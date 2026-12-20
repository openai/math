module
public import OAI.NumberTheory.BSD.C02.Spray.Read
public import OAI.NumberTheory.BSD.C02.Shear.Fmt

/-!
Spray tensor algebra, in particular laws up to format matching.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open scoped Classical

namespace Format.Corresponds

variable {S : Type} {F G F' G' : Format S} {r : ℝ → ℝ → Prop}
variable {A : Type*} [Zero A] {x : F → A} {x' : F' → A}

lemma pair (h : Corresponds r F F' x x') {y : G → A} {y' : G' → A}
    (h' : Corresponds r G G' y y') {t u : Finset S} (ht : t.Nonempty) (hu : u.Nonempty)
    (he : F.tags G t = F'.tags G' u) :
    Corresponds r (F.direct G t ht) (F'.direct G' u hu) (Sum.elim x y) (Sum.elim x' y') := by
  obtain ⟨I,a,b,w,xs,ys,p,v⟩ := h
  obtain ⟨J,a',b',w',xs',ys',p',v'⟩ := h'
  refine ⟨I ⊕ J, Sum.map a a', Sum.map b b', ?_,?_,?_,?_,?_⟩
  · rintro s (i | i) (j | j)
    <;> simp only [Sum.map_inl, Sum.map_inr, rel_direct_inl, rel_direct_inr,
      rel_direct_inl_inr, rel_direct_inr_inl, w, w', he]
  · rintro (i | i) h
    · obtain ⟨j,rfl⟩ := xs i h
      exact ⟨.inl j,rfl⟩
    · obtain ⟨j,rfl⟩ := xs' i h
      exact ⟨.inr j,rfl⟩
  · rintro (i | i) h
    · obtain ⟨j,rfl⟩ := ys i h
      exact ⟨.inl j,rfl⟩
    · obtain ⟨j,rfl⟩ := ys' i h
      exact ⟨.inr j,rfl⟩
  · rintro (i | i)
    · exact p i
    · exact p' i
  · rintro (i | i)
    · exact v i
    · exact v' i

end Format.Corresponds

namespace Spray

variable {K : Type} [Field K] {A B C D E F : Slot}

lemma Match.id (x : Spray K B A) : x.Match x := Format.Match.refl ..

lemma MatchLE.id (x : Spray K B A) : x.MatchLE x := Format.MatchLE.refl ..

variable {x y : Spray K B A}

lemma Match.of_eq (h : x = y) : x.Match y := by cases h; exact .id x

lemma Match.equiv (e : x.fmt ≃ y.fmt)
    (rel : ∀ s i j, y.fmt.rel s (e i) (e j) ↔ x.fmt.rel s i j)
    (score : ∀ i, y.fmt.score (e i) = x.fmt.score i)
    (val : ∀ i b a, y.val (e i) b a = x.val i b a) :
    x.Match y :=
  Format.Match.of_equiv e rel score fun i => funext fun _ => funext (val i _)

lemma vanishing (h : x.val = 0) : x.Match 0 := by
  unfold Spray.Match
  rw [h]
  exact .zero ..

lemma MatchLE.relabel (h : x.MatchLE y) (e : B ≃ C) :
    (x.remap e).MatchLE (y.remap e) :=
  h.post (fun f c => f (e.symm c)) rfl

lemma MatchLE.reshift' (h : x.MatchLE y) (t : ℝ) : (x.shift t).MatchLE (y.shift t) :=
  Format.MatchLE.shift h le_rfl

lemma MatchLE.repost (h : x.MatchLE y) (m : Matrix D A K) :
    (x.post m).MatchLE (y.post m) :=
  h.post (fun f b d => ∑ a, m d a * f b a) (by ext; simp)

lemma MatchLE.kron (h : x.MatchLE y) {x' y' : Spray K C D} (h' : x'.MatchLE y') :
    (x.kron x').MatchLE (y.kron y') :=
  Format.MatchLE.prod h h'
    (fun f g (b : ↥(B*C)) (a : ↥(A*D)) => f b.1 a.1 * g b.2 a.2)
    (by intro; ext; simp) (by intro; ext; simp)

lemma MatchLE.mingle (h : x.MatchLE y) {z w : Spray K B A} (h' : z.MatchLE w)
    {t : Finset Arena2} (ht : t.Nonempty) (e : x.fmt.tags z.fmt t = y.fmt.tags w.fmt t) :
    (x.merge t ht z).MatchLE (y.merge t ht w) :=
  h.pair h' ht ht e

@[implicit_reducible]
def expanded (x : Spray K B A) : Spray K B A :=
  ⟨x.fmt.expand, Function.extend x.fmt.embed x.val 0⟩

lemma match_expanded (x : Spray K B A) : x.Match x.expanded :=
  x.fmt.emb_embed.match_extend _

lemma supp_expanded (x : Spray K B A) : x.expanded.fmt.supp = x.fmt.supp :=
  x.fmt.supp_expand

variable (x : Spray K B A)

lemma post_one [DecidableEq A] : x.post (1 : Matrix A A K) = x := by
  cases x
  simp [post,Matrix.one_apply]

lemma post_mul (m : Matrix D E K) (n : Matrix E A K) :
    x.post (m*n) = (x.post n).post m := by
  unfold post
  congr 1
  ext
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma post_zero (D : Slot) : (x.post (0 : Matrix D A K)).Match 0 :=
  vanishing (by ext; simp [post])

lemma post_perm [DecidableEq A] (e : A ≃ D) :
    post (D := D) ((1 : Matrix A A K).submatrix e.symm id) x = x.reindex e := by
  simp [post, reindex, Matrix.one_apply]

lemma post_scalar_val [DecidableEq A] (c : K) (i b a) :
    (x.post (c • (1 : Matrix A A K))).val i b a = c * x.val i b a := by
  simp [post, Matrix.one_apply]

open scoped Kronecker

lemma post_kron (y : Spray K C D) (m : Matrix E A K) (n : Matrix F D K) :
    post (D := E*F) (m ⊗ₖ n) (x.kron y) = (x.post m).kron (y.post n) := by
  unfold post kron
  congr 1
  ext i b a
  dsimp only
  erw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

lemma post_merge (y : Spray K B A) (t : Finset Arena2) (ht) (m : Matrix D A K) :
    (x.merge t ht y).post m = (x.post m).merge t ht (y.post m) := by
  unfold post merge
  congr 1
  ext i
  cases i <;> rfl

lemma remap_origin (K : Type) [Field K] (A : Slot) (e : B ≃ C) :
    ((origin K B A).remap e).Match (origin K C A) := by
  refine .equiv (Equiv.prodCongr (.refl _) e) ?_ (fun _ => rfl) ?_
  · intro s i j
    exact imp_congr_right fun _ => Equiv.apply_eq_iff_eq ..
  · intro i b a
    simp only [remap, origin, core]
    exact if_congr (Equiv.eq_symm_apply ..).symm rfl rfl

lemma kron_comm (y : Spray K C D) :
    (reindex (Equiv.prodComm ..) ((x.kron y).remap (Equiv.prodComm ..))).Match (y.kron x) := by
  refine .equiv (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ => add_comm ..)
    (fun _ _ _ => mul_comm ..)

lemma kron_assoc (y : Spray K C D) (z : Spray K E F) :
    (reindex (Equiv.prodAssoc ..) (((x.kron y).kron z).remap (Equiv.prodAssoc ..))).Match
      (x.kron (y.kron z)) := by
  refine .equiv (Equiv.prodAssoc ..) (fun _ _ _ => and_assoc.symm)
    (fun _ => (add_assoc ..).symm) (fun _ _ _ => (mul_assoc ..).symm)

lemma kron_unit :
    (reindex (Equiv.prodPUnit ..)
      ((x.kron (origin K 1 1)).remap (Equiv.prodPUnit ..))).Match x := by
  -- origin's format has carrier `Unit × Unit`
  refine .equiv ⟨Prod.fst, fun i => (i,(),()), fun _ => rfl, fun _ => rfl⟩ ?_
    (fun _ => (add_zero _).symm) ?_
  · rintro s ⟨i,⟨⟨⟩,⟨⟩⟩⟩ ⟨j,⟨⟨⟩,⟨⟩⟩⟩; exact ⟨fun h => ⟨h, fun _ => rfl⟩, fun h => h.1⟩
  · rintro ⟨i,⟨⟨⟩,⟨⟩⟩⟩ b a
    change x.val i b a = x.val i b a * (origin K 1 1).val ((),()) () ()
    simp [origin, core]

lemma delta_split {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p ↔ q ∧ r) :
    (if p then (1:K) else 0) = (if q then 1 else 0) * if r then 1 else 0 := by
  by_cases hq : q <;> simp [h,hq]

lemma kron_origin (K : Type) [Field K] (B A C D : Slot) :
    ((origin K B A).kron (origin K C D)).Match (origin K (B*C) (A*D)) := by
  let e := Equiv.prodProdProdComm A B D C
  refine .equiv e ?_ (fun _ => (add_zero _).symm) ?_
  · intro s i j
    refine (imp_congr_right fun _ => e.injective.eq_iff).trans ?_
    exact ⟨fun h => ⟨fun p => congrArg Prod.fst (h p), fun p => congrArg Prod.snd (h p)⟩,
      fun h p => Prod.ext (h.1 p) (h.2 p)⟩
  · intro i b a
    have h : e i = (a,b) ↔ i.1 = (a.1,b.1) ∧ i.2 = (a.2,b.2) :=
      (e.eq_symm_apply.symm).trans Prod.ext_iff
    simp only [kron, origin, core]
    exact delta_split h

lemma merge_comm (y : Spray K B A) (t : Finset Arena2) (ht) :
    (x.merge t ht y).Match (y.merge t ht x) := by
  refine .equiv (Equiv.sumComm _ _) ?_ (by rintro (_|_) <;> rfl)
    (by rintro (_|_) <;> intros <;> rfl)
  intro s i j
  change (y.fmt.direct x.fmt t ht).rel s (Sum.swap i) (Sum.swap j) ↔
    (x.fmt.direct y.fmt t ht).rel s i j
  cases i <;> cases j <;> simp [Format.tags, Set.union_comm]

lemma merge_kron (y : Spray K B A) (z : Spray K C D) (t : Finset Arena2) (ht)
    (hz : z.fmt.supp ⊆ ↑t) :
    ((x.merge t ht y).kron z).Match ((x.kron z).merge t ht (y.kron z)) := by
  refine .equiv (Equiv.sumProdDistrib ..) ?_
    (by rintro ⟨(_|_),_⟩ <;> rfl) (by rintro ⟨(_|_),_⟩ <;> intros <;> rfl)
  intro s
  have tags : (x.fmt * z.fmt).tags (y.fmt * z.fmt) t = x.fmt.tags y.fmt t := by
    simp only [Format.tags,Format.supp_mul]
    ext v; specialize @hz v; simp only [Set.mem_union]; tauto
  have aux (i j) (h : s ∉ x.fmt.tags y.fmt t) : z.fmt.rel s i j := by
    by_contra hn; exact h (.inl (hz ⟨i,j,hn⟩))
  let f (i : x.fmt ⊕ y.fmt) (a : z.fmt) :
      ↥(x.fmt*z.fmt).slot ⊕ ↥(y.fmt*z.fmt).slot :=
    Equiv.sumProdDistrib _ _ _ (i,a)
  rintro ⟨i,a⟩ ⟨j,b⟩
  change ((x.fmt*z.fmt).direct (y.fmt*z.fmt) t ht).rel s (f i a) (f j b) ↔
    (x.fmt.direct y.fmt t ht).rel s i j ∧ z.fmt.rel s a b
  have l i a : f (Sum.inl i) a = Sum.inl (i,a) := rfl
  have r i a : f (Sum.inr i) a = Sum.inr (i,a) := rfl
  cases i <;> cases j
  · erw [l, l, Format.rel_direct_inl, Format.rel_direct_inl]; rfl
  · erw [l, r, Format.rel_direct_inl_inr, Format.rel_direct_inl_inr, tags]
    exact ⟨fun h => ⟨h,aux a b h⟩, And.left⟩
  · erw [l, r, Format.rel_direct_inr_inl, Format.rel_direct_inr_inl, tags]
    exact ⟨fun h => ⟨h,aux a b h⟩, And.left⟩
  · erw [r, r, Format.rel_direct_inr, Format.rel_direct_inr]; rfl

end Spray
end OAI.NumberTheory.BSD.C02
