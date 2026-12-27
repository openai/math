module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EW
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Itinerary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PathTame

/-! # Chain and sum estimates on the Shore -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound



open Depth

namespace Shore

variable {R : P2.Realization} {I J : Type}
variable {u v a b a' b' : I → ℝ}


section chain

lemma Hom.Rep.chain {n : ℕ} {X : Fin (n+1) → Shore R}
    {q : Fin (n+1) → ℝ}
    {f : ∀ j : Fin n, X (src j) ⟶ X (tgt j)}
    {m : ∀ j : Fin n, (X (src j)).sea (q (src j)) ⟶ (X (tgt j)).sea (q (tgt j))}
    (h : ∀ j, (f j).Rep (m j)) :
    (BSD.chain f).Rep
      (BSD.chain (X := fun i => (X i).sea (q i)) m) := by
  induction n with
  | zero => rw [chain_nil,chain_nil]; exact .id ..
  | succ n ih =>
    rw [chain_cons,chain_cons (X := fun i => (X i).sea (q i))]
    exact (h _).comp (ih (X := X ∘ tgt) (q := q ∘ tgt)
      (f := fun j => f (tgt j)) (m := fun j => m (tgt j)) (fun j => h (tgt j)))


lemma Hom.Zone.chain {n : ℕ} {X : Fin (n+1) → Shore R}
    {f : ∀ j : Fin n, X (src j) ⟶ X (tgt j)}
    {w : Place ℚ} {a b e : Fin n → ℝ}
    (h : ∀ j, (f j).Zone w (a j) (b j) (e j))
    (hab : ∀ j, a j ≤ b j) (he : ∀ j, 0 ≤ e j) :
    (BSD.chain f).Zone w (∑ j, a j) (∑ j, b j)
      (Real.exp (∑ j, |b j|) * ∑ j, e j) := by
  induction n with
  | zero =>
    rw [chain_nil]
    intro p _ x
    exact .id (by simp)
  | succ n ih =>
    have s := ih (X := X ∘ tgt) (f := fun j => f (tgt j)) (a := a ∘ tgt)
        (b := b ∘ tgt) (e := e ∘ tgt) (fun j => h (tgt j)) (fun j => hab (tgt j))
        (fun j => he (tgt j))
    rw [chain_cons, sum_tgt, sum_tgt b, sum_tgt (fun j => |b j|), sum_tgt e]
    refine ((h _).comp s (hab _) (Finset.sum_le_sum (fun j _ => hab (tgt j))) (he _)).mono ?_
    have k := le_add_of_nonneg_left (a := ∑ j, |b (tgt j)|) (abs_nonneg (b fstV))
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      ((Finset.sum_le_sum fun j _ => le_abs_self (b (tgt j))).trans k)) (he _))
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr k)
        (Finset.sum_nonneg fun j _ => he (tgt j)))

lemma EW.cost {X Y : I → Shore R} {w : I → Place ℚ}
    {q r : I → ℝ} {f : ∀ i, X i ⟶ Y i}
    (h : EW u v w q r a b f) :
    ∃ c, ∀ i, (f i).Zone (w i) (a i) (b i) (Real.exp (c * (1 + |v i|))) :=
  let ⟨_,m,z⟩ := h.zone
  let ⟨_,_,k⟩ := m.bound
  ⟨_,fun i => (z i).mono (le_of_abs_le (k i))⟩

variable {n : I → ℕ}
variable {a b : ∀ i, Fin (n i) → ℝ}

private lemma lin_subsum (ha : Lin v (fun i => ∑ j, |a i j|))
    (s : ∀ i, Finset (Fin (n i))) :
    Lin v (fun i => ∑ j ∈ s i, a i j) :=
  ha.of_le fun _ => (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => abs_nonneg _)).trans (le_abs_self _))

lemma ARuns.chain {X : ∀ i, Fin (n i+1) → L R}
    {f : ∀ i j, X i (src j) ⟶ X i (tgt j)}
    (m : Poly u v) (mn : Poly u (fun i => n i))
    (ha : Lin v (fun i => ∑ j, |a i j|)) (hb : Lin v (fun i => ∑ j, |b i j|))
    (hx : RT u (fun i => X i fstV))
    (h : ARuns (fun p : Σ i, Fin (n i) => u p.1) (v ∘ Sigma.fst)
      (fun p => a p.1 p.2) (fun p => b p.1 p.2) (fun p => f p.1 p.2)) :
    ARuns u v (fun i => ∑ j, a i j) (fun i => ∑ j, b i j)
      (fun i => BSD.chain (f i)) := by
  obtain ⟨l,g,r,d⟩ := h.regular (m.comp _)
  let k i j := l ⟨i,j⟩
  refine ⟨⟨lin_subsum ha _,lin_subsum hb _,fun i =>
    Finset.sum_le_sum (fun j _ => g.ab ⟨i,j⟩)⟩,_,Cruise.chain (l:=k) g ?_,
    (RWt.chain_L (X := fun i j => (X i j).seq) (F := fun i j => (f i j).mat) (l:=k)
      mn hx d r).congr (fun i => (MatSystem.mat_chain _).symm)⟩
  exact (lin_subsum (a := fun (p : Σ i, Fin (n i)) j => a p.1 j) (ha.comp Sigma.fst) _).neg.exp

lemma EW.chain {X : ∀ i, Fin (n i+1) → Shore R}
    {w : I → Place ℚ} {q : ∀ i, Fin (n i+1) → ℝ}
    {f : ∀ i j, X i (src j) ⟶ X i (tgt j)}
    (m : Poly u v) (mn : Poly u (fun i => n i))
    (ha : Lin v (fun i => ∑ j, |a i j|)) (hb : Lin v (fun i => ∑ j, |b i j|))
    (en : ExpLin v (fun i => n i))
    (hx : Deck u w (fun i => q i fstV) (fun i => X i fstV))
    (h : EW (fun p : Σ i, Fin (n i) => u p.1) (v ∘ Sigma.fst) (w ∘ Sigma.fst)
      (fun p => q p.1 (src p.2)) (fun p => q p.1 (tgt p.2))
      (fun p => a p.1 p.2) (fun p => b p.1 p.2) (fun p => f p.1 p.2)) :
    EW u v w (fun i => q i fstV) (fun i => q i lastV)
      (fun i => ∑ j, a i j) (fun i => ∑ j, b i j)
      (fun i => BSD.chain (f i)) := by
  let rep i j : (X i (src j)).sea (q i (src j)) ⟶ (X i (tgt j)).sea (q i (tgt j)) := (h.reaches ⟨i,j⟩).rep
  obtain ⟨c,e⟩ := h.cost
  have ec := (((Lin.const v 1).add (Lin.refl v).abs).const_mul c).exp
  refine .of_rep (fun i => Hom.Rep.chain (m:=rep i) (q:=q i)
    (fun j => (h.reaches ⟨i,j⟩).spec)) ?_ ?_ (hb.exp.mul (en.mul ec)) ?_
  · exact (ARuns.chain (X:=fun i j => (X i j).B) (f:=fun i j => (f i j).betti)
      m mn ha hb hx.betti h.betti).congr (fun i => (map_chain (f i) (Shore.betti R)).symm)

  · exact (ARuns.chain (X:=fun i j => (X i j).LA (q i j) (w i))
      (f:=fun i j => (rep i j).localMap (w i))
      m mn ha hb hx.la (h.rep (m:=fun p => rep p.1 p.2) (fun p => (h.reaches ⟨p.1,p.2⟩).spec))).congr (fun i =>
        (map_chain (X:=fun j => (X i j).sea (q i j)) (rep i)
          (Atlantic.localFunctor (w i))).symm)
  · intro i
    simpa using Hom.Zone.chain (f:=f i) (a:=a i) (b:=b i)
      (e:=fun _ => Real.exp (c * (1 + |v i|))) (w:=w i)
      (fun j => e ⟨i,j⟩) (fun j => h.span.le ⟨i,j⟩) (fun _ => (Real.exp_pos _).le)

end chain

section sum
variable {J : I → Type} [∀ i, Fintype (J i)]

lemma ARuns.sum {X Y : I → L R} {f : ∀ i, J i → (X i ⟶ Y i)}
    (s : Span v a b) (hx : RT u X) (hy : RT u Y)
    (c : Moderate u (fun i => Fintype.card (J i)))
    (h : ARuns (fun p : Σ i, J i => u p.1) (v ∘ Sigma.fst)
      (a ∘ Sigma.fst) (b ∘ Sigma.fst) (fun p => f p.1 p.2)) :
    ARuns u v a b (fun i => ∑ j, f i j) := by
  obtain ⟨t,_,z⟩ := h.envelope
  refine ⟨s,_,.envelope_cruise v s.le t, ?_⟩
  simp only [Weight, MatSystem.mat_sum]
  exact RWt.sum hx hy c z


lemma EW.sum {X Y : I → Shore R} {f : ∀ i, J i → (X i ⟶ Y i)}
    {q r : I → ℝ} {w : I → Place ℚ}
    (s : Span v a b) (hx : Deck u w q X) (hy : Deck u w r Y)
    (c : Moderate u (fun i => Fintype.card (J i)))
    (h : EW (fun p : Σ i, J i => u p.1) (v ∘ Sigma.fst) (w ∘ Sigma.fst)
      (q ∘ Sigma.fst) (r ∘ Sigma.fst) (a ∘ Sigma.fst) (b ∘ Sigma.fst)
      (fun p => f p.1 p.2)) :
    EW u v w q r a b (fun i => ∑ j, f i j) := by
  let rep i (j : J i) : (X i).sea (q i) ⟶ (Y i).sea (r i) := (h.reaches ⟨i,j⟩).rep
  obtain ⟨t,z⟩ := h.cost
  refine .of_rep (fun i => Hom.Rep.sum (m:=rep i) (fun j _ => (h.reaches ⟨i,j⟩).spec))
    ?_ ?_ (((Lin.const v 1).add (Lin.refl v).abs).const_mul t).exp ?_
  · simp only [sum_betti]
    exact .sum s hx.betti hy.betti c h.betti
  · simp only [Atlantic.Hom.localMap_sum]
    exact .sum s hx.la hy.la c (h.rep (m:=fun p => rep p.1 p.2)
      (fun p => (h.reaches ⟨p.1,p.2⟩).spec))
  · exact fun i p hp x => .sum (fun j _ => z ⟨i,j⟩ p hp x)

end sum

section word

variable {α : Type*} {E : α → α → Type*} {x y : I → α}
variable {w : I → Place ℚ} {q r : I → ℝ}

private def mile {n : ℕ} (b : Fin n → ℝ) (j : Fin (n+1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j.val), |b k|

private lemma mile_fst {n} (b : Fin n → ℝ) : mile b fstV = 0 := by simp [mile]
private lemma mile_last {n} (b : Fin n → ℝ) : mile b lastV = ∑ j, |b j| := by
  simp [mile]

private lemma mile_step {n} (b : Fin n → ℝ) (j : Fin n) :
    mile b (src j) + |b j| = mile b (tgt j) := by
  unfold mile
  rw [add_comm,← Finset.sum_insert (f := fun k => |b k|) (by simp)]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext; simp; omega

lemma EW.word
    (F : Word.Val E (Shore R))
    (a b : ∀ {x y}, E x y → ℝ)
    (p : ∀ i, Word E (x i) (y i))
    (hu : ∀ x, F.unit x = 𝟙 _)
    (m : Poly u v) (mn : Poly u (fun i => (p i).length))
    (ha : Lin v (fun i => (p i).weight (fun e => |a e|)))
    (hb : Lin v (fun i => (p i).weight (fun e => |b e|)))
    (en : ExpLin v (fun i => (p i).length))
    (hx : Deck u w q (fun i => F.X (x i)))
    (step : ∀ {J : Type} (t : J → I) {x' y' : J → α}
      (e : ∀ j, E (x' j) (y' j)) {s : J → ℝ},
      (∀ j, (p (t j)).Uses (e j)) → Lin (v ∘ t) s → (∀ j, 0 ≤ s j) →
      EW (u ∘ t) (v ∘ t) (w ∘ t) (fun j => q (t j) + s j) (fun j => q (t j) + s j + |b (e j)|)
        (fun j => a (e j)) (fun j => b (e j)) (fun j => F.step (e j))) :
    EW u v w q (fun i => q i + (p i).weight (fun e => |b e|))
      (fun i => (p i).weight a) (fun i => (p i).weight b)
      (fun i => (p i).eval F) := by
  induction x,y,p using Word.family_chain with
  | chains n x f =>
    simp only [Word.length_ofChain, Word.weight_ofChain] at mn ha hb en

    let d i k := b (f i k)
    let s (j : Σ i, Fin (n i)) := mile (d j.1) (src j.2)
    have pos : ∀ j, 0 ≤ s j := fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have lin : Lin (v ∘ Sigma.fst) s := by
      refine (hb.comp Sigma.fst).of_le fun j => ?_
      rw [abs_of_nonneg (pos j)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => abs_nonneg _)).trans (le_abs_self _)
    have h := step Sigma.fst (fun j => f j.1 j.2) (fun _ => Word.ofChain_uses ..) lin pos
    rw [show (fun j => q j.1 + s j + |b (f j.1 j.2)|) =
      fun (j : Σ i, Fin (n i)) => q j.1 + mile (d j.1) (tgt j.2) from
        funext (fun _ => by rw [add_assoc, ← mile_step])] at h
    have k := EW.chain (X:=fun i j => F.X (x i j)) (q:=fun i j => q i + mile (d i) j)
      (f:=fun i j => F.step (f i j)) (a:=fun i j => a (f i j)) (b:=d) (w:=w)
      m mn ha hb en (by simpa only [mile_fst,add_zero] using hx) h
    simp only [mile_fst,mile_last,add_zero] at k
    simp only [Word.weight_ofChain,Word.eval_ofChain,hu,Category.id_comp]
    exact k

lemma EW.sign {X Y : I → Shore R} {f : ∀ i, X i ⟶ Y i}
    (h : EW u v w q r a b f) (s : I → Bool) :
    EW u v w q r a b (fun i => Expr.sign (s i) (f i)) := by
  apply EW.glue (fun i => s i)
  · exact (h.reindex Subtype.val).congr (fun i => by rw [i.property]; rfl)
  · exact (h.neg.reindex Subtype.val).congr
      (fun i => by rw [Bool.eq_false_iff.mpr i.property]; rfl)

private lemma sum_get {A B : Type*} [AddCommMonoid B] (s : Multiset A) (f : A → B) :
    (s.map f).sum = ∑ j, f (s.toList.get j) := by
  have eq : (List.ofFn s.toList.get : Multiset A) = s := by
    rw [List.ofFn_get, Multiset.coe_toList]
  conv_lhs => rw [← eq]
  change ((List.ofFn _).map f).sum = _
  rw [List.map_ofFn,List.sum_ofFn]
  rfl


lemma EW.expr (F : Word.Val E (Shore R)) (p : ∀ i, Expr E (x i) (y i))
    (s : Span v a b)
    (hx : Deck u w q (fun i => F.X (x i)))
    (hy : Deck u w r (fun i => F.X (y i)))
    (c : Moderate u (fun i => (p i).card))
    (h : ∀ {J : Type} (t : J → I) (e : ∀ j, Bool × Word E (x (t j)) (y (t j))),
      (∀ j, e j ∈ p (t j)) →
      EW (u ∘ t) (v ∘ t) (w ∘ t) (q ∘ t) (r ∘ t) (a ∘ t) (b ∘ t)
        (fun j => (e j).2.eval F)) :
    EW u v w q r a b (fun i => (p i).eval F) := by
  simp only [Expr.eval,Expr.collect,sum_get]
  refine EW.sum (J:=fun i => Fin (p i).toList.length)
    (f:=fun i j => Expr.sign ((p i).toList.get j).1 (((p i).toList.get j).2.eval F))
    s hx hy (by simpa only [Fintype.card_fin, Multiset.length_toList] using c) ?_
  exact ((h Sigma.fst (fun j : Σ i, Fin (p i).toList.length => (p j.1).toList.get j.2)
      (fun _ => Multiset.mem_toList.mp (List.get_mem ..))).sign (fun j => ((p j.1).toList.get j.2).1))

end word

namespace EW
variable {X Y Z : I → Shore R} {w : I → Place ℚ} {q r t : I → ℝ}
    {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}

lemma zero_comp (h : EW u v w q r 0 0 f) (k : EW u v w r t a b g)
    (m : Poly u v) :
    EW u v w q t a b (fun i => f i ≫ g i) := by
  simpa only [zero_add] using h.comp k m

lemma comp_zero (h : EW u v w q r a b f) (k : EW u v w r t 0 0 g)
    (m : Poly u v) :
    EW u v w q t a b (fun i => f i ≫ g i) := by
  simpa only [add_zero] using h.comp k m

lemma pre (h : EW u v w q r a b f) (m : Poly u v)
    (hx : Tame u X) (mt : Poly u t) (mq : Poly u q)
    (mw : Moderate u (fun i => (w i).sizeR)) (k : t ≤ q) :
    EW u v w t r a b f :=
  ((hx.incEW v mt mq mw k).zero_comp h m).congr (fun i => Category.id_comp (f i))

end EW
end Shore
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
