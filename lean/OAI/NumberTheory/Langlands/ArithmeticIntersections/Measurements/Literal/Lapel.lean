module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Pass

/-!
# Small tags are interchangeable with grade-zero ports at a vertical site
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC Filter

open Classical

variable {s : Scale}
variable {I : Type} [Finite I]

namespace Bundle

abbrev tinySpace (s : Scale) (I : Type) [Finite I] : Space s where
  grade := 0
  basis _ := I
  fintype _ := Fintype.ofFinite _
  bound := ⟨@Fintype.card I (Fintype.ofFinite _), .of_forall fun _ => by simp⟩

abbrev tiny (t : ℝ) (v : I → ℝ) : Bundle s :=
  leaf (tinySpace s I) t
    { val := fun _ => v
      bound := by
        obtain ⟨c,h⟩ := (Set.finite_range (fun i => |v i|)).bddAbove
        exact ⟨c,.of_forall fun _ i => h ⟨i,rfl⟩⟩ }

lemma score_tiny (t : ℝ) (v : I → ℝ) (k i) : (tiny (s := s) t v).score k i = v i :=
  score_leaf ..

lemma grade_tiny (t : ℝ) (v : I → ℝ) : (tiny (s := s) t v).grade = 0 := grade_leaf ..

end Bundle

namespace Reader.Law

variable {F : Type} [CommRing F] {p : Budget s F}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable {D : ProbeData.{1}} {r : Reader s F N D}
variable (h : r.Law p)
include h

variable [Finite L]
variable (t : ℝ) (v : I → ℝ)

/-- Compose along tiny tags. -/
theorem button (x : Book N) {f : Entries F L A B (T ⊗ₜₛ .single x v)}
    {g : Entries F L A' B' (.single x (-v))}
    (hf : Valid p A B (T ⊗ₜₛ .single x v) f) (hg : Valid p A' B' (.single x (-v)) g) :
    let cut : Entries F L (A ⊗ᵦ A') (B ⊗ᵦ B') T :=
      fun l u k b a => ∑ᶠ i, f l (u,i) k b.1 a.1 * g l i k b.2 a.2
    Valid p _ _ T cut ∧
    r.read (A ⊗ᵦ A') (B ⊗ᵦ B') T cut ≤
      r.read A B (T ⊗ₜₛ .single x v) f * r.read A' B' (.single x (-v)) g := by
  intro cut
  rw [← h.tensor hf hg]
  let e (w : (T.Val × I) × I) : Option T.Val := if w.1.2 = w.2 then some w.1.1 else none
  have he (w u) : e w = some u ↔ w.1.2 = w.2 ∧ w.1.1 = u := by simp [e]
  refine h.squeeze_tag (hf.tensor hg) e (fun _ => True) ⟨?_,?_⟩
    (fun _ _ => .of_forall fun _ _ _ _ => trivial) ?_ ?_
  · intro w _ E
    refine ⟨x, fun z _ h => ?_⟩
    unfold e at *
    rw [← (Tags.single_eqAt ..).mp h.1.2 rfl, ← (Tags.single_eqAt ..).mp h.2 rfl]
    split at E
    · cases E
    · rw [ite_eq_right (by assumption)]
  · intro w z _ _ k l E E' x h
    rw [← ((he ..).mp E).2, ← ((he ..).mp E').2]
    exact h.1.1
  · intro w u _ E
    obtain ⟨e,rfl⟩ := (he ..).mp E
    change _ ≤ _ + v w.1.2 + -v w.2
    rw [e,add_neg_cancel_right]
  · intro l u
    refine .of_forall fun k b a => ?_
    let := Fintype.ofFinite T.Val
    let := Fintype.ofFinite I
    change cut l u k b a = ∑ᶠ w : (T.Val × I) × I, _
    simp [cut,he,finsum_eq_sum_of_fintype,Fintype.sum_prod_type,ite_and]

omit h in
private lemma flip {X Y : Prop} {α : Type*} [PartialOrder α] {a b : α}
    (hx : X → Y ∧ b ≤ a) (hy : Y → X ∧ a ≤ b) : (X ↔ Y) ∧ (X → a = b) :=
  ⟨⟨fun v => (hx v).1, fun v => (hy v).1⟩,
    fun v => le_antisymm (hy (hx v).1).2 (hx v).2⟩

theorem port_out (f : Entries F L A (B ⊗ᵦ .tiny t v) T) :
    let g : Entries F L A B (T ⊗ₜₛ .single (0,t) v) :=
      fun l u k b a => f l u.1 k (b,u.2) a
    (Valid p A (B ⊗ᵦ .tiny t v) T f ↔ Valid p A B (T ⊗ₜₛ .single (0,t) v) g) ∧
    (Valid p A (B ⊗ᵦ .tiny t v) T f →
      r.read A (B ⊗ᵦ .tiny t v) T f = r.read A B (T ⊗ₜₛ .single (0,t) v) g) := by
  intro g
  let Z : Bundle s := .tiny t v
  have hz : Z.At t := fun _ => rfl
  have he : (Bundle.one (s := s)).At t := fun i => Empty.elim i
  have gr : Z.grade = (Bundle.one (s := s)).grade :=
    (Bundle.grade_tiny ..).trans Bundle.grade_one.symm
  apply flip
  · intro hf
    let m : I → Block F Z.opp .one :=
      fun i _ _ a => if i = a then 1 else 0
    obtain ⟨vm,c⟩ := h.instant_cheap (A := Z.opp) hz he gr v m (by
      intros; unfold m; split <;> simp) (by
      refine .of_forall fun k i b a ne => ?_
      obtain rfl : i = a := of_not_not fun e => ne (ite_eq_right e)
      simp [Z]) L
    have d := Free.delta (p := p) B
    let U : Tag N := .single (0,t) v
    let n : Entries F L (B ⊗ᵦ Z).opp B U :=
      fun _ i _ b a => if (b,i) = a then 1 else 0
    have e := h.tensor d.valid vm
    obtain ⟨vn,e'⟩ := h.iso (d.valid.tensor vm)
      (.oppPair ..) (.symm (.right _))
      (U := U) (g := n) (Equiv.punitProd _).symm
      (fun _ _ _ => ⟨fun e => ⟨trivial,e⟩,And.right⟩)
      (fun _ => (zero_add _).symm) (by
        intro l i
        refine .of_forall fun k b a => ?_
        change _ = (if b = a.1 then 1 else 0) * m i k () a.2
        simp only [n,m,Prod.ext_iff,ite_mul,one_mul,zero_mul,ite_and])
    have cn := (e'.trans e).trans_le ((mul_le_mul' (d.cheap h L) c).trans (one_mul _).le)
    have E : g = fun l u k b a => ∑ᶠ z, n l u.2 k b z * f l u.1 k z a := by
      funext l u k b a
      rw [finsum_eq_single _ (b,u.2) (by intro z ne; simp [n,ne.symm])]
      simp [n,g]
    rw [E]
    exact ⟨hf.seq vn, (h.seq hf vn).trans ((mul_le_mul' le_rfl cn).trans (mul_one _).le)⟩
  · intro hg
    let m : I → Block F .one Z :=
      fun i _ b _ => if i = b then 1 else 0
    obtain ⟨vm,c⟩ := h.instant_cheap he hz gr.symm (-v) m (by
      intros; unfold m; split <;> simp) (by
      refine .of_forall fun k i b a ne => ?_
      obtain rfl : i = b := of_not_not fun e => ne (ite_eq_right e)
      simp [Z]) L
    obtain ⟨v',le⟩ := h.button v (0,t) hg vm
    refine (h.rewire v' (.symm (.right _)) (.refl _) (g := f) ?_).imp
      id (fun e => e.trans_le (le.trans ((mul_le_mul' le_rfl c).trans (mul_one _).le)))
    intro l u
    refine .of_forall fun k b a => ?_
    change _ = ∑ᶠ i, g l (u,i) k b.1 a * m i k b.2 ()
    rw [finsum_eq_single _ b.2 (by intro i n; simp [m,n])]
    simp [m,g]

theorem port_in (f : Entries F L (A ⊗ᵦ .tiny t v) B T) :
    let g : Entries F L A B (T ⊗ₜₛ .single (0,t) v) :=
      fun l u k b a => f l u.1 k b (a,u.2)
    (Valid p (A ⊗ᵦ .tiny t v) B T f ↔ Valid p A B (T ⊗ₜₛ .single (0,t) v) g) ∧
    (Valid p (A ⊗ᵦ .tiny t v) B T f →
      r.read (A ⊗ᵦ .tiny t v) B T f = r.read A B (T ⊗ₜₛ .single (0,t) v) g) := by
  intro g
  let Z : Bundle s := .tiny t v
  have hz : Z.At t := fun _ => rfl
  have he : (Bundle.one (s := s)).At t := fun i => Empty.elim i
  have gr : Z.grade = (Bundle.one (s := s)).grade :=
    (Bundle.grade_tiny ..).trans Bundle.grade_one.symm
  apply flip
  · intro hf
    let m : I → Block F .one Z.opp :=
      fun i _ b _ => if i = b then 1 else 0
    obtain ⟨vm,c⟩ := h.instant_cheap (B := Z.opp) he hz gr.symm v m (by
      intros; unfold m; split <;> simp) (by
      refine .of_forall fun k i b a ne => ?_
      obtain rfl : i = b := of_not_not fun e => ne (ite_eq_right e)
      simp [Z]) L
    have d := Free.opp_delta (p := p) A
    let U : Tag N := .single (0,t) v
    let n : Entries F L A (A ⊗ᵦ Z).opp U :=
      fun _ i _ b a => if b = (a,i) then 1 else 0
    have e := h.tensor d.valid vm
    obtain ⟨vn,e'⟩ := h.iso (d.valid.tensor vm)
      (.symm (.right _)) (.oppPair ..)
      (U := U) (g := n) (Equiv.punitProd _).symm
      (fun _ _ _ => ⟨fun e => ⟨trivial,e⟩,And.right⟩)
      (fun _ => (zero_add _).symm) (by
        intro l i
        refine .of_forall fun k b a => ?_
        change _ = (if b.1 = a then 1 else 0) * m i k b.2 ()
        simp only [n,m,Prod.ext_iff,ite_mul,one_mul,zero_mul,ite_and]
        rw [eq_comm (a := i)])
    have cn := (e'.trans e).trans_le ((mul_le_mul' (d.cheap h L) c).trans (one_mul _).le)
    obtain ⟨vc,le⟩ := h.seqOpp vn hf
    refine (h.iso vc (.refl _) (.refl _) (Equiv.prodComm ..)
      (fun _ _ _ => and_comm) (fun _ => add_comm ..) ?_).imp
      id (fun e => e.trans_le (le.trans ((mul_le_mul' cn le_rfl).trans (one_mul _).le)))
    intro l u
    refine .of_forall fun k b a => ?_
    change _ = ∑ᶠ z, f l u.1 k b z * n l u.2 k z a
    rw [finsum_eq_single _ (a,u.2) (by intro z ne; simp [n,ne])]
    simp [n,g]
  · intro hg
    let m : I → Block F Z .one :=
      fun i _ _ a => if i = a then 1 else 0
    obtain ⟨vm,c⟩ := h.instant_cheap hz he gr (-v) m (by
      intros; unfold m; split <;> simp) (by
      refine .of_forall fun k i b a ne => ?_
      obtain rfl : i = a := of_not_not fun e => ne (ite_eq_right e)
      simp [Z]) L
    obtain ⟨v',le⟩ := h.button v (0,t) hg vm
    refine (h.rewire v' (.refl _) (.symm (.right _)) (g := f) ?_).imp
      id (fun e => e.trans_le (le.trans ((mul_le_mul' le_rfl c).trans (mul_one _).le)))
    intro l u
    refine .of_forall fun k b a => ?_
    change _ = ∑ᶠ i, g l (u,i) k b a.1 * m i k () a.2
    rw [finsum_eq_single _ a.2 (by intro i n; simp [m,n])]
    simp [m,g]

end Reader.Law
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
