module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Test
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution.Valid.Localized
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Reduced

/-!
# The localized model in the bits pass

Conditions on the pre-solution sufficient for solving one test, including
bit lifting. The transverse shift is zero.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA

open PreSolution Filter

variable {ι C T R σ : Type} [CommRing R]

@[expose] def upper (s : PreSolution R C T σ) (P : Rect ι) (i : σ) :=
  s.cut P.hi (s.var i) - s.cut P.lo (s.var i)

variable [AddCommGroup C] [Lattice C] [Module ℝ C]

@[expose] def Input (F : Frame ι C) (s : PreSolution R C T σ) (i : σ) : Kind ι True → Prop
  | .rect P => upper s P i = s.var i
  | .bit _ b =>
    s.cut 1 (s.var i) = s.var i ∧
    s.cut 1 (s.var i * s.var i) = s.cut 1 (s.d * s.var i) ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → s.cut a (s.var i) ∈ s.box (a • F.j b.q)

variable [Fintype ι]

structure Ready (F : Frame ι C) (charge : T → C) (E : Set (Word T))
    (D : Test ι T True) (s : PreSolution R C T D.s.index) : Prop where
  valid : s.Valid charge E
  shift : s.shift = 0
  kill : ∀ i p, F.width i p < 0 → ∀ x ∈ s.box p, x=0
  input : ∀ i, Input F s i (D.k i)
  box : ∀ i, upper s (D.k i).P i ∈ s.box (F.j (D.k i).P.box)
  active : ¬ ∀ i, s.d * upper s (D.k i).P i = 0
  target : ∀ j k, 0 < k →
    let x := s.d ^ k * s.numer (D.term j)
    x ∈ s.above (D.Q j).lo → x ∈ s.below (D.Q j).hi →
    x ∈ s.box (F.j (D.Q j).box) → x=0
  silent : ∀ t (k : ℕ) b, 0 < b →
    let y := s.d^k * s.numer t
    ∀ m : ℕ, 0 < m → y*y = s.d^m * y → s.cut b y = y

variable [IsOrderedAddMonoid C]
    {F : Frame ι C} {charge : T → C} {E : Set (Word T)}
    {D : Test ι T True} {s : PreSolution R C T D.s.index}
    (h : Ready F charge E D s)

private theorem idem (x : s.Loc) (hx : x*x=x) : h.valid.model.quiet x := by
  intro b hb
  rw [h.valid.cut_model]
  obtain ⟨t,rfl⟩ := s.surj x
  apply s.ext
  filter_upwards [h.valid.rep_knife b (s.ofTerm t), s.rep_mul (s.ofTerm t) (s.ofTerm t),
    s.rep_next (s.ofTerm t), s.rep_term t] with n e m d g
  rw [hx,d,g] at m
  rw [e,g]
  exact h.silent _ _ _ hb _ (Nat.pow_pos (by decide)) m.symm


private def same (x : s.Loc) (y : R) :=
  ∀ᶠ n in atTop, s.rep x n = s.d ^ (2^n-1) * y

omit [AddCommGroup C] [Lattice C] [Module ℝ C] [IsOrderedAddMonoid C] in
private theorem same_var (i) : same (s.locVar i) (s.var i) :=
  s.rep_term (.var i)

omit [AddCommGroup C] [Lattice C] [Module ℝ C] [IsOrderedAddMonoid C] in
private theorem same_unique {x z : s.Loc} {y} (hx : same x y) (hz : same z y) :
    x = z := s.ext ((hx.and hz).mono fun _ g => g.1.trans g.2.symm)

private theorem same_cut (i a) :
    same (h.valid.model.B.cut a (s.locVar i)) (s.cut a (s.var i)) := by
  change same (h.valid.model.eval s.locVar (.cut a (.var i))) _
  rw [h.valid.eval_model]
  exact s.rep_term (.cut a (.var i))

private theorem same_slice (P : Rect ι) (i) :
    same (h.valid.model.B.slice P.band (s.locVar i)) (upper s P i) := by
  rw [Spectrum.slice_apply]
  filter_upwards [same_cut h i P.band.hi, same_cut h i P.band.lo,
    s.rep_sub (h.valid.model.B.cut P.band.hi (s.locVar i))
      (h.valid.model.B.cut P.band.lo (s.locVar i))] with n a b e
  rw [e,a,b,← mul_sub]
  rfl

private theorem in_box {x : s.Loc} {y p} (hx : same x y) (hy : y ∈ s.box p) :
    x ∈ h.valid.model.B.box p := by
  rw [h.valid.box,h.shift]
  filter_upwards [hx] with n e
  rw [e, smul_zero, add_zero]
  generalize (2^n-1) = k
  induction k with
  | zero => simpa
  | succ _ ih =>
    rw [pow_succ',mul_assoc]
    simpa [h.shift] using h.valid.box_mul h.valid.d_box ih

private theorem bit_eq (i)
    (e : s.cut 1 (s.var i * s.var i) = s.cut 1 (s.d * s.var i)) :
    h.valid.model.B.cut 1 (s.locVar i * s.locVar i) =
      h.valid.model.B.cut 1 (s.locVar i) := by
  let t : Term T _ := .cut 1 (.mul (.var i) (.var i))
  let u : Term T _ := .cut 1 (.mul (.int 1) (.var i))
  have eq : h.valid.model.eval s.locVar t = h.valid.model.eval s.locVar u := by
    rw [h.valid.eval_model,h.valid.eval_model]
    apply s.ext
    filter_upwards [s.rep_term t, s.rep_term u] with n a b
    rw [a,b]
    change _ * s.cut 1 (s.var i * s.var i) = _ * s.cut 1 ((s.d * ((1:ℤ) : R)) * s.var i)
    rw [e, Int.cast_one, mul_one]
    rfl
  simpa [t,u,Model.eval] using eq

private theorem domain (i) : s.locVar i ∈ h.valid.model.domain F (D.k i) := by
  have up : h.valid.model.B.slice (D.k i).P.band (s.locVar i) ∈
      h.valid.model.packet F (D.k i).P :=
    ⟨Spectrum.slice_mem_part .., in_box h (same_slice h _ _) (h.box i)⟩
  have inp := h.input i
  revert up inp
  cases D.k i with
  | rect P =>
    intro up inp
    have eq : h.valid.model.B.slice P.band (s.locVar i) = s.locVar i :=
      same_unique (same_slice h _ _) ((show upper s P i = _ from inp).symm ▸ same_var _)
    rw [← eq]
    exact up
  | bit _ b =>
    rintro up ⟨lo,e,c⟩
    have eq := same_unique (same_cut h i 1) (lo.symm ▸ same_var i)
    exact ⟨eq,(bit_eq h i e).trans eq,up,
      fun a ha ha' => in_box h (same_cut h i a) (c a ha ha')⟩

include h in
theorem solve :
    ∃ (X : Type) (_ : CommRing X) (M : Model C T X), M.Valid F charge E True ∧ M.Win F D := by
  refine ⟨_,_,h.valid.model,
    h.valid.valid h.kill (fun i => by rw [h.shift,map_zero]) (fun _ => idem h),
    s.locVar, ⟨domain h,?_⟩,?_⟩
  · intro j
    rw [h.valid.eval_model, Model.packet,h.valid.wire]
    intro g
    apply s.ext
    filter_upwards [g,s.rep_term (D.term j),s.rep_zero,
      large ((D.term j).weight+1)] with n gn e z hn
    rw [e] at gn
    rw [e,z]
    exact h.target _ _ (by omega) gn.1 gn.2.1
      (by simpa [h.shift] using gn.2.2)
  · intro e
    apply h.active
    intro i
    obtain ⟨n,f,z⟩ := ((same_slice h (D.k i).P i).and s.rep_zero).exists
    rw [e i,z] at f
    exact reduced_cancel h.valid.sq f.symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA
