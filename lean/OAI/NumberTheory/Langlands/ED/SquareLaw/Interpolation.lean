module

public import OAI.NumberTheory.Langlands.ED.Complexify
public import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Interpolation from square pencils

A function on an upper domain satisfying second differences along
nonnegative square rays has a unique polynomial extension. We use
a basis made of squares, interpolate on orthants and glue.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Filter

variable {d : Type}

/-- Second difference vanishes along every forward square step. -/
def SquareLaw (D : Set (Width d)) (f : Width d → ℂ) : Prop :=
  ∀ ⦃W⦄, W ∈ D → ∀ (x : d → GaussRat) (q : ℚ), 0 ≤ q →
    f (W + q • Width.sq x) + f (W + q • Width.sq x) =
      f W + f (W + q • Width.sq x + q • Width.sq x)

namespace SquareLaw

variable [Fintype d] {D : Set (Width d)} {f : Width d → ℂ}
variable {W : Width d}

private theorem step (hs : SquareLaw D f) (hd : Upper D)
    (hw : W ∈ D) (x : d → GaussRat) (q : ℚ) (hq : 0 ≤ q) (n : ℕ) :
    f (W + ((n : ℚ) * q) • Width.sq x) =
      f W + n * (f (W + q • Width.sq x) - f W) := by
  let g (n : ℕ) := f (W + ((n : ℚ) * q) • Width.sq x)
  have hh (n : ℕ) : g (n+1) - g n = f (W + q • Width.sq x) - f W := by
    induction n with
    | zero => simp [g]
    | succ n ih =>
      rw [← ih]
      unfold g
      simp only [Nat.cast_succ, add_mul, one_mul, add_smul, ← add_assoc]
      have h : W + ((n : ℚ) * q) • Width.sq x ∈ D :=
        hd.add hw ((Width.nonneg_sq x).smul (by positivity))
      linear_combination - hs h x q hq
  change g n = _
  induction n with
  | zero => simp [g]
  | succ n ih =>
    rw [Nat.cast_succ]
    linear_combination ih + hh n

theorem line (hs : SquareLaw D f) (hd : Upper D)
    (hw : W ∈ D) (x : d → GaussRat) (q : ℚ) (hq : 0 ≤ q) :
    f (W + q • Width.sq x) = f W + q * (f (W + Width.sq x) - f W) := by
  have e : (q.den : ℚ) * q = q.num.toNat := by
    rw [Rat.den_mul_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  have h := hs.step hd hw x q hq q.den
  have h' := hs.step hd hw x 1 (by decide) q.num.toNat
  rw [e] at h
  rw [mul_one, one_smul] at h'
  have e' : (q.den : ℂ) * q = q.num.toNat := by exact_mod_cast e
  apply mul_left_cancel₀ (show (q.den : ℂ) ≠ 0 from by exact_mod_cast q.den_ne_zero)
  linear_combination h' - h - (f (W + Width.sq x) - f W) * e'

open Module

private lemma box {ι : Type} (b : Basis ι ℚ (Width d))
    (hb : ∀ i, b i ∈ Set.range Width.sq)
    (hs : SquareLaw D f) (hd : Upper D)
    (s : Finset ι) (hw : W ∈ D) :
    ∃ P, Poly P ∧ ∀ X : Width d, (∀ i, 0 ≤ b.coord i X) →
      let V := W + ∑ i ∈ s, b.coord i X • b i
      P X.mat = f V ∧ V ∈ D := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty => exact ⟨_,.const (f W),by simp [hw]⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx⟩ := hb i
    obtain ⟨P,hp,ep⟩ := ih hw
    obtain ⟨Q,hq,eq⟩ := ih (hd.add hw (Width.nonneg_sq x))
    obtain ⟨l,el⟩ := Width.exists_extend_mat
      ((Rat.castHom ℂ).toAddMonoidHom.comp (b.coord i).toAddMonoidHom)
    refine ⟨_, hp.add ((Poly.linear l).mul (hq.sub hp)), fun X hX => ?_⟩
    dsimp only
    rw [Finset.sum_insert hi, ← hx, ← add_assoc W, add_right_comm W]
    have el' : l X.mat = b.coord i X := el X
    rw [(ep X hX).1, (eq X hX).1, el', add_right_comm W (Width.sq x)]
    exact ⟨(hs.line hd (ep X hX).2 x _ (hX i)).symm, hd.add (ep X hX).2
      ((Width.nonneg_sq x).smul (hX i))⟩

private lemma cone {ι : Type} [Fintype ι] (b : Basis ι ℚ (Width d))
    (hb : ∀ i, b i ∈ Set.range Width.sq)
    (hs : SquareLaw D f) (hd : Upper D) (hw : W ∈ D) :
    ∃ P, Poly P ∧ ∀ V : Width d, (∀ i, 0 ≤ b.coord i (V - W)) →
      P V.mat = f V := by
  obtain ⟨P,hp,ep⟩ := box b hb hs hd Finset.univ hw
  refine ⟨_, hp.translate (-W.mat), fun V h => ?_⟩
  have h' := (ep (V - W) h).1
  rw [show ∑ i, b.coord i (V - W) • b i = V - W from b.sum_repr _] at h'
  simpa [sub_eq_add_neg] using h'

private lemma glue {ι : Type} (b : Basis ι ℚ (Width d))
    (hb : ∀ i, b i ∈ Set.range Width.sq)
    (hs : SquareLaw D f) (hd : Upper D) :
    ∃ P, Poly P ∧ ∀ W ∈ D, P W.mat = f W := by
  let := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨V,hV⟩ := hd.nonempty
  obtain ⟨P,hp,ep⟩ := cone b hb hs hd hV
  refine ⟨P,hp,fun W hW => ?_⟩
  obtain ⟨Q,hq,eq⟩ := cone b hb hs hd hW
  let J := ∑ i, b i
  have ej (i) : b.coord i J = 1 := by
    classical
    simp [J, Basis.coord_apply, Finsupp.single_apply]
  have eu (U : Width d) : ∀ᶠ n : ℕ in atTop, ∀ i, 0 ≤ b.coord i (W + n • J - U) := by
    rw [eventually_all]
    intro i
    obtain ⟨n,hn⟩ := exists_nat_ge (b.coord i U - b.coord i W)
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [map_sub, map_add, map_nsmul, ej, nsmul_eq_mul, mul_one]
    exact sub_nonneg.mpr (sub_le_iff_le_add'.mp (hn.trans (by exact_mod_cast hm)))
  have h := (hp.line W.mat J.mat).ext_nat (hq.line _ _) (by
    filter_upwards [eu V, eu W] with n h1 h2
    rw [← Width.mat_nsmul, ← Width.mat_add, ep _ h1, eq _ h2])
  rw [← eq W (by simp)]
  simpa using congrFun h 0

theorem exists_poly (hs : SquareLaw D f) (hd : Upper D) :
    ∃ P, Poly P ∧ ∀ W ∈ D, P W.mat = f W := by
  have h : (⊤ : Submodule ℚ (Width d)) ≤ Submodule.span ℚ (Set.range Width.sq) := by
    intro V h
    clear h
    induction V using Width.sq_induction with
    | square x => exact Submodule.subset_span ⟨x,rfl⟩
    | add => exact add_mem ‹_› ‹_›
    | neg => exact neg_mem ‹_›
  exact glue (Basis.ofSpan h) (fun i => Basis.ofSpan_subset h ⟨i,rfl⟩) hs hd

end SquareLaw
end OAI.NumberTheory.Langlands.ED
