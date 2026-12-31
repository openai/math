module

public import OAI.NumberTheory.Langlands.SceneBounds
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Link
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole

/-!
# Comparing paths through one turn

Elementary frame-level inputs to the horizontal, echo and lag tests.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open Digit Fr LatticeModifications Matrix.GeneralLinearGroup Real

variable {ι κ : Type} [Fintype κ]

namespace Sheet

open Analysis.Langlands

variable (S : Sheet ι κ)

open Classical in
lemma times_rotate (θ : Equiv.Perm ι) (P : ℝ) (T : Sheet ι κ)
    (hc : ∀ i, θ (T.color i) = S.color i)
    (hl : ∀ i, T.lo i = S.lo i + P) (hr : ∀ i, T.hi i = S.hi i + P) :
    T.times P θ = S.times P θ := by
  funext u i
  rw [times, times, ← finsum_comp_equiv (Equiv.addRight 1)]
  apply finsum_congr
  intro n
  change T.turn P θ (n+1) u i = _
  refine Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  simp only [band, hl, hr, Equiv.Perm.eq_inv_iff_eq, zpow_add, zpow_one,
    Equiv.Perm.mul_apply, hc, Set.mem_Ioc, Int.cast_add, Int.cast_one,
    add_mul, one_mul, ← add_assoc, add_lt_add_iff_right, add_le_add_iff_right]

lemma fold_add {κ' κ'' : Type} [Fintype κ'] [Fintype κ''] {M : Type*} [CommMonoid M]
    {P : ℝ} (hp : 0 < P) (θ : Equiv.Perm ι) (β : ℤ → M)
    {S₁ : Sheet ι κ'} {S₂ : Sheet ι κ''} (hc : S.count = S₁.count + S₂.count) (u : ℝ) :
    S.fold P θ β u = S₁.fold P θ β u * S₂.fold P θ β u := by
  let s := S.roll P u ∪ (S₁.roll P u ∪ S₂.roll P u)
  have h : S.roll P u ⊆ s := Finset.subset_union_left
  have h₁ : S₁.roll P u ⊆ s := Finset.subset_union_left.trans Finset.subset_union_right
  have h₂ : S₂.roll P u ⊆ s := Finset.subset_union_right.trans Finset.subset_union_right
  funext i
  simp only [Pi.mul_apply, S.fold_eq θ β hp h, S₁.fold_eq θ β hp h₁, S₂.fold_eq θ β hp h₂,
    turn, hc, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

def extra (D : Set κ) (P : ℝ) : Sheet ι D :=
  ⟨fun i => S.color i, fun i => S.hi i, fun i => S.hi i + P⟩

open Classical in
lemma count_lengthen (D : Set κ) {P : ℝ} (hp : 0 < P) (h : ∀ i ∈ D, S.lo i ≤ S.hi i) :
    (S.lengthen D P).count = S.count + (S.extra D P).count := by
  rw [count_sum, count_sum S, count_sum (S.extra ..),
    ← Fintype.sum_subtype_add_sum_subtype (· ∈ D), ← Fintype.sum_subtype_add_sum_subtype (· ∈ D)]
  conv_rhs => rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simpa [oneAt, lengthen, extra, i.property] using split_single (S.color i) (h i i.property)
      (show S.hi i ≤ S.hi i + P by linarith)
  · exact Finset.sum_congr rfl fun i _ => by simp [oneAt, lengthen, i.property]

open Classical in
lemma times_extra [DecidableEq ι] (D : Set κ) {P : ℝ} (hp : 0 < P)
    (u : ℝ) (j : ι) :
    ((S.extra D P).times P 1 u j : ℤ) = S.mult D j := by
  rw [times_sum _ _ hp, mult]
  conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ D)]
  rw [Nat.cast_sum]
  apply Eq.symm
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_eq_zero ?_)).trans (add_zero _)
  · intro i _
    dsimp only [extra]
    obtain ⟨n,e⟩ := turns_singleton hp (S.hi i) u
    by_cases h : S.color i = j <;> simp [e,h,i.property]
  · intro i _
    simp [i.property]

end Sheet

variable [Fintype ι] [DecidableEq ι]

section Fold
variable {p : ℕ} [Fact p.Prime] {U : Fr p ι} {g : GL ι ℚ_[p]} {t : ℝ}

local notation "P" => logP p

lemma rotate_path (S T : Sheet ι κ) (θ : Equiv.Perm ι) (split : FrSplit U g)
    (hc : ∀ i, θ (T.color i) = S.color i)
    (hl : ∀ i, T.lo i = S.lo i + P) (hr : ∀ i, T.hi i = S.hi i + P)
    (depth : ∀ i, t ≤ P * exp (S.lo i)) :
    SubTo t (S.path p θ U g) (T.path p θ U g) ∧ SubTo t (T.path p θ U g) (S.path p θ U g) := by
  have hd (i) : t ≤ P * exp (T.lo i) := by
    rw [hl]
    apply (depth i).trans
    have h := (logP_pos p).le
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_add_of_nonneg_right h)) h
  have e := S.times_rotate θ P T hc hl hr
  refine ⟨fun u _ => split.subAt fun i => ?_, fun u _ => split.subAt fun i => ?_⟩
  · apply (S.fits_base θ u i depth).1.trans
    rw [← e]
    exact (T.fits_base θ u i hd).2
  · apply (T.fits_base θ u i hd).1.trans
    rw [e]
    exact (S.fits_base θ u i depth).2

lemma lengthen_path (S : Sheet ι κ) (D : Set κ) (u : ℝ) (split : FrSplit U g)
    (h : ∀ i ∈ D, S.lo i ≤ S.hi i)
    (depth : ∀ i ∈ D, t ≤ P * exp (S.hi i)) :
    let x := (S.lengthen D P).path p 1 U g u
    let y := Pulse.twist U g (S.fold P 1 (betaU p) u * fun i => ruby p ^ S.mult D i)
    SubAt (t * exp (-u)) x y ∧ SubAt (t * exp (-u)) y x := by
  classical
  dsimp only [Sheet.path]
  rw [Sheet.fold_add _ (logP_pos p) _ _ (S.count_lengthen D (logP_pos p) h)]
  have fit (i) := (S.extra D P).fits_base 1 u i (fun j => depth j j.property)
  refine ⟨split.subAt fun i => ?_, split.subAt fun i => ?_⟩ <;>
    simp only [Pi.mul_apply, ← S.times_extra D (logP_pos p) u, zpow_natCast]
  · exact Fits.mul (.refl _) (fit i).1
  · exact Fits.mul (.refl _) (fit i).2

/-- Rational gauge and diagonal rescaling. -/
lemma gauge_twist (V : Fr p ι) (r g : GL ι ℚ_[p]) (d : ι → (FrameC p)ˣ)
    (h : ∃ a, U * rat r = gdiag a * V) :
    rat r * Pulse.twist V g d = Pulse.twist U (r*g) d := by
  obtain ⟨a,e⟩ := h
  unfold Pulse.twist
  apply mul_left_cancel (a := U)
  simp only [map_mul, mul_assoc, mul_inv_cancel_left]
  simp only [← mul_assoc U (rat r), e]
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc, ← map_mul, mul_comm a d, map_mul, mul_assoc]

end Fold

variable {E : GField} {P : PlaceTower} {p : Nat.Primes} {v : AbovePrime E p}

local notation "cast" => map (algebraMap ℚ ℚ_[p.val])

lemma Lines.eye_gauge (L R : Lines ι E) (l : P.Lens E v) (r : GL ι ℚ)
    (h : ∃ a, L.coeff * map (algebraMap _ _) r = gdiag a * R.coeff) :
    ∃ a, L.eye P v * rat (cast r) = gdiag a * R.eye P v := by
  obtain ⟨a,e⟩ := h
  have ee : map (algebraMap E v.val.Comp) (map (algebraMap ℚ E) r) =
      map (algebraMap _ _) (cast r) := by
    ext i j
    simp
  have e' := congrArg (map l.fr.toRingHom) (congrArg (map (algebraMap E v.val.Comp)) e)
  rw [map_mul, ee, map_mul (map (algebraMap E _)), map_gdiag] at e'
  rw [← l.chart, R.eye_eq l]
  unfold Lines.chart Lines.loc
  rw [e', map_mul, map_gdiag]
  exact ⟨_,rfl⟩

namespace Scene.IsLink

open Period
variable {l h : Scene ι E κ} {T δ : ℝ} {r : GL ι ℚ} {D : Set κ}

lemma inclusion (s : l.IsLink h v T δ r D) :
    lat (cast r * l.Λ.fin p.val) ≤ lat (h.Λ.fin p.val) := by
  rw [lat_le_iff_whole, ← h.L.within_zero v]
  apply s.here.within.mono s.high.splits
  intro i
  change (0 : ℤ) ≤ _
  unfold Sheet.mult
  exact Finset.sum_nonneg fun _ _ => by split <;> decide

lemma paths [PlaceTower.LensAPI] (P : PlaceTower) (s : l.IsLink h v T δ r D) :
    let x := fun u => rat (cast r) * l.path P v u
    let y := (h.change (l.S.lengthen D (logP p.val))).path P v
    SubTo T x y ∧ SubTo T y x := by
  let f := P.lens E v s.high.unram
  have gauge := h.L.eye_gauge l.L f r s.lines
  simp only [Scene.path, change, Scene.θ, s.split, map_one, Sheet.path, gauge_twist _ _ _ _ gauge]
  have len (u) := lengthen_path l.S D u (s.high.frSplit P) s.band s.depth
  exact ⟨fun u _ => (s.here.within.subAt f _).trans (len u).2,
    fun u _ => (len u).1.trans (s.here.subAt f _)⟩

end Scene.IsLink
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
