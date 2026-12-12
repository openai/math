module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.PuncturedLines

/-!
Single-column algebra of the flick tokens.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration

open Grid OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel Circuit
open Filter Real
open scoped _root_.Topology Alphabet

open Matrix Equiv ArithmeticLayout

variable (L : TensorBand)

abbrev dyadic : GL L.n ℤ_[2] →* Perm L.X :=
  (DigitWindows.ccontra _).comp (reduceP L.R)

def pocket (M : Matrix L.n L.n ℤ) (rev : Bool) : Token L :=
  duet false (tip false (if rev then -M else M))

def rangeBound (n D : ℕ) : ℕ := max D ((n.factorial * D^n)^2)

lemma ready (M : Matrix L.n L.n ℤ) (D : ℕ) (det : M.det ≠ 0)
    (size : ∀ i j, (M i j).natAbs ≤ D) (σ : Perm L.X) (rev : Bool) :
    AnnularComparison.Ready L.R (L.rack.tabulate σ) L.rack.flat.toEquiv
      ((left L σ)⁻¹ * pocket L M rev * left L σ)
      (rangeBound (Fintype.card L.n) D) := by
  have h : IdealAlignment (fun _ : Unit => M) D := ⟨fun _ => det, fun _ => size⟩
  convert h.ready L.rack σ rev using 1
  · cases rev <;> rfl
  · simp [rangeBound,trillBound,bassBound]

abbrev leaf (M : Matrix L.n L.n ℤ) : Token L := duet false (tip false M)
lemma leaf_zero : leaf L 0 = 1 := L.rack.sweep_zero false
lemma leaf_add (M N : Matrix L.n L.n ℤ) : leaf L (M+N) = leaf L M * leaf L N :=
  L.rack.sweep_add false (fun _ => M) (fun _ => N)
lemma pocket_flip (M : Matrix L.n L.n ℤ) :
    pocket L M true = (pocket L M false)⁻¹ :=
  L.rack.sweep_neg false (fun _ => M)
lemma pocket_sum (M : Matrix L.n L.n ℤ) (rev : Bool) :
    pocket L M rev = leaf L (∑ j, pluck rev j (M.col j)) := by
  rw [sum_pluck]; rfl

private lemma flick_hit (rev : Bool) (j : L.n) (v : L.n → ℤ) :
    flick L rev j v = L.rack.hit false () rev j v := by
  apply Equiv.ext; intro z
  exact (solo_shearAt false () (tip false (pluck rev j v)) z).symm

lemma bypass (rev : Bool) (j : L.n) (v : L.n → ℤ) (g : GL L.n ℤ) :
    left L (labels L g) * flick L rev j v =
      flick L rev j (g.val *ᵥ v) * left L (labels L g) := by
  rw [flick_hit,flick_hit]
  exact L.rack.perm_hit ((fun _ => labels L g),1) false () rev j v _ g (ccontra_tip g) rfl

lemma dyadic_add (g : GL L.n ℤ_[2]) (x y) :
    dyadic L g (x+y) = dyadic L g x + dyadic L g y :=
  map_add (DigitWindows.ccontraAdd _ (reduceP L.R g)) x y

lemma dyadic_cast (g : GL L.n ℤ) :
    dyadic L (GeneralLinearGroup.map (Int.castRingHom _) g) = labels L g := by
  rw [dyadic,reduceP,MonoidHom.comp_apply]
  exact DigitWindows.ccontra_map ((PadicInt.toZModPow L.R.len).comp (Int.castRingHom _))
    (fun i x => by simp) g

lemma bypass_dyadic (rev : Bool) (j : L.n) (v : L.n → ℤ) (g : GL L.n ℤ_[2])
    (fixed : g.val *ᵥ (fun i => (v i : ℤ_[2])) = (fun i => (v i : ℤ_[2]))) :
    Commute (left L (dyadic L g)) (flick L rev j v) := by
  rw [flick_hit,← L.rack.hit_cast (R := Word L.R)]
  exact L.rack.perm_hit ((fun _ => dyadic L g),1) false () rev j _ _
    (reduceP _ g) (ccontra_tip _) (by
      funext i
      let f : ℤ_[2] →+* Word L.R := PadicInt.toZModPow L.R.len
      have e := f.map_mulVec g.val (fun i => (v i : ℤ_[2])) i
      rw [fixed] at e
      simpa only [Function.comp_def,map_intCast] using! e)

end OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration
