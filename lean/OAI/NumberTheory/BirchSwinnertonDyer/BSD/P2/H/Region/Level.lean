module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.PinPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ChargeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BasicShifts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Arith
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Arith.ShiftAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length

/-!
# Charge regions indexed by places at a level
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Region

variable {A : Arith} {X : A.C}

section Refinement
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {R : Region A ι} {R' : Region A κ} {d : κ → ι}
  {f : ι → SimpleScore (Cut X)}

/-- Finer family of shifts preserving the weights. -/
structure Refines (R' : Region A κ) (R : Region A ι) (d : κ → ι) : Prop where
  le_shift (j) (s) : R'.shift j s ≤ R.shift (d j) s
  avg (p : ι → ℝ) : ∑ j, R'.weight j * p (d j) = ∑ i, R.weight i * p i

theorem Refines.modify_eq [Bundle X] (h : R'.Refines R d)
    (hf : ∀ i, (f i).Rational) (hn : ∀ i, f i ≤ 0) :
    R'.modify (fun j => f (d j)) = R.modify f := by
  symm
  apply eq_of_subdeg_le
  · rw [le_modify]
    intro j
    apply le_trans (R.modify_le_patch f (d j))
    rw [Shift.patch_le]
    exact fun s => (Depth.onSub_anti (h.le_shift j _) _).trans
      ((R'.shift j).onSub_le_patch ..)
  · simp
  · rw [subdeg_modify R hf hn, subdeg_modify R' (fun j => hf (d j)) (fun j => hn _),
      h.avg (fun i => (f i).trace)]

theorem Refines.hn_eq [Bundle X] (h : R'.Refines R d) (hf : ∀ i, (f i).Rational) :
    R'.hn (fun j => f (d j)) = R.hn f := by
  let b := fun i => (f i).separates.choose
  have hb (i) : (f i).shift (-b i) ≤ 0 := by
    rw [SimpleScore.zero_eq, SimpleScore.le_const_iff, SimpleScore.strict_shift, zero_sub, neg_neg]
    exact bot_unique (((f i).strict_le_level _).trans (f i).separates.choose_spec.le)
  rw [R.hn_as_tone hf hb, R'.hn_as_tone (fun j => hf (d j)) (fun j => hb (d j)),
      h.avg b, h.modify_eq (fun i => (hf i).shift _) hb]

end Refinement

variable (A : Arith) [Shifts A]

theorem coprmAt (K : Level) {v w : Place K} (h : v ≠ w) :
    (A.shiftAt K v).Coprm (A.shiftAt K w) := A.shiftAt_coprm _ h

@[instance_reducible] def arch (K : Level) : Region A (IPlace K) where
  shift v := A.shiftAt K (.infinite v)
  coprm h := coprmAt A _ (fun e => h (Place.infinite.inj e))

@[simp] theorem weight_arch (K : Level) (v : IPlace K) :
    (arch A K).weight v = K.mass (.infinite v) := A.weight_shiftAt ..

theorem sum_arch (K : Level) [Fintype (IPlace K)] (s : ℝ) :
    ∑ v, (arch A K).shift v s = A.shiftArch s := by
  classical
  rw [Arith.shiftArch, ← A.sum_shiftAt_eq_shiftBase K _
    (Finset.univ.image Place.infinite), Finset.sum_image]
  · rfl
  · exact fun _ _ _ _ => Place.infinite.inj
  · rintro (v|v)
    · simp [Place.below_finite]
    · simp [Place.below_infinite, Subsingleton.elim (v.below ℚ) ratInf]

theorem sum_weight_arch (K : Level) [Fintype (IPlace K)] : ∑ v, (arch A K).weight v = 1 := by
  have h := congrArg Depth.cost (sum_arch A K 1)
  rw [Depth.cost_sum] at h
  simpa only [Arith.shiftArch, Shift.cost_apply _ zero_le_one, A.weight_shiftBase,
    mul_one] using h

open FullSha

@[instance_reducible] def fiber (K : Level) (b : Place ℚ) : Region A (Fiber K b) where
  shift v := A.shiftAt K v.1
  coprm h := coprmAt A _ (fun e => h (Subtype.ext e))

abbrev pins (K : Level) (p : Nat.Primes) : Region A (Pins K p) :=
  fiber A K (.finite (ratPlace p))

@[simp] theorem weight_fiber (K : Level) (b : Place ℚ) (v : Fiber K b) :
    (fiber A K b).weight v = v.mass := A.weight_shiftAt ..

theorem sum_weight_fiber (K : Level) (b : Place ℚ) :
    ∑ v, (fiber A K b).weight v = 1 := by
  simp only [weight_fiber]
  exact Fiber.sum_mass ..

theorem refines_fiber {K L : Level} (b : Place ℚ) (h : K ≤ L) :
    (fiber A L b).Refines (fiber A K b) (Fiber.down h) where
  le_shift j s := A.shiftAt_le h j.1 s
  avg p := by
    simp only [weight_fiber]
    exact Fiber.sum_mass_down ..

theorem sum_fiber (K : Level) (b : Place ℚ) (s : ℝ) :
    ∑ v, (fiber A K b).shift v s = A.shiftBase b s := by
  classical
  rw [← A.sum_shiftAt_eq_shiftBase K _ (Finset.univ.image (Subtype.val : Fiber K b → _)),
      Finset.sum_image]
  · rfl
  · exact fun _ _ _ _ => Subtype.ext
  · intro w
    simp

@[simp] theorem weight_pins (K : Level) (p : Nat.Primes) (v : Pins K p) :
    (pins A K p).weight v = v.mass := A.weight_shiftAt ..

theorem sum_weight_pins (K : Level) (p : Nat.Primes) :
    ∑ v, (pins A K p).weight v = 1 := sum_weight_fiber ..

theorem sum_pins (K : Level) (p : Nat.Primes) (s : ℝ) :
    ∑ v, (pins A K p).shift v s = A.shiftP p s := sum_fiber ..

theorem refines_pins {K L : Level} (p : Nat.Primes) (h : K ≤ L) :
    (pins A L p).Refines (pins A K p) (Fiber.down h) := refines_fiber A _ h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Region
