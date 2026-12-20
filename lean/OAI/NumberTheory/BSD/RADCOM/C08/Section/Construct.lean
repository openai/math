module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.Pressure.TensorTask
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Scaling
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Pass
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Paid
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Greedy
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap

/-!
# Constructing the sections, proving capacity and degree scaling

We match the lower and upper rank estimates using `Greedy`.
Then the common value, because characterized independently of the
translation used, gives exactly the expected degree scaling law.
This in turn allows us to conclude the rank formula in the masked case.
Finally, we prove the uniform leakage estimate even there.

`OAI.NumberTheory.BSD.RADCOM/C08/Section/Fun.lean` completes this part of the kernel theorem
(functorial properties of sections).
-/

namespace OAI.NumberTheory.BSD.RADCOM.C08.Construct
open Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology Kernel

variable [CoreTheory] [TensorPressureTheory]
  {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
  {R : Rotor W G} [R.Law]
  {T : Kernel W G} {A : W.C.Ob} {X : W.G.Cut}

local notation "e[" A "]" => Ob.full (W.η.ob A)

section Solve

variable (hT : T.Input R) (hX : R.action.Core A X)
include hT hX

omit [TensorPressureTheory] [W.Scaled] in
private lemma limit_core {U p} (h : Greedy.Limit (T.Paid R A X) U p) :
    R.action.Core (T.obj * A) U :=
  h.ind (P := fun u _ => R.action.Core (T.obj * A) u)
    ((R.action.isClosed_core _).preimage continuous_fst)
    (fun _ _ h => h.core hT hX)

private lemma setup (z : Z G) :
    Greedy.Setup e[T.obj * A] (T.Paid R A X) (T.Pass R A X)
      (T.ρ * (W.cap A (R.action.tr A X z) (z.R * T.width) / z.R)) where
  full := .full
  meet := .meet
  le h := (h.core hT hX).le
  nonneg h := h.nonneg hT
  lower h := h.lower hT hX z
  pass_bot := .bot hT
  pass_le h := h.le
  upper h k := k.upper hT hX (limit_core hT hX h) z
  pass {u Y} k hk l hy f := by
    refine ⟨l,fun ε hε => ?_⟩
    let η := ε / (2 * k)
    have hη : 0 < η := by unfold η; positivity
    have e : η * (2 * k) = ε := div_mul_cancel₀ _ (by positivity)
    obtain ⟨δ,d,h⟩ := exists_allowed hX hη
    obtain ⟨δ',d',h'⟩ := hy.leak η hη
    refine ⟨min δ δ', lt_min d d', fun P y t => ?_⟩
    rw [← e]
    linear_combination f (.test (h (t.mono (min_le_left ..)))) +
      k * h' (t.mono (min_le_right ..))

private lemma solve (z : Z G) :
    (∀ U, U ≤ T.Γ R A X ↔ T.Pass R A X U) ∧
    len (T.Γ R A X) = T.ρ * (W.cap A (R.action.tr A X z) (z.R * T.width) / z.R) ∧
    Greedy.Limit (T.Paid R A X) (T.Γ R A X) 0 ∧
    ∀ ⦃U p⦄, T.Paid R A X U p → gap (T.Γ R A X) U ≤ p := by
  obtain ⟨x,hx,great,len,lim,leak⟩ := (setup hT hX z).solve
  have e (U) : U ≤ x ↔ T.Pass R A X U := ⟨hx.of_le,great U⟩
  rw [T.Γ_eq_of_greatest R e]
  exact ⟨e,len,lim,leak⟩

private lemma pass : T.Pass R A X (T.Γ R A X) :=
  ((solve hT hX 1).1 _).mp le_rfl

private lemma core : R.action.Core (T.obj * A) (T.Γ R A X) :=
  limit_core hT hX (solve hT hX 1).2.2.1

private lemma clear : W.Clear (T.obj * A) (T.Γ R A X) :=
  (core hT hX).clear fun z => eq_of_len_eq
    (((solve hT hX 1).1 _).mpr ((pass hT hX).tr hT hX (core hT hX) z))
    ((core hT hX).len_tr z)

private lemma length : len (T.Γ R A X) = T.ρ * W.cap A X T.width := by
  simpa [hX.tr_one] using (solve hT hX 1).2.1

private lemma length_mask [R.action.Scaling] (M : Profile G) :
    len (T.masked R A X M) = T.ρ * W.cap A X (T.width - M.mass) := by
  apply le_antisymm
  · simpa [hX.tr_one, masked] using
      (pass hT hX).upper_mask hT hX (core hT hX) M 1
  · let H := T.ρ * W.cap A X (T.width - M.mass)
    have k := (solve hT hX 1).2.2.1.ind
      (P := fun u p => H ≤ len (u ⊓ T.ker M * e[A]) + p)
      (isClosed_le continuous_const
        ((continuous_fst.inf continuous_const).len.add continuous_snd))
      (fun _ _ h => by simpa [H,hX.tr_one] using h.lower_mask hT hX 1 M)
    rwa [add_zero] at k

end Solve

private lemma uniform (hX : R.action.Core A X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃T : Kernel W G⦄, T.Input R →
      ∀ (M : Profile G) ⦃P : Profile G⦄ ⦃y : Z G⦄, P.ThinAt y δ →
        gap (T.masked R A X M) (W.cyl T.obj A (T.ker (M + P)) (R.action.tr A X y)) ≤
          T.ρ * P.mass * ε := by
  obtain ⟨δ,d,h⟩ := exists_allowed hX hε
  refine ⟨δ,d,fun T hT M P y t => ?_⟩
  have c := (core hT hX).inf ((hT.core M).mul (hX.neutral.core_full _))
  have a := (hT.collapse M P).cyl (hX.tr y).collapse_tr
  refine a.gap_le c.visible (Eventually.of_forall fun n => ?_)
  have leak := (solve hT hX 1).2.2.2 (.test (h (t.rt (Z.tau (-n)))))
  rw [Profile.mass_rt] at leak
  rw [hX.tr_tr, Coh.cyl_inf_left (hT.ker_le _) (hT.ker_le _) (hX.tr _).le, masked,
    inf_comm (T.Γ R A X)]
  apply (gap_inf_le ..).trans
  rw [gap_of_le (show T.ker M * e[A] ≤ W.cyl _ _ _ _ from le_sup_left), zero_add]
  exact leak

variable (R) [R.HasTapes]

public lemma capScaling : R.action.CapScaling where
  cap_tr hX z t := by
    rcases le_total t 0 with ht|ht
    · rw [hX.neutral.cap_nonpos _ (mul_nonpos_of_nonneg_of_nonpos z.R_pos.le ht),
        hX.neutral.cap_nonpos _ ht, mul_zero]
    have hT := R.tape_input t
    have e := (solve hT hX z).2.1
    rw [length hT hX, R.tape_width_of_nonneg ht, R.tape_ρ, one_mul, one_mul] at e
    rw [e, mul_div_cancel₀ _ z.R_pos.ne']

public lemma scaling : R.action.Scaling := by
  let := capScaling R
  exact R.action.scaling_of_capScaling

public lemma sections : R.Sections := by
  let := scaling R
  exact {
    le_Γ_iff hT hX := (solve hT hX 1).1 _
    clear_Γ := clear
    len_Γ := length
    len_masked hT hX := length_mask hT hX
    uniform_masked := uniform }

end OAI.NumberTheory.BSD.RADCOM.C08.Construct
