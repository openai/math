module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Char
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.ST

/-!
# Periods of formal towers

A p-division tower over a small point on the model gives, on each
coordinate of the dual Tate module of its finite part, a period in
A_cris. This is the logarithm of the tilt element given by evaluating
the corresponding characters over the tower. It is linear in the
coordinate and has residue given by the differential of the character.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open Hodge Module
open scoped BSD.LocalIntAlgebra

variable {p : Nat.Primes} (K : Base p) (M : GS (LocalInt K)) [M.IsSmooth]

local notation "O" => CpInt p
local notation "X" => M.bc (algebraMap _ O)
local notation "T" => M.intTate K

structure IntArc where
  x : (X).Lie
  m : ℕ → M.pts O
  start : m 0 = (X).formalExp p (n := 2) le_rfl x
  step (n : ℕ) : p.val • m (n+1) = m n

lemma intArc_exists (h : M.IntTateResults K) (x : (X).Lie) :
    ∃ a : M.IntArc K, a.x = x := by
  choose s hs using h.surjective
  exact ⟨⟨x,Nat.rec ((X).formalExp p (n := 2) le_rfl x) (fun _ => s),rfl,fun _ => hs _⟩,rfl⟩

variable {K M}
namespace IntArc

attribute [local instance] FormalBase.complete

variable (a : M.IntArc K) (e : M.CharPairing K) (l : M.TateChar K)

lemma topPrimary (n : ℕ) : TopPrimary p (G := X) (a := RingHom.id _) (a.m n) := by
  induction n with
  | zero =>
    rw [a.start]
    exact topPrimary_exp le_rfl _
  | succ n ih =>
    apply TopPrimary.root 1
    rwa [pow_one,a.step]

def eval (n : ℕ) : Additive (CpInt p)ˣ :=
  ((e.test l).exists_eval (a.topPrimary n)).choose

lemma paired (n : ℕ) : e.Paired l (a.m n) (a.eval e l n) :=
  ((e.test l).exists_eval (a.topPrimary n)).choose_spec

lemma eval_start :
    a.eval e l 0 = (Gm O).formalExp p le_rfl ((e.test l).diff a.x) := by
  have h := a.paired e l 0
  rw [a.start] at h
  exact h.unique ((e.test l).eval_exp _ _)

lemma eval_step (n : ℕ) : p.val • a.eval e l (n+1) = a.eval e l n := by
  have h := (a.paired e l (n+1)).nsmul p.val
  rw [a.step] at h
  exact h.unique (a.paired e l n)

lemma eval_add (l' : M.TateChar K) (n : ℕ) :
    a.eval e (l+l') n = a.eval e l n + a.eval e l' n :=
  (a.paired e (l+l') n).unique (e.paired_add (a.paired e l n) (a.paired e l' n))

private lemma exists_tiltEval :
    ∃ t : TiltInt p, ∀ n, Tilt.coord n t.val = ((a.eval e l n).toMul.val : Cp p) := by
  obtain ⟨t,ht⟩ := Tilt.exists_coord (fun n => ((a.eval e l n).toMul.val : Cp p))
    (fun n => congrArg (fun y => (y.toMul.val : Cp p)) (a.eval_step e l n))
  refine ⟨⟨t,?_⟩,ht⟩
  change ‖t‖ ≤ 1
  rw [← Tilt.norm_sharp,Tilt.sharp,ht]
  exact (a.eval e l 0).toMul.val.prop

def tiltEval : TiltInt p := (a.exists_tiltEval e l).choose

lemma tiltEval_coord (n : ℕ) :
    Tilt.coord n (a.tiltEval e l).val = ((a.eval e l n).toMul.val : Cp p) :=
  (a.exists_tiltEval e l).choose_spec n

lemma tiltEval_sharp :
    TiltInt.sharp (a.tiltEval e l) = (a.eval e l 0).toMul.val :=
  Subtype.ext (a.tiltEval_coord e l 0)

lemma tiltEval_add (l' : M.TateChar K) :
    a.tiltEval e (l+l') = a.tiltEval e l * a.tiltEval e l' := by
  refine Subtype.ext (Tilt.ext (fun n => ?_))
  change _ = Tilt.coord n ((a.tiltEval e l).val * (a.tiltEval e l').val)
  rw [map_mul,tiltEval_coord,tiltEval_coord,tiltEval_coord,eval_add]
  rfl

lemma principal : ACris.Principal (a.tiltEval e l) := by
  rw [ACris.Principal,tiltEval_sharp,eval_start]
  exact dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    ((Gm.reducePow_eq_zero _).mp ((Gm O).reducePow_formalExp p _ _))

/-- Reading an ordinary scalar dual as a character via our roots. -/
@[expose] def asChar (m : Dual ℤ_[p] T) : M.TateChar K :=
  (zetaTate p).toLinearMap.comp m

/-- Tower defect of g is t. -/
@[expose] def Shift (g : GalAbs K) (t : T) : Prop :=
  ∀ n, M.mapPts (K.actCpInt g) (a.m n) = a.m n + t n

private lemma eval_shift
    {g : GalAbs K} {t} (hg : a.Shift g t)
    (l' : M.TateChar K)
    (hl : ∀ z n, l' (M.intTateAction K g z) n =
      (Units.map (K.actCpInt g).toMonoidHom).toAdditive (l z n)) (n : ℕ) :
    (Units.map (K.actCpInt g).toMonoidHom).toAdditive (a.eval e l n) =
      a.eval e l' n + l' t n := by
  have h := e.paired_galois (a.paired e l n) g l' hl
  rw [hg n] at h
  exact h.unique ((a.paired e l' n).add (e.paired_tate l' t n))

local notation "cy" g:max => ((cyc ℚ_[p] p (K.iota g) : ℤ_[p]ˣ) : ℤ_[p])

private lemma tiltEval_shift
    {g : GalAbs K} {t} (hg : a.Shift g t) (m : Dual ℤ_[p] T) :
    K.iota g • a.tiltEval e (asChar (m.comp (M.intTateAction K g))) =
      a.tiltEval e (asChar (cy g • m)) * epsPow p (cy g * m t) := by
  let l := asChar (m.comp (M.intTateAction K g))
  let l' := asChar (cy g • m)
  have he := a.eval_shift e l hg l' (by
    intro z n
    refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
    let r := m (M.intTateAction K g z)
    change ((zetaTate p (cy g * r) n).toMul.val : Cp p) =
      K.iota g • ((zetaTate p r n).toMul.val : Cp p)
    rw [coe_zetaTate, coe_zetaTate,Cp.smul_algebraMap,apply_zetaPow])
  refine Subtype.ext (Tilt.ext (fun n => ?_))
  change Tilt.coord n (K.iota g • (a.tiltEval e l).val) =
    Tilt.coord n ((a.tiltEval e l').val * (epsPow p (cy g * m t)).val)
  rw [Tilt.coord_smul,map_mul,tiltEval_coord,tiltEval_coord,epsPow_coord, ← coe_zetaTate]
  exact congrArg (fun z => (z.toMul.val : Cp p)) (he n)

private lemma additive_continuity
    {U : Type} [AddCommGroup U] [Module ℤ_[p] U]
    (f : U →+ ACris p) (c : ℤ_[p]) (x : U) :
    f (c • x) = c • f x := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := Ideal.span {(p : ACris p)}) inferInstance _ (fun n => ?_)
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  let i := (PadicInt.toZModPow n c).val
  have hi : (p : ℤ_[p])^n ∣ c - i := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast]
    unfold i
    rw [ZMod.natCast_zmod_val,sub_self]
  obtain ⟨d,hd⟩ := hi
  rw [sub_eq_iff_eq_add.mp hd,add_smul,map_add,Nat.cast_smul_eq_nsmul,map_nsmul,
    add_smul,Nat.cast_smul_eq_nsmul,add_sub_add_right_eq_sub,
    mul_smul,mul_smul,← Nat.cast_pow,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,
    Nat.cast_smul_eq_nsmul, ← smul_sub,nsmul_eq_mul]
  exact dvd_mul_right _ _

private def periodAdd : Dual ℤ_[p] T →+ ACris p := AddMonoidHom.mk'
    (fun m => ACris.logTeich (a.tiltEval e (asChar m))) (by
  intro m m'
  rw [show asChar (m + m') = asChar m + asChar m' from
      LinearMap.ext (fun x => map_add (zetaTate p) (m x) (m' x)),
    tiltEval_add, ACris.logTeich_mul (a.principal ..) (a.principal ..)])

/-- The pole numerator of the primitive on scalar coordinates. -/
def numerator : Dual ℤ_[p] T →ₗ[ℤ_[p]] ACris p where
  __ := a.periodAdd e
  map_smul' := additive_continuity (a.periodAdd e)

lemma numerator_def (m) :
    a.numerator e m = ACris.logTeich (a.tiltEval e (asChar m)) := by rfl

lemma numerator_phi (m) {F : ACris p →+* ACris p} (hF : ACris.LiftPhi F) :
    F (a.numerator e m) = p * a.numerator e m := by
  rw [numerator_def]
  exact hF.map_logTeich (a.principal ..)

lemma numerator_shift {g : GalAbs K} {t} (hg : a.Shift g t)
    (m : Dual ℤ_[p] T) :
    K.iota g • a.numerator e (m.comp (M.intTateAction K g)) =
      cy g • (a.numerator e m + m t • ACris.t p) := by
  rw [numerator_def,ACris.smul_logTeich _ (a.principal ..),tiltEval_shift _ _ hg,
    ACris.logTeich_mul (a.principal ..) (ACris.principal_epsPow ..),ACris.logTeich_epsPow,
    ← numerator_def,map_smul,mul_smul,smul_add]

lemma numerator_θ (m) :
    ACris.θ (a.numerator e m) =
      p^2 * Gm.dlog O ((e.test (asChar m)).diff a.x) := by
  have h := ACris.tendsto_θ_logTeich (a.principal e (asChar m))
  have hp : ‖(p : Cp p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  rw [← numerator_def,tiltEval_sharp,eval_start] at h
  apply Subtype.ext
  push_cast
  exact tendsto_nhds_unique h
    (((Gm O).isFormalLog_formalExp p le_rfl _).tendsto_Gm hp (by decide : 1 ≤ 2))

lemma numerator_θ_smul {a a' : M.IntArc K} {c : O} (h : a'.x = c • a.x) (m) :
    ACris.θ (a'.numerator e m) = c * ACris.θ (a.numerator e m) := by
  rw [numerator_θ,numerator_θ,h,map_smul,map_smul,smul_eq_mul,mul_left_comm]

end IntArc
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
