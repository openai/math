module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Differentials on abelian varieties

We use direct tangent evaluations, with points over a ring and
infinitesimal increments into another ring. A fills condition on a point
implies it detects forms on the Lie algebra.
-/

public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    {A B : AV ℚ}

abbrev Forms (A : AV ℚ) := A.Lie →ₗ[ℚ] ℂ

theorem forms_dim (A : AV ℚ) : finrank ℂ (Forms A) = A.dim := by
  unfold Forms
  rw [finrank_linearMap, finrank_self, mul_one, A.finrank_lie]

private def play (R : Type) [CommRing R] [Algebra ℂ R]
    (w : Forms A) : (A.toGS.bc (via R)).Lie →ₗ[R] R :=
  letI := (via R).toAlgebra
  A.lieLift R (((Algebra.linearMap ℂ R).restrictScalars ℚ).comp w)

private lemma play_bc (w : Forms A) (v : A.Lie) :
    play R w (A.lieBaseChange (via R) v) = algebraMap ℂ R (w v) := by
  let := (via R).toAlgebra
  exact A.lieLift_lieExtend _ v

private lemma play_map (w : Forms A) (i : R →ₐ[ℂ] S)
    (v : (A.toGS.bc (via R)).Lie) :
    play S w (A.lieMap i.toRingHom (Subsingleton.elim _ _) v) = i (play R w v) := by
  induction v using GS.lie_bc_induction with
  | bc v => rw [GS.lieMap_lieBaseChange, play_bc, play_bc, i.commutes]
  | smul r v h => rw [map_smulₛₗ, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, map_mul]; rfl
  | add _ _ h k => rw [map_add, map_add, map_add, h, k, map_add]

private def click (y : A.pt (via (DualNumber R))) : (A.toGS.bc (via R)).Lie where
  val := y - remap (algebraMap R _) (remap (DualNum.proj R) y)
  reduce_eq_zero := by
    change remap _ _ = _
    rw [map_sub, remap_remap]
    rw [sub_eq_zero]
    exact (A.map_id _).symm

private lemma click_val (y : A.pt (via (DualNumber R))) :
    (click y).val = y - remap (algebraMap R _) (remap (DualNum.proj R) y) := rfl

/-- Evaluate a differential on a point, given an infinitesimal substitution. -/
def voice (d : R →ₐ[ℂ] DualNumber S) :
    A.pt (via R) →+ (Forms A →ₗ[ℂ] S) where
  toFun x :=
    { toFun := fun w => play S w (click (remap d.toRingHom x))
      map_add' := by
        intro u w
        induction click (remap d.toRingHom x) using GS.lie_bc_induction with
        | bc v => rw [play_bc, play_bc, play_bc, LinearMap.add_apply, map_add]
        | smul r v h => rw [map_smul, h, smul_add, map_smul, map_smul]
        | add _ _ h k => rw [map_add, h, k, add_add_add_comm, map_add, map_add]
      map_smul' := by
        intro c w
        rw [RingHom.id_apply]
        induction click (remap d.toRingHom x) using GS.lie_bc_induction with
        | bc v =>
          rw [play_bc, play_bc, LinearMap.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
        | smul r v h => rw [map_smul, h, smul_comm, map_smul]
        | add _ _ h k => rw [map_add, h, k, map_add, smul_add] }
  map_zero' := by
    ext w
    change play _ _ (click _) = 0
    rw [map_zero, show click _ = 0 from GS.Lie.ext ?_, map_zero]
    rw [click_val, map_zero, map_zero, sub_self]
    rfl
  map_add' x y := by
    ext w
    change play S w (click _) = play S w _ + play S w _
    rw [← map_add]
    apply congrArg
    apply GS.Lie.ext
    rw [GS.Lie.add_val, click_val, click_val, click_val, map_add, map_add, map_add,
      add_sub_add_comm]

@[expose] def echo (i : R →ₐ[ℂ] S) : DualNumber R →ₐ[ℂ] DualNumber S where
  __ := DualNum.map i.toRingHom
  commutes' c := by
    ext
    · exact i.commutes c
    · exact map_zero i

@[expose] def pitch (c : S) : DualNumber S →ₐ[ℂ] DualNumber S where
  __ := DualNum.scale c
  commutes' b := by
    ext
    · rfl
    · exact mul_zero c

private lemma voice_apply (d : R →ₐ[ℂ] DualNumber S)
    (x : A.pt (via R)) (w : Forms A) :
    voice d x w = play S w (click (remap d.toRingHom x)) := rfl

lemma voice_remap (d : S →ₐ[ℂ] DualNumber T)
    (i : R →ₐ[ℂ] S) (x : A.pt (via R)) (w : Forms A) :
    voice d (remap i.toRingHom x) w = voice (d.comp i) x w := by
  rw [voice_apply, voice_apply, remap_remap]
  rfl

lemma echo_fst (i : R →ₐ[ℂ] S) (a) : (echo i a).fst = i a.fst := rfl
lemma echo_snd (i : R →ₐ[ℂ] S) (a) : (echo i a).snd = i a.snd := rfl
lemma pitch_fst (c : S) (a) : (pitch c a).fst = a.fst := rfl
lemma pitch_snd (c : S) (a) : (pitch c a).snd = c * a.snd := rfl

lemma voice_echo (d : R →ₐ[ℂ] DualNumber S)
    (i : S →ₐ[ℂ] T) (x : A.pt (via R)) (w : Forms A) :
    voice ((echo i).comp d) x w = i (voice d x w) := by
  rw [voice_apply, voice_apply, ←play_map]
  apply congrArg
  apply GS.Lie.ext
  rw [GS.lieMap_val, click_val, click_val, map_sub]
  congr 1
  · exact (remap_remap ..).symm
  · change _ = remap (DualNum.map i.toRingHom) _
    simp only [remap_remap]
    apply A.map_apply_congr
    ext z
    · rfl
    · exact (map_zero i).symm

lemma voice_pitch (d : R →ₐ[ℂ] DualNumber S)
    (c : S) (x : A.pt (via R)) (w : Forms A) :
    voice ((pitch c).comp d) x w = c * voice d x w := by
  rw [voice_apply, voice_apply, ←smul_eq_mul, ←map_smul]
  apply congrArg
  apply GS.Lie.ext
  rw [GS.Lie.smul_val, click_val, click_val, map_sub]
  congr 1
  · exact (remap_remap ..).symm
  · change _ = remap (DualNum.scale c) _
    simp only [remap_remap]
    apply A.map_apply_congr
    ext z
    · rfl
    · exact (mul_zero c).symm

lemma voice_app (d : R →ₐ[ℂ] DualNumber S)
    (t : A.toGS ⟶ B.toGS) (x : A.pt (via R)) (w : Forms B) :
    voice d (t.app _ x) w = voice d x (w.comp t.lie) := by
  have H (v : (A.toGS.bc (via S)).Lie) :
      play S (w.comp t.lie) v = play S w ((t.bc (via S)).lie v) := by
    induction v using GS.lie_bc_induction with
    | bc v => rw [play_bc, t.lie_baseChange, play_bc]; rfl
    | smul r v h => rw [map_smul, h, map_smul, map_smul]
    | add _ _ h k => rw [map_add, h, k, map_add, map_add]
  rw [voice_apply, voice_apply, H]
  apply congrArg
  apply GS.Lie.ext
  rw [GS.lie_val, click_val, click_val]
  change _ = t.app (via (DualNumber S)) _
  unfold remap
  rw [map_sub, t.naturality, t.naturality, t.naturality, t.naturality]

lemma voice_silent (d : R →ₐ[ℂ] DualNumber S)
    (hd : ∀ r, (d r).snd = 0)
    (x : A.pt (via R)) (w : Forms A) : voice d x w = 0 := by
  have h := voice_pitch d 0 x w
  rw [show (pitch 0).comp d = d from ?_, zero_mul] at h
  · exact h
  · apply AlgHom.ext; intro x; ext
    · rfl
    · rw [AlgHom.comp_apply, pitch_snd, hd, mul_zero]

lemma voice_konst (d : R →ₐ[ℂ] DualNumber S)
    (x : A.pt (via ℂ)) (w : Forms A) :
    voice d (konst R x) w = 0 := by
  change voice d (remap (Algebra.ofId ℂ R).toRingHom x) w = _
  rw [voice_remap]
  apply voice_silent
  intro c
  rw [AlgHom.comp_apply, Algebra.ofId_apply, d.commutes]
  rfl

lemma lift_echo [Algebra R S] [IsScalarTower ℂ R S] [Algebra.FormallySmooth R S]
    (d : R →ₐ[ℂ] DualNumber T) (i : S →ₐ[ℂ] T)
    (h : ∀ r : R, i (algebraMap R S r) = (d r).fst) :
    ∃ d' : S →ₐ[ℂ] DualNumber T,
      (∀ s, (d' s).fst = i s) ∧ (∀ r, d' (algebraMap R S r) = d r) := by
  let := ((DualNum.proj T).comp d.toRingHom).toAlgebra
  -- R-algebra via d, shadowing the composite through T.
  let := d.toRingHom.toAlgebra
  let j : DualNumber T →ₐ[R] T := { DualNum.proj T with commutes' := fun _ => rfl }
  let i' : S →ₐ[R] T := { i with commutes' := h }
  have hj : Function.Surjective j := fun t => ⟨⟨t,0⟩,rfl⟩
  have hn : IsNilpotent (RingHom.ker j.toRingHom) := ⟨2, TrivSqZeroExt.kerIdeal_sq ..⟩
  let f := Algebra.FormallySmooth.liftOfSurjective i' j hj hn
  refine ⟨{ f with commutes' := ?_ },
    Algebra.FormallySmooth.liftOfSurjective_apply i' j hj hn, f.commutes⟩
  intro c
  change f _ = _
  rw [IsScalarTower.algebraMap_apply ℂ R S, f.commutes]
  exact d.commutes c

omit [Algebra ℂ R] in
lemma eq_echo [Algebra R S] [Algebra.FormallyUnramified R S]
    (d e : S →ₐ[ℂ] DualNumber T)
    (h : ∀ s, (d s).fst = (e s).fst)
    (h' : ∀ r, d (algebraMap R S r) = e (algebraMap R S r)) :
    d = e := by
  let := (e.toRingHom.comp (algebraMap R S)).toAlgebra
  let f : S →ₐ[R] DualNumber T := { d with commutes' := h' }
  let g : S →ₐ[R] DualNumber T := { e with commutes' := fun _ => rfl }
  have := Algebra.FormallyUnramified.ext' (DualNum.proj T)
    ⟨2, TrivSqZeroExt.kerIdeal_sq ..⟩ f g h
  exact AlgHom.ext fun s => show f s = g s from AlgHom.congr_fun this s

private lemma voice_detect (w : Forms A)
    (h : ∀ (L : Type) [Field L] [Algebra ℂ L] (y : A.pt (via L))
      (d : L →ₐ[ℂ] DualNumber L), (∀ r, (d r).fst = r) → voice d y w = 0) :
    w = 0 := by
  let X := (A.bc (algebraMap ℚ ℂ)).space
  have : AlgebraicGeometry.IsIntegral X.scheme.left :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton X.scheme.hom
  let L := X.ff
  let y : A.pt (via L) := X.eta
  let P := TrivSqZeroExt.fstHom ℂ L L
  ext v
  let δ := A.lieBaseChange (via L) v
  let z : A.pt (via (DualNumber L)) := δ.val + remap (algebraMap L _) y
  have hz : remap P.toRingHom z = y := by
    unfold z
    rw [map_add, remap_remap]
    rw [show remap P.toRingHom δ.val = 0 from δ.reduce_eq_zero, zero_add]
    exact A.map_id _
  have hz' : X.map P.toRingHom P.comp_algebraMap z = X.eta := hz
  have hzg : X.Generic (z : X.pts _) := by
    intro p
    obtain ⟨q,rfl⟩ := Arch.spec_trivSq_surjective p
    have := X.generic_eta q
    rw [←hz', Sch.probe_map] at this
    exact this
  obtain ⟨d, hd⟩ := hzg.exists_mapPts_eta
  have hd' : remap d.toRingHom y = z := hd

  have hf : P.comp d = .id _ _ := by
    apply X.eta_inj'
    rw [←Sch.mapPts_mapPts, hd, Sch.mapPts_id]
    exact hz'
  have ha := h L y d (AlgHom.congr_fun hf)
  have hzδ : click z = δ := by
    apply GS.Lie.ext
    rw [click_val]
    change _ - remap _ (remap P.toRingHom z) = _
    rw [hz]
    exact add_sub_cancel_right _ _
  rw [voice_apply, hd', hzδ, play_bc] at ha
  exact (map_eq_zero (algebraMap ℂ L)).mp ha

lemma voice_detect_ac (w : Forms A)
    (h : ∀ (L : Type) [Field L] [Algebra ℂ L] [IsAlgClosed L] (y : A.pt (via L))
      (d : L →ₐ[ℂ] DualNumber L), voice d y w = 0) :
    w = 0 := by
  apply voice_detect
  intro L _ _ y d hd
  let M := AlgebraicClosure L
  let i := IsScalarTower.toAlgHom ℂ L M
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have := Algebra.FormallyEtale.of_isSeparable L M
  obtain ⟨e,_,he⟩ := lift_echo ((echo i).comp d) (AlgHom.id ℂ M)
    (fun r => show i r = i (d r).fst from by rw [hd])

  have he' : e.comp i = _ := AlgHom.ext he
  apply i.injective
  change i _ = i _
  rw [map_zero, ←voice_echo, ←he', ←voice_remap]
  exact h M _ _

@[expose] def Bright (x : A.pt (via R)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] [IsAlgClosed L] (y : A.pt (via L)),
    ∃ (n : ℕ) (i : Fin n → R →ₐ[ℂ] L), Same y (∑ j, remap (i j).toRingHom x)

theorem voice_ext {x : A.pt (via R)} (hx : Bright x)
    {w : Forms A}
    (h : ∀ (L : Type) [Field L] [Algebra ℂ L] (d : R →ₐ[ℂ] DualNumber L),
      voice d x w = 0) :
    w = 0 := by
  apply voice_detect_ac
  intro M _ _ _ y d
  obtain ⟨n,i,b,hb⟩ := hx M y
  rw [hb, map_add, LinearMap.add_apply,
    voice_konst, add_zero, map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [voice_remap]
  exact h M _

open scoped Polynomial

abbrev red (S : Type) [CommRing S] [Algebra ℂ S] :
    DualNumber S →ₐ[ℂ] S := TrivSqZeroExt.fstHom _ _ _

variable {K : Type} [Field K] [Algebra ℂ K] [Algebra ℂ[X] K]
  [IsScalarTower ℂ ℂ[X] K] [Algebra.FormallyEtale ℂ[X] K]

private def dial (K : Type) [Field K] [Algebra ℂ[X] K] : K :=
  algebraMap ℂ[X] K Polynomial.X

private lemma echo_X :
    ∃ d : K →ₐ[ℂ] DualNumber K,
      (∀ r, (d r).fst = r) ∧ (d (dial K)).snd = 1 := by
  let y : DualNumber K := ⟨dial K,1⟩
  let e := Polynomial.aeval (R := ℂ) y
  have h : (red K).comp e = IsScalarTower.toAlgHom ℂ ℂ[X] K := by
    apply Polynomial.algHom_ext
    change (e Polynomial.X).fst = dial K
    rw [show e Polynomial.X = y from Polynomial.aeval_X _]
    rfl
  obtain ⟨d,hf,he⟩ := lift_echo e (AlgHom.id ℂ K) (AlgHom.congr_fun h.symm)
  refine ⟨d,hf,?_⟩
  rw [dial, he, show e Polynomial.X = y from Polynomial.aeval_X _]
  rfl

private lemma voice_X (d : K →ₐ[ℂ] DualNumber K) (hf : ∀ r, (d r).fst = r)
    (hx : (d (dial K)).snd = 1) (e : K →ₐ[ℂ] DualNumber S)
    (x : A.pt (via K)) (w : Forms A) :
    voice e x w = (e (dial K)).snd * ((red S).comp e) (voice d x w) := by
  let i := (red S).comp e
  let c := (e (dial K)).snd
  let f := (pitch c).comp ((echo i).comp d)
  have hfst (r) : (f r).fst = (e r).fst := by
    change i (d r).fst = _
    rw [hf]
    rfl
  let j := IsScalarTower.toAlgHom ℂ ℂ[X] K
  have h : f.comp j = e.comp j := by
    apply Polynomial.algHom_ext
    ext
    · exact hfst _
    · change c * i (d (dial K)).snd = c
      rw [hx, map_one, mul_one]
  have he := eq_echo (R := ℂ[X]) f e hfst (AlgHom.congr_fun h)
  rw [← voice_echo, ← voice_pitch]
  change _ = voice f _ _
  rw [he]

/-- A filling point over a one-variable function field detects all differentials,
even if we evaluate via an infinitesimal substitution into another field. -/
theorem voice_injective {L : Type} [Field L] [Algebra ℂ L]
    {x : A.pt (via K)} (hx : Bright x)
    (d : K →ₐ[ℂ] DualNumber L)
    (hd : (d (algebraMap ℂ[X] K Polynomial.X)).snd ≠ 0) :
    Function.Injective (voice d x) := by
  obtain ⟨a,hf,ha⟩ := echo_X (K := K)
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [voice_X a hf ha, mul_eq_zero, map_eq_zero] at hw
  apply voice_ext hx
  intro M _ _ e
  rw [voice_X a hf ha,hw.resolve_left hd,map_zero,mul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe
