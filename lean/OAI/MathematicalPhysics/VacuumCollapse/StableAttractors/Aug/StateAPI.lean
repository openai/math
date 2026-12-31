module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcExtend -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDomain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomainAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierClip -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierSmoothMul -- internal
import Mathlib.Analysis.Complex.OperatorNorm

-- internal

/-!
# Snapshots and states

Conversion is encoded by `Stage.Holds`. The idea: not just any torus
extension of the snapshot, but the **canonical** one (fixed by
`Stage.project`). By construction the projection doesn't depend on
regularity level. Here we show it's uniformly bounded over slices at
any given level.

On a valid stage, at levels k ≥ 5:
* `holds_encode`: snapshot has regularity k ⇒ `Holds` with its encoding
  (and that's the unique state).
* `agree_iff`: snapshots agree on the slice iff their states agree.
* Reality, linearity, compatibility across echo shifts; energy and sup estimates.

See `Second.Aug.State` for more on the ambient state convention.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
public section
noncomputable section

open Set
open Source (Config)

variable {c : Config} {k : ℕ} {s : Stage} {t : ℝ}

open Torus HScale
open scoped ComplexConjugate

-- begin internal

private theorem proper_flat (ι : Type) [Finite ι] : (flat ι).Proper := by
  let : Finite (flat ι).Idx := ‹Finite ι›
  exact proper_of_finite _

-- end internal

theorem level_proper (c : Config) : (level c).Proper := /-impl-/
  (((proper_flat _).prod scalar_proper).prod (proper_flat _)).prod (Wave.Y.proper _)

theorem RealSpace.real (v : RealSpace c k) : v.raw.Real := /-impl-/
  congrArg HScale.Space.val ((Reality.mem_real _).mp v.property)

theorem hasDesk (k : ℝ) (v : Desk c ℂ) : (deskScale c).Has k v := /-impl-/
  prod_has.mpr ⟨prod_has.mpr ⟨flat_has.mpr Summable.of_finite, scalar_has _ _⟩,
    flat_has.mpr Summable.of_finite⟩

/-- No regularity cost for slots. -/
@[expose] def deskEquiv (c : Config) (k : ℝ) :
    Desk c ℂ ≃L[ℂ] (deskScale c).Space k :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun x := ⟨x, hasDesk k x⟩
      invFun := HScale.Space.val
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

namespace State
variable {v w : State c}

theorem val_bundle (hv : v.Has k) : (v.bundle k).val = v := /-impl-/
  Classical.epsilon_spec (p := fun w : Space c k => w.val = v) ⟨⟨v, hv⟩, rfl⟩

theorem raw_realBundle (hv : v.Has k) (hr : v.Real) : (v.realBundle k).raw = v := /-impl-/ by
  let R := (level c).reality k
  have hm : v.bundle k ∈ R.real := by
    refine (Reality.mem_real _).mpr (HScale.Space.ext ?_)
    rw [reality_conj, val_bundle hv]
    exact hr
  have e : v.realBundle k = ⟨v.bundle k, hm⟩ := R.re_coe ⟨_, hm⟩
  rw [e]
  exact val_bundle hv

theorem has_wave (hv : v.Has k) : (Wave.Y ER.IdS).Has k v.wave := /-impl-/
  (prod_has.mp hv).2

theorem has_iff_wave : v.Has k ↔ (Wave.Y ER.IdS).Has k v.wave := /-impl-/
  ⟨has_wave, fun hw => prod_has.mpr ⟨hasDesk _ _, hw⟩⟩

/-- Norm equivalence for states (the desk of slots is finite-dimensional). -/
theorem slot_wave_le (c : Config) (k : ℕ) :
    ∃ C, ∀ v : State c, v.Has k →
      ‖v.slots‖ + (Wave.Y ER.IdS).norm k v.wave ≤ C * v.norm k ∧
      v.norm k ≤ C * (‖v.slots‖ + (Wave.Y ER.IdS).norm k v.wave) := /-impl-/ by
  let L := (deskEquiv c k).toContinuousLinearMap
  let G := (deskEquiv c k).symm.toContinuousLinearMap
  let C := max (‖G‖ + 1) ‖L‖
  have h₁ : ‖G‖ + 1 ≤ C := le_max_left _ _
  have h₂ : ‖L‖ ≤ C := le_max_right _ _
  have hC : 1 ≤ C := (le_add_of_nonneg_left (_root_.norm_nonneg _)).trans h₁
  refine ⟨C, fun v hv => ⟨?_, ?_⟩⟩
  · have h := hv.bd.fst
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ ((level c).norm_nonneg _ _))
    rw [add_mul, one_mul]
    exact add_le_add (G.le_of_opNorm_le_of_le le_rfl (x := ⟨_, h.has⟩) h.norm_le)
      hv.bd.snd.norm_le
  · rw [mul_add]
    apply ((hasDesk k v.slots).bd.prod (has_wave hv).bd).norm_le.trans
    exact add_le_add (L.le_of_opNorm_le h₂ v.slots) (le_mul_of_one_le_left
      ((Wave.Y _).norm_nonneg _ _) hC)

/-- The two components of bundled states. -/
@[expose] def splitSpace (c : Config) (k : ℕ) :
    Space c k ≃L[ℝ] Desk c ℂ × (Wave.Y ER.IdS).Space k := by
  let f : Space c k ≃ₗ[ℝ] Desk c ℂ × (Wave.Y ER.IdS).Space k :=
    { toFun := fun x => (x.val.slots, ⟨_, State.has_wave x.property⟩)
      invFun := fun x => ⟨(x.1, x.2.val), State.has_iff_wave.mpr x.2.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine f.toContinuousLinearEquivOfContinuous ?_
  obtain ⟨C, h⟩ := State.slot_wave_le c k
  refine AddMonoidHomClass.continuous_of_bound f C (fun x => le_trans ?_ (h _ x.property).1)
  exact max_le_add_of_nonneg (_root_.norm_nonneg (f x).1) (_root_.norm_nonneg _)

theorem decode_zero : (0 : State c).decode = 0 := /-impl-/ by
  refine Prod.ext rfl (funext fun x => Prod.ext (funext fun _ => ?_) (funext fun _ => ?_))
  all_goals exact congrFun (syn_zero (d := 3)) x

variable (hk : 5 ≤ k) (hv : v.Has k)
include hk hv

-- begin internal

private theorem summable1 (i) : Summable (v.wave.1 i) :=
  ((has_wave hv).y1 i).tor_summable
    (lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hk))

private theorem summable2 (i) : Summable (v.wave.2 i) :=
  ((has_wave hv).y2 i).tor_summable
    (lt_sub_iff_add_lt.mpr (lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hk)))

-- end internal

theorem decode_add (hw : w.Has k) : decode (v+w) = v.decode + w.decode := /-impl-/ by
  refine Prod.ext rfl (funext fun x => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact congrFun (syn_add (summable1 hk hv i) (summable1 hk hw i)) x
  · exact congrFun (syn_add (summable2 hk hv i) (summable2 hk hw i)) x

theorem decode_sub (hw : w.Has k) : decode (v-w) = v.decode - w.decode := /-impl-/ by
  refine Prod.ext rfl (funext fun x => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact congrFun (syn_sub (summable1 hk hv i) (summable1 hk hw i)) x
  · exact congrFun (syn_sub (summable2 hk hv i) (summable2 hk hw i)) x

-- To keep the assumptions uniform.

set_option linter.unusedSectionVars false in
theorem decode_smul (z : ℂ) : decode (z • v) = z • v.decode := /-impl-/ by
  refine Prod.ext rfl (funext fun x => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact congrFun (syn_smul z (v.wave.1 i)) x
  · exact congrFun (syn_smul z (v.wave.2 i)) x

set_option linter.unusedSectionVars false in
theorem decode_bar : v.bar.decode = Snap.map (starRingEnd ℂ) v.decode := /-impl-/ by
  refine Prod.ext rfl (funext fun x => Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact congrFun (syn_conjD (v.wave.1 i)) x
  · exact congrFun (syn_conjD (v.wave.2 i)) x

theorem decode_real (hr : v.Real) : v.decode.re.ofReal = v.decode := /-impl-/ by
  let a := v.decode
  have e : a.map conj = a := (decode_bar hk hv).symm.trans (congrArg decode hr)
  have avg : a.re.ofReal = (2 : ℂ)⁻¹ • (a + a.map conj) := by
    have f (z : ℂ) : (z.re : ℂ) = (2 : ℂ)⁻¹ • (z + conj z) := by
      rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul,
        inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
    exact congrArg (fun g => a.map g) (funext f)
  rw [e, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at avg
  exact avg

end State

namespace Snap
variable {E : Type} {d : Set (X 3)}

namespace Agree
variable {a b a' b' : Snap c E}

theorem refl (d) (a : Snap c E) : Agree d a a := /-impl-/
  ⟨rfl, fun _ _ => rfl⟩

theorem symm (h : Agree d a b) : Agree d b a := /-impl-/
  ⟨h.1.symm, h.2.symm⟩

theorem trans (h : Agree d a b) (h' : Agree d b a') : Agree d a a' := /-impl-/
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem map {F : Type} (f : E → F) (h : Agree d a b) : Agree d (a.map f) (b.map f) := /-impl-/
  ⟨congrArg (Desk.map f) h.1, fun _ hx =>
    congrArg (fun p => (f ∘ p.1, f ∘ p.2)) (h.2 hx)⟩

theorem mono (h : Agree d a b) {d' : Set (X 3)} (hd : d' ⊆ d) : Agree d' a b := /-impl-/
  ⟨h.1, h.2.mono hd⟩

theorem add [Add E] (h : Agree d a b) (h' : Agree d a' b') : Agree d (a+a') (b+b') := /-impl-/
  ⟨congrArg₂ (· + ·) h.1 h'.1, fun _ hx => congrArg₂ (· + ·) (h.2 hx) (h'.2 hx)⟩

theorem sub [Sub E] (h : Agree d a b) (h' : Agree d a' b') : Agree d (a-a') (b-b') := /-impl-/
  ⟨congrArg₂ (· - ·) h.1 h'.1, fun _ hx => congrArg₂ (· - ·) (h.2 hx) (h'.2 hx)⟩

theorem smul {F : Type} [SMul F E] (z : F) (h : Agree d a b) : Agree d (z • a) (z • b) := /-impl-/
  ⟨congrArg (z • ·) h.1, fun _ hx => congrArg (z • ·) (h.2 hx)⟩

end Agree

theorem agree_real {a b : Snap c ℝ} : Agree d a.ofReal b.ofReal ↔ Agree d a b := /-impl-/
  ⟨fun h => h.map Complex.re, Agree.map Complex.ofReal⟩

-- begin internal

private theorem re_im (a : Snap c ℂ) :
    a.re.ofReal + Complex.I • a.im.ofReal = a := by
  have f (z : ℂ) : (z.re : ℂ) + Complex.I • (z.im : ℂ) = z := by
    rw [smul_eq_mul, mul_comm, Complex.re_add_im]
  exact congrArg (fun g => a.map g) (funext f)

-- end internal

theorem agree_complex {a b : Snap c ℂ} :
    Agree d a b ↔ Agree d a.re b.re ∧ Agree d a.im b.im := /-impl-/ by
  refine ⟨fun h => ⟨h.map _, h.map _⟩, fun h => ?_⟩
  rw [← re_im a, ← re_im b]
  exact (agree_real.mpr h.1).add ((agree_real.mpr h.2).smul _)

theorem hasC_iff {a : Snap c ℂ} :
    a.HasC d k ↔ ∃ v : State c, v.Has k ∧ Agree d a v.decode := /-impl-/ by
  constructor
  · rintro ⟨w, e, h⟩
    exact ⟨(a.1, w), State.has_iff_wave.mpr (Wave.Y.has_iff.mpr h), rfl, e⟩
  · rintro ⟨v, h, e⟩
    exact ⟨v.2, e.2, Wave.Y.has_iff.mp (State.has_wave h)⟩

namespace HasC
variable {a b : Snap c ℂ}

theorem lower (ha : a.HasC d k) {j : ℕ} (hj : j ≤ k) : a.HasC d j := /-impl-/ by
  obtain ⟨v, h, e⟩ := hasC_iff.mp ha
  exact hasC_iff.mpr ⟨v, h.lower (Nat.cast_le.mpr hj), e⟩

theorem mono (ha : a.HasC d k) {d' : Set (X 3)} (hd : d' ⊆ d) : a.HasC d' k := /-impl-/ by
  obtain ⟨v, h, e⟩ := hasC_iff.mp ha
  exact hasC_iff.mpr ⟨v, h, e.mono hd⟩

theorem congr (ha : a.HasC d k) (hb : Agree d a b) : b.HasC d k := /-impl-/ by
  obtain ⟨v, h, e⟩ := hasC_iff.mp ha
  exact hasC_iff.mpr ⟨v, h, hb.symm.trans e⟩

theorem zero : HasC d k (0 : Snap c ℂ) := /-impl-/
  hasC_iff.mpr ⟨0, HScale.has_zero .., by rw [State.decode_zero]; exact .refl ..⟩

end HasC

namespace Has
variable {a b : Snap c ℝ}

theorem lower (ha : a.Has d k) {j : ℕ} (hj : j ≤ k) : a.Has d j := /-impl-/
  HasC.lower ha hj

theorem mono (ha : a.Has d k) {d' : Set (X 3)} (hd : d' ⊆ d) : a.Has d' k := /-impl-/
  HasC.mono ha hd

theorem congr (ha : a.Has d k) (hb : Agree d a b) : b.Has d k := /-impl-/
  HasC.congr ha (agree_real.mpr hb)

theorem zero : Has d k (0 : Snap c ℝ) := /-impl-/
  HasC.zero

end Has
end Snap

variable {a b : Snap c ℂ} {v w : State c}

namespace Stage.Valid

variable (hs : s.Valid)
include hs

theorem cover (t : ℝ) : s.cover.Valid (s.slice t) := /-impl-/ by
  obtain ⟨d, hd, h⟩ := hs.cones
  let ε := min d 1
  have hp : 0 < ε := lt_min hd one_pos
  have h1 : ε ≤ 1 := min_le_right _ _
  let A := {δ : ℝ | δ ≤ 1 ∧ CommonCones (cell '' range s.slice) δ}
  have hε : ε / 2 ∈ A := by
    refine ⟨(half_lt_self hp).le.trans h1,
      (h.mono (min_le_left _ 1)).common_slice.cells ?_ (half_lt_self hp)⟩
    rintro _ ⟨_, rfl⟩ x hx
    exact (norm_slice hs.small hx).trans (by linarith only [Real.two_le_pi, h1])
  have sup : 0 < sSup A :=
    (half_pos hp).trans_le (le_csSup ⟨1, fun _ h => h.1⟩ hε)
  obtain ⟨_, ⟨h1, h⟩, hd⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨_, hε⟩)
    (half_lt_self sup)
  exact grid_valid (h.mono hd.le) (half_pos sup) (hd.le.trans h1) (mem_range_self t)

theorem project_op (c : Config) (k : ℝ) :
    ∃ C, ∀ t, (level c).Op k (level c) k (s.project t) C := /-impl-/ by
  obtain ⟨n, C, _, h⟩ := Wave.Boundary.op_proj ER.IdS k
  refine ⟨1 + C * s.cover.cost n ^ n, fun t => ?_⟩
  have p := h .out (hs.cover t)
  refine ⟨fun hx hy => Prod.ext rfl (p.add hx.snd hy.snd),
    fun z _ hx => Prod.ext rfl (p.smul z hx.snd), fun hx => ?_⟩
  rw [add_mul, one_mul]
  exact hx.fst.prod (p.bd hx.snd)

theorem isProj (c : Config) (t : ℝ) : (level c).IsProj (s.project t) := /-impl-/ by
  have h := Wave.Boundary.isProj ER.IdS .out (hs.cover t)
  constructor
  · intro k
    obtain ⟨C, h⟩ := hs.project_op c k
    exact ⟨C, h t⟩
  · rintro _ ⟨_, hx⟩
    exact Prod.ext rfl (h.fixed hx.snd.reg)
  · rintro _ ⟨_, hx⟩
    exact Prod.ext rfl (h.real hx.snd.reg)

theorem project_shift (v : State c) (m : ℤ) (t : ℝ) :
    s.project (t + m*s.L) v = s.project t v := /-impl-/ by
  unfold project
  rw [hs.echo.int_mul m t]

-- begin internal

private theorem eqIn_iff {f g : Torus.D 3} (hf : Summable f) (hg : Summable g) :
    EqIn f g (s.slice t) ↔ EqOn (syn f) (syn g) (s.slice t) := by
  rw [eqIn_syn_iff hf hg]
  refine ⟨fun e => ?_, fun e => e.mono interior_subset⟩
  have e := e.closure (continuous_syn hf) (continuous_syn hg)
  rw [(hs.lip_slice t).closure_interior] at e
  exact e.mono subset_closure

-- end internal

variable (hk : 5 ≤ k)
include hk

theorem project_eq_iff (hv : v.Has k) (hw : w.Has k) :
    s.project t v = s.project t w ↔ Snap.Agree (s.slice t) v.decode w.decode := /-impl-/ by
  rw [Prod.ext_iff]
  change (v.1 = w.1 ∧ Wave.Boundary.out.proj s.cover (s.slice t) v.wave =
    Wave.Boundary.out.proj s.cover (s.slice t) w.wave) ↔ _
  rw [Wave.Boundary.out_eq_iff (hs.cover t) (State.has_wave hv).reg (State.has_wave hw).reg]
  have a (i) := hs.eqIn_iff (t := t) (State.summable1 hk hv i) (State.summable1 hk hw i)
  have b (i) := hs.eqIn_iff (t := t) (State.summable2 hk hv i) (State.summable2 hk hw i)
  constructor
  · rintro ⟨hs, hu, hv⟩
    exact ⟨hs, fun _ hx => Prod.ext
      (funext fun i => (a i).mp (hu i) hx)
      (funext fun i => (b i).mp (hv i) hx)⟩
  · rintro ⟨hs, e⟩
    exact ⟨hs, fun i => (a i).mpr fun _ hx => congrFun (congrArg Prod.fst (e hx)) i,
      fun i => (b i).mpr fun _ hx => congrFun (congrArg Prod.snd (e hx)) i⟩

theorem holds_project (hv : v.Has k) :
    s.Holds k t v.decode (s.project t v) := /-impl-/ by
  have P := hs.isProj c t
  obtain ⟨_, op⟩ := P.bounded k
  exact ⟨op.has hv, P.fixed hv.reg,
    (hs.project_eq_iff hk hv (op.has hv)).mp (P.fixed hv.reg).symm⟩

theorem holds_encode (ha : a.HasC (s.slice t) k) :
    s.Holds k t a (s.encode t a) := /-impl-/ by
  obtain ⟨v, hv, e⟩ := Snap.hasC_iff.mp ha
  have hv' : v.Has 5 := hv.lower (Nat.cast_le.mpr hk)
  have e' : s.encode t a = s.project t v := by
    let P (w : State c) := Snap.Agree (s.slice t) a w.decode ∧ (level c).Has 5 w
    obtain ⟨ew, hw⟩ := Classical.epsilon_spec (p := P) ⟨v, e, by exact_mod_cast hv'⟩
    exact (hs.project_eq_iff le_rfl (by exact_mod_cast hw) hv').mpr (ew.symm.trans e)
  have h := hs.holds_project (t := t) hk hv
  rw [e']
  exact ⟨h.has, h.fixed, e.trans h.agree⟩

end Stage.Valid

namespace Stage.Holds

theorem hasC (h : s.Holds k t a v) : a.HasC (s.slice t) k := /-impl-/
  Snap.hasC_iff.mpr ⟨_, h.has, h.agree⟩

theorem congr (h : s.Holds k t a v) (hb : Snap.Agree (s.slice t) a b) : s.Holds k t b v := /-impl-/
  ⟨h.has, h.fixed, hb.symm.trans h.agree⟩

theorem lower (h : s.Holds k t a v) {j} (hj : j ≤ k) : s.Holds j t a v := /-impl-/
  ⟨h.has.lower (Nat.cast_le.mpr hj), h.fixed, h.agree⟩

theorem shift (h : s.Holds k t a v) (hs : s.Valid) (m : ℤ) :
    s.Holds k (t + m*s.L) a v := /-impl-/
  ⟨h.has, (hs.project_shift v m t).trans h.fixed,
   by rw [hs.echo.int_mul m t]; exact h.agree⟩

theorem zero (hs : s.Valid) : s.Holds k t (0 : Snap c ℂ) 0 := /-impl-/ by
  obtain ⟨_, op⟩ := (hs.isProj c t).bounded k
  exact ⟨HScale.has_zero .., op.zero, by rw [State.decode_zero]; exact .refl ..⟩

variable (h : s.Holds k t a v) (hs : s.Valid) (hk : 5 ≤ k)
include h hs hk

theorem add (h' : s.Holds k t b w) : s.Holds k t (a+b) (v+w) := /-impl-/ by
  obtain ⟨_, op⟩ := (hs.isProj c t).bounded k
  exact ⟨h.has.add h'.has, by rw [op.add h.has h'.has, h.fixed, h'.fixed],
    by rw [State.decode_add hk h.has h'.has]; exact h.agree.add h'.agree⟩

theorem sub (h' : s.Holds k t b w) : s.Holds k t (a-b) (v-w) := /-impl-/ by
  obtain ⟨_, op⟩ := (hs.isProj c t).bounded k
  exact ⟨h.has.sub h'.has, by rw [op.sub h.has h'.has, h.fixed, h'.fixed],
    by rw [State.decode_sub hk h.has h'.has]; exact h.agree.sub h'.agree⟩

theorem smul (z : ℂ) : s.Holds k t (z • a) (z • v) := /-impl-/ by
  obtain ⟨_, op⟩ := (hs.isProj c t).bounded k
  exact ⟨h.has.smul z, by rw [op.smul z h.has, h.fixed],
    by rw [State.decode_smul hk h.has]; exact h.agree.smul z⟩

theorem bar : s.Holds k t (a.map (starRingEnd ℂ)) v.bar := /-impl-/ by
  refine ⟨h.has.bar, ?_, ?_⟩
  · unfold State.bar
    rw [← (hs.isProj c t).real h.has.reg, h.fixed]
  · rw [State.decode_bar hk h.has]
    exact h.agree.map _

theorem agree_iff (h' : s.Holds k t b w) : Snap.Agree (s.slice t) a b ↔ v = w := /-impl-/ by
  have e := hs.project_eq_iff (t := t) hk h.has h'.has
  rw [h.fixed, h'.fixed] at e
  exact ⟨fun ab => e.mpr (h.agree.symm.trans (ab.trans h'.agree)),
    fun vw => h.agree.trans ((e.mp vw).trans h'.agree.symm)⟩

theorem unique (h' : s.Holds k t a w) : v = w := /-impl-/
  (h.agree_iff hs hk h').mp (.refl ..)

theorem encode_eq : s.encode t a = v := /-impl-/
  (hs.holds_encode hk h.hasC).unique hs hk h

omit h hs hk

theorem real {a : Snap c ℝ} (h : s.Holds k t a.ofReal v) (hs : s.Valid) (hk : 5 ≤ k) :
    v.Real := /-impl-/ by
  refine ((h.bar hs hk).agree_iff hs hk h).mp ?_
  have e : a.ofReal.map conj = a.ofReal :=
    congrArg (fun g => a.map g) (funext Complex.conj_ofReal)
  rw [e]; exact .refl ..

end Stage.Holds

namespace Play.HasData

variable {p : Play c} (h : p.HasData k t)
include h

theorem lower {j} (hj : j ≤ k) : p.HasData j t := /-impl-/
  Snap.Has.lower h hj

theorem holds (hs : p.Valid) (hk : 5 ≤ k) :
    p.Holds k t (p.snap t).ofReal (p.state t) := /-impl-/
  hs.holds_encode hk h

end Play.HasData

/-! ## Estimates -/

-- begin internal
-- Extend a bounded C^k field to Fourier data, preserving it on the closed unit ball.

private theorem extend (hk : 2 ≤ k) :
    ∃ C, ∀ (f : X 3 → ℂ) (r : ℝ), CBd k f r → ∃ u : D 3,
      (tor 3).Bd k u (C*r) ∧ ∀ x, ‖x‖ ≤ 1 → syn u x = f x := by
  have hp := lt_of_lt_of_le one_lt_two Real.two_le_pi
  let φ : ContDiffBump (0 : X 3) := ⟨1, Real.pi, one_pos, hp⟩
  obtain ⟨A, hA⟩ := CBd.exists_of_compact (k := k) φ.hasCompactSupport (φ.contDiff (n := k))
  obtain ⟨B, _, hB⟩ := cBd_roll (E := ℂ) 3 (isBounded_cube 3)
  refine ⟨((3 : ℕ) + 1 : ℝ)^k * (B * (2^k * A)), fun f r hf => ?_⟩
  let g (x) := φ x • f x
  have hg : Function.support g ⊆ cube 3 := by
    refine Subset.trans ?_ (ball_subset_cube 3)
    rw [show Real.pi = φ.rOut from rfl, ← φ.support_eq]
    intro x hx hh
    exact hx (by unfold g; rw [hh, zero_smul])
  have h := hB hg (hA.smul hf)
  have b := (CBdD.of_fc (per_roll g) h).bd
  refine ⟨fc (roll g), by rwa [mul_assoc, mul_assoc B], fun x hx => ?_⟩
  have hx' : x ∈ cube 3 := ball_subset_cube 3 (by simpa using hx.trans_lt hp)
  have hj : ((3 : ℕ) : ℝ)/2 < k := lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hk)
  rw [syn_fc (per_roll g) h.continuous (b.has.tor_summable hj), roll_eqOn_cube hg hx']
  unfold g; rw [φ.one_of_mem_closedBall (by simpa [φ] using hx), one_smul]

private theorem piece {y : Tensor ℝ} {r : ℝ} (h : CBd k y r) (t : ℝ) (i : ER.IdS) :
    CBd k (fun x => (y (X.cons t x) i : ℂ)) r := by
  have h' : CBd k (Wave.slice y t) r := by
    refine ⟨h.reg.comp (X.contDiff_cons.comp (contDiff_const.prodMk contDiff_id)), ?_⟩
    intro w hw x
    rw [Wave.pds_slice _ ((h.lower hw).cAt _)]
    exact h.bound _ (by simpa) _
  have hc := ((CBd.pi_iff.mp h').2 i).clm Complex.ofRealCLM
  rw [Complex.ofRealCLM_norm, one_mul] at hc
  exact hc

private theorem norm_desk (z : Desk c ℝ) : ‖z.ofReal‖ = ‖z‖ := by
  have aux {ι : Type} [Fintype ι] (f : ι → ℝ) :
      ‖Complex.ofReal ∘ f‖ = ‖f‖ := by
    simp [Pi.norm_def]
  simp only [Desk.ofReal, Desk.map, Prod.norm_def, aux, Complex.norm_real]

-- end internal

/-- Convenient conversion when one has an extension with global
spacetime bounds. -/
theorem snap_estimate (c : Config) (k : ℕ) (hk : 5 ≤ k) :
    ∃ C, 0 < C ∧ ∀ (t : ℝ) (y : Tensor ℝ) (z : ℝ → Desk c ℝ) (r : ℝ),
    CBd k y r → ‖z t‖ ≤ r →
    ∃ v : State c, v.Bd k (C*r) ∧
      Snap.Agree {x : X 3 | Cyl.rad (X.cons t x) ≤ 1}
        (Snap.fromPair z y t).ofReal v.decode := /-impl-/ by
  obtain ⟨A, ha⟩ := extend (k := k) (by omega)
  obtain ⟨B, hb⟩ := extend (k := k-1) (by omega)
  let L := (deskEquiv c k).toContinuousLinearMap
  let C := ‖L‖ + 2 * Fintype.card ER.IdS * max A B
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left ..), fun t y z r h hz => ?_⟩
  have hd : CBd (k-1) (pd 0 y) r := CBd.pd (h.lower (by omega)) _
  choose u hu eu using fun i => ha _ _ (piece h t i)
  choose v hv ev using fun i => hb _ _ (piece hd t i)
  refine ⟨((z t).ofReal, u, v), ?_, rfl, ?_⟩
  · refine HScale.Bd.mono ?_
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) h.nonneg)
    unfold C
    rw [add_mul, mul_assoc _ (max A B) r]
    refine ((L (z t).ofReal).bd.mono ?_).prod (Wave.Y.bd (x := (u, v)) ?_ ?_)
    · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_desk _).le.trans hz) (_root_.norm_nonneg _))
    · exact fun i => (hu i).mono (mul_le_mul_of_nonneg_right (le_max_left ..) h.nonneg)
    · rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
      exact fun i => (hv i).mono (mul_le_mul_of_nonneg_right (le_max_right ..) h.nonneg)
  · intro x hx
    have hx := norm_slice Subset.rfl hx
    exact Prod.ext (funext fun i => (eu i x hx).symm) (funext fun i => (ev i x hx).symm)

open MeasureTheory in
/-- Bound at level zero by slice energy. Take L²-small representatives
by clipping Fourier syntheses (`small_rep_energy`), then project. -/
theorem Stage.Valid.holds_energy (hs : s.Valid) (c : Config) (hk : 5 ≤ k) :
    ∃ C ≥ 0, ∀ {t} {a : Snap c ℂ} {v r} {f : X 3 → ℝ},
      s.Holds k t a v → ‖a.slots‖ ≤ r → Integrable f (μ 3) →
      (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ 3) ≤ r^2 →
      (∀ y ∈ interior (s.slice t), ‖a.pair y‖ ^ 2 ≤ f y) →
      (level c).Bd 0 v (C*r) := /-impl-/ by
  obtain ⟨C, hC⟩ := hs.project_op c 0
  let L := (deskEquiv c 0).toContinuousLinearMap
  refine ⟨C * (‖L‖ + 2 * Fintype.card ER.IdS), mul_nonneg (hC 0).nonneg (by positivity), ?_⟩
  intro t a v r f hv ha hi hn hb hp
  have hr := (_root_.norm_nonneg _).trans ha
  have sub : s.slice t ⊆ cube 3 := fun _ hy =>
    mem_cube_of_lt ((norm_slice hs.small hy).trans_lt (one_lt_two.trans_le Real.two_le_pi))
  have part {y} (hy : y ∈ cell (s.slice t) ∩ cube 3) (z : ℂ)
      (hz : ‖z‖ ≤ ‖v.decode.pair y‖) : ‖z‖ ^ 2 ≤ f y := by
    rw [cell_inter_cube sub] at hy
    rw [← hv.agree.2 (interior_subset hy)] at hz
    exact (pow_le_pow_left₀ (_root_.norm_nonneg _) hz _).trans (hp _ hy)
  choose u hu bu using fun i =>
    small_rep_energy (State.summable1 hk hv.has i) hr hi hn hb
      (fun y hy => part hy _ ((norm_le_pi_norm (v.decode.pair y).1 i).trans (norm_fst_le _)))
  choose w hw bw using fun i =>
    small_rep_energy (State.summable2 hk hv.has i) hr hi hn hb
      (fun y hy => part hy _ ((norm_le_pi_norm (v.decode.pair y).2 i).trans (norm_snd_le _)))
  have by' := Wave.Y.bd (x := (u, w)) bu (fun i => (bw i).lower (by norm_num))
  have eq : s.project t ((a.slots, u, w) : State c) = v := by
    rw [← hv.fixed]
    exact Prod.ext hv.agree.1 ((Wave.Boundary.out_eq_iff (hs.cover t)
      by'.has.reg (State.has_wave hv.has).reg).mpr ⟨hu, hw⟩)
  rw [mul_assoc, add_mul, ← eq]
  exact (hC t).bd (((L a.slots).bd.mono ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ha (_root_.norm_nonneg _)))).prod by')

open MeasureTheory in
/-- Bound at level zero using only supremum values on the slice. -/
theorem Stage.Valid.holds_low (hs : s.Valid) (c : Config) (hk : 5 ≤ k) :
    ∃ C : ℝ, ∀ t (a : Snap c ℂ) v r, s.Holds k t a v → ‖a.slots‖ ≤ r →
      (∀ y ∈ s.slice t, ‖a.pair y‖ ≤ r) → (level c).Bd 0 v (C*r) := /-impl-/ by
  obtain ⟨C, _, h⟩ := hs.holds_energy c hk
  exact ⟨C, fun _ _ _ r hv ha hp =>
    h hv ha (integrable_const (r^2)) (fun _ => sq_nonneg r) (by simp)
      fun _ hy => pow_le_pow_left₀ (_root_.norm_nonneg _) (hp _ (interior_subset hy)) 2⟩

/-! ## Comparison to classical regularity -/

namespace Snap

variable {d : Set (X 3)}

-- begin internal

private theorem has_syn (hk : 5 ≤ k) (hd : IsCompact d) (hs : ∀ x ∈ d, ‖x‖ ≤ 1)
    {f : X 3 → ℂ} (hf : COn k f d) :
    ∃ w, (tor 3).Has k w ∧ EqOn f (syn w) d := by
  obtain ⟨g, hg, he⟩ := hf.extend_closed_nat hd.isClosed
  let φ : ContDiffBump (0 : X 3) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨_, h⟩ := CBd.exists_of_compact (k := k)
    φ.hasCompactSupport.smul_right (φ.contDiff.smul hg)
  obtain ⟨_, ha⟩ := extend (k := k) (by omega)
  obtain ⟨w, b, e⟩ := ha _ _ h
  refine ⟨w, b.has, fun x hx => ?_⟩
  rw [e _ (hs x hx), (he x hx).self_of_nhds]
  simp [φ.one_of_mem_closedBall (by simpa [φ] using hs x hx)]

-- end internal

theorem hasC_of_reg {a : Snap c ℂ} (hk : 5 ≤ k) (hd : IsCompact d) (hs : ∀ x ∈ d, ‖x‖ ≤ 1)
    (h : COn k a.pair d) : a.HasC d k := /-impl-/ by
  choose u hu eu using fun i => has_syn hk hd hs (fun x hx => contDiffAt_pi.mp (h x hx).fst i)
  choose v hv ev using fun i => has_syn hk hd hs (fun x hx => contDiffAt_pi.mp (h x hx).snd i)
  exact ⟨(u, v), fun x hx => Prod.ext (funext fun i => eu i hx) (funext fun i => ev i hx),
    hu, fun i => (hv i).lower (sub_le_self _ zero_le_one)⟩

theorem reg_of_hasC {a : Snap c ℂ} {m : ℕ} (h : a.HasC d k) (hk : m+4 ≤ k) :
    ∃ f : X 3 → Wave.Pair ER.IdS ℂ, COn m f univ ∧ EqOn a.pair f d := /-impl-/ by
  obtain ⟨w, e, l, r⟩ := h
  have hk : (m : ℝ) + ((3 : ℕ) : ℝ) / 2 < k - 1 := by
    have hk' : (m : ℝ) + 4 ≤ k := by exact_mod_cast hk
    linarith only [hk']
  refine ⟨_, fun x _ => ?_, e⟩
  exact (contDiffAt_pi.mpr fun i =>
    ((l i).contDiff_syn (hk.trans (sub_lt_self _ one_pos))).contDiffAt).prodMk
    (contDiffAt_pi.mpr fun i => ((r i).contDiff_syn hk).contDiffAt)

theorem has_of_reg {a : Snap c ℝ} (hk : 5 ≤ k) (hd : IsCompact d) (hs : ∀ x ∈ d, ‖x‖ ≤ 1)
    (h : COn k a.pair d) : a.Has d k := /-impl-/ by
  apply hasC_of_reg hk hd hs
  intro x hx
  have c := Complex.ofRealCLM.contDiff (n := k)
  exact (contDiffAt_pi.mpr fun i => c.contDiffAt.comp x
    (contDiffAt_pi.mp (h x hx).fst i)).prodMk (contDiffAt_pi.mpr fun i =>
    c.contDiffAt.comp x (contDiffAt_pi.mp (h x hx).snd i))

theorem reg_of_has {a : Snap c ℝ} {m : ℕ} (h : a.Has d k) (hk : m+4 ≤ k) :
    ∃ f : X 3 → Wave.Pair ER.IdS ℝ, COn m f univ ∧ EqOn a.pair f d := /-impl-/ by
  obtain ⟨f, hf, e⟩ := reg_of_hasC h hk
  let R (v : Wave.Pair ER.IdS ℂ) : Wave.Pair ER.IdS ℝ :=
    (Complex.re ∘ v.1, Complex.re ∘ v.2)
  refine ⟨R ∘ f, fun x hx => ?_, fun _ hx => congrArg R (e hx)⟩
  have c := Complex.reCLM.contDiff (n := m)
  exact (contDiffAt_pi.mpr fun i => c.contDiffAt.comp x
    (contDiffAt_pi.mp (hf x hx).fst i)).prodMk (contDiffAt_pi.mpr fun i =>
    c.contDiffAt.comp x (contDiffAt_pi.mp (hf x hx).snd i))

end Snap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
