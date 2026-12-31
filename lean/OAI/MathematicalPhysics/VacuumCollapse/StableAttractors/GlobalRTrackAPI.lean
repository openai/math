module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoHomothetyBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyInduced -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsIntMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCertAPI

-- internal

/-!
# Getting the early geometry input from tracking

We can always take the tracked launch with arbitrary positive
length multiplier; the cosmological constant becomes
`Λ/s²`. Also covers the model itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section
noncomputable section

variable {s : ℝ}

open EarlySlab (ofLaunch ofModel)

theorem EarlySlab.data_ofLaunch (l : Cyl.Launch) (hs : 0 < s) :
    (ofLaunch l s).data = l.data.scale s := /-impl-/
  induced_scale hs _ (l.phys .inner) _

theorem EarlySlab.data_ofModel (m : Cyl.Model) (hs : 0 < s) :
    (ofModel m s).data = m.data.scale s := /-impl-/
  induced_scale hs _ (m.phys .inner) _

-- begin internal

namespace Cyl
open Set Filter Topology

/-! ### Conformal restoration -/

private def weight (s : ℝ) (L : LogField) (a : Side) (x : X 4) :=
  s^2 * Real.exp (2 * L a x)

/-- Restoring physical lengths and a constant scale. -/
private def restore (s : ℝ) (L : LogField) (g : Pair) :=
  s^2 • phys L g

variable {L : LogField} {g : Pair} {a : Side} {x : X 4} {k : ℕ∞}

private theorem restore_eq (s : ℝ) (L : LogField) (g : Pair) (a : Side) :
    restore s L g a = fun x => weight s L a x • g a x :=
  funext fun x => (mul_smul (s^2) (Real.exp (2 * L a x)) (g a x)).symm

private theorem weight_pos (hs : 0 < s) : 0 < weight s L a x :=
  mul_pos (pow_pos hs _) (Real.exp_pos _)

private theorem weight_reg (s : ℝ) (hL : CAt k (L a) x) :
    CAt k (weight s L a) x :=
  contDiffAt_const.mul ((contDiffAt_const.mul hL).exp)

private theorem good_restore (hs : 0 < s) (hL : CAt ⊤ (L a) x)
    (hg : GoodAt k (g a) x) : GoodAt k (restore s L g a) x := by
  rw [restore_eq]
  exact TemporalAt.smul hg (weight_reg s (hL.lower le_top)) (weight_pos hs)

private theorem agree_restore {b : Side} (s : ℝ)
    (hL : L a x = L b (cross a x)) (hg : g a x = pullMetric (cross a) (g b) x) :
    restore s L g a x = pullMetric (cross a) (restore s L g b) x := by
  simp only [restore_eq, hg, pullMetric, Mat.smul_pull]
  unfold weight
  rw [hL]

private theorem switch_restore (hs : 0 < s) (hg : SwitchTime (g a) a x) :
    SwitchTime (restore s L g a) a x := by
  rw [restore_eq]
  exact (isTime_smul (weight_pos hs)).mpr hg

private theorem horizon_restore {H : Horizon} {I : Set ℝ}
    (hs : 0 < s) (hh : IsHorizon k a (g a) I H) :
    IsHorizon k a (restore s L g a) I H := by
  refine { hh with null := fun x hx hx0 => ?_ }
  rw [restore_eq, Mat.inv_smul, Mat.smul_mv]
  exact (lightlike_smul (weight_pos hs)).mpr
    ((hh.null x hx hx0).smul (inv_pos.mpr (weight_pos hs)))

private theorem shield_restore {j : ℕ∞} {H : Horizon} {f : X 4 → ℝ} {c : ℝ}
    (hs : 0 < s) (hk : 1 ≤ k)
    (hg : ∀ x ∈ slab (early .outer), Temporal (g .outer x))
    (hh : IsHorizon j .outer (g .outer) (early .outer) H)
    (hc : Cert k .outer (g .outer) (early .outer) H f c) :
    EarlySlab.Shield ⟨restore s L g, H⟩ := by
  refine ⟨c, hc.pos, fun x => f x - 0.25, fun x hx h0 => ?_⟩
  have hl := (hc.gt hx.2 hx.1).mpr h0
  have hr := hc.le_one hk hh hx.2 hx.1
  refine ⟨((hc.reg x hx.2 hx.1).lower hk).sub contDiffAt_const,
    ⟨sub_pos.mpr hl, by linarith only [hr]⟩, fun v hv => ?_⟩
  change Future (restore s L g .outer x) _ _ at hv
  simp only [restore_eq, future_smul (weight_pos hs)] at hv
  rw [fderiv_sub_const]
  by_cases hz : v = 0
  · rw [hz, map_zero, Pi.zero_apply, mul_zero]
  -- Normalize to time speed one to apply the radial certificate.
  have hp := (hg x hx).coord_pos hv hz
  have norm : ((v 0)⁻¹ • v) 0 = 1 := inv_mul_cancel₀ hp.ne'
  have hb := hc.speed x hx.2 hx.1 h0.le _ norm (hv.smul (inv_pos.mpr hp).le)
  rw [Side.sign, neg_one_mul, map_smul, smul_eq_mul, ← div_eq_inv_mul] at hb
  rwa [neg_mul, ← div_le_iff₀ hp, ← neg_le_neg_iff, neg_neg]

variable {m : Model} {l : Launch} {M J : ℕ} {Λ ε : ℝ}

/-- Trace uses positivity (unchanged under the rescaling).
Transfer it by the Sobolev algebra property on the slice. -/
private theorem Tracks.trace_restore (h : Tracks m l M J Λ ε) (hJ : 103 ≤ J) (hs : 0 < s)
    (a : Side) (F : X 3 → X 4) (y : X 3) (hF : CAt ⊤ F y)
    (hp : (pullMetric F (restore s l.scl l.g a) y).PosDef)
    (he : ∀ᶠ z in 𝓝 y, F z ∈ slab (early a)) :
    HAt J (restore s l.scl l.g a ∘ F) y ∧
    ∀ i, HAt (J-1) (pd i (restore s l.scl l.g a) ∘ F) y := by
  rw [restore_eq] at hp ⊢
  have wp : 0 < weight s l.scl a (F y) := weight_pos hs
  simp only [pullMetric, Mat.smul_pull] at hp
  have hp' := hp.smul (inv_pos.mpr wp)
  rw [inv_smul_smul₀ wp.ne'] at hp'
  obtain ⟨hg, hdg⟩ := h.trace a F y hF hp' he
  have wr (x : X 4) (hx : x ∈ slab (early a)) :=
    weight_reg s (h.scale a x hx.1)
  have wx := wr _ he.self_of_nhds
  have wh := CAt.hAt (n := J) ((wx.chain hF).lower le_top)
  refine ⟨wh.smul_field hg (by omega), fun i => ?_⟩
  have dh := CAt.hAt (n := J-1) ((wx.pd i le_top).chain (hF.lower le_top))
  have step : J-1 ≤ J := Nat.sub_le _ _
  have alg : 3 < 2 * (J-1) := by omega
  refine ((dh.smul_field (hg.of_le step) alg).add
    ((wh.of_le step).smul_field (hdg i) alg)).congr ?_
  filter_upwards [he] with z hz
  have hk : 1 ≤ ((J-3 : ℕ) : ℕ∞) := by norm_cast; omega
  exact (pd_smul i ((wr _ hz).diff le_top) ((h.good.good a _ hz).smooth.diff hk)).symm

end Cyl

-- end internal

namespace Cyl

variable {m : Model} {l : Launch} {M J : ℕ} {Λ ε : ℝ}

namespace Tracks

variable (h : Tracks m l M J Λ ε)
include h

theorem good_early (hs : 0 < s) :
    GoodEarly (J-3 : ℕ) (ofLaunch l s).pair := /-impl-/ by
  change GoodEarly _ (restore s l.scl l.g)
  refine
    { good := fun a x hx => good_restore hs (h.scale a x hx.1) (h.good.good a x hx)
      agree := fun x hx ht => agree_restore s ?_ (h.good.agree x hx ht)
      both := fun x hx ht => switch_restore hs (h.good.both x hx ht) }
  have hh := (h.agree _ (cross_over (s := .outer) hx)).symm
  rw [show Side.inner = Side.outer.other from rfl, cross_cross (over_rad hx)] at hh
  exact hh

theorem horizon_early (hs : 0 < s) :
    IsHorizon (M-20 : ℕ) .outer ((ofLaunch l s).pair .outer) (early .outer)
      (ofLaunch l s).horizon := /-impl-/
  horizon_restore (L := l.scl) (g := l.g) hs h.null

/-- Input for the global geometric construction from tracking. -/
theorem sound_early (hM : 120 ≤ M) (hJ : 103 ≤ J) (hs : 0 < s) :
    (ofLaunch l s).Sound (Λ / s^2) J := /-impl-/ by
  obtain ⟨_, _, cert⟩ := h.radial
  refine
    { good := (h.good_early hs).of_le (by norm_cast; omega)
      null := (h.horizon_early hs).of_le (by norm_cast; omega)
      shield := shield_restore (L := l.scl) (g := l.g) hs (by norm_cast; omega)
        (fun x hx => (h.good.good .outer x hx).temporal) h.null cert
      trace := h.trace_restore hJ hs
      vac := fun a x hx ht => ?_
      regular := fun a x hx => ?_ }
  · have hn : s^2 ≠ 0 := (pow_pos hs 2).ne'
    change ric (s^2 • l.phys a) x = _ • s^2 • l.phys a x
    rw [ric_smul hn, h.vacuum a x hx ht, smul_smul, div_mul_cancel₀ _ hn]
  · change HAt J (restore s l.scl l.g a) x
    rw [restore_eq]
    exact (CAt.hAt ((weight_reg s (h.scale a x hx.1)).lower le_top)).smul_field
      (h.regular a x hx) (by omega)

end Tracks

namespace LocalModel

variable {p : Orbit} {κ δ : ℝ} (h : LocalModel m p M J κ δ)
include h

theorem good_ofModel (hs : 0 < s) :
    Good (6*J/5 : ℕ) (ofModel m s).pair := /-impl-/ by
  change Good _ (restore s m.scl m.g)
  exact
    { good := fun a x hx => good_restore hs (h.scale.reg a x hx) (h.extra.good a x hx)
      agree := fun x hx => agree_restore s (h.scale.agree x hx) (h.extra.agree x hx)
      both := fun x hx ht => switch_restore hs (h.extra.both x hx ht) }

theorem horizon_ofModel (hs : 0 < s) :
    IsHorizon M .outer ((ofModel m s).pair .outer) Set.univ (ofModel m s).horizon := /-impl-/
  horizon_restore (L := m.scl) (g := m.g) hs h.null

theorem vacuum_ofModel (hs : 0 < s) {side : Side} {x : X 4} (hx : x ∈ tube 1)
    (ht : Through (ofModel m s).horizon side x) :
    ric ((ofModel m s).pair side) x = 0 := /-impl-/ by
  change ric (s^2 • m.phys side) x = 0
  rw [ric_smul (pow_pos hs 2).ne', h.vacuum side x hx ht]

/-- Input for the global geometric construction from the model itself.
The stronger model regularity gives even trace regularity immediately. -/
theorem sound_early (hM : 100 ≤ M) (hJ : 100 ≤ J) (hs : 0 < s) :
    (ofModel m s).Sound 0 J := /-impl-/ by
  obtain ⟨_, _, cert, _⟩ := h.radial
  have jk : (J : ℕ∞) ≤ ((6*J/5 : ℕ) : ℕ∞) := by norm_cast; omega
  have g := (h.good_ofModel hs).early.of_le jk
  have sub := Set.subset_univ (early .outer)
  refine
    { good := g.of_le (by exact_mod_cast hJ)
      null := ((h.horizon_ofModel hs).mono sub).of_le (by exact_mod_cast hM)
      shield := shield_restore (L := m.scl) (g := m.g) hs (by norm_cast; omega)
        (fun x hx => (h.good.good .outer x hx.1).temporal) (h.null.mono sub)
        (cert.mono le_rfl sub)
      vac := fun _ _ hx ht => (h.vacuum_ofModel hs hx.1 ht).trans (zero_smul ℝ _).symm
      regular := fun a x hx => (g.good a x hx).smooth.hAt
      trace := fun a F x hF _ he => ?_ }
  have reg := (g.good a _ he.self_of_nhds).smooth
  have step : ((J-1 : ℕ) : ℕ∞) + 1 ≤ J := by norm_cast; omega
  exact ⟨(reg.chain (hF.lower le_top)).hAt,
    fun i => ((reg.pd i step).chain (hF.lower le_top)).hAt⟩

end LocalModel
end Cyl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
