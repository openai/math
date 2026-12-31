module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayAdmOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb.AmbientMaterial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClimateDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellCov
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellHam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutInner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReel

/-!
# Low ambient estimates

We apply the local low estimates (`AmbientMaterial`) to the cylinder
data. On the deep comoving shells we have the estimates from ESlow:
the raw host is aligned exactly and the smoothing errors are negligible
to the orders needed. This supplies both the remaining slots in the metric
and the gains on the ray vector field.

We also record low comparison to the *early* station data, using the
uniform fee lemma for the long wide budget.

Main steps:
* `World` for a good epoch including uncut host estimates.
* `Cold` and `polar`: applying shell estimates to the needed slots.
* `Flight.low`: small vector field on the comoving patch, by the
  shell Hamiltonian estimates.
* `Wide.budget`: low price uniform in wide corridors.
* `Case`: apply local frame estimates and establish bare boxes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Dominance Est PD VDom

open Filter Topology ER Wedge Axial
open Ep (K H rates tuned cfg)
open scoped Accelerate

/-! ## Changing between gauges -/

section

lemma recover {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Scale} {k : ℕ∞}
    {f : ℋ (E → F)} {x : ℋ E} {c : ℋ (ι → ℝ)}
    {d : ℋ ℝ} (m : D.Mag (-1) d) (p : Ev (0 < d)) {a b : ℝ}
    (h : D.g.Sym k f x c (d ^ a)) (hab : b < a) :
    ordinary.Sym k f x c (d ^ b) :=
  ⟨h.uc, fun w hw hm => by dominance only [h.bound w hw hm, m, p, hab]⟩

variable {N d : ℋ ℝ}

lemma deep_scale (cv : Deep N d) (p : Ev (0 < d)) (hn : Ev (1 ≤ N)) :
    ∃ D : Scale, D.Mag (-1) d ∧ D.Mag 0 N := by
  have u : Cv d 0 := by simpa using cv 0
  have big (c : ℝ) : Ev (c ≤ d⁻¹) := by dominance only [cv_zero_iff.mp u, p]
  let D : Scale := {
    val := max 2 d⁻¹
    one_lt := by simp
    large := fun c => (big c).mono fun e => e.trans (le_max_right ..) }
  have e : Ev (D.val = d⁻¹) := (big 2).mono fun h => max_eq_right h
  have m : D.Mag (-1) d := by dominance only [e, p]
  refine ⟨D, m, ?_, by dominance only [hn]⟩
  intro c hc
  obtain ⟨n, h⟩ := exists_nat_gt (1/c)
  have nc := (div_lt_iff₀ hc).mp h
  dominance only [nc, hc, (cv n).dom, m]

end

lemma recover_evap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {f : ℋ (X 4 → F)} {x : ℋ (X 4)}
    (h : Ep.Evap k f x) {d : ℋ ℝ} (p : Ev (0 < d)) (m : K.Modt d⁻¹) :
    ordinary.Sym k f x 1 d :=
  .of_one_cost h.uc fun w hw _ => by dominance only [h.bound w hw, p, m]

/-! ## Setup -/

abbrev roll [Epoch] := Ep.roll Ep.RI

/-- Assumptions on the epoch; discharged in `AmbientAPI`. -/
class World [Epoch] extends Ladder where
  climate : Ep.Fill.Climate
  aux : (View.of H (Cyl.tube 1)).Low Ep.Fill.temperOrder (-0.03)
    (Region.interior.aux - ((Ep.station.law .inner).freeze (Ep.station.g .inner)).a)
  unc : Ep.UncutBook tuned
  part : Ep.PartBook tuned
  inner : Ep.InnerBook roll tuned
  rates : Source.Good cfg rates
  rims : Ep.Rims

section
open scoped EO Price
variable [Epoch]

lemma heavy_modt (j : Task) : K.Modt j.heavy := by unfold Task.heavy; dominance

section
variable [Cur]
abbrev φ := Ep.chartNiceOn tuned
abbrev ψ := Ep.chartInvNiceOn tuned
abbrev φ₀ := Ep.chartOn tuned
abbrev ψ₀ := Ep.chartInvOn tuned
abbrev g₀ := Ep.gHostOn tuned

/-- The aligned nice host. -/
def align (R : Region) := pullMetric φ (tensor R.host)

/-- The raw aligned host (interior). -/
def raw := pullMetric φ₀ (tensor g₀)

def stage (R : Region) (j : Task) (a : ℝ) : Stage j rates :=
  ⟨a, j.N, φ, ψ, R.host, R.aux⟩

lemma φ_time (x) : φ x 0 = x 0 := rfl
lemma φ₀_time (x) : φ₀ x 0 = x 0 := rfl

end

variable [w : World]
include w

lemma kHost : (80 : ℕ∞) + cfg.N ≤ Ep.kHost := by
  have := w.toLadder
  have v : (100 : ℝ) * (80 + cfg.N) ≤ 30 * Ep.root := by simp only [cfg]; price
  have : 100 * (80 + cfg.N) ≤ 30 * Ep.root := by exact_mod_cast v
  unfold Ep.kHost
  enat_omega

lemma kTemp : (80 : ℕ∞) ≤ Ep.Fill.temperOrder := by
  have := w.toLadder
  have v : (80 : ℝ) ≤ Ep.Fill.temperOrder := by price
  exact_mod_cast v

lemma width (j : Task) : Ev (1 ≤ j.N) := by
  unfold Task.N
  split
  · exact w.rims.widthPos
  · exact .all le_rfl

lemma width_mag (j : Task) : K.Mag 0 j.N := by
  unfold Task.N
  split
  · exact w.rims.widthMag
  · dominance

lemma legal (R : Region) (j : Task) :
    Ev (∀ a, (stage R j a).Legal) := by
  have v := w.climate.temper R
  evt [width j, w.unc.smooth_chart, w.unc.smooth_chartInv, w.unc.nice.maps.left,
    v.host.smooth, v.aux.smooth, v.host.temporal] with one m i l g aux t
  intro a
  refine ⟨one, ?_, m, i, φ_time, l, g, aux, t⟩
  intro h
  cases j <;> first | rfl | exact (h rfl).elim

lemma adm (R : Region) (x : ℋ (X 4)) : ordinary.Adm (tensor R.host x) := by
  have v := (w.climate.temper R).host
  obtain ⟨C, h⟩ := v.size
  exact ⟨v.temporal.mono fun e => e _, .of_temporalSize_le (h.mono fun e => e x)⟩

lemma adm₀ (x : ℋ (X 4)) : ordinary.Adm (tensor g₀ x) := by
  obtain ⟨t, b⟩ := Ray.dom_of_regular (P := ordinary) w.unc.raw.host.regular x
  exact (Ray.dom_of_size t b).1

lemma host (R : Region) (x : ℋ (X 4)) : ordinary.Sym 70 R.host x 1 1 :=
  ((w.climate.temper R).low x).lower (le_trans (by decide) kTemp)

lemma host₀ (x : ℋ (X 4)) : ordinary.Sym (80 + cfg.N) g₀ x 1 1 :=
  (w.unc.raw.host.low x).lower kHost

lemma map (x : ℋ (X 4)) : ordinary.Drift 70 φ x 1 1 :=
  (w.unc.nice.maps.speed_chart x).low.lower (le_trans (by enat_omega) kHost)

lemma inv (x : ℋ (X 4)) : ordinary.Drift 70 ψ x 1 1 :=
  (w.unc.nice.maps.speed_inv x).low.lower (le_trans (by enat_omega) kHost)

lemma map₀ (x : ℋ (X 4)) : ordinary.Drift (80 + cfg.N) φ₀ x 1 1 :=
  (w.unc.raw.maps.speed_chart x).low.lower kHost

lemma inv₀ (x : ℋ (X 4)) : ordinary.Drift (80 + cfg.N) ψ₀ x 1 1 :=
  (w.unc.raw.maps.speed_inv x).low.lower kHost

lemma align_adm (R : Region) (x : ℋ (X 4)) : ordinary.Adm (align R x) :=
  (adm R _).pull_jac ((map x).lower (by decide)) ((inv _).lower (by decide))
    w.unc.nice.maps.left (.all φ_time)

lemma raw_adm (x : ℋ (X 4)) : ordinary.Adm (raw x) :=
  (adm₀ _).pull_jac ((map₀ x).lower (by enat_omega)) ((inv₀ _).lower (by enat_omega))
    w.unc.raw.maps.left (.all φ₀_time)

lemma raw_sym (x : ℋ (X 4)) : ordinary.Sym (79 + cfg.N) raw x 1 1 := by
  exact (((host₀ _).along_unpack.comp (map₀ x).fits_one).lower
    (by enat_omega)).pull_bounded ((map₀ x).along_jac (by enat_omega))

abbrev I := Region.interior

lemma agree (x : ℋ (X 4)) (hx : Ev (x ∈ interior (Cyl.tube 1))) :
    Ev (I.host =ᶠ[𝓝 x] Ep.gHostNiceOn tuned) := by
  evt [hx, w.climate.host_i] with hx h
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz using h hz

/-- Through low ordinary derivatives the normalized precision errors can
beat any moderate inverse cost. -/
lemma align_sub (x : ℋ (X 4)) (hx : Ev (φ x ∈ interior (Cyl.tube 1)))
    (d : ℋ ℝ) (p : Ev (0 < d)) (m : K.Modt d⁻¹) :
    ordinary.Sym 68 (align I - raw) x 1 d := by
  have dm := recover_evap (w.unc.smooth.chart x) p m
  have dg : ordinary.Sym 68 (I.host - g₀) (φ x) 1 d :=
    ((recover_evap (w.unc.smooth.host _) p m).lower (le_trans (by enat_omega) kHost)).congr
      ((agree _ hx).mono fun e => e.sub .rfl)
  have a := (map x).lower (by decide : (68 : ℕ∞) ≤ 70)
  have b := (map₀ x).lower (by enat_omega : (68 : ℕ∞) ≤ 80 + cfg.N)
  have e₁ := dg.comp a.fits_one
  have e₂ := Gauge.Sym.comp_sub_one (g := g₀) (dm.lower le_top) a b
    (fun y _ => (host₀ y).drift.lower (by enat_omega))
  have e : ordinary.Sym 68 (I.host ∘ φ - g₀ ∘ φ₀) x 1 d :=
    (e₁.add e₂).congr (.all (Eventually.of_forall fun u => by simp))
  have tensor : ordinary.Sym 68 (tensor I.host ∘ φ - tensor g₀ ∘ φ₀) x 1 d :=
    .pi fun _ => .pi fun _ => e.apply _
  exact tensor.pull_delta_bounded ((((host₀ _).lower (by enat_omega)).comp b.fits_one).along_unpack)
    ((map x).along_jac (by decide)) ((map₀ x).along_jac (by enat_omega))
    ((dm.lower le_top).drift.along_jac_sub (map₀ x).uc (by enat_omega)) (by vdom)

variable {R : Region} {j : Task} {a : ℋ ℝ} {q : ℋ (X 4)}

omit w in
lemma d_pos (j : Task) (a t : ℋ ℝ) : Ev (0 < j.d a t) :=
  .all ((stage I j a).d_pos t)

omit w in
lemma halo (h : Permit R j a q) : Halo R j a q := by
  obtain ⟨_, -, hr, hy⟩ := h.stencil
  exact hy q (hr.mono fun p => by simpa using p.le)

omit w in
lemma inside (h : Permit R j a q) : Ev (j.place a q ∈ interior (Cyl.tube 1)) :=
  (halo h _ (by simp only [sub_self]; dominance only)).1

/-- A permitted tail point, equipped with its shell scale (inverse depth). -/
structure Cold (j : Task) (a : ℋ ℝ) (q : ℋ (X 4)) (D : Scale) : Prop extends Permit I j a q where
  tail : j.tail
  size : D.Mag (-1) (j.d a (q 0))
  slow : D.Mag 0 j.N

lemma cold (h : Permit R j a q) (ht : j.tail) : R = I ∧ ∃ D, Cold j a q D := by
  obtain ⟨rfl, u, -⟩ := h.deep ht
  obtain ⟨D, m, n⟩ := deep_scale u (d_pos ..) (width j)
  exact ⟨rfl, D, h, ht, m, n⟩

namespace Cold
variable {D : Scale} (c : Cold j a q D)
include c

omit w in
lemma position : D.g.Dom (X.tail q) 1 := by
  dominance only [(c.deep c.tail).2.2, c.slow]
end Cold

lemma location (h : Permit R j a q) : Location (stage R j a) q where
  weights := w.rates.weights
  legal := (legal R j).mono (· _)
  shell ht i := by
    obtain ⟨-, D, c⟩ := cold h ht
    have p : D.g.Dom (j.N + ‖X.tail q‖) 1 := by vdom [c.slow, c.position]
    change Ev (j.d a (q 0) ^ _ * (j.N + ‖X.tail q‖) ≤ 1)
    dominance only [p, c.size, d_pos j a (q 0), (w.rates.weights.wt_mem i).1]

lemma basic (h : Permit R j a q) : Basic (stage R j a) q :=
  ⟨location h, fun _ => map _, inv _, host R _,
   ((w.climate.temper R).aux.low _).lower le_top, adm R _⟩

/-! ## ESlow shell estimates -/

def shell (D : Scale) (a : ℋ ℝ) (q : ℋ (X 4)) : Shell 0 where
  G := D.g
  k := 67
  c := cfg
  b := rates
  τc := a
  p := 0
  x := q
  pc := 1
  R := 1
  cap := 1

namespace Cold
variable {D : Scale} (c : Cold j a q D)
include c
local notation "T" => shell D a q

omit w in
lemma d [Cur] : (T).d = j.d a (q 0) := by
  unfold Task.d; rw [ite_eq_left c.tail]; rfl

lemma ok : (T).Ok := by
  refine ⟨w.rates, ?_, c.position, .refl, fun _ => .refl⟩
  simp only [fun [Cur] => c.d]
  exact (location c.toPermit).d.of_ordinary

lemma input : (T).Input 1 (fun _ => align I) (fun _ => raw) := by
  refine ⟨Shell.plainMain c.ok ?_ ?_, ?_, ?_⟩
  · have all : Ev (∀ x, Temporal (raw x)) := Ev.forall_iff.mpr fun x => (raw_adm x).temporal
    exact fun y _ =>
      ⟨((raw_sym y).lower (by dsimp only [shell]; enat_omega)).of_ordinary,
       all.mono (fun e => Eventually.of_forall e), (raw_adm y).size⟩
  · exact w.part.host_tracks.aligned.mono fun e => Eventually.of_forall e
  · have hx := inside c.toPermit
    simp only [Task.place, ite_eq_left c.tail] at hx
    have m : K.Modt ((T).d ^ 2)⁻¹ := by
      simp only [fun [Cur] => c.d]
      dominance only [c.depth, d_pos j a (q 0), heavy_modt j]
    have u := align_sub (T).y hx ((T).d ^ 2)
      ((T).d_pos.mono fun h => by positivity) m
    refine Shell.fine_of_sym c.ok 1 .refl .refl (Shell.sym_lift u.of_ordinary) ?_
    vdom
  · have all : Ev (∀ x, Temporal (align I x)) := Ev.forall_iff.mpr fun x => (align_adm I x).temporal
    exact ⟨all.mono (fun e => Eventually.of_forall fun _ => e _), (align_adm I _).size⟩

end Cold

lemma metric_tail (ht : j.tail) :
    Ev (j.metric a R = pullMetric (com Cyl.focus rates a) (align R)) := by
  evt [w.unc.smooth_chart] with sm
  rw [Task.metric, Task.place, ite_eq_left ht]
  funext x
  exact pullMetric_comp _ ((sm _ trivial).diff le_top) ((com_reg _ _ _ _).diff le_top)

omit w in
lemma ratio [Cur] (j : Task) (a : ℝ) (ht : j.tail)
    (e : j.metric a I = pullMetric (com Cyl.focus rates a) (align I))
    (i) (hi : i ≠ 1) (x : X 4) :
    (stage I j a).metric x 0 i = ((if i = 0 then 1 else Real.sqrt j.N) / j.N) *
      (scaledCov rates a (align I) x - leadingCov raw (x 0)) 0 i := by
  rw [Stage.metric_eq]
  change j.metric a I x 0 i * j.V a (x 0) 0 * j.V a (x 0) i / (j.N * j.d a (x 0)) = _
  rw [e]
  have z : leadingCov raw (x 0) 0 i = 0 := by
    cases i using three
    · rfl
    · contradiction
    · simp [leadingCov, covModel]
  have v : j.V a (x 0) i =
      (if i = 0 then 1 else Real.sqrt j.N) * sVec rates (depth rates a (x 0)) i := by
    cases i using three
    · simp [Task.V, sVec]
    · contradiction
    · simp [Task.V, Task.ti, Task.d, ht, sVec, tVec, show (0.5 : ℝ) = 2⁻¹ by norm_num]
  rw [Pi.sub_apply, Pi.sub_apply, z, sub_zero, v, Task.d, ite_eq_left ht]
  have algebra (A R S N d : ℝ) :
      A * 1 * (R * S) / (N * d) = (R/N) * (1*S*A/d) := by ring
  exact algebra _ _ _ _ _

/-- Special slots are infinitesimal: the model vanishes here and
width N is subpower at the shell scale. -/
lemma polar (h : Permit R j a q) (ht : j.tail) (i) (hi : i ≠ 1) :
    Fading 67 (fun x => (stage R j a).metric x 0 i) q (stage R j a).wide := by
  obtain ⟨rfl, D, c⟩ := cold h ht
  have u := ((c.input.lower (by decide : 0 ≤ 1)).cov_error c.ok).at_param
  have r : D.g.Dom ((if i = 0 then 1 else Real.sqrt j.N) / j.N) 1 := by
    split <;> dominance only [width j, c.slow]
  have v : D.g.Sym 67 (fun x => (stage I j a).metric x 0 i)
      q (stage I j a).wide ((shell D a q).gain) := by
    refine ((((Gauge.Sym.const r).mul ((u.apply 0).apply i)).mono
      (by vdom)).congr ?_).cost ?_
    · exact (metric_tail ht).mono fun e => Eventually.of_forall (ratio _ _ ht e i hi)
    · change ∀ i, D.g.Dom (1 : ℋ ℝ) (X.cons 1 (X.cons j.N⁻¹ 1) i)
      refine fun i => three .refl ?_ ?_ i
      · simp only [cons_one, X.cons_zero]; dominance only [c.slow]
      · intro; simp only [X.cons_succ, Pi.one_apply]; exact .refl
  unfold Shell.gain at v
  simp only [fun [Cur] => c.d] at v
  have a₀ := (w.rates.weights 0).1
  refine Fading.of_sym (recover c.size (d_pos ..) (a := shellGain rates)
    (b := weak) v (by unfold shellGain weak; linarith only [a₀])) ?_
  rw [cv_zero_iff]
  dominance only [c.size, d_pos j a (q 0), show 0 < weak from by unfold weak; linarith only [a₀]]

lemma ready (h : Permit R j a q) : Ready (stage R j a) q :=
  ⟨basic h, fun ht i hi => (polar h ht i hi).sym⟩

/-! ## Placed temporal metric and flow -/

lemma chart (j : Task) : Ev (∀ a q, Ray.ChartAt ⊤ (j.place a) q) := by
  evt [legal I j] with e
  intro a q
  rw [Task.place]
  split
  · apply (chart_com Cyl.focus rates a q).comp
    refine ⟨(e a).map _ trivial, Eventually.of_forall φ_time, ?_⟩
    exact jac_left_det (((e a).inv _ trivial).diff le_top) (((e a).map _ trivial).diff le_top)
      (Eventually.of_forall (e a).left)
  · exact ⟨by est, Eventually.of_forall fun _ => rfl, by simp⟩

lemma temporal (R : Region) (j : Task) :
    Ev (∀ a q, TemporalAt ⊤ (j.metric a R) q) := by
  evt [chart j, legal R j] with c e
  intro a q
  apply (c a q).temporalAt
  refine ⟨?_, Eventually.of_forall (e a).temp⟩
  have : CAt ⊤ R.host (j.place a q) := (e a).host _ trivial
  unfold tensor unpack
  est

abbrev Zone := ℝ × Ray.Phase 3
abbrev Dir := Unit ⊕ (Fin 3 ⊕ Fin 3)
def point (z : Zone) := X.cons z.1 z.2.1
def ham (g : X 4 → Mat 4) (z : Zone) := Ray.ham (g (point z)) 0 z.2.2

omit [Epoch] w in
lemma point_drift (z : ℋ Zone) : ordinary.Drift ⊤ point z 1 1 := by
  refine .pi fun i => Fin.cases ?_ ?_ i <;> simp only [point, X.cons_zero, X.cons_succ]
  · exact Gauge.Drift.id.fst
  · exact fun _ => Gauge.Drift.id.snd.fst.apply _

omit w in
lemma ham_rhs {k : ℕ∞} {G : Gauge} {p : ℋ Zone} {c : ℋ (Dir → ℝ)} {u v : ℋ ℝ}
    (h : G.Sym (k+1) (ham (j.metric a R)) p c u)
    (cv : ∀ i, G.Dom (u * c i) v) :
    G.Sym k (j.field a R) p c v := by
  have d (i : Fin 3 ⊕ Fin 3) :
      G.Sym k (fun z => pd i (Ray.H (j.metric a R) 0 z.1) z.2) p c v := by
    refine ((h.pd (.inr i) le_rfl).mono (cv _)).congr ?_
    evt [h.uc 1 (by enat_omega)] with reg
    filter_upwards [reg.eventually (by simp)] with z hz
    exact pds_right [i] (g := ham (j.metric a R)) hz
  exact .prodMk (.pi fun _ => d _) (.pi fun _ => (d _).neg)

/-- Phase-space conditions. In the tail we require negative longitudinal momentum of unit size. -/
structure Flight (R : Region) (j : Task) (a : ℋ ℝ) (z : ℋ Zone) : Prop where
  permit : Permit R j a (point z)
  high : ordinary.Dom z.2.2 1
  lo : ordinary.Dom (1 : ℋ ℝ) ‖z.2.2‖
  south : j.tail → Ev (z.2.2 0 < 0) ∧ ordinary.Dom (1 : ℋ ℝ) (z.2.2 0)

def angular [Cur] (R : Region) (j : Task) (a : ℝ) (z : Zone) :=
  X.tail (j.field a R z).1

namespace Flight
variable {z : ℋ Zone} (h : Flight R j a z)
include h

lemma regular (ht : ¬ j.tail) : ordinary.Sym 64 (j.field a R) z 1 1 := by
  apply ham_rhs (v := 1) (u := 1) _ (fun _ => by vdom)
  simp only [Task.metric, Task.place, ite_eq_right ht, pullMetric_id]
  have p : ordinary.Sym 65 (fun z => z.2.2) z 1 1 :=
    Gauge.Drift.id.snd.snd.sym h.high
  have t : ordinary.Sym 65 (tensor R.host ∘ point) z 1 1 :=
    (((host _ _).lower (by decide)).comp ((point_drift _).lower le_top).fits_one).along_unpack
  exact (t.twin.ham (adm R _) (adm R _) p.twin h.lo h.lo).left

lemma low : ordinary.Sym 64 (j.field a R) z 1 (j.d a z.1 ^ weak) ∧
    ordinary.Sym 64 (angular R j a) z 1 (j.d a z.1 ^ (0.8 : ℝ)) := by
  by_cases ht : ¬ j.tail
  · simp only [Task.d, ite_eq_right ht, Pi.one_apply, Real.one_rpow]
    exact ⟨h.regular ht, .pi fun _ => (h.regular ht).fst.apply _⟩
  replace ht := not_not.mp ht
  obtain ⟨rfl, D, c⟩ := cold h.permit ht
  let T := shell D a (point z)
  have hp : T.Momentum z.2.2 :=
    ⟨(h.south ht).1, (h.south ht).2.of_ordinary, h.high.of_ordinary⟩
  have pass := c.input.pass c.ok
  let shift (z : Zone) := (point z, z.2.2)
  have f : T.G.Fits T.k shift z 1 (Sum.elim T.cap 1) := by
    have u [Cur] : Sum.elim T.cap 1 = (1 : Fin 4 ⊕ Fin 3 → ℝ) := by ext i; cases i <;> rfl
    simp only [u]
    exact (((point_drift z).of_ordinary.lower le_top).prodMk Gauge.Drift.id.snd.snd).fits_one
  have e : Ev (∀ u, j.field a I u = T.rhs (fun _ => align I) T.p (shift u)) := by
    evt [metric_tail (a := a) (R := I) ht] with m
    intro u
    simp only [Task.field, m, Shell.rhs, Nat.reduceAdd, point, Fin.isValue, X.cons_zero,
      X.tail_cons, Prod.mk.eta, shift]
    rfl
  have b : D.g.Sym 67 (j.field a I) z 1 T.gain :=
    ((pass.rhs c.ok hp).at_param.comp (f := shift) (x := z) f).congr
      (e.mono fun v => Eventually.of_forall v)
  have v : D.g.Sym 67 (angular I j a) z 1 (T.d ^ (0.9 : ℝ)) := by
    refine ((pass.angular c.ok hp).at_param.comp (f := shift) (x := z) f).congr
      (e.mono fun eq => Eventually.of_forall fun u => ?_)
    rw [angular, eq]; rfl
  unfold Shell.gain at b
  simp only [T, fun [Cur] => c.d] at b v
  have gap : weak < shellGain rates := by
    unfold weak shellGain; linarith only [(w.rates.weights 0).1]
  exact ⟨(recover c.size (d_pos ..) b gap).lower (by decide),
    (recover c.size (d_pos ..) v (by norm_num : (0.8 : ℝ) < 0.9)).lower (by decide)⟩

end Flight

end

/-! ## Early cost for the wide corridor -/

namespace Wide

def keyOf {c} (s : Station c) : Key :=
  ⟨s.orbit.phi, s.orbit.psi, s.g .inner, ((s.law .inner).freeze (s.g .inner)).a⟩

def key [Epoch] : ℋ Key := keyOf Ep.station

def quoteFee [Epoch] := fee rates key

def cost (ps : List Rough.Probe) (c : ℝ) := (Frame.low ps c).choose

lemma early : Early 40000001 quoteFee := by
  have r : Early 40000001 rates := Ep.early_flatStation.map fun p => p.2.v
  have k : Early 40000001 @key := Ep.early_stationAt.map fun p =>
    (keyOf (p.2 (Ep.slow 0)) : ℋ Key)
  exact (r.map fee).ap k

lemma budgeted (ps : List Rough.Probe) : Usually (cost ps quoteFee ≤ Mild.A) :=
  (((early.mono (by decide : 40000001 ≤ 47800000)).map (cost ps)).lt_big).mono
    (fun h => h.le)

variable [Epoch] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {x : ℋ (X 4)}

lemma fade_key [w : World]
    (h : K.g.Sym ⊤ f x (fun _ => Ep.RI) (H.val ^ (-0.55 : ℝ))) :
    Fading 70 f x 1 := by
  refine ⟨h.uc.lower le_top, fun v hv _ n => ?_⟩
  have b := h.bound_iso v le_top
  unfold Ep.RI at b
  simp only [Pi.one_def, List.prod_map_one, abs_one]
  have hn : v.length ≤ 70 := by exact_mod_cast hv
  have := w.toLadder
  dominance only [b, show (v.length : ℝ) ≤ 70 by exact_mod_cast hn]

lemma fade_match (h : H.g.Sym 70 f x 1 (H.val ^ (-0.03 : ℝ))) :
    Fading 70 f x 1 := by
  refine ⟨h.uc, fun v hv _ n => ?_⟩
  simp only [Pi.one_def, List.prod_map_one, abs_one]
  dominance only [h.bound_one v hv]

variable [w : World]
include w

lemma fade_low (h : (View.of H (Cyl.tube 1)).Low Ep.Fill.temperOrder (-0.03) f)
    (hx : Ev (x ∈ interior (Cyl.tube 1))) : Fading 70 f x 1 := by
  apply fade_match
  exact ((h x (hx.mono fun p => interior_subset p)).lower (le_trans (by decide) kTemp)).mono
    (by simp only [View.of, one_mul]; exact .refl)

lemma fade_map (x : ℋ (X 4)) : Fading 70 (φ - key.φ) x 1 :=
  fade_key (w.unc.nice.maps.close_chart x)

lemma fade_inv (x : ℋ (X 4)) : Fading 70 (ψ - key.ψ) x 1 :=
  fade_key (w.unc.nice.maps.close_inv x)

lemma fade_host (hx : Ev (x ∈ interior (Cyl.tube 1))) :
    Fading 70 (I.host - key.g) x 1 :=
  fade_low (w.climate.temper I).match_host hx

lemma fade_aux (hx : Ev (x ∈ interior (Cyl.tube 1))) :
    Fading 70 (I.aux - key.aux) x 1 :=
  fade_low w.aux hx

/-- Key is itself regular by infinitesimal approximation. -/
lemma good : Good key where
  φ x := by simpa using (map x).sub (fade_map x).sym.drift
  ψ x := by simpa using (Amb.inv x).sub (fade_inv x).sym.drift
  g hx := by simpa using (host I _).sub (fade_host hx).sym
  aux hx := by
    simpa using! (((w.climate.temper I).aux.low _).lower le_top).sub (fade_aux hx).sym
  adm {y} hx := by
    refine adm_neighbor (Amb.adm I y) (.all (unpack_swap _)) ?_
    simpa using (cv_unpack (fade_host hx).cv).neg

local notation "J" => Task.wide

/-- With settled basis we can use the uniform quotation. -/
lemma budget (ps : List Rough.Probe) (cost_le : cost ps quoteFee ≤ Mild.A)
    (B : Ledger) : Budget ps B := by
  unfold Budget
  dsimp only
  intro a s P fit input hop widths x hx dom settled
  have src : Ev ((stage I J a).Script s P x) := by
    evt [dom, hop, widths, fit.shape] with u e v h
    refine ⟨?_, ?_, ?_, v.1, ?_, h.smooth _ u, ?_⟩
    all_goals try (rw [e]; rfl)
    intro _
    filter_upwards [h.open_dom.mem_nhds u] with z hz using h.clock _ hz (by decide)
  have permit := fit.place x dom
  have loc := location permit
  have cabin := inside permit
  have request : Request key (stage I J a) s P x := by
    obtain ⟨ε, hε, swap, more⟩ := settled
    exact ⟨loc, input.base, hx, src, cabin, fade_map _, fade_inv _,
      fade_host cabin, fade_aux cabin,
      polar permit rfl, Fading.of_sym swap hε,
      fun i k => Fading.of_sym (more i k) hε⟩
  have cap (i) : K.g.Dom (P.χ i * P.T (x 1) i) P.R := by
    have e : Ev (P.χ i * P.T (x 1) i = (stage I J a).ti (s.q x 0) i) := by
      evt [widths, src] with v r
      rw [v.1, v.2, (r.clock rfl).self_of_nhds]
      exact one_mul _
    vdom! [e, loc.ti i, input.base.mono fun p => p.pos.2.2.1]
  exact ((Frame.low ps quoteFee).choose_spec input le_rfl x
    (hx.and (uniform good request)) cap).mono fun p => p _ cost_le

end Wide

/-! ## Exact bare box identities -/

lemma pd_pull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {g : X 4 → X 4} {x : X 4}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x)
    (e : (jac g x).det ≠ 0) (i) :
    pd i f (g x) = ∑ j, (jac g x).inv j i • pd j (f ∘ g) x := by
  unfold pd
  rw [← Mat.mv_inv_mv e (axis (X 4) i), jac_mv]
  change _ = ∑ j, _ • pd j (f ∘ g) x
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp x hf hg, fderiv_eq_sum]
  simp [Mat.mv_axis_apply]

variable [Epoch]

abbrev rate := Fourth.Shape.red.rate

lemma factor_eq [Cur] (R : Region) (s : ℝ) :
    factor R s = (fun z => R.rho z * Real.exp (rate R * (s - z 0))) := by
  cases R <;> ext <;> simp [rate, factor, Fourth.Shape.rate]

lemma pd_factor [Cur] (R : Region) (s : ℝ) (x : X 4) (i)
    (h : CAt ⊤ R.rho x)
    (d : pd i R.rho x = R.rho x *
      (R.aux x (IdA.z i) + if i = 0 then rate R else 0)) :
    pd i (factor R s) x = factor R s x * R.aux x (IdA.z i) := by
  rw [factor_eq]
  pdiff
  rw [d]
  simp only [Fin.isValue, axis_apply, eq_comm, zero_sub, mul_neg, mul_ite, mul_one, mul_zero]
  split_ifs <;> ring

/-- Query for estimates through a panel. -/
structure Case (R : Region) (j : Task) (b : Bill) where
  a : ℋ ℝ
  v : ℋ Shape
  dummy : ℋ Bool
  ℓ : ℋ ℝ
  Ω : ℋ ℝ
  w : ℋ ℝ
  fit : Fits R j a v b.book

namespace Case
variable {R : Region} {j : Task} {b : Bill}
variable (k : Case R j b)

def s [Cur] := stage R j k.a
def p [Cur] := panel R j k.a b.book k.v k.dummy k.ℓ k.Ω k.w
def box [Cur] := j.box k.a k.v R

lemma script [Cur] (h : Straight R j k.a k.v) (x) (hx : x ∈ k.v.dom) :
    k.s.Script k.v k.p.toPack x where
  y := rfl
  g := rfl
  aux := rfl
  T := rfl
  D := rfl
  smooth := h.smooth _ hx
  clock ht := by
    filter_upwards [h.open_dom.mem_nhds hx] with z hz
    exact h.clock z hz (by rintro rfl; cases ht)

variable [w : World]
include w

lemma legal : Ev k.s.Legal := (Amb.legal R j).mono (· _)

lemma plot (x : ℋ (X 4)) (hx : Ev (x ∈ k.p.dom)) :
    Plot j.gauge k.s k.v k.p.toPack x := by
  have bd := k.fit.builds x hx
  exact ⟨ready (k.fit.place x hx),
    (k.fit.shape.and hx).mono (fun e => k.script e.1 x e.2),
    bd.low, bd.more, bd.tight, bd.future⟩

lemma plotK (x : ℋ (X 4)) (hx : Ev (x ∈ k.p.dom)) :
    Plot K.g k.s k.v k.p.toPack x := by
  have e := k.plot x hx
  unfold Task.gauge at e
  split at e
  · exact e
  · exact ⟨e.toReady, e.script, e.low.of_ordinary, fun i j => (e.more i j).of_ordinary,
      e.tight.of_ordinary, e.future.of_ordinary⟩

lemma info : Ev (∀ x ∈ k.p.dom,
    (k.p.host.J x).det ≠ 0 ∧ k.p.host.y x ∈ Cyl.tube 1) := by
  refine Ev.forall_iff.mpr (fun x => Ev.imp_iff.mpr fun hx => ?_)
  have d := (k.plot x hx).det
  have e : Ev ((table k.p.toPack x).det ≠ 0) := by vdom [d]
  exact (e.and (inside (k.fit.place x hx))).mono fun p =>
    ⟨table_ne p.1, interior_subset p.2⟩

lemma bare (g : ℋ TenF) (hg : Ev (COn ⊤ g Set.univ ∧ ∀ x, Temporal (tensor g x))) :
    Ev (Frame.Bare (k.box g)) := by
  have f := (w.climate.temper R).toFixtures
  obtain ⟨δ, hδ, p⟩ := f.rho_pos
  evt [k.fit.shape, k.legal, k.info, f.rho.smooth, f.drho, p, hg] with h e info rho dr p hg
  have y : COn ⊤ (k.box g).y k.v.dom := fun x hx =>
    (e.smooth _).chain (h.smooth x hx)
  have inj : Set.InjOn (k.box g).y k.v.dom := fun _ hx _ hz eq =>
    h.injective hx hz (e.injective eq)
  have sf (x) : CAt ⊤ (factor R k.v.mark) x := by
    rw [factor_eq]
    have := rho x trivial
    est
  have left := inj.leftInvOn_invFunOn
  have inv := inverse_on h.open_dom y le_top (fun x hx => jac_det_ne_iff.mp (info x hx).1)
  refine ⟨h.open_dom, y, fun x hx => (sf _).chain (y x hx), ?_, ?_, fun _ _ => e.depth _,
    left, fun x hx => (info x hx).1, inv.1, inv.2 _ left,
    fun _ _ => hg.1 _ trivial, fun _ _ => e.aux _ trivial, fun _ _ => (hg.2 _).lorentz.det,
    fun _ _ => (hg.2 _).inv_zero_neg, ?_⟩
  · intro x _
    change CAt ⊤ (k.s.D k.v) x
    unfold Stage.D Stage.depth Stage.d
    split
    · unfold depth; est
    · simp only [Pi.one_apply, mul_one]; est
  · exact fun _ _ => mul_pos (lt_of_lt_of_le hδ (p _)) (Real.exp_pos _)
  · intro i x hx
    have ix := info x hx
    exact (pd_pull ((sf _).diff le_top) ((y x hx).diff le_top) ix.1 i).symm.trans
      (pd_factor _ _ _ _ (rho _ trivial) (dr _ ix.2 i))

lemma host : Ev (Frame.Bare k.p.host) :=
  k.bare R.host (k.legal.mono fun e => ⟨e.host, e.temp⟩)

lemma act : Ev (Frame.Bare k.p.act) := by
  refine k.bare (if k.dummy then R.host else R.actual) ?_
  have v := (w.climate.temper R).actual
  evt [k.legal, v.smooth, v.temporal] with e a b
  split
  · exact ⟨e.host, e.temp⟩
  · exact ⟨a, b⟩

lemma sheet : Ev (Flat k.p.toPack) := by
  evt [k.host, k.fit.shape, k.legal] with a h e
  have rel (x) (hx : x ∈ k.p.dom) :
      Flat.raw k.p.toPack x = pullMetric k.v.q (j.metric k.a R) x :=
    pullMetric_comp _ ((e.smooth _).diff le_top) ((h.smooth x hx).diff le_top)
  refine ⟨a, fun x _ i => e.U k.v x i, ?_, ?_, ?_⟩
  · intro x hx
    rw [Flat.mul, rel x hx, Flat.unit0, Flat.unit1, Pi.one_apply, mul_one, mul_one]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (a.depth_pos x hx)) (h.flat x hx).1
  · intro x hx i
    rw [table, Flat.mul, rel x hx, (h.flat x hx).2 i, mul_zero, zero_mul, zero_mul]
  · intro x hx
    rw [(k.script h x hx).future e]
    exact h.future _ hx

lemma mild (x : ℋ (X 4)) (hx : Ev (x ∈ k.p.dom)) :
    Frame.Mild j.gauge k.p.toPack x :=
  (k.plot x hx).mild k.sheet hx

lemma mildK (x : ℋ (X 4)) (hx : Ev (x ∈ k.p.dom)) :
    Frame.Mild K.g k.p.toPack x :=
  (k.plotK x hx).mild k.sheet hx

open Opt.Frame (m cut)

lemma flat : Ev (∀ x ∈ k.p.dom, m k.p.toPack k.p.host 0 1 x < 0 ∧
    (∀ i : Fin 3, m k.p.toPack k.p.host 1 i.succ x = 0) ∧
    0 < cut k.p.toPack k.p.host x 0 0 ∧ 0 < (cut k.p.toPack k.p.host x).det ∧
    0 < k.p.host.J x 0 1) := by
  evt [k.sheet, k.legal] with f e
  intro x hx
  have l : IsLorentz (table k.p.toPack x) := by
    rw [table_pull, Box.metric]
    refine (((e.temp _).lorentz.pull (f.bare.det_J x hx)).smul
      (inv_pos.mpr (f.bare.depth_pos x hx))).pull ?_
    rw [det_diag]; exact (Finset.prod_pos (fun i _ => f.units x hx i)).ne'
  have h := cut_pos l (f.sheet x hx)
  exact ⟨f.neg x hx, f.sheet x hx, h.1, h.2, f.future x hx⟩

omit w in
lemma compare_d (j : Task) (a t t' : ℋ ℝ) (h : ordinary.Dom (t - t') 1) :
    ordinary.Dom (j.d a t) (j.d a t') := by
  unfold Task.d
  split
  · obtain ⟨c, cv⟩ := h.exists_cv
    have v : ordinary.Dom (Real.exp (rates.κ * (t - t'))) 1 :=
      Cv.dom (cv.const_mul rates.κ).rexp
    have e : Ev (depth rates a t = Real.exp (rates.κ * (t - t')) * depth rates a t') := by
      exact .all (by intro; rw [mul_comm]; exact (depth_mul ..).symm)
    vdom [e, v]
  · exact .refl

omit w in
lemma uc_quick [Cur] (hq : j.quick) (x : X 4) (i) :
    Frame.uc k.p.toPack x i = 1 := by
  change (X.cons 1 (X.cons 1 (j.T k.a k.v (x 1))) i)⁻¹ = 1
  cases i using three <;> simp [cons_one, Task.T, hq]

lemma shift (hs : j = .short) (x : ℋ (X 4)) (hx : Ev (x ∈ k.p.dom))
    (steep : Steep k.a k.v x) (i) (hi : i ≠ 1) :
    ordinary.Sym 4 (m k.p.toPack k.p.host 0 i) x 1
      (j.d k.a k.v.lag ^ (0.1 : ℝ)) tang := by
  subst j
  have pl : Plot ordinary k.s k.v k.p.toPack x := k.plot x hx
  have e : Ev (k.v.q x 0 = k.v.lag + x 1) :=
    pl.script.mono fun h => (h.clock rfl).self_of_nhds
  have c := compare_d .short k.a (k.v.q x 0) k.v.lag (by
    vdom [e, (k.fit.builds _ hx).quick rfl])
  have u (i) : Ev (Frame.uc k.p.toPack x i = 1) := .all (k.uc_quick rfl x i)
  refine (pl.shift rfl ?_ (fun i => (steep i).cost (fun m => by vdom [u m])) i hi).cost
    (fun m => by simp only [Pi.one_apply]; vdom [u m])
  change ordinary.Dom (Task.short.d k.a (k.v.q x 0) ^ (0.1 : ℝ)) _
  dominance only [c, d_pos .short k.a (k.v.q x 0), d_pos .short k.a k.v.lag]

end Case

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Amb
