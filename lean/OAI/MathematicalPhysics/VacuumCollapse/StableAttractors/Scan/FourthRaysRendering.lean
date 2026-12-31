module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysLocation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverFrame
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinSep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym

/-!
# Rendering the tape force in world coordinates

Continues `Location` (see also `Atmosphere` for the statement).

* Through the decode map. Depth can be arbitrarily tiny, so
  all bounds are arranged with depth powers.
* A symbol argument whenever the forward derivatives only need
  upper bounds. For example to estimate the Hessian of the edge
  contribution in a crossing, we first fit the local taped data
  to **one symbol profile**, Hessian size the desired weight,
  derivative cost intermediate, the lower derivatives small
  enough to fit the same profile. This makes them stable under
  coordinate, frame, and taper derivatives.
* Null contraction gain for the carrier by using the null frame;
  if the ray direction nearly annihilates the phase we get
  improved velocity components (or are off-axis).
* Carrier derivatives via restriction to a test plane. On tangent
  inputs the fast phase has better cost. Even for the null
  contraction we arrange for the gain as a symbol estimate,
  so not only the size but also derivative bounds improve.

All the way through we budget with the exterior crossing bill
where needed. Only **tangential** second derivatives of the carrier
need that budget, but we do need it on all second derivatives of
the edge, including the difficult longitudinal component where
we are using ellipticity and diffraction.

Main result `world`: the `recipe` atmosphere is
sound. Work first at hits (`Hit` — with a specific lens, `q` always the
corresponding tape point, `w` local width). Away from hits both the carrier
and the rim vanish. We also record the retained depth factor in
`quiet_charge`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

open scoped Accelerate FastAdditive

section
namespace Brew
open scoped Dominance EvRW VDom

open Ep Cyl Gauge Ribbon ER Filter Topology
open Kit (Lens)
open Region (frameMap decode render)

/-- Playback without carrier. -/
def rim [Epoch] [Cur] (R : Region) : GField :=
  tensor R.playback - (recipe R).h

/-! ## Two-direction derivative probes -/

namespace Plane

abbrev Directions := Fin 2 → X 4

def L (v : Directions) := Mat.clm (Mat.tp v)

def atPt (x : X 4) (v : Directions) (t : X 2) := x + L v t

@[simp] lemma origin (x : X 4) (v : Directions) : atPt x v 0 = x := by simp [atPt]

lemma push (v : Directions) (i) : L v (axis _ i) = v i := by
  funext j
  exact Mat.mv_axis_apply (Mat.tp v) _ _

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {x : X 4} {v : Directions}

lemma deriv (t) : HasFDerivAt (atPt x v) (L v) t :=
  (L v).hasFDerivAt.const_add _

lemma tendsto : Tendsto (atPt x v) (𝓝 0) (𝓝 x) := by
  simpa using (deriv (x := x) (v := v) 0).continuousAt.tendsto

variable {f : X 4 → F}

lemma chain {t} (h : DifferentiableAt ℝ f (atPt x v t)) (i) :
    pd i (f ∘ atPt x v) t = 𝒟 f (atPt x v t) (v i) := by
  rw [pd, (h.hasFDerivAt.comp t (deriv t)).fderiv, ContinuousLinearMap.comp_apply, push]

lemma first (h : DifferentiableAt ℝ f x) (i) :
    pd i (f ∘ atPt x v) 0 = 𝒟 f x (v i) := by rw [chain (by simpa), origin]

lemma second (h : CAt 2 f x) (i j) :
    pd i (pd j (f ∘ atPt x v)) 0 = 𝒟 (𝒟 f) x (v i) (v j) := by
  let A := ContinuousLinearMap.apply ℝ F (v j)
  have e : pd j (f ∘ atPt x v) =ᶠ[𝓝 0] fun t => A ((𝒟 f ∘ atPt x v) t) := by
    filter_upwards [tendsto.eventually (h.ev (by decide))] with t h
    exact chain (h.diff (by decide)) j
  have d := (h.fderiv_c le_rfl).diff1
  rw [pd_congr i e, pd_clm, first d]
  · rfl
  · exact DifferentiableAt.comp _ (by simpa) (deriv _).differentiableAt

end

variable {x : ℋ (X 4)} {v : ℋ Directions} {f : ℋ (X 4 → F)}
  {G : Gauge} {k : ℕ∞} {r s : ℋ ℝ} {c : ℋ (X 2)}

lemma fits : G.Fits k (atPt x v) 0 (fun i => r * ‖v i‖) (fun _ => r) := by
  refine (Fits.const _).add (Fits.of_linear (L v) (fun i j => ?_))
  simp only [push]
  change G.Dom (r * v i j) (r * ‖v i‖)
  vdom

lemma drift (v : ℋ Directions) (h : G.Drift k f x (fun _ => r) s) :
    G.Drift k (fun t => f (atPt x v t)) 0 (fun i => r * ‖v i‖) s :=
  Drift.comp (by simpa) fits

lemma sym (v : ℋ Directions) (h : G.Sym k f x (fun _ => r) s) :
    G.Sym k (fun t => f (atPt x v t)) 0 (fun i => r * ‖v i‖) s :=
  Sym.comp (by simpa) fits

lemma extract (h : G.Sym 2 (f ∘ atPt x v) 0 c s) (hf : UCAt ⊤ f x) :
    G.Dom (f x) s ∧
    (∀ i, G.Dom (𝒟 f x (v i)) (s * c i)) ∧
    (∀ i j, G.Dom (𝒟 (𝒟 f) x (v i) (v j)) (s * (c i * c j))) :=
  ⟨by simpa using h.val,
    fun i => (h.drift.p1 (by decide) i).congr ((hf.diff le_top).mono fun h => first h _),
    fun i j => (h.drift.p2 le_rfl i j).congr ((hf 2 le_top).mono fun h => second h _ _)⟩

end Plane

/-! ## Base climate and playback residual -/

def residue [Epoch] [Cur] (R : Region) : GField :=
  R.sun - tensor R.playback - R.scene.g

open Atmosphere
variable [Epoch] [Pantry] [Ladder] {R : Region} {x : ℋ (X 4)}

local notation "A" => (recipe R)

omit [Pantry] [Ladder] in
lemma wide [Cur] : R.scene.g = station.wide R.rulingSide := by cases R <;> rfl

section
open scoped Price
variable (hx : Ev (x ∈ R.chamber))
include hx

omit [Pantry] [Ladder] in
lemma tube_mem : Ev (x ∈ tube 1) :=
  ((chamber_tube R).and hx).mono fun p => p.1 p.2

omit [Ladder] in
lemma near_sun : H.Bd (-0.03) (R.sun x - R.scene.g x) := by
  have e : Ev (R.scene.g x = station.G R.rulingSide x) := by
    evt [Stage.wide_eq, tube_mem hx] with s t
    rw [wide]
    exact s _ t
  evrw [e]
  have h : H.g.Dom (R.sun x - station.G R.rulingSide x) (1 * H.val ^ (-0.03 : ℝ)) :=
    ((Pantry.climate.temper R).match_actual x hx).clm unpackCLM
  dominance only [h]

omit [Ladder] in
lemma extension_diff (s : Side) :
    H.g.Sym 2 (station.G s - station.wide s) x (fun _ => 1) 0 := by
  have g : UCAt 2 (station.G s) x :=
    UCAt.of_ev (((tube_mem hx).and StationBounds.good).mono fun ⟨t, c⟩ =>
      (c.good s _ t).smooth.lower Stage.far2)
  have w := (StationBounds.wide s x).uc.lower Stage.far2
  refine ⟨UCAt.of_ev (((g 2 le_rfl).and (w 2 le_rfl)).mono fun ⟨f, g⟩ => f.sub g),
    fun p hp _ => ?_⟩
  refine Dom.zero.congr ?_
  evt [g _ hp, w _ hp, Stage.wide_tape, tube_mem hx] with g w e t
  symm
  exact (pds_sub p g w).trans (sub_eq_zero.mpr
    (congrFun (e s _ t) ⟨p, Nat.cast_le.mp (hp.trans Stage.far2)⟩).symm)

lemma residue_est : K.g.Sym 2 (residue R) x (fun _ => 1) (H.val ^ (-0.03 : ℝ)) := by
  suffices h : H.g.Sym 2 (residue R) x (fun _ => 1) (H.val ^ (-0.03 : ℝ)) by
    exact ⟨h.uc, fun w hw m => by dominance only [h.bound w hw m]⟩
  have k : (2 : ℕ∞) ≤ Fill.temperOrder := by norm_cast; unfold Fill.temperOrder; price only
  have h : H.g.Sym 2 (tensor R.host - station.G R.rulingSide)
      x (fun _ => 1) (1 * H.val ^ (-0.03 : ℝ)) :=
    (((Pantry.climate.temper R).match_host x (tube_mem hx)).clm unpackCLM).lower k
  have d : H.g.Sym 2 (R.sun - tensor R.host - tensor R.playback)
      x (fun _ => 1) (1 * H.val ^ (-0.3 : ℝ)) :=
    (((Pantry.installed R).chamber x hx).clm unpackCLM).lower (by decide)
  have t [Cur] : residue R =
      (R.sun - tensor R.host - tensor R.playback) +
      (tensor R.host - station.G R.rulingSide) +
      (station.G R.rulingSide - station.wide R.rulingSide) := by
    rw [residue, wide]; abel
  simp only [t, Pi.add_def]
  refine ((d.mono ?_).add (h.mono ?_)).add ((extension_diff hx _).mono Dom.zero)
  all_goals dominance only

lemma charge_absent (absent : Ev (x ∉ R.seen)) :
    K.g.Sym 2 ((A).charge R) x (fun _ => 1) (H.val ^ (-0.03 : ℝ)) := by
  obtain ⟨g, p, _⟩ := off (tube_mem hx) absent
  refine (residue_est hx).congr ?_
  evt [g, p]
  filter_upwards [g, p] with y u t
  simp [charge, residue, u, t]

end

omit [Pantry] [Ladder] in
lemma charge_add [Cur] : (A).charge R = rim R + residue R := by
  unfold charge rim residue
  abel

/-! ## Working on a tape -/

structure Hit (R : Region) (x : ℋ (X 4)) (l : ℋ Lens) (q : ℋ (X 4)) : Prop
    extends TapeAt R x l q where
  here : Ev (x ∈ R.chamber)

namespace Hit

-- Uniform world-field hypotheses for this local derivation

set_option linter.unusedSectionVars false

variable {q : ℋ (X 4)} {l : ℋ Lens} (a : Hit R x l q)
include a

local notation "T" => (R.test l)
local notation "S" => (Test.s T)
local notation "b" => (R.tapes l)
local notation "Q" => (R.fields l)
local notation "d" => (Span.d S (q 3))
local notation "ℓ" => (Span.ℓ S)
local notation "w" => (ℓ + ‖xx q‖)

-- Z: soft rate, also affordable to the bill; C: coordinate rate.

local notation "Z" => (Span.R0 S ^ (0.001 : ℝ))
local notation "C" => (Span.R0 S / d)
local notation "Dec" => (decode R l)

lemma ds : Ev (0 < d) ∧ K.g.Dom d 1 := a.valid.d_size a.inside.time

lemma sep : GoodSpan.Sep K S (T).R := a.valid.sep

lemma width : Ev (‖xx q‖ ≤ (S).R0 ^ (-0.1 : ℝ)) := a.inside.width

lemma d_m : Ev (0 < d ^ (S).m) ∧ K.g.Dom (d ^ (S).m) (d ^ (10 ^ 10 : ℝ)) :=
  a.valid.force_depth a.inside.time

lemma tap : K.g.Dom ((T).taper (q 0)) 1 := a.valid.force_taper _

/-! ## World to tube -/

lemma master' : ordinary.Drift ⊤ R.master x (fun _ => 1) 1 :=
  a.master (tube_mem a.here)

lemma center : Ev (R.master x - (R.roster l).offset = (b).emb q) :=
  a.sight.mono fun s => s.at_emb

lemma back_c : UCAt ⊤ (b).back ((b).emb q) := by
  have h : UCAt ⊤ (fun z => (R.reed.p, z)) ((b).emb q) :=
    .prod (.const _) (.of_ev (.all contDiffAt_id))
  exact UCAt.comp (f := fun z => (R.reed.p, z)) (g := fun z => (b).back z.2)
    (a.tape.geometry.back q a.inside) h

lemma decode_c : UCAt ⊤ Dec x := by
  have h := a.back_c
  evrw [← a.center] at h
  exact h.comp (f := fun z => R.master z - (R.roster l).offset) (a.master'.sub (.const _)).uc

lemma back_p (i) : ordinary.Dom (pd i (b).back ((b).emb q)) d⁻¹ := by
  have j : ordinary.Dom ((b).dj S q) 1 := (a.tape.product.bounds a.inside).2.2.1
  apply Dom.pi
  intro k
  have u : ordinary.Dom (d * pd i (b).back ((b).emb q) k) 1 := by
    change ordinary.Dom ((b).dj S q k i) _
    vdom [j]
  dominance only [u, a.ds.1]

lemma back_pp (i j) :
    K.g.Dom (pd i (pd j (b).back) ((b).emb q)) (Z / d ^ 2) := by
  have e : K.g.Dom (d ^ 2 • hes4 (b).back ((b).emb q))
      ((S).R0 ^ (0.000001 : ℝ) * 1) := (a.tape.geometry.hes q a.inside [] (by simp)).val
  have u : K.g.Dom (d ^ 2 • pd i (pd j (b).back) ((b).emb q)) ((S).R0 ^ (0.000001 : ℝ) * 1) := by
    change K.g.Dom ((d ^ 2 • hes4 (b).back ((b).emb q)) i j) _
    exact (e.clm (.proj i)).clm (.proj j)
  dominance only [u, a.sep, a.ds]

lemma dm : Ev (𝒟 Dec x = (𝒟 (b).back ((b).emb q)).comp (𝒟 R.master x)) := by
  evt [a.center, a.back_c.diff le_top, a.master'.uc.diff le_top] with e hb hm
  rw [← e] at hb ⊢
  exact (hb.hasFDerivAt.comp x (hm.hasFDerivAt.sub_const _)).fderiv

lemma decoder_first : ordinary.Dom (𝒟 Dec x) d⁻¹ := by
  evrw [a.dm]
  exact ((Dom.of_columns a.back_p).clm_comp (a.master'.d1 le_top)).trans (by dominance)

lemma decoder {c : ℋ ℝ} (hc : K.g.Dom Z c) :
    K.g.Drift 2 Dec x (fun _ => c / d) c⁻¹ := by
  have hi : K.g.Drift 2 R.master x (fun _ => c / d) (d / c) := by
    have h := a.master'
    refine .build2 (h.uc.lower le_top) (fun i => ?_) (fun i j => ?_)
    · dominance only [h.p1 le_top i, hc, a.ds, a.sep]
    · dominance only [h.p2 le_top i j, hc, a.ds, a.sep]
  have ho : K.g.Drift 2 (b).back (R.master x - (R.roster l).offset) (fun _ => c / d) c⁻¹ := by
    evrw [a.center]
    refine .build2 (a.back_c.lower le_top) (fun i => ?_) (fun i j => ?_)
    · dominance only [a.back_p i, hc, a.ds, a.sep]
    · dominance only [a.back_pp i j, hc, a.ds, a.sep]
  exact ho.comp (f := fun y => R.master y - (R.roster l).offset)
    ((hi.sub (.const _)).fits (fun _ => by dominance only))

lemma jac_master : K.g.Sym ⊤ (jac R.master) x (fun _ => 1) 1 :=
  (a.master'.along_jac le_top).of_ordinary

lemma normal_c : UCAt ⊤ (normal R l) x := by
  have jc : UCAt ⊤ (fun y => jac Dec y 0) x :=
    .pi fun i => (a.decode_c.pd i le_top).clm (.proj 0)
  intro n hn
  evt [a.decode_c n hn, jc n hn] with hc jc
  have ht : CAt n (fun y => Dec y 3) x := hc.clm (.proj _)
  exact (((contDiffAt_const.mul ht).exp).pow 10).smul jc

lemma normal_sym : K.g.Sym 1 (normal R l) x (fun _ => Z / d) (d ^ 9) := by
  have h := a.decoder .refl
  have jc : K.g.Sym 1 (fun y => jac Dec y 0) x (fun _ => Z / d) (Z⁻¹ * (Z / d)) :=
    .pi fun i => (h.pd i le_rfl).apply 0
  have kt : K.g.Drift 1 (fun y => (S).κ * Dec y 3) x (fun _ => Z / d) 1 := by
    have u : K.g.Dom (S).κ 1 := .of_ordinary a.valid.good.κ_bound
    exact (((h.lower (show 1 ≤ (2 : ℕ∞) by decide)).apply 3).map (u.clm (.lsmul ℝ ℝ))).mono (t := 1)
      (by dominance only [a.sep])
  have t : K.g.Sym 1 (fun y => (S).d (Dec y 3)) x (fun _ => Z / d) d := by
    apply kt.exp
    evrw [a.address]
    exact Dom.refl
  unfold normal
  simp only [@roster_s _ R l]
  exact ((t.pow 10).smul jc).mono (by dominance only)

lemma k_bd : K.Bd 0 ((A).k x) := by
  evrw [a.k_value]
  dominance only [a.normal_sym.val, a.ds]

lemma k_der (on : ¬ Ev ((A).h =ᶠ[𝓝 x] 0)) :
    UCAt ⊤ (A).k x ∧ K.g.Dom (𝒟 (A).k x) Z := by
  refine ⟨a.normal_c.congr (a.k_read on), ?_⟩
  exact ((a.normal_sym.congr (a.k_read on)).drift.d1 le_rfl).trans (by dominance only [a.ds])

lemma k_id : Ev ((A).k x = d ^ 10 • jac Dec x 0) := by
  evrw [a.k_value]
  unfold normal
  evrw [a.address]
  simp only [@roster_s _ R l]
  exact .all trivial

lemma k_dot (v : ℋ (X 4)) :
    Ev ((A).k x ⬝ᵥ v = d ^ 10 * 𝒟 Dec x v 0) := by
  evt [a.k_id] with e
  rw [e, smul_dotProduct]
  change d ^ 10 * (jac Dec x).mv v 0 = _
  simp [jac_eq]

lemma crossing_d (cx : Crossing R x) :
    Ev (1 ≤ d) ∧ ordinary.Dom d 1 := by
  have e := cx.1
  subst R
  exact a.depth cx

lemma transverse (cx : Crossing R x) :
    ordinary.Dom (1 : ℋ ℝ) ((A).k x ⬝ᵥ exteriorGen x) ∧ ordinary.Dom ((A).k x) 1 := by
  evrw [a.k_id]
  constructor
  · have tr : ordinary.Dom (1 : ℋ ℝ) (jac Dec x 0 ⬝ᵥ exteriorGen x) := by
      have e := cx.1
      subst R
      evrw [← a.trace]
      unfold decode
      simp only [roster_offset]
      exact a.tape.sky.transverse (a.crosses cx)
    simp only [smul_dotProduct]
    dominance only [tr, a.crossing_d cx]
  · have h : ordinary.Dom (𝒟 Dec x) 1 :=
      a.decoder_first.trans (by dominance only [a.crossing_d cx])
    have jc : ordinary.Dom (jac Dec x 0) 1 :=
      .pi fun i => ((h.clm_apply (.const (axis (X 4) i))).clm (.proj 0)).trans
        (by dominance only)
    dominance only [jc, a.crossing_d cx]

/-! ## Rendering estimates -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma fine {f : ℋ (X 4 → F)} {y : ℋ (X 4)}
    (hf : (T).Fine R.reed.p (fun _ => f) (fun _ => 1))
    (hy : (T).In y) (hf0 : K.g.Dom (f y) 1) :
    UCAt ⊤ f y ∧ K.g.Sym 2 f y (fun _ => (S).R0) 1 := by
  have h := hf y hy
  have hc : UCAt ⊤ f y := ((h [] (by simp)).onFiber).uc
  refine ⟨hc, (Drift.build2 (hc.lower le_top) (fun i => ?_) (fun i j => ?_)).sym hf0⟩
  · apply Dom.trans (a := (S).R0 ^ (0.000001 : ℝ) * 1)
    · exact (h [i] (by simp)).val
    dominance only [a.sep]
  · apply Dom.trans (a := (S).R0 ^ (0.000001 : ℝ) * 1)
    · exact (h [i, j] (by simp)).val
    dominance only [a.sep]

lemma inv_frm : UCAt ⊤ (fun y => ((b).frm y).inv) q ∧
    K.g.Sym 2 (fun y => ((b).frm y).inv) q (fun _ => (S).R0) 1 :=
  a.fine a.tape.geometry.frm_inv a.inside
    (.of_ordinary (a.tape.product.bounds a.inside).2.1)

lemma taper : K.g.Sym ⊤ (R.roster l).tape q (fun _ => (S).R0) 1 := by
  apply Case.sym_tape <;> simp only [@roster_s _ R l, Span.width] <;> dominance only [a.sep]

lemma through_c {f : ℋ (X 4 → F)} (h : UCAt ⊤ f q) :
    UCAt ⊤ (fun y => f (Dec y)) x := by
  apply UCAt.comp _ a.decode_c
  evrw [a.address]
  exact h
lemma through {f : ℋ (X 4 → F)} {s : ℋ ℝ} {k : ℕ∞} (hk : k ≤ 2)
    (h : K.g.Sym k f q (fun _ => (S).R0) s) :
    K.g.Sym k (fun y => f (Dec y)) x (fun _ => C) s := by
  have dec := a.decoder (c := (S).R0) (by dominance only [a.sep])
  refine Sym.comp ?_ ((dec.lower hk).fits («d» := fun _ => (S).R0) (fun _ => by dominance only))
  evrw [a.address]
  exact h

lemma co_c : UCAt ⊤ (frameMap R l) x := by
  intro n hn
  evt [a.through_c a.inv_frm.1 n hn, a.jac_master.uc n hn] with u v
  exact u.mm v

lemma co_sym : K.g.Sym 2 (frameMap R l) x (fun _ => C) 1 := by
  have j : K.g.Sym 2 (jac R.master) x (fun _ => C) 1 :=
    (a.jac_master.lower le_top).cost (fun _ => by dominance only [a.sep, a.ds])
  simpa using! (a.through le_rfl a.inv_frm.2).mm j

lemma taper_sym : K.g.Sym 2 (fun y => (R.roster l).tape (Dec y)) x (fun _ => C) 1 :=
  a.through le_rfl (a.taper.lower le_top)

lemma render_c {p : ℋ TenF} (hp : UCAt ⊤ p q) :
    UCAt ⊤ (render R l p) x := by
  intro n hn
  evt [a.through_c a.taper.uc n hn, a.through_c hp n hn, a.co_c n hn] with u v h
  exact u.smul ((v.clm unpackCLM).pull h)

lemma render_rim {k : ℕ∞} (hk : k ≤ 2) {s : ℋ ℝ}
    (hp : K.g.Sym k (Q).p q (fun _ => (S).R0) s) :
    K.g.Sym k (rim R) x (fun _ => C) s := by
  refine Sym.congr ?_ a.edge_read
  have h := ((a.through hk hp).clm unpackCLM).pull (a.co_sym.lower hk)
  simpa only [one_mul, mul_one] using! (a.taper_sym.lower hk).smul h

/-! ## The edge -/

local notation "edge" => (Span.edge S (Test.R T) q)
local notation "amp" => (d ^ 300 * ℓ ^ (0.999 : ℝ))

lemma edge_base : K.g.Sym ⊤ (Q).p q edge amp :=
  a.tape.force.easy q a.inside

lemma cap (i) : K.g.Dom (S).R0 (edge i) ∧
    K.g.Dom (edge i) ((T).R / (w * d)) := by
  change (T).K.g.Dom _ _ ∧ (T).K.g.Dom _ _
  constructor
  · dominance only [a.valid.edge_vs_W a.inside.time i, a.valid.sep]
  · dominance only [a.valid.edge_vs_W a.inside.time i, a.valid.W_tube a.inside.width,
      a.valid.sep]

lemma rim_c : UCAt ⊤ (rim R) x :=
  (a.render_c a.edge_base.uc).congr a.edge_read

lemma rim_error : K.g.Dom (𝒟 ((A).charge R) x - 𝒟 (rim R) x) (H.val ^ (-0.03 : ℝ)) := by
  have z := residue_est a.here
  have h := z.drift.d1 (by decide)
  simp only [mul_one] at h
  refine h.congr ?_
  evt [a.rim_c.diff le_top, z.uc.diff (by decide)] with dr dz
  rw [charge_add, fderiv_add dr dz, add_sub_cancel_left]

lemma rim_first {z : ℋ ℝ} (lo : K.g.Dom ((S).B⁻¹) z)
    (hp : ∀ i, K.g.Dom (pd i (Q).p q) (d ^ 100 * z)) :
    K.g.Dom (𝒟 (rim R) x) (d * z) := by
  have h : K.g.Sym 1 (Q).p q (fun _ => (S).R0) (d ^ 100 * z / (S).R0) := by
    refine (Drift.build1 (a.edge_base.uc.lower le_top) (fun i => (hp i).trans ?_)).sym ?_
    · dominance only [a.sep]
    · exact a.edge_base.val.trans (by dominance only [a.sep, lo, a.ds])
  exact ((a.render_rim (by decide) h).drift.d1 le_rfl).trans (by dominance only [a.ds])

lemma charge_shutter : K.g.Dom (𝒟 ((A).charge R) x) shutter⁻¹ := by
  have h := a.tape.force.first q a.inside
  simp only [div_eq_mul_inv] at h
  have s := a.rim_first (by dominance only [a.sep]) h
  evrw [(roster_scales R l).1] at s
  dominance +defeq only [s, a.ds, a.rim_error]

lemma rim_quiet (off : ¬ Ev ((A).burst x)) :
    K.g.Dom (𝒟 (rim R) x) (d * diffB ^ (-0.1 : ℝ)) := by
  evrw [← (roster_scales R l).2.1]
  rw [a.burst_iff, ← Ev.not_iff] at off
  apply a.rim_first (by dominance only [a.sep])
  apply a.tape.outside a.inside
  evt [off]
  by_contra! h
  exact off ⟨h.1.le, h.2.le⟩

lemma rank (cx : Crossing R x) :
    K.Lo 0 ((b).transfer S (q 0) (q 3)).det := by
  suffices h : ordinary.Dom (1 : ℋ ℝ) ((b).transfer S (q 0) (q 3)).det by dominance only [h]
  have e := cx.1
  subst R
  exact a.tape.sky.det (a.crosses cx)

local notation "priceTag" => (Span.B S ^ (-0.05 : ℝ) / w)

lemma bill_eq : Ev ((A).bill x = priceTag) := by
  unfold Atmosphere.bill
  evrw [← (roster_scales R l).2.1, a.width_value]
  exact .all rfl

lemma bill_dom : K.g.Dom Z ((A).bill x) := by
  evrw [a.bill_eq]
  dominance only [a.sep, a.width]

lemma bill_lo : K.Lo 0 ((A).bill x) := by
  dominance only [a.sep, a.bill_dom]

lemma charge_cross (cx : Crossing R x) :
    K.g.Sym 2 ((A).charge R) x (fun _ => 1) ((A).bill x) := by
  evrw [a.bill_eq]
  have hd : K.Lo 0 d := by dominance only [a.crossing_d cx]
  have h : K.g.Sym 2 (Q).p q (fun _ => (S).R0) (priceTag / (S).R0 ^ 2) := by
    refine (Drift.build2 (a.edge_base.uc.lower le_top) (fun i => ?_) (fun i j => ?_)).sym
      (a.edge_base.val.trans (by dominance only [a.sep, a.width, a.ds]))
    · exact (a.edge_base.drift.p1 le_top i).trans (by dominance only [a.cap i, a.sep, a.ds])
    · exact Dom.trans (a.tape.force.hessian q a.inside (a.rank cx) i j)
        (by dominance only [a.sep])
  have g : K.g.Sym 2 ((A).charge R) x (fun _ => C) (priceTag / (S).R0 ^ 2) := by
    simp only [charge_add, Pi.add_def]
    refine (a.render_rim le_rfl h).add ?_
    refine ((residue_est a.here).cost (fun _ => ?_)).mono ?_
    · dominance only [a.sep, a.ds]
    · dominance only [a.sep, a.width, (roster_scales R l).2.2.2]
  refine .of_one_cost g.uc fun word hw hm => (g.bound_iso word hw hm).trans ?_
  rcases eq : word.length with _ | _ | _ | _
  · dominance only [a.sep]
  · dominance only [a.sep, hd]
  · dominance only [hd]
  · rw [eq] at hw; norm_cast at hw

lemma place_diff : Ev (DifferentiableAt ℝ (R.roster.place R.tapes l) q) := by
  have h : ordinary.Drift 1 (b).emb q (fun _ => 1) 1 := a.tape.product.drawn.slope a.on
  exact (h.uc.diff le_rfl).mono fun h => h.add_const _

lemma placed_sym (int : R = .interior) :
    K.g.Sym 2 (rim R ∘ R.roster.place R.tapes l) q edge amp := by
  have e : R.master = id := by subst R; rfl
  have loc : K.g.Sym 2
      (fun y => (R.roster l).tape y • Mat.pull (unpack ((Q).p y)) ((b).frm y).inv) q edge amp := by
    have m := ((a.taper.lower (show 2 ≤ (⊤ : ℕ∞) from le_top)).cost
      (c' := edge) (fun i => (a.cap i).1))
    have f := a.inv_frm.2.cost (c' := edge) (fun i => (a.cap i).1)
    simpa using! m.smul (((a.edge_base.lower le_top).clm unpackCLM).pull f)
  apply loc.congr
  evt [a.place, a.edge_read, a.point, a.place_diff] with p g h pd'
  rw [e, id_eq] at p
  rw [← p] at g
  filter_upwards [h, g.comp_tendsto pd'.continuousAt] with y h g
  unfold rim
  rw [g, Function.comp_apply, render]
  simp [frameMap, decode, e, Album.place, h.back]

/-- Cheap slot during bursts. Un-render by evaluating rim on placements
(`placed_sym`); this yields an estimate on a direction very close to
the desired one. -/
lemma along (int : R = .interior) (hot : Ev (Hot S q)) :
    K.Bd 0 (𝒟 ((A).charge R) x l.bend.vel) := by
  let v : ℋ (X 4) := pd 3 (b).emb q
  have t : K.g.Dom (𝒟 (rim R) x v) 1 := by
    refine ((a.placed_sym int).drift.p1 (by decide) 3).trans ?_ |>.congr ?_
    · simp only [Span.edge, Span.cap, ixt_last]
      dominance only [a.ds, a.sep]
    evt [a.place, a.place_diff, a.rim_c.diff le_top] with p dp dh
    rw [show R.master = id from by subst R; rfl, id_eq] at p
    rw [← p] at dh ⊢
    refine (pd_chain 3 dh dp).trans ?_
    unfold Album.place
    simp [pd, v]
  have align : ordinary.Dom (1 : ℋ ℝ) (v 0) ∧
      K.g.Dom (v - v 0 • l.bend.vel) shutter := a.aligned hot
  have step : ordinary.Dom v (1 * 1) := (a.tape.product.drawn.slope a.on).p1 le_rfl 3
  have c := a.rim_error.clm_apply (.of_ordinary step)
  simp only [sub_apply] at c
  have h := a.charge_shutter.clm_apply align.2
  simp only [map_sub, map_smul] at h
  dominance +defeq only [c, t, h, align.1]

/-! ## Frame components of nearly co-propagating nulls -/

lemma co_lift (v : ℋ (X 4)) :
    Ev (((b).frm q).mv ((frameMap R l x).mv v) = (jac R.master x).mv v) := by
  evt [a.point, a.address] with h p
  rw [frameMap, p, Mat.mm_mv, Mat.mv_inv_mv h.self_of_nhds.frame_det]

lemma almost_null {v : ℋ (X 4)} (hv : K.g.Dom v 1) (hn : Ev ((R.sun x).bil v v = 0)) :
    K.g.Dom (nullGram.bil ((frameMap R l x).mv v) ((frameMap R l x).mv v)) grain := by
  let g : ℋ (Mat 4) := tensor (R.bring R.loom.G) x
  have err : K.g.Dom (R.sun x - g) grain := by
    have h : H.g.Dom (R.sun x - g) (1 * H.val ^ (-0.7 : ℝ)) :=
      ((Pantry.installed R).amplitude x (a.here.and a.seen)).clm unpackCLM
    dominance only [h]
  have e : Ev (nullGram.bil ((frameMap R l x).mv v) ((frameMap R l x).mv v) =
      - (R.sun x - g).bil v v) := by
    evt [hn, a.loom] with hn eq
    unfold g
    rw [Mat.sub_bil, hn, zero_sub, neg_neg, eq, Mat.pull_bil]
  evrw [e]
  simpa using (err.bil hv hv).neg

lemma phase_id (v : ℋ (X 4)) :
    Ev ((A).k x ⬝ᵥ v = d ^ 9 * ((b).djFrame (S) q).mv ((frameMap R l x).mv v) 0) := by
  evt [a.k_dot v, a.co_lift v, a.dm] with n f h
  rw [n, h, Tube.djFrame, Mat.mm_mv, f, Tube.dj, Mat.smul_mv, Tube.jacBack, jac_mv, jac_mv,
    ContinuousLinearMap.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma phase_sym {y : ℋ (X 4)} (hy : (T).In y) :
    K.g.Sym 2 (fun z => (b).djFrame S z 0) y (fun _ => (S).R0) 1 := by
  obtain ⟨f, _, j, _⟩ := a.tape.product.bounds hy
  have f' := (a.fine a.tape.geometry.frm hy (.of_ordinary f)).2
  have j' := (a.fine (f := fun z => (b).dj S z 0) (a.tape.geometry.dj 0) hy
    (.of_ordinary (j.clm (.proj _)))).2
  refine ((f'.tp.mv j').mono (by dominance only)).congr (.all (.of_forall fun z => ?_))
  funext i
  exact dotProduct_comm ..

lemma main_phase :
    K.g.Dom (1 : ℋ ℝ) (Z * (b).djFrame S q 0 0) := by
  have small : K.g.Dom ((b).djFrame S q 0 0)⁻¹ ((S).R0 ^ (0.000001 : ℝ) * 1) :=
    (a.tape.geometry.djFrame_inv q a.inside [] (by simp)).val
  dominance only [small, a.sep, a.point.mono fun h => h.self_of_nhds.e_transv]

lemma side_phase {i} (hi : i ≠ 0) :
    K.g.Dom ((b).djFrame S q 0 i) ((S).R0 * ‖xx q‖) := by
  let z : ℋ (X 4) := axisPt (axisKey q)
  have axes := a.valid.axis_in a.inside
  have zero : Ev ((b).djFrame S z 0 i = 0) := by
    evt [a.tape.geometry.center (axisKey q) axes] with h
    cases i using tx_cases
    · contradiction
    · exact h.self_of_nhds.screen _
    · exact h.self_of_nhds.null
  have diff : K.g.Dom ((b).djFrame S z 0 i - (b).djFrame S q 0 i) ((S).R0 * ‖xx q‖) := by
    simpa only [ixt_xx] using! dom_axial (u := q 0) (t := q 3) (G := K.g)
      (f := fun y => (b).djFrame S y 0 i) (m := (S).R0) a.inside.width (fun y hy => by
        have s := (a.phase_sym (inTube_ixt a.inside.label hy a.inside.time)).apply i
        exact ⟨s.uc.diff (by decide), fun j => by
          simpa only [one_mul] using s.drift.p1 (by decide) (tx j)⟩)
  dominance only [diff, zero]

-- Frame gain for pairs of components: geometric losses and width error
-- allowed. Losses will be absorbed against the size of the field in place.

local notation "costOf " v => (C ^ 20 * (|Atmosphere.k A x ⬝ᵥ v| + grain + w))
section
variable {v : ℋ (X 4)} (hv : K.g.Dom v 1)
local notation "U" => (Mat.mv (frameMap R l x) v)
local notation "P" => (Tube.djFrame b S q)

include hv

lemma ubd (i) : K.g.Dom (U i) 1 :=
  ((a.co_sym.val.mv hv).clm (.proj i)).trans (by dominance only)

lemma uzero : K.g.Dom (U 0) (costOf v) := by
  let J := Finset.univ.erase (0 : Fin 4)
  let tail : ℋ ℝ := ∑ i ∈ J, P 0 i * U i
  have tail_bd : K.g.Dom tail ((S).R0 * ‖xx q‖) := Dom.sum _ fun i hi =>
    ((a.side_phase (Finset.mem_erase.mp hi).1).mul (a.ubd hv i)).trans (by dominance only)
  have e : Ev ((A).k x ⬝ᵥ v = d ^ 9 * (P 0 0 * U 0 + tail)) := by
    evt [a.phase_id v] with h
    unfold tail J
    rw [Finset.add_sum_erase _ (fun i => P 0 i * U i) (Finset.mem_univ _)]
    exact h
  dominance only [tail_bd, e, a.main_phase, a.sep, a.ds, H.pow_mag 0]

lemma utensor (hn : Ev ((R.sun x).bil v v = 0)) (i j)
    (h : i = 0 ∨ j = 0 ∨ (i ≠ 3 ∧ j ≠ 3)) :
    K.g.Dom (U i * U j) (costOf v) := by
  have trace_bd : K.g.Dom ((U 1) ^ 2 + (U 2) ^ 2) (costOf v) := by
    have e := a.almost_null hv hn
    simp only [← unpack_nullTen] at e
    change K.g.Dom (Raw.quad nullTen U) _ at e
    simp only [quad_nullTen, add_assoc] at e
    dominance only [a.uzero hv, a.ubd hv 3, e, a.sep, a.ds, H.pow_mag 0]
  have sq (k) (hk : k ≠ 3) : K.g.Dom ((U k) ^ 2) (costOf v) := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by revert hk; fin_cases k <;> decide
    rcases this with rfl | rfl | rfl
    · dominance only [a.uzero hv, a.ubd hv 0]
    all_goals dominance only [trace_bd]
  rcases h with rfl | rfl | h
  · exact ((a.uzero hv).mul (a.ubd hv j)).trans (by dominance only)
  · exact ((a.ubd hv i).mul (a.uzero hv)).trans (by dominance only)
  · dominance only [sq i h.1, sq j h.2]
end

/-! ## Carrier -/

local notation "ρ" => (d ^ 100 * ℓ ^ (2.498 : ℝ) / w)
local notation "fee" => (Test.ang (Span.core S (Test.R T)))

lemma field (ψ : ℋ ℝ) :
    K.g.Sym ⊤ (Q).h (q, ψ) fee ρ ∧
    K.g.Sym ⊤ (fun z => defect ((Q).h z)) (q, ψ) fee (ℓ * ρ) := by
  have loc : K.g.Dom ((S).rc q * (S).rh q) ((S).B * ℓ / w) := by
    have rc : K.g.Dom ((S).rc q) 1 := (a.valid.rc a.inside).2.1
    unfold Span.rh
    dominance only [rc, a.sep]
  refine ⟨Sym.mono (a.tape.strong.h q a.inside ψ 1).onFiber ?_,
    Sym.mono (a.tape.strong.defect_h q a.inside ψ 1).onFiber ?_⟩ <;>
    unfold Test.hRad Span.dt <;>
    dominance +defeq only [a.sep, a.ds, a.tap, a.d_m, loc]

lemma carrier_c : UCAt ⊤ (A).h x := by
  apply UCAt.congr _ a.carrier_read
  apply a.render_c
  intro n hn
  evt [(a.field (q 0 / (R.roster l).s.lam)).1.uc n hn] with hc
  have hi : CAt n (fun z : X 4 => (z, z 0 / (R.roster l).s.lam)) q :=
    by unfold CAt; fun_prop
  exact hc.comp q hi

open Brew.Plane (atPt Directions)

/--
Admissible two-direction probe at rate r. For tangent planes
we can allow r = ℓ⁻¹, versus ℓ⁻² for general planes.
Each derivative costs this rate times a basic coordinate fee C
(mild for d ∼ 1; the depth dependence is absorbed by the damping).
-/
def Suitable (_ : Hit R x l q) (u : ℋ Directions) (r : ℋ ℝ) : Prop :=
  K.g.Dom ℓ⁻¹ r ∧ (K.g.Dom (ℓ⁻¹ ^ 2) r ∨ ∀ i, Ev ((A).k x ⬝ᵥ u i = 0))

section
variable {u : ℋ Directions} {r : ℋ ℝ} (hu : a.Suitable u r)
local notation "probe" => (atPt x u)
local notation "phase" => (fun t => Dec (probe t) 0 / Span.lam S)
local notation "basic" => (fun i => C * ‖u i‖)
local notation "cost" => (fun i => (C * ‖u i‖) * r)

lemma phase_flat (i) (tan : Ev ((A).k x ⬝ᵥ u i = 0)) : Ev (pd i phase 0 = 0) := by
  evt [tan, a.k_dot (u i), a.decode_c.diff le_top, a.ds.1] with tan e h pos
  let M : X 4 →L[ℝ] ℝ := (S).lam⁻¹ • ContinuousLinearMap.proj 0
  simp only [div_eq_inv_mul]
  change pd i (fun y => M ((Dec ∘ probe) y)) 0 = _
  rw [pd_clm i M (f := Dec ∘ probe), Plane.first h]
  · change (S).lam⁻¹ * 𝒟 Dec x (u i) 0 = 0
    rw [e] at tan
    rw [(mul_eq_zero.mp tan).resolve_left (by positivity), mul_zero]
  exact DifferentiableAt.comp _ (by simpa using h) (Plane.deriv _).differentiableAt

include hu

lemma phase_turn : K.g.Drift 2 phase 0 cost 1 := by
  have dec : K.g.Drift 2 Dec x (fun _ => C) 1 :=
    (a.decoder (by dominance only [a.sep])).mono (by dominance only [a.sep])
  have lam : K.g.Dom (S).lam⁻¹ (ℓ⁻¹ ^ 2) := by unfold Span.lam; dominance only [a.sep]
  have h : K.g.Drift 2 phase 0 basic (ℓ⁻¹ ^ 2 * 1) := by
    simpa only [div_eq_inv_mul] using! ((Plane.drift u dec).apply 0).map (lam.clm (.lsmul ℝ ℝ))
  refine .build2 h.uc (fun i => ?_) (fun i j => (h.p2 le_rfl i j).trans
    (by dominance only [hu.1]))
  rcases hu.2 with high | tan
  · exact (h.p1 (by decide) i).trans (by dominance only [high])
  evrw [a.phase_flat i (tan i)]
  exact Dom.zero

lemma access : K.g.Fits 2 (fun t => (Dec (probe t), phase t)) 0 cost fee := by
  have dec := a.decoder (c := (S).R0 / ℓ) (by dominance only [a.sep])
  have h : K.g.Drift 2 (fun t => Dec (probe t)) 0 cost ℓ :=
    ((Plane.drift u dec).mono (by dominance only [a.sep])).cost
      (fun _ => by dominance only [hu.1])
  refine (h.fits ?_).prodMk (a.phase_turn hu).fits_one
  intro i
  cases i using tx_cases <;> simp only [Span.core, ixt_zero, ixt_tx, ixt_last] <;>
    dominance only [a.sep]

local notation "input" => (fun t => carrier R l (Dec (probe t)))

lemma sampled : K.g.Sym 2 input 0 cost ρ ∧
    K.g.Sym 2 (fun t => defect (input t)) 0 cost (ℓ * ρ) := by
  unfold carrier
  simp only [@roster_s _ R l]
  refine ⟨Sym.comp (g := (Q).h) ?_ (a.access hu),
    Sym.comp (g := fun z => defect ((Q).h z)) ?_ (a.access hu)⟩ <;>
    simp only [Plane.origin] <;> evrw [a.address]
  · exact (a.field _).1.lower le_top
  · exact (a.field _).2.lower le_top

omit hu in
lemma probe_germ :
    Ev ((A).h ∘ probe =ᶠ[𝓝 0] render R l (carrier R l) ∘ probe) :=
  a.carrier_read.mono fun h => h.comp_tendsto Plane.tendsto

lemma cost_base (i) : K.g.Dom (basic i) (cost i) := by
  dsimp only
  dominance only [hu.1, a.sep]

lemma multiplier : K.g.Sym 2 (fun t => (R.roster l).tape (Dec (probe t))) 0 cost 1 :=
  (Plane.sym u a.taper_sym).cost (a.cost_base hu)

lemma sample_h : K.g.Sym 2 ((A).h ∘ probe) 0 cost ρ := by
  have co_rate : K.g.Sym 2 (fun t => frameMap R l (probe t)) 0 cost 1 :=
    (Plane.sym u a.co_sym).cost (a.cost_base hu)
  refine Sym.congr ?_ a.probe_germ
  exact ((a.multiplier hu).smul (((a.sampled hu).1.clm unpackCLM).pull co_rate)).mono
    (by dominance only)

/-- Direction pairs where we use the defect bound. -/
def Defective (i j : Fin 4) : Prop :=
  ¬ (i = 0 ∨ j = 0 ∨ (i ≠ 3 ∧ j ≠ 3))

lemma defect_entry {i j} (h : Defective i j) :
    K.g.Sym 2 (fun t => unpack (input t) i j) 0 cost (ℓ * ρ) := by
  have row (k) (hk : k ≠ 0) :
      K.g.Sym 2 (fun t => unpack (input t) 3 k) 0 cost (ℓ * ρ) := by
    simpa only [defect, ite_eq_right hk] using! (a.sampled hu).2.apply k
  unfold Defective at h
  push Not at h
  by_cases hi : i = 3
  · exact hi ▸ row j h.2.1
  rw [h.2.2 hi]
  simp_rw [fun g : Ten ℝ => unpack_swap g i 3]
  exact row i h.1

variable {v : ℋ (X 4)} (hv : K.g.Dom v 1) (hn : Ev ((R.sun x).bil v v = 0))

local notation "vel" => (fun t => Mat.mv (frameMap R l (probe t)) v)

omit hu in
lemma cheap : K.g.Dom ℓ (costOf v) := by
  dominance only [a.sep, a.ds, H.pow_mag 0]

include hv hn

-- When using frame gain as a symbol estimate, change rate. The pair only
-- gains in value; its positive derivatives are cheap (no r in the cost).

lemma contracted :
    K.g.Sym 2 (fun t => Mat.bil (unpack (input t)) (vel t) (vel t)) 0 cost (ρ * (costOf v)) := by
  simp only [Mat.bil, mul_assoc (unpack _ _ _ : ℝ)]
  apply Sym.sum
  intro i _
  apply Sym.sum
  intro j _
  have vel_sym : K.g.Sym 2 vel 0 basic 1 := by
    simpa using (Plane.sym u a.co_sym).mv (.const hv)
  have pair : K.g.Sym 2 (fun t => vel t i * vel t j) 0 basic 1 := by
    simpa using (vel_sym.apply i).mul (vel_sym.apply j)
  have lo := a.cheap (v := v)
  by_cases h : Defective i j
  · exact ((a.defect_entry hu h).mul (pair.cost (a.cost_base hu))).mono
      (by dominance only [lo])
  simp only [Defective, not_not] at h
  refine ((((a.sampled hu).1.clm unpackCLM).apply i).apply j).mul ?_
  refine (Drift.build2 pair.uc (fun s => (pair.drift.p1 (by decide) s).trans ?_)
    (fun s t => (pair.drift.p2 le_rfl s t).trans ?_)).sym ?_
  · dominance only [lo, hu.1, a.sep]
  · dominance only [lo, hu.1, a.sep]
  · simpa only [Plane.origin] using a.utensor hv hn i j h

lemma sample_gain :
    K.g.Sym 2 (fun t => ((A).h (probe t)).bil v v) 0 cost (ρ * (costOf v)) := by
  refine (((a.multiplier hu).smul (a.contracted hu hv hn)).mono (by dominance only)).congr ?_
  evt [a.probe_germ (u := u)] with g
  filter_upwards [g] with t h
  simp only [Function.comp_apply, render] at h
  rw [h, Mat.smul_bil, Mat.pull_bil]

local notation "cheapρ" =>
  (d ^ 10 * ℓ ^ (1.495 : ℝ) * (|Atmosphere.k A x ⬝ᵥ v| + grain))

omit hu hv hn in
lemma compress : K.g.Dom (ρ * (costOf v)) cheapρ := by
  dominance +defeq only [a.sep, a.ds, (roster_scales R l).2.2.2, H.pow_mag 0]

lemma sample_extract_gain :
    K.g.Dom (((A).h x).bil v v) cheapρ ∧
      ∀ i, K.g.Dom ((𝒟 (A).h x (u i)).bil v v) (cheapρ * cost i) := by
  let M : ℋ (Mat 4 →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun g => g.bil v v, map_add' := fun _ _ => Mat.add_bil ..,
      map_smul' := fun _ _ => Mat.smul_bil .. }
  have h : K.g.Sym 2 ((M ∘ (A).h) ∘ probe) 0 cost cheapρ :=
    (a.sample_gain hu hv hn).mono a.compress
  obtain ⟨h0, h1, _⟩ := Plane.extract h (a.carrier_c.clm M)
  refine ⟨h0, fun i => (h1 i).congr ?_⟩
  evt [a.carrier_c.diff le_top] with df
  rw [fderiv_comp _ M.differentiableAt df, M.fderiv]
  rfl

end

/-! ## Carrier estimates in common scales -/

lemma high (u : ℋ Directions) : a.Suitable u (ℓ⁻¹ ^ 2) :=
  ⟨by dominance only [a.sep], Or.inl .refl⟩

lemma low {z : ℋ (X 4)} (hz : Ev ((A).k x ⬝ᵥ z = 0)) :
    a.Suitable (fun _ => z) ℓ⁻¹ :=
  ⟨.refl, Or.inr (fun _ => hz)⟩

lemma gain (v : ℋ (X 4)) (hv : K.Bd 0 v) (hn : Ev ((R.sun x).bil v v = 0)) :
    Atmosphere.Gain A x v := by
  have bd : K.g.Dom v 1 := by dominance only [hv]
  refine ⟨(a.sample_extract_gain (a.high 0) bd hn).1.trans ?_,
    fun z => ((a.sample_extract_gain (a.high (fun _ => z)) bd hn).2 0).trans ?_,
    fun _ hz => ((a.sample_extract_gain (a.low hz) bd hn).2 0).trans ?_⟩ <;>
    dominance only [a.sep, a.ds, (roster_scales R l).2.2.2, H.pow_mag 0]

lemma carrier_d :
    K.g.Dom (𝒟 (A).h x) (ρ * (C * ℓ⁻¹ ^ 2)) := by
  apply Dom.of_clm
  intro z hz
  exact ((Plane.extract (a.sample_h (a.high (fun _ => z))) a.carrier_c).2.1 0).trans
    (by dominance only [hz])

lemma carrier_bill : K.g.Dom (𝒟 (A).h x) ((A).bill x) := by
  evrw [a.bill_eq]
  exact a.carrier_d.trans (by dominance only [a.sep, a.ds])

lemma carrier_pair {r : ℋ ℝ} (y z : ℋ (X 4)) (h : a.Suitable ![y, z] r) :
    K.g.Dom (𝒟 (𝒟 (A).h) x y z) (ρ * ((C * ‖y‖ * r) * (C * ‖z‖ * r))) :=
  (Plane.extract (a.sample_h h) a.carrier_c).2.2 0 1

lemma carrier_dd (y z : ℋ (X 4)) (hy : Ev ((A).k x ⬝ᵥ y = 0)) (hz : Ev ((A).k x ⬝ᵥ z = 0)) :
    K.g.Dom (𝒟 (𝒟 (A).h) x y z) ((A).bill x * ‖y‖ * ‖z‖) := by
  evrw [a.bill_eq]
  refine (a.carrier_pair y z ⟨.refl, Or.inr (fun i => ?_)⟩).trans ?_
  · fin_cases i; exact hy; exact hz
  dominance only [a.sep, a.ds]

lemma wave : Atmosphere.Wave A x R := by
  refine ⟨a.carrier_c, ?_, ?_, ?_, a.k_bd, ?_, a.gain⟩
  · dominance only [(Plane.extract (a.sample_h (a.high 0)) a.carrier_c).1,
      a.sep, a.ds, (roster_scales R l).2.2.2]
  · dominance only [a.carrier_d, a.sep, a.ds, (roster_scales R l).2.2.2]
  · intro z hz
    refine ((Plane.extract (a.sample_h (a.low hz)) a.carrier_c).2.1 0).trans ?_
    dominance only [a.sep, a.ds, (roster_scales R l).2.2.2, H.pow_mag 0]
  · intro on
    obtain ⟨h, u⟩ := a.k_der on
    exact ⟨h, by dominance only [u, a.sep, (roster_scales R l).2.2.2]⟩

end Hit

/-! ## Assembly -/

section
variable (hx : Ev (x ∈ R.chamber))
include hx

/-- Off bursts, the cost for a first derivative of the charge retains
a depth factor (except for the smooth residual).
Here `r` pays for the depth in case of a tape encounter. -/
public lemma quiet_charge (quiet : ¬ Ev ((A).burst x)) {r : ℋ ℝ} (nn : Ev (0 ≤ r))
    (pay : ∀ l q, TapeAt R x l q → K.g.Dom ((R.test l).s.d (q 3)) r) :
    K.g.Dom (𝒟 ((A).charge R) x)
      (H.val ^ (-0.03 : ℝ) + r * diffB ^ (-0.1 : ℝ)) := by
  by_cases seen : Ev (x ∈ R.seen)
  · obtain ⟨l, q, t⟩ := get seen
    have a : Hit R x l q := ⟨t, hx⟩
    dominance +defeq only [a.rim_quiet quiet, a.rim_error, pay _ _ t, nn]
  exact ((charge_absent hx (Ev.not_iff.mpr seen)).drift.d1 (by decide)).trans
    (by dominance only [nn, H.pow_mag 0])

lemma build (wave : Wave A x R)
    (dq : K.g.Dom (𝒟 ((A).charge R) x) shutter⁻¹)
    (loud : Ev ((A).burst x) → ∃ l : ℋ Lens, Burst A x R l)
    (cross : Crossing R x → Cost A x R) :
    Atmosphere.Good A x R := by
  have g := (Pantry.climate.temper R).actual
  refine ⟨wave, ((chamber_zone R).and hx).mono (fun ⟨s, h⟩ => s h), ?_, ?_, near_sun hx,
    dq, ?_, loud, cross⟩
  · evt [g.smooth, g.temporal] with h t
    exact ⟨(h x trivial).clm unpackCLM, .of_forall t⟩
  · obtain ⟨C, u⟩ := g.size
    obtain ⟨a, h, c⟩ := exists_cv_mem (x := R.sun x) (isCompact_temporal 3 C)
      ((g.temporal.and u).mono fun ⟨t, u⟩ => ⟨t x, u x⟩)
    exact ⟨_, c, h.1⟩
  · intro quiet
    refine (quiet_charge hx quiet (.all zero_le_one) ?_).trans ?_
    · exact fun l q a => (a.valid.d_size a.inside.time).2
    · dominance only [H.pow_mag 0]
end

namespace Hit
variable {l : ℋ Lens} {q : ℋ (X 4)} (a : Hit R x l q)
include a

lemma span_limits : Ev (H.val⁻¹ ≤ (A).width x) ∧ Ev ((A).width x < 1) := by
  evrw [a.width_value]
  constructor
  · dominance +defeq only [a.sep, (roster_scales R l).2.2.2, H.pow_mag 0]
  · dominance only [a.width, a.sep]

lemma complete : Atmosphere.Good A x R := by
  refine build a.here a.wave a.charge_shutter ?_ ?_
  · intro on
    have hot := a.burst_iff.mp on
    have int := a.inner hot a.here
    have along := a.along int hot
    subst R
    exact ⟨l, rfl, a.ok, a.close hot, a.guided hot, along⟩
  · intro cx
    obtain ⟨lo, hi⟩ := a.span_limits
    refine ⟨lo.and (hi.mono le_of_lt), fun off => ?_,
      fun _ => ⟨a.bill_lo, a.transverse cx⟩, a.charge_cross cx,
      fun on => (a.k_der on).2.trans a.bill_dom, a.carrier_bill, a.carrier_dd⟩
    · obtain ⟨_, e, t⟩ := (off.and hi).exists
      exact (t.ne e).elim
end Hit

lemma good (hx : Ev (x ∈ R.chamber)) : Atmosphere.Good A x R := by
  by_cases seen : Ev (x ∈ R.seen)
  · obtain ⟨_, _, a⟩ := get seen
    exact Hit.complete ⟨a, hx⟩
  obtain ⟨g, _, k, w, quiet⟩ := off (tube_mem hx) (Ev.not_iff.mpr seen)
  have v : Ev ((A).h x = 0) := g.mono fun h => h.eq_of_nhds
  have d : Ev (𝒟 (A).h x = 0) := g.mono fun h => by rw [h.fderiv_eq]; simp
  have h : Ev (𝒟 (𝒟 (A).h) x = 0) :=
    g.mono fun h => by rw [h.fderiv.fderiv_eq]; simp
  have wave : Wave A x R := by
    refine ⟨(UCAt.const _).congr g, by dominance only [v], by evrw [d]; exact .zero, ?_,
      by dominance only [k], fun on => (on g).elim, ?_⟩
    · intro _ _
      evrw [d]
      exact Dom.zero
    · intro _ _ _
      constructor
      · evrw [v]
        simp only [Mat.zero_bil]
        exact Dom.zero
      all_goals
        intros
        evrw [d]
        simp only [zero_apply, Mat.zero_bil]
        exact Dom.zero
  have z := charge_absent hx (Ev.not_iff.mpr seen)
  refine build hx wave ?_ (fun loud => (Ev.not_iff.mp quiet loud).elim) (fun _ => ?_)
  · exact (z.drift.d1 (by decide)).trans (by dominance only [H.pow_mag 0])
  · refine ⟨?_, fun _ => g, fun t => (Ev.not_iff.mp t w).elim, ?_, fun on => (on g).elim, ?_, ?_⟩
    · evt [w]; rw [w]; exact ⟨inv_le_one_of_one_le₀ H.one_lt.le, le_rfl⟩
    · unfold bill
      evrw [w]
      exact z.mono (by dominance only [H.pow_mag 0])
    · evrw [d]; exact Dom.zero
    · intros
      evrw [h]
      exact Dom.zero

public lemma sound_recipe : Atmosphere.Sound A R := by
  refine ⟨fun _ => good, ?_, ?_, ?_⟩
  · rintro rfl; exact reflect
  · rintro rfl l ok u hu
    exact guide_tangent ok hu
  intro x y hx hy cx cy near sec
  have px : Ev (0 < (A).width x) :=
    ((good hx).cross cx).width.mono fun h => (inv_pos.mpr H.pos).trans_le h.1
  have py : Ev (0 < (A).width y) :=
    ((good hy).cross cy).width.mono fun h => (inv_pos.mpr H.pos).trans_le h.1
  have h : K.g.Dom (y 0 - x 0) ‖y - x‖ :=
    (show K.g.Dom (y - x) ‖y - x‖ from Dom.self_norm).clm (.proj 0)
  by_cases mx : Ev (x ∈ R.seen)
  swap
  · dominance only [h, near, px, py, (off (tube_mem hx) (Ev.not_iff.mpr mx)).2.2.2.1]
  by_cases my : Ev (y ∈ R.seen)
  swap
  · dominance only [h, near, px, py, (off (tube_mem hy) (Ev.not_iff.mpr my)).2.2.2.1]
  obtain ⟨_, _, a⟩ := get mx
  obtain ⟨_, _, b⟩ := get my
  evrw [a.width_value, b.width_value]
  have e := cx.1
  subst R
  dominance only [h, a.pair cx b (tube_mem hx) (tube_mem hy) cy near sec,
    a.valid.ℓ_pos, b.valid.ℓ_pos]

lemma world_here : World := fun _ => ⟨_, sound_recipe⟩

end Brew
end

open Brew

public lemma world : Usually World :=
  Pantry.usually.mono fun _ => world_here

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
