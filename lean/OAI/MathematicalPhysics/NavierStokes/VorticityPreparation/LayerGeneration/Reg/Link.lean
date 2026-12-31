module
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RegAPI
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Reg.Comparison
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.RibbonConstruction


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace VorticityPreparation.LayerGeneration.Reg

open VortexLayer Phys
open Set Filter Metric
open scoped FastVector Topology ContDiff

/-! ## Spectrum readout -/

section

open Spec Pack

variable {d : Rigging} {k : ℕ} {Λ : Carriers}
local notation "q" => order k

/-- Resources for endpoint readout. -/
structure Ticket (d : Rigging) (k : ℕ) (Λ : Carriers) where
  grid : (last d).Good
  depth : (last d).R ≤ d.p.tierBudget 180100
  st : Stored d.p k
  rules : Ribbon.Budget d.p (order k)
  fee (b : Bool) : Fees d.p Λ b

/-- Labels for local spectrum estimates. Quiet=true restricts
by transverse proximity to a quiet room. -/
def zone (d : Rigging) (b : Bool) (r : ℝ) := {x : R3 | b = true → near d x r}

def waves (d : Rigging) (k : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Bool → Weight) (r : ℝ) (p : R3 → E) (A : ℝ) : Prop :=
  ∀ b, RibbonOn (w b) (order k) (last d).δ p (zone d b r) A

lemma zone_expand {x y : R3} {b : Bool} {r s t h : ℝ}
    (hx : x ∈ zone d b r) (hy : y ∈ box x h s) (ht : s + r ≤ t) :
    y ∈ zone d b t := by
  intro hb
  obtain ⟨z, hz, he⟩ := hx hb
  have hy' : dist (hor y) (hor x) ≤ s := by
    rw [dist_eq_norm, ← map_sub]
    exact hor_le_of_mem_box hy
  exact ⟨z, hz, (dist_triangle ..).trans ((add_le_add hy' he).trans ht)⟩

lemma zone_mono {r s} (h : r ≤ s) (b : Bool) : zone d b r ⊆ zone d b s := by
  intro x hx hb
  obtain ⟨z, hz, he⟩ := hx hb
  exact ⟨z, hz, he.trans h⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A field on labels with sufficient estimates for eventual spectrum extraction. -/
structure Display (d : Rigging) (k : ℕ) (w : Bool → Weight) (r : ℝ)
    (p : R3 → E) (C : ℝ) : Prop where
  per : ZPer (last d).per p
  jet : DJetOn (order k) (last d).δ p univ C
  wave : waves d k w r p C

lemma Display.post {w r C} {p : R3 → E} (h : Display d k w r p C)
    (L : E →L[ℝ] F) (z : F) {K} (hk : ‖z‖ + ‖L‖ * C ≤ K) :
    Display d k w r (fun y => z + L (p y)) K where
  per y := congrArg (fun x => z + L x) (h.per y)
  jet y _ := (DJetAt.add (f := fun _ => z) (JetBoundAt.const z)
    ((h.jet y trivial).map L)).weaken hk
  wave b y hy := ((Ribbon.const z).add ((h.wave b y hy).map L)).mono hk

namespace Ticket
variable (t : Ticket d k Λ)

abbrev sharp (b : Bool) := (t.fee b).endpt
abbrev first (b : Bool) := (t.fee b).first
abbrev second (b : Bool) := (t.fee b).second

variable [CompleteSpace E] {p m : R3 → E} {r C : ℝ}

include t

/-- Extract genuine `VorticityPreparation.LayerGeneration.Bands` from a display; only need equality
on the inner region, which gives germs at readout points. -/
lemma read {w : Bool → Weight} {A K : ℝ} (hA : 1 ≤ A)
    (hw : ∀ b, Windows d.p Λ b A (w b))
    (hs : Display d k w r p C)
    (hr : 6 ≤ r)
    (hK : K ∈ Icc d.p.reg d.p.loose) (hc : C ≤ K / d.p.tierBudget 172000)
    (eq : EqOn m p (last d).inner) :
    LayerGeneration.Bands d.p d.plan Λ k A K m := by
  exact t.rules.extract t.grid.δpos (by unfold order; omega) hA hK hs.per
    (fun x _ => (hs.jet x trivial).weaken hc)
    (fun b => ⟨_, hw b, fun x hx => (hs.wave b x (zone_mono hr b hx)).mono hc⟩)
    (fun x hx => eventually_of_mem (t.grid.inner_core hx) (fun _ hy => eq hy))

/-- Extract sharp spectrum. -/
lemma top (hs : Display d k t.sharp r p (d.p.tierBudget 185000)) (hr : 6 ≤ r)
    (eq : EqOn m p (last d).inner) :
    Sharp d.p d.plan Λ k m :=
  t.read (by payfund []) (fun b => (t.fee b).unit) hs hr
    ⟨le_rfl, by payfund []⟩ (by payfund []) eq

/-- Extract basic spectrum. -/
lemma basic (hs : Display d k t.second r p C)
    (hr : 6 ≤ r) (hc : C ≤ d.p.tierBudget 269990)
    (eq : EqOn (m ∘ (last d).F) p (last d).inner) :
    BasicBand d.p d.plan Λ k m :=
  ⟨t.read (by payfund []) (fun b => (t.fee b).cheap) hs hr
    ⟨by payfund [], le_rfl⟩ (hc.trans (by payfund [])) eq⟩

end Ticket

/-! ### Label packet spectrum -/

/-- Read a symbol stamp in thin units and normalized state units. -/
lemma tile_eval {g : Grid} (h : g.Good)
    {σ : R3 → State → E} (hs : g.Symbol σ) (y : R3) {z : State}
    (hz : ‖z‖ ≤ 1) (j : ℕ) :
    JetBoundAt j 2 (g.cash 152000)⁻¹
      (fun a : R3 × State => σ (y + vertScale g.δ a.1)
        ((g.cash 130000)⁻¹ • (z + a.2))) 0 (g.cash 130000) := by
  let b := (g.cash 130000)⁻¹ • z
  have hb : ‖b‖ ≤ (g.cash 130000)⁻¹ := by
    unfold b; rw [norm_smul]; payfund [hz]
  let A := (g.cash 130000)⁻¹ • ContinuousLinearMap.id ℝ State
  let L := g.shrink.prodMap A
  have hL : ‖L‖ ≤ 1 := norm_prodMap_le h.shrink_norm (by
    unfold A; rw [norm_smul]; simp; payfund [])
  have hx := hs.stamp y b hb j
  rw [show (0, b) = (0, b) + L 0 by simp] at hx
  have e : (fun a : R3 × State => σ (y + vertScale g.δ a.1)
        ((g.cash 130000)⁻¹ • (z + a.2))) =
      (fun a => g.tile σ y ((0, b) + L a)) := by
    funext a
    change _ = σ (g.atZ y (0 + g.shrink a.1)) (b + A a.2)
    rw [zero_add, h.shrink_eq, smul_add]
    rfl
  rw [e]
  exact (show JetBoundAt .. from hx).pull L (by payfund [hL])

/-- Endpoint spectrum inputs at one parameter of one fluid. -/
structure Music (t : Ticket d k Λ) (f : Fluid (last d)) (u : ℝ) : Prop where
  wet : Full k f u
  bands (b : Bool) : Bands d k f.plot u (t.fee b)

namespace Music
variable {t : Ticket d k Λ} {f : Fluid (last d)} {u : ℝ}
  (h : Music t f u)
include h

/-- With even the normalized input small in spectral budget,
we are set for composition. -/
lemma state {b : Bool} {y : R3} (hy : y ∈ (last d).warm)
    (hz : y ∈ zone d b 1000) :
    Ribbon (t.sharp b) q (last d).δ (fun y => d.p.tierBudget 130000 • f.state u y)
      y (d.p.tierBudget 179000)⁻¹ := by
  have rd : Ribbon (t.sharp b) q (last d).δ (f.data u)
      y (d.p.tierBudget 178000 + d.p.tierBudget 178000) :=
    ((h.bands b).wave y hy hz).prod ((h.bands b).waveTan y hy hz)
  exact ((rd.csmul (last d).c⁻¹).csmul _).mono (by payfund [t.grid.deep])

/-- Spectrum for an evaluated symbol. Even where state budgets unavailable,
symbol vanishes with room for box tests. -/
lemma eval [CompleteSpace E] {σ : R3 → State → E} (hs : (last d).Symbol σ) :
    Display d k t.sharp 900 (f.eval σ u) (d.p.tierBudget 179000) := by
  refine ⟨h.wet.eval_per hs, fun y _ => ?_, ?_⟩
  · exact t.st.up 178100 (h.wet.eval_jet hs y)
      (by unfold order crudeOrder; omega) zero_le_one (by payfund []) (by payfund [])
  intro b x hx
  rcases lt_or_ge ((last d).b.hot x) 0.805 with hc | hc
  · exact ((Ribbon.const (0 : E)).mono (by rw [norm_zero]; payfund [])).congr_box
      (by norm_num : (1 : ℝ) < 50) (fun _ hy => hs.cold (t.grid.nearCold hc hy) _)
  · let J (y : R3) (a : State) := σ y ((d.p.tierBudget 130000)⁻¹ • a)
    let v (y : R3) := d.p.tierBudget 130000 • f.state u y
    have eq : f.eval σ u = (fun y => J y (v y)) := by
      funext y; simp [Fluid.eval, J, v, inv_smul_smul₀ (d.p.pos _).ne']
    rw [eq]
    refine (t.rules.eval (f := v) (J := J) (t.fee b).unit.toRegular t.grid.δpos
      (fun y _ _ hz => tile_eval t.grid hs y hz) ?_).mono (by payfund [])
    intro y hy
    exact h.state (t.grid.nearWarm hc (box_mono (by norm_num : (16 : ℝ) ≤ 50)
      (box_mono_left t.grid.δpos t.grid.vδ hy))) (zone_expand hx hy (by norm_num))

/-- Hence display for entire core packet. -/
lemma leaf : Display d k t.sharp 900 (f.leaf u) (d.p.tierBudget 179000) :=
  h.eval t.grid.symbol

lemma reference_map [CompleteSpace E] (L : R3 × M3 →L[ℝ] E)
    (hl : ‖L‖ ≤ d.p.tierBudget 181000) {p : R3 → E}
    (eq : ∀ x, p x = L ((last d).F x, (last d).L x)) :
    Sharp d.p d.plan Λ k p := by
  refine t.top ((h.eval t.grid.reference).post L 0 (by rw [norm_zero]; payfund [hl]))
    (by norm_num) ?_
  intro x hx
  dsimp only
  rw [eq, zero_add, Fluid.eval, t.grid.reference_inner hx]

lemma reference : Sharp d.p d.plan Λ k (last d).F :=
  h.reference_map Pick.fst.read (Pick.fst.one.trans (by payfund [])) (fun _ => rfl)

lemma derivative : Sharp d.p d.plan Λ k (fderiv ℝ (last d).F) := by
  let a := ((last d).chart.ax (last d).t).inverse
  let L : R3 × M3 →L[ℝ] M3 :=
    (a.precomp R3).comp Pick.snd.read
  refine h.reference_map L ?_ (t.grid.chart.fderiv_eq t.grid.time)
  have ha : ‖a‖ ≤ d.p.tierBudget 181000 :=
    (t.grid.chart.norm_inverse_ax t.grid.time).trans (by
      change (last d).R ^ 2 ≤ _
      payfund [t.depth, t.grid.deep])
  exact comp_bound_left ((norm_precomp_le _ _).trans ha) Pick.snd.one

end Music

/-! ### Reading from the whole packet -/

variable {t : Ticket d k Λ} {f e : Fluid (last d)}
  {π ψ : R3 → R3} {p n : R3 → Pack} {ε : ℝ}

/-- Whole packet `p` and spectrum inputs on labels at `u=0`. -/
structure Part (t : Ticket d k Λ) (f : Fluid (last d)) (π : R3 → R3)
    (p : R3 → Pack) : Prop extends Ready k f π p where
  music : Music t f 0

/-- Paired whole packets with jet comparison. -/
structure Duet (t : Ticket d k Λ) (f e : Fluid (last d)) (π ψ : R3 → R3)
    (p n : R3 → Pack) (ε : ℝ) : Prop where
  v : Part t f π p
  euler : Part t e ψ n
  close : JetBoundOn k 1 d.p.V⁻¹ (p - n) univ ε

lemma Comparing.duet (h : Comparing k f e π ψ p n (ε ^ 8))
    (hs : Saving d.p k) (he : ε ∈ range d.p) (hm : Music t f 0) (hm' : Music t e 0) :
    Duet t f e π ψ p n ε :=
  ⟨⟨h.left, hm⟩, ⟨h.right, hm'⟩, h.upgrade hs he rfl t.depth⟩

def Pick.unscale (c : Pick Pack E) (s : ℝ) (hs : 1 ≤ s) : Pick Pack E :=
  ⟨s⁻¹ • c.read, by rw [norm_smul]; payfund [hs, c.one]⟩

lemma Pick.agree {c : Pick Pack E} {a : R3 → E} {s : ℝ} (hs : 1 ≤ s)
    (ha : ∀ x, c (p x) = s • a x) (x : R3) : a x = 0 + (c.unscale s hs) (p x) := by
  rw [zero_add]
  change _ = s⁻¹ • c (p x)
  rw [ha, inv_smul_smul₀ (zero_lt_one.trans_le hs).ne']

variable [CompleteSpace E]

/-- Read spectrum and jet estimates for an aligned field
from an affine readout of the whole packet. -/
lemma Part.cover (h : Part t f π p)
    (c : Pick Pack E) (z : E) (hz : ‖z‖ ≤ 1)
    {a : R3 → E} (ha : ∀ x, a x = z + c (p x)) :
    Covered d.p d.plan Λ k a := by
  constructor
  · rw [funext ha]
    intro x _
    exact ((JetBoundAt.const z).add (c.jet ((h.jet rfl x trivial).order
      (by unfold order; omega)))).weaken (by payfund [hz])
  · refine t.top (h.music.leaf.post c.read z (by payfund [hz, c.one])) (by norm_num) ?_
    intro x hx
    change a ((last d).F x) = _
    rw [ha, h.inner hx]

lemma Part.scaled (h : Part t f π p)
    (c : Pick Pack E) {s : ℝ} (hs : 1 ≤ s)
    {a : R3 → E} (ha : ∀ x, c (p x) = s • a x) :
    Covered d.p d.plan Λ k a :=
  h.cover (c.unscale _ hs) 0 (by simp) (Pick.agree hs ha)

namespace Duet
variable (h : Duet t f e π ψ p n ε)
include h

/-- Read matched spectra (estimates only) and jet comparison. -/
lemma matched (c : Pick Pack E) (z : E) (hz : ‖z‖ ≤ 1)
    {a b : R3 → E} (ha : ∀ x, a x = z + c (p x)) (hb : ∀ x, b x = z + c (n x)) :
    Matched d.p d.plan Λ k ε a b := by
  refine ⟨h.v.cover c z hz ha, h.euler.cover c z hz hb, ?_⟩
  have eq : a - b = fun x => c ((p - n) x) := by
    funext x; rw [Pi.sub_apply, ha, hb, add_sub_add_left_eq_sub, Pi.sub_apply, map_sub]
  rw [eq]
  exact fun x _ => c.jet (h.close x trivial)

lemma scaled (c : Pick Pack E) {s : ℝ} (hs : 1 ≤ s)
    {a b : R3 → E} (ha : ∀ x, c (p x) = s • a x) (hb : ∀ x, c (n x) = s • b x) :
    Matched d.p d.plan Λ k ε a b :=
  h.matched _ 0 (by simp) (Pick.agree hs ha) (Pick.agree hs hb)

lemma position : Matched d.p d.plan Λ k ε
    (fun x => f.warp 0 x - x) (fun x => e.warp 0 x - x) := by
  refine h.scaled P (s := (last d).R) (by payfund [t.grid.deep]) ?_ ?_
  · intro x; rw [h.v.reads.pos, Fluid.Wet.warp_sub, smul_inv_smul₀ t.grid.rpos.ne']
  · intro x; rw [h.euler.reads.pos, Fluid.Wet.warp_sub, smul_inv_smul₀ t.grid.rpos.ne']

lemma jacobian : Matched d.p d.plan Λ k ε (fderiv ℝ (f.warp 0)) (fderiv ℝ (e.warp 0)) :=
  h.matched K 1 (by simp)
    (fun x => by rw [h.v.reads.jac, h.v.wet.d_warp])
    (fun x => by rw [h.euler.reads.jac, h.euler.wet.d_warp])

lemma inverse : Matched d.p d.plan Λ k ε (inverter (f.warp 0)) (inverter (e.warp 0)) :=
  h.matched H 1 (by simp)
    (fun x => by rw [h.v.reads.inv, h.v.wet.inverter_warp])
    (fun x => by rw [h.euler.reads.inv, h.euler.wet.inverter_warp])

lemma vorticity : Matched d.p d.plan Λ k ε
    (f.w 0 ∘ f.warp 0) (e.w 0 ∘ e.warp 0) :=
  h.scaled W (by payfund [t.grid.deep]) h.v.reads.vort h.euler.reads.vort

lemma potential : Matched d.p d.plan Λ k ε
    (π ∘ f.warp 0) (ψ ∘ e.warp 0) :=
  h.scaled Pot (by payfund [t.grid.deep]) h.v.reads.imp h.euler.reads.imp

end Duet

namespace Part
variable (h : Part t f π (f.core 0))
include h

lemma position_tan : Covered d.p d.plan Λ k (f.Z 0 ∘ f.warp 0) :=
  h.scaled Y (s := (last d).R) (by payfund [t.grid.deep])
    (fun x => by rw [Function.comp_apply, h.wet.Z_eq, smul_inv_smul₀ t.grid.rpos.ne'])

lemma jacobian_tan : Covered d.p d.plan Λ k (fderiv ℝ (f.Z 0) ∘ f.warp 0) :=
  h.cover T 0 (by simp) (fun x => by rw [Function.comp_apply, h.wet.d_Z, zero_add])

lemma covariant_tan {B} (hc : f.Clear 0 B) :
    Covered d.p d.plan Λ k (f.covar 0 ∘ f.warp 0) :=
  h.scaled Ω (by payfund [t.grid.deep]) (fun x => (h.wet.clear_world hc x).covar)

end Part

end

/-! ## Through second variations -/

section

open Pack Spec

variable {d : Rigging} {k : ℕ} {Λ : Carriers}

/-! ### A family of displays, and an operation on them -/

abbrev Space := ℝ × R3
def slice {E : Type} (p : Space → E) (u : ℝ) (y : R3) := p (u, y)
def advect (v : Space → Space) (p : Space → R3) (z : Space) :=
  fderiv ℝ p z (v z)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joint family. Jet order `40*(order+1)+j` available, unit radius. -/
structure Bundle (d : Rigging) (k j : ℕ) (w : Bool → Weight) (r s : ℝ)
    (p : Space → E) (C : ℝ) : Prop where
  jet (u : ℝ) (hu : |u| < s) (y : R3) :
    JetBoundAt (40 * (order k + 1) + j) 1 1 p (u, y) C
  per (u : ℝ) (hu : |u| < s) : ZPer (last d).per (slice p u)
  wave (u : ℝ) (hu : |u| < s) : waves d k w r (slice p u) C

namespace Bundle
variable {w : Bool → Weight} {r s C : ℝ} {j : ℕ} {p : Space → E}

lemma display (t : Ticket d k Λ) (h : Bundle d k j w r s p C) {u} (hu : |u| < s) :
    Display d k w r (slice p u) C := by
  refine ⟨h.per u hu, fun y _ => ?_, h.wave u hu⟩
  let L : R3 →L[ℝ] Space := (0 : R3 →L[ℝ] ℝ).prod (vertScale (last d).δ)
  have hL : ‖L‖ ≤ 1 := by
    have ha : ‖vertScale (last d).δ‖ ≤ 1 :=
      (norm_vertScale_le _).trans (max_le le_rfl (by payfund [t.grid.deep]))
    exact opNorm_le_one_iff.mpr fun v => max_le (by simp [L]) (shrinks_norm ha v)
  have hh := ((h.jet u hu y).order (show order k ≤ 40 * (order k + 1) + j by omega))
  rw [show (u, y) = (u, y) + L 0 by simp] at hh
  have hl (v : R3) : (u, y) + L v = (u, y + vertScale (last d).δ v) := by simp [L]
  simpa only [hl] using! hh.pull L (r := 1) (by simpa)

lemma per_deriv (h : Bundle d k j w r s p C) {u} (hu : |u| < s) :
    ZPer (last d).per (slice (fderiv ℝ p) u) := by
  let a : Space := (0, (last d).per • ez)
  intro y
  have eq : (fun z => p (z + a)) =ᶠ[𝓝 (u, y)] p := by
    filter_upwards [(continuous_fst.abs.tendsto (u, y)).eventually (gt_mem_nhds hu)]
      with ⟨v, x⟩ hv
    simp only [a, Prod.mk_add_mk, add_zero]
    exact h.per v hv x
  simpa only [fderiv_comp_add_right, a, Prod.mk_add_mk, add_zero] using!
    eq.fderiv_eq (𝕜 := ℝ)

lemma reissue (h : Bundle d k j w r s p C) {i r' s' C'} {w' : Bool → Weight}
    (hi : i ≤ j) (hr : r' ≤ r) (hs : s' ≤ s) (hc : C ≤ C')
    (hd : ∀ b, Discount (w b) (w' b) 0.97) :
    Bundle d k i w' r' s' p C' where
  jet u hu y := ((h.jet u (hu.trans_le hs) y).order (by omega)).weaken hc
  per u hu := h.per u (hu.trans_le hs)
  wave u hu b x hx :=
    ((h.wave u (hu.trans_le hs) b x (zone_mono hr b hx)).discount (hd b) (by norm_num)).mono hc

/-- Derivative recurrence: use high joint jets to interpolate
through spectrum tests, then multiply. -/
lemma adv {p : Space → R3} {v : Space → Space}
    (t : Ticket d k Λ)
    (hp : Bundle d k (j + 1) w r s p C)
    (hv : Bundle d k (j + 1) w r s v C)
    {r' s' C'} {w' : Bool → Weight}
    (reg : ∀ b, Regular d.p (w b)) (reg' : ∀ b, Regular d.p (w' b))
    (hd : ∀ b, Discount (w b) (w' b) 0.97)
    (hj : j ≤ 1) (hc : d.p.tierBudget 260000 ≤ C)
    (hr : 16 + r' ≤ r) (hs : s' + 0.05 ≤ s) (hc' : C ^ 13 ≤ C') :
    Bundle d k j w' r' s' (advect v p) C' := by
  have hs' : s' ≤ s := by linarith only [hs]
  have hr' : r' ≤ r := by linarith only [hr]
  have hv' := hv.reissue (Nat.le_succ j) hr' hs' le_rfl hd
  refine ⟨?_, ?_, ?_⟩
  · intro u hu y
    refine (((hp.jet _ (hu.trans_le hs') y).fderiv zero_lt_one).clm_apply
      (hv'.jet u hu y)).weaken ?_
    rw [max_self, Real.rpow_one, div_one]
    have lo : (↑(40 * (order k + 1) + j) : ℝ) + 1 ≤ d.p.tierBudget 0 :=
      le_trans (by exact_mod_cast (show 40 * (order k + 1) + j + 1 ≤ crudeOrder k + 1 by
        unfold order crudeOrder; omega)) t.st.order
    have hn : 0 ≤ C := by payfund [hc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo hn) hn).trans
      (by payfund [hc, hc'])
  · intro u hu y
    change slice (fderiv ℝ p) u _ (slice v u _) = _
    rw [hp.per_deriv (hu.trans_le hs') y, hv'.per u hu y]
    rfl
  · intro u hu b x hx
    have margin {z : ℝ} (hz : |z - u| ≤ 0.05) : |z| < s := by
      linarith only [abs_sub_abs_le_abs_sub z u, hz, hu, hs]
    -- Localized difference engine. Native joint derivatives control
    -- the interpolation since the Bundle pays 40 times the jet order.
    have ribbon : Ribbon (w' b) (order k) (last d).δ (slice (fderiv ℝ p) u) x (C ^ 10) :=
      t.rules.diff (reg b) (reg' b) (hd b) (by payfund [hc])
        ⟨t.grid.δpos, by payfund [t.grid.deep]⟩
        (fun _ hz _ hy => (hp.wave _ (margin hz) b _ (zone_expand hx hy hr)).base)
        (fun _ hz y => (hp.jet _ (margin hz) y).order (Nat.le_add_right _ _))
    refine (ribbon.bilin
      (hv'.wave u hu b x hx) (ContinuousLinearMap.id ℝ (Space →L[ℝ] R3))).mono ?_
    have pow : (2 : ℝ) ^ order k ≤ d.p.tierBudget 1 :=
      (pow_le_pow_left₀ zero_le_two (by payfund [] : (2 : ℝ) ≤ d.p.tierBudget 0) _).trans
        ((pow_le_pow_right₀ (by payfund []) (by unfold order crudeOrder; omega)).trans
          (t.st.steep 0))
    simpa using (show (2 : ℝ) ^ order k * C ^ 10 * C ≤ C' by payfund [hc, hc', pow])

end Bundle

/-! ### The recursion on labels -/

namespace Fluid
variable {g : Grid} (f : Fluid g)

def field (z : Space) : R3 := g.ν⁻¹ • W (f.leaf z.1 z.2)
/-- Operator direction to hold the physical point fixed. -/
def variation (z : Space) : Space := (1, -drift (f.leaf z.1 z.2))
/-- `W₁`. -/
def first := advect f.variation f.field
/-- `W₂`. -/
def second := advect f.variation f.first
def secondParam (u : ℝ) (x : R3) := iteratedDeriv 2 (fun v => f.w v x) u

end Fluid

/-- Viscous family of spectra. -/
structure Series (t : Ticket d k Λ) (f : Fluid (last d)) : Prop where
  vis : f.c.vis = true
  kJet : f.c.k = crudeOrder k
  budget : f.c.A = d.p.tierBudget 269000
  music (u : ℝ) (hu : |u| < 0.7) : Music t f u

namespace Series
variable {t : Ticket d k Λ} {f : Fluid (last d)}
  (h : Series t f)
include h

lemma joint {u : ℝ} (hu : |u| < 0.7) (y : R3) :
    JetBoundAt (40 * (order k + 1) + 2) 1 1 (Function.uncurry f.leaf)
      (u, y) (d.p.tierBudget 269200) := by
  have hk : 40 * (order k + 1) + 2 + 1 ≤ f.c.k := by
    rw [h.kJet]; unfold order crudeOrder; omega
  exact t.st.up 269100 ((h.music u hu).wet.joint h.vis h.budget hk y)
    (by rw [← h.kJet]; exact (Nat.le_succ _).trans hk) zero_le_one (by payfund []) (by payfund [])

lemma field : Bundle d k 2 t.sharp 900 0.7 f.field (d.p.tierBudget 269300) where
  jet _ hu y := ((W.jet (h.joint hu y)).const_smul _).weaken (by payfund [t.grid.deep])
  per u hu y := congrArg (fun p => (last d).ν⁻¹ • W p) ((h.music u hu).leaf.per y)
  wave u hu b x hx :=
    ((((h.music u hu).leaf.wave b x hx).map_small W.read W.one).csmul _).mono
      (by payfund [t.grid.deep])

lemma variation : Bundle d k 2 t.sharp 900 0.7 f.variation (d.p.tierBudget 269300) where
  jet _ hu y := ((JetBoundAt.const 1).prodMk (drift.jet (h.joint hu y)).neg).weaken
    (by payfund [])
  per u hu y := congrArg (fun p => ((1 : ℝ), -drift p)) ((h.music u hu).leaf.per y)
  wave u hu b x hx :=
    ((Ribbon.const _).prod
      (((h.music u hu).leaf.wave b x hx).map_small drift.read drift.one).neg).mono
        (by payfund [])

lemma first : Bundle d k 1 t.first 800 0.6 f.first (d.p.tierBudget 269400) :=
  h.field.adv t h.variation (fun b => (t.fee b).unit.toRegular)
    (fun b => (t.fee b).first_reg) (fun b => (t.fee b).to_first)
    le_rfl (by payfund []) (by norm_num)
    (by norm_num) (by payfund [])

lemma second : Bundle d k 0 t.second 700 0.5 f.second (d.p.tierBudget 269500) :=
  h.first.adv t
    (h.variation.reissue (by decide) (by norm_num) (by norm_num) (by payfund [])
      (fun b => (t.fee b).to_first))
    (fun b => (t.fee b).first_reg) (fun b => (t.fee b).cheap.toRegular)
    (fun b => (t.fee b).to_second)
    (by decide) (by payfund []) (by norm_num)
    (by norm_num) (by payfund [])

end Series

/-! ### What this variation computes -/

variable {g : Grid}

lemma Grid.Good.inner_near (h : g.Good) {y : R3} (hy : y ∈ g.inner) : g.inner ∈ 𝓝 y := by
  have hx : 0.84 < g.fire (g.F y) := h.in_hot hy
  have hd := h.dom (Grid.in_lit hy)
  have ct := h.fire_cont.continuousAt.comp (h.chart.diff h.time hd).continuousAt
  filter_upwards [ct.eventually (lt_mem_nhds hx), h.chart.dom_open.mem_nhds hd] with z hz hdz
  exact hz.trans_eq (h.deck.fire_F h.time hdz)

namespace Fluid.Wet
variable {f : Fluid g} {u : ℝ} {n : ℕ} {A : ℝ} (h : f.Wet u n A) {y : R3}
include h

lemma field_eq (hy : y ∈ g.inner) :
    f.field (u, y) = f.w u (f.warp u (g.F y)) := by
  have o := (h.full (h.grid.in_hot hy)).vort
  rw [h.core_F (h.grid.dom (Grid.in_lit hy))] at o
  unfold field
  rw [o, inv_smul_smul₀ (show 0 < g.ν by payfund [h.grid.deep]).ne']

/-- Label vector for the registration motion. Its negative gives
label component to compute variation at a fixed physical point. -/
lemma drift_eq (hy : y ∈ g.inner) :
    fderiv ℝ (f.warp u) (g.F y) (fderiv ℝ g.F y (drift (f.leaf u y))) =
      f.Z u (f.warp u (g.F y)) := by
  have hd := h.grid.dom (Grid.in_lit hy)
  let w := inverter (f.warp u) (g.F y) (Y (f.core u (g.F y)))
  have hd' : drift (f.leaf u y) = g.S ((g.L y).inverse w) := by
    unfold w
    rw [← h.core_F hd, h.inverter_warp, h.core_coat hd, coat, drift_pack, H_pack,
      add_sub_cancel]
    rfl
  have hl : fderiv ℝ g.F y (drift (f.leaf u y)) = g.R⁻¹ • w := by
    apply smul_right_injective R3 h.grid.rpos.ne'
    dsimp only
    rw [hd', g.DF, smul_inv_smul₀ h.grid.rpos.ne']
    exact DFunLike.congr_fun (h.grid.chart.inv_L h.grid.time hd).self_comp_inverse _
  rw [hl, map_smul, h.Z_eq]
  exact congrArg (g.R⁻¹ • ·) (DFunLike.congr_fun (h.d_inv _).self_comp_inverse _)

lemma warp_param (hy : y ∈ g.inner) (hw : ∀ᶠ v in 𝓝 u, f.Wet v n A) :
    HasDerivAt (fun v => f.warp v (g.F y)) (f.Z u (f.warp u (g.F y))) u := by
  have he : 0.82 < g.b.hot y :=
    (show (0.82 : ℝ) < 0.84 by norm_num).trans hy
  rw [h.warp_point he]
  exact (h.point_deriv_Z he).congr_of_eventuallyEq (hw.mono fun _ hv => hv.warp_point he)

/-- `(1,-drift)` differentiation on labels takes variation at fixed
physical point. Combine parameter and spatial derivatives separately,
without needing a joint chain rule through the extended warp. -/
lemma adv_eq (hy : y ∈ g.inner) (hw : ∀ᶠ v in 𝓝 u, f.Wet v n A)
    {a b : Space → R3}
    (eq : ∀ᶠ v in 𝓝 u, ∀ x ∈ g.inner, a (v, x) = b (v, f.warp v (g.F x)))
    (ha : DifferentiableAt ℝ a (u, y))
    (hb : DifferentiableAt ℝ b (u, f.warp u (g.F y))) :
    advect f.variation a (u, y) =
      deriv (fun v => b (v, f.warp u (g.F y))) u := by
  let x := f.warp u (g.F y)
  let da := fderiv ℝ a (u, y)
  let db := fderiv ℝ b (u, x)
  have va : HasDerivAt (fun v => a (v, y)) (da (1, 0)) u :=
    ha.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))

  have va_eq : da (1, 0) = db (1, f.Z u x) :=
    va.unique ((hb.hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id u).prodMk (h.warp_param hy hw))).congr_of_eventuallyEq
      (eq.mono fun _ he => he y hy))
  have vb : HasDerivAt (fun v => b (v, x)) (db (1, 0)) u :=
    hb.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))
  let r := drift (f.leaf u y)
  have hr : da (0, r) = db (0, f.Z u x) := by
    have hd := h.grid.dom (Grid.in_lit hy)
    have dx := (h.warp_diff _).hasFDerivAt.comp y
      (h.grid.chart.diff h.grid.time hd).hasFDerivAt
    have hc := hasFDerivAt_const (𝕜 := ℝ) u y
    have he := (ha.hasFDerivAt.comp y (hc.prodMk (hasFDerivAt_id y))).unique
      ((hb.hasFDerivAt.comp y (hc.prodMk dx)).congr_of_eventuallyEq
        (eventually_of_mem (h.grid.inner_near hy) eq.self_of_nhds))
    rw [show f.Z u x = _ from (h.drift_eq hy).symm]
    exact DFunLike.congr_fun he r
  change da (1, -r) = deriv (fun v => b (v, x)) u
  rw [vb.deriv, show (1, -r) = ((1, 0) : Space) - (0, r) by simp, map_sub, va_eq, hr, ← map_sub]
  simp

end Fluid.Wet

namespace Series
variable {t : Ticket d k Λ} {f : Fluid (last d)} (h : Series t f)
include h

lemma first_eq (u : ℝ) (hu : |u| < 0.7) {y : R3} (hy : y ∈ (last d).inner) :
    f.first (u, y) = f.dw u (f.warp u ((last d).F y)) := by
  have w := (h.music u hu).wet
  have hw := ((continuous_abs.tendsto u).eventually (gt_mem_nhds hu)).mono fun v hv =>
    (h.music v hv).wet
  exact w.adv_eq hy hw (b := Function.uncurry f.w)
    (hw.mono fun _ hv _ hx => hv.field_eq hx)
    ((h.field.jet u hu y).smooth.differentiableAt (by simp))
    ((w.wShot.joint u h.vis w.turn.1 _ trivial).smooth.differentiableAt w.positive)

lemma second_eq {y : R3} (hy : y ∈ (last d).inner) :
    f.second (0, y) = f.secondParam 0 (f.warp 0 ((last d).F y)) := by
  have hu : |(0 : ℝ)| < 0.7 := by norm_num
  have w := (h.music 0 hu).wet
  have ne := (continuous_abs.tendsto 0).eventually (gt_mem_nhds hu)
  have hw := ne.mono fun v hv => (h.music v hv).wet
  rw [Fluid.secondParam, iteratedDeriv_succ, iteratedDeriv_one]
  refine w.adv_eq hy hw (b := Function.uncurry f.dw)
    (ne.mono fun _ hv _ hx => h.first_eq _ hv hx)
    ((h.first.jet 0 (by norm_num) y).smooth.differentiableAt (by simp)) ?_

  have hk : 1 + 1 ≤ f.c.k := by rw [h.kJet]; unfold crudeOrder; omega
  exact (joint_tan ((w.wShot.joint 0 h.vis w.turn.1 _ trivial).order hk)).smooth.differentiableAt
    (by simp)

lemma first_band : BasicBand d.p d.plan Λ k (f.dw 0 ∘ f.warp 0) :=
  t.basic ((h.first.reissue le_rfl le_rfl le_rfl le_rfl
      (fun b => (t.fee b).to_second)).display t (u := 0) (by norm_num))
    (by norm_num) (by payfund []) (fun _ hy => (h.first_eq 0 (by norm_num) hy).symm)

lemma second_band : BasicBand d.p d.plan Λ k (f.secondParam 0 ∘ f.warp 0) :=
  t.basic (h.second.display t (u := 0) (by norm_num))
    (by norm_num) (by payfund []) (fun _ hy => (h.second_eq hy).symm)

end Series

/-! ### Putting together the ledger -/

lemma Setup.rules (h : Setup d) (st : Stored d.p k) (savings : Saving d.p k)
    (r : Ribbon.Budget d.p (order k)) : Rules d k where
  reset := h.reset st
  crude := h.crude st
  moves := h.moves st savings
  finish := by
    intro v e q s s' Λ ε hv he hb hε hc
    have ht : d.f ∈ d.plan.deep := ⟨h.ok.sf, le_rfl⟩
    -- Spectrum inputs in both fluids; chord also tracks across parameter.
    let f := visc d k v d.f
    let a := ideal d k e d.f
    choose fee bands using hb
    let t : Ticket d k Λ := ⟨late_good h.ok h.fee ht, h.last_depth, st, r, fee⟩
    have chord : Series t f := ⟨rfl, rfl, rfl, fun u hu =>
      ⟨h.visc_wet hv ht hu.le ((bands false).1 u hu.le).toBounds,
        fun b => (bands b).1 u hu.le⟩⟩
    have solo : Music t a 0 :=
      ⟨h.ideal_wet he ht (bands false).2.toBounds, fun b => (bands b).2⟩

    -- Take spliced potential and match packets to read ledger entries.
    obtain ⟨π, p, hp, htan, _, hreg⟩ :=
      h.visc_ready st hv ht ((bands false).1 0 (by norm_num)).toBounds
    have pair : Duet t f a π (e.π d.f) p (a.core 0) ε :=
      (Comparing.mk hp (h.ideal_ready st he ht (bands false).2.toBounds) (window hε) hc).duet
        savings hε (chord.music 0 (by norm_num)) solo

    have ew : e.deep.ω d.plan.f = a.w 0 := solo.wet.curl_eq
    have ed : e.deep.tangent d.plan.f = a.dw 0 := (he.spool _ ht).curl_pot
    have hk : (k : ℕ∞ω) + 1 ≤ order k := by
      exact_mod_cast (show k + 1 ≤ order k by unfold order; omega)
    exact ⟨⟨hp.wet.equiv, solo.wet.equiv, a.Z 0, π⟩, {
      γ := hp.wet.registration
      γe := solo.wet.registration
      graph := fun _ hx => solo.wet.graph hx
      tangent := htan
      π_reg := hreg rfl
      Z_reg := ⟨solo.wet.Z_contDiff.of_le hk, solo.wet.Z_per⟩
      Z_supp := fun _ hx hy => (solo.wet.support hx hy).2
      position := pair.position
      jacobian := pair.jacobian
      inverse := pair.inverse
      vorticity := by rw [ew]; exact pair.vorticity
      potential := pair.potential
      position_tan := pair.euler.position_tan
      jacobian_tan := pair.euler.jacobian_tan
      covariant_tan := by rw [ew, ed]; exact pair.euler.covariant_tan (ideal_clear he ht)
      first := chord.first_band
      second := chord.second_band
      reference := solo.reference
      derivative := solo.derivative
    }⟩

public theorem proof : Theory where
  rules m := by
    filter_upwards [allow, stored m, saving m, Ribbon.budget (order m)] with p ha hs hv hr
    rintro d rfl ok
    exact Setup.rules ⟨ok, ha⟩ hs hv hr

end

end VorticityPreparation.LayerGeneration.Reg


end

end OAI.MathematicalPhysics.NavierStokes
