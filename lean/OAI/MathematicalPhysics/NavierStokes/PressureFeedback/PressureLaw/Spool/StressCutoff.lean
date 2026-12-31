module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.Loom
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Spool.Render
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.ExactReproductionAndSeparation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing

/-!
# Cutting out an implementable stress

Paper III §§N2–3. Completes the primitive rules of Loom. Our remaining
job is the `balanced` force. We need a physically compact stress that
realizes this force, and moreover whose input dependence is *clean* –
it only uses scalar operations we know how to render.

* At each node, in the frozen geometry there, use a scalar divergence
  solver. The available solver is Newton potential gradient plus smooth
  integral kernel. By exact sampling (internal finite sum), write the
  latter in separated form.
* Build all components out of renderable pieces.
* Transport the three solves to the current geometry by a Piola
  transform to get the desired stress. Cut off harmlessly so even
  the separate pieces have compact support.

Everything must respect the wide time guards and be priced, including
this solver applied to the rank-one force profiles with *all* their
time dependence. Thus we begin with the Newton term's pricing.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Spool.Loom
open scoped QuickWeave

variable [Scale] [Params] [Loom]

section

/-!
## Newton-gradient pricing at frozen shots

`Projection` handles kernels on any parameter space; here we cash
it in twice to handle families of spacetime fields:

1. joint regularity on (index × time),
2. estimates per index (frozen shot extends to spacetime
   with the same relative-movement bounds as on the slice).
-/

theorem shotY : Bill (sunny.spatial Ω) (fun i => (pic i).Y) (cost 545) :=
  (Bill.const day.rate.Y).atTime time_varies time_mem time_wide

theorem shot_jet (i) {x} (hx : x ∈ Ω) :
    JetBound (ball (cost 545)) (pic i).Y x (cost 545) :=
  (shotY.tab i).cjet hx trivial

variable [Projection]

theorem newt_act (i : Node) (j : Fin 3) :
    Act Ω (Source Ω) ((pic i).newt Ω j) :=
  ((vie.asScene board).newt_scene j).toAct.static (time_mem i)

/-- Frozen Newton potential gradient on time-dependent functions. -/
abbrev frozenNewt (i : Node) (j : Fin 3) :=
  onShots (P := 𝓡) (fun _ => pic i) (fun s => s.newt Ω j)

variable [HarmonicTransfer.FarApart]

omit [Projection] in
theorem movement (i : Node) :
    Movement Ω wide (fun t => shifts (ball (cost 645)) plan.pace t ∪ web.thick)
      (fun p => (pic i).Y p.2) := by
  intro t _ x hx y hy
  have h := day.move.steady (time_wide i) Subset.rfl x hx y hy
  refine JetBound.comp_snd (p := (0 : Event)) h ?_
  rintro q ((m | m) | m)
  · exact sunny_web.thin x m.2
  · rw [show q.2 = 0 from m.2, ball, mem_ofPred_eq, norm_zero]
    positivity
  · exact m.2.elim

theorem frozenNewt_bill {f : Node → FieldOn 𝓡} {A : ℝ} (hf : Bill web f A)
    (hs : ∀ i, b.Holds v.R (f i)) (j : Fin 3) :
    Bill web (fun i => frozenNewt i j (f i)) (cost 545 * A) := by
  constructor
  · exact (vie.asScene board).store (fun s => s.newt Ω j)
      (fun h => (h.newt_scene j).reg) board.openU time_varies.store
      (fun i _ _ => time_mem i) venue.inner RΩ hf.store hs
  intro i
  have act := (Scene.const board.openU openΩ (shot i)).newt_scene j
  refine act.tab (k := 0) (movement i) ⟨v.R, venue.inner, RΩ, hs i⟩
    (hf.tab i) (Real.exp_pos _).le ?_
  intro _ _ _ hx _ hy
  exact um_sub (shot_jet i hx).norm (shot_jet i hy).norm

end

section

/-!
## Ribbon: compact scalar divergence kernel in separated form

At each node we solve negative divergence by the Newton potential
plus smooth rank-one operators that can be stored on a finite (indexed)
rack. Volume charges use any convenient time, since the density is
fixed.

Here are the elementary properties needed of such a ribbon.
The final part handles applying a frozen ribbon to families of varying
spacetime profiles—a rank-one correction built into force balance.
-/

variable {κ : Type} [Index κ]

/-- The separated part of the kernel. -/
structure Ribbon (κ : Type) where
  weight : Node × κ → AsymptoticVector3 → 𝓡
  target : Node × κ → AsymptoticVector3 → AsymptoticVector3

namespace Ribbon

variable {c : Ribbon κ}

/-- Charge at one ribbon index. -/
def coeff (c : Ribbon κ) (i : Node) (f : AsymptoticVector3 → 𝓡) (k : κ) : 𝓡 :=
  (pic i).vol Ω (fun y => c.weight (i, k) y * f y)

/-- Solve on a shot; output in physical components, in labels. -/
def solve (c : Ribbon κ) (i : Node) (f : AsymptoticVector3 → 𝓡)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  fun j => (pic i).newt Ω j f x +
    total fun k => c.coeff i f k * c.target (i, k) x j

/-- Prices and action on balanced input. -/
structure OK (c : Ribbon κ) : Prop where
  size : ‖Index.size κ‖ ≤ cost 555
  weight : Bill leaf c.weight (cost 555)
  target : Bill leaf c.target (cost 555)
  action : ∀ i f, RegularOn f Ω → Inside Ω r.ink f → (pic i).vol Ω f = 0 →
    RegularOn (c.solve i f) Ω ∧ Inside Ω r.work (c.solve i f) ∧
      ∀ x ∈ Ω, -((pic i).jac (c.solve i f) x).trace = f x

namespace OK

variable (hc : c.OK) {f g' : AsymptoticVector3 → 𝓡} {x : AsymptoticVector3}
include hc

theorem varies_coeff (i) (hf : Source Ω f) : Varies (c.coeff i f) := by
  obtain ⟨K, hk, sub, hi⟩ := hf.tucked
  exact (shot i).varies_vol openΩ hk sub
    ((hc.weight.store.pull ((Change.const i).prod Change.id)).mul (.const hf.reg))
    fun k => hi.smul (c.weight (i, k))

theorem varies_terms (i) (hf : Source Ω f) (hx : x ∈ Ω) (j) :
    Varies (fun k => c.coeff i f k * c.target (i, k) x j) :=
  (hc.varies_coeff i hf).mul
    (((hc.target.apply j).store.pull ((Change.const i).prod Change.id)).varies hx)

variable [Projection]

theorem add (i) (hf : Source Ω f) (hg : Source Ω g') (hx : x ∈ Ω) :
    c.solve i (f + g') x = c.solve i f x + c.solve i g' x := by
  have e k : c.coeff i (f + g') k = c.coeff i f k + c.coeff i g' k := by
    have hw := (hc.weight.tab (i, k)).reg
    simp only [coeff, Pi.add_apply, mul_add]
    exact (shot i).vol_add openΩ (hf.smul_left hw) (hg.smul_left hw)
  funext j
  simp only [Pi.add_apply, solve, (newt_act i j).add hf hg hx, e, add_mul,
    total_add (hc.varies_terms i hf hx j) (hc.varies_terms i hg hx j)]
  exact add_add_add_comm ..

theorem smul (i) (hf : Source Ω f) (hx : x ∈ Ω) (a : 𝓡) :
    c.solve i (a • f) x = a • c.solve i f x := by
  have e k : c.coeff i (a • f) k = a • c.coeff i f k :=
    ((pic i).vol_congr fun _ _ => mul_left_comm _ a _).trans
      ((shot i).vol_smul openΩ (hf.smul_left (hc.weight.tab (i, k)).reg) a)
  funext j
  rw [Pi.smul_apply, solve, solve, (newt_act i j).smul hf a hx, Pi.smul_apply, smul_add,
    ← total_smul (hc.varies_terms i hf hx j)]
  simp only [e, smul_eq_mul, mul_assoc]

omit hc in
theorem zero_of_eq (i) (he : EqOn f 0 Ω) (hx : x ∈ Ω) :
    c.solve i f x = 0 := by
  have e (k) : c.coeff i f k = 0 :=
    ((pic i).vol_congr (fun _ hy => by rw [he hy, Pi.zero_apply, mul_zero])).trans
      ((pic i).vol_zero _)
  funext j
  rw [solve, (newt_act i j).congr he hx, (newt_act i j).zero hx]
  simp only [e, zero_mul, total_zero, add_zero, Pi.zero_apply]

end OK

theorem OK.solve_bill [HarmonicTransfer.FarApart] [Projection] (hc : c.OK)
    {f : Node → FieldOn 𝓡} (hf : Bill web f (cost 650))
    (hs : ∀ i, b.Holds v.R (f i)) (j : Fin 3) :
    Bill web (fun i p => c.solve i (slice (f i) p.1) p.2 j) (cost 652) := by
  have ch : Bill web
      (fun (z : Node × κ) p => c.coeff z.1 (slice (f z.1) p.1) z.2) (cost 651) := by
    have vol := volume_bill
      ((Bill.static (b := b) (d := weavePlan) hc.weight).smul (hf.pull Change.id.fst))
      (fun z => (hs z.1).smul _)
    have h := Bill.clock (b := b) (d := weavePlan) vol
    refine (h.mono (by tfast)).congr board.isOpen fun z p hp =>
      vie.vol_eq board (time_mem z.1) hp.1 _
  have th := ch.mul (hc.target.apply j).static
  exact ((frozenNewt_bill hf hs j).add (th.total board.isOpen)).mono
    (max_le (by tfast)
      ((mul_le_mul_of_nonneg_right hc.size th.nonneg).trans (by tfast)))

end Ribbon

end

section

/-!
## Constructing the ribbon

Apply exact sampling in the input argument of the smooth part of
the compact divergence kernel. All in physical coordinates at the
node. There is no temporal pricing obligation beyond storing.
-/

variable {R : Moments.ScalarKernel} {x : AsymptoticVector3}

/-- Smooth kernel on frozen shot. -/
def correction (R : Moments.ScalarKernel) (i : Node) (z : AsymptoticVector3 × AsymptoticVector3) :=
  R.smooth (time i, z)

/-- Node form of the divergence provision. -/
structure KernelReady (R : Moments.ScalarKernel) : Prop where
  store : Store univ (correction R)
  jet : ∀ i p, JetBound (ball (cost 548) ×ˢ ball (cost 548)) (correction R i) p (cost 548)
  action : ∀ i f, Regular f → Function.support f ⊆ (pic i).Y '' r.ink → spaceIntegral f = 0 →
    Regular (R.solve (time i) f) ∧
    Function.support (R.solve (time i) f) ⊆ (pic i).Y '' r.work ∧
      ∀ y, -cdiv univ (R.solve (time i) f) y = f y

theorem has_kernel : ∃ R, KernelReady R := by
  obtain ⟨B, I, w, Γ, R, hB, hb, info, hR⟩ := game.div
  refine ⟨R, ?_, ?_, ?_⟩
  · exact (Store.const hR.smooth.reg).comp
      (time_varies.store.prod (Store.const .id))
      fun i _ _ => ⟨(info i).1, trivial⟩
  · intro i p
    have j := (hR.smooth.paid _ (info i).1 p).jet
    have pos : 0 < Moments.bill B := pow_pos (zero_lt_one.trans hB) _
    refine (j.mono hb).right fun _ ⟨h₁, h₂⟩ => ⟨?_, ?_⟩
    · simpa [Moments.steps] using (info i).2.1
    · exact le_trans (max_le h₁ h₂) (inv_anti₀ pos hb)
  · intro i f hf hs hz
    have act := hR.action _ (info i).1 f hf (hs.trans (info i).2.2.1) hz
    exact ⟨act.reg, act.support.trans (info i).2.2.2, act.neg_div⟩

variable [HarmonicTransfer.FarApart]

theorem shot_map (i) (hx : x ∈ Ω) :
    PositiveOrderJetBound (ball (cost 645)) (pic i).Y x (ball (cost 552)) := by
  exact (shot_jet i hx).map.narrow (by tfast) (by tfast) (by tfast)

variable {κ : Type} [Index κ] (s : Sampler κ (cost 552))

/-- Quadrature: kernel at sampling points paired with sampling weights. -/
def stripe (R : Moments.ScalarKernel) : Ribbon κ where
  weight z x := s.weight z.2 ((pic z.1).Y x)
  target z x := correction R z.1 ((pic z.1).Y x, s.node z.2)

theorem stripe_weight : Bill leaf (stripe s R).weight (cost 555) := by
  have h : Store Ω (stripe s R).weight :=
    (s.store.pull Change.id.snd).comp (shotY.store.pull Change.id.fst) (fun _ _ _ => trivial)
  exact ⟨h, fun z => .of_cjet rfl (h.slice z) (by tfast) fun x hx _ =>
    ((s.jet _ _).comp (shot_map _ hx)).mono (by tfast)⟩

omit [Loom] in
theorem zero_ball : 0 ∈ ball (cost 548) := by
  rw [ball, mem_ofPred_eq, norm_zero]
  tfast

namespace KernelReady

variable (h : KernelReady R)
include h

theorem stripe_target : Bill leaf (stripe s R).target (cost 555) := by
  have g : Store Ω (stripe s R).target :=
    (h.store.pull Change.id.fst).comp
      ((shotY.store.pull Change.id.fst).prod (s.varies.store.pull Change.id.snd))
      (fun _ _ _ => trivial)
  refine ⟨g, fun z => .of_cjet rfl (g.slice z) (by tfast) fun x hx _ => ?_⟩
  exact ((h.jet _ _).comp (((shot_map _ hx).mono
    (ball_subset (by tfast))).prod (.const _ zero_ball))).mono (by tfast)

omit [HarmonicTransfer.FarApart] in
theorem reg (i p) : Regular (fun y => correction R i (p, y)) :=
  (h.store.slice i).comp (by fun_prop) fun _ _ => trivial

/-- Exact separation. -/
theorem separate (i) (x) {y} (hy : y ∈ Ω) (j) :
    total (fun k => (stripe s R).weight (i, k) y * (stripe s R).target (i, k) x j) =
      correction R i ((pic i).Y x, (pic i).Y y) j :=
  s.separate (r := (cost 548)⁻¹) (by tfast) ((h.reg i ((pic i).Y x)).apply j) (fun _ =>
    ((h.jet _ _).right fun _ hz => ⟨zero_ball, hz⟩).apply j)
    _ ((shot_jet i hy).norm.trans_lt (by tfast))

variable {f : AsymptoticVector3 → 𝓡}

/-- Exchange sum and integral. This gives the intended smooth correction. -/
theorem exchange (i) (hf : Source Ω f) (hx : x ∈ Ω) (j) :
    total (fun k => (stripe s R).coeff i f k * (stripe s R).target (i, k) x j) =
      (pic i).vol Ω (fun y => correction R i ((pic i).Y x, (pic i).Y y) j * f y) := by
  let w k := (stripe s R).weight (i, k)
  let q k := (stripe s R).target (i, k) x j
  have ix := (Change.const (ι := κ) i).prod Change.id
  have hw : Store Ω w := (stripe_weight s).store.pull ix
  have hq : Varies q := (((h.stripe_target s).apply j).store.pull ix).varies hx
  obtain ⟨K, hk, sub, hs⟩ := hf.tucked
  calc
    _ = total (fun k => (pic i).vol Ω fun y => w k y * q k * f y) := by
      refine congrArg _ ?_
      funext k
      rw [mul_comm]
      exact ((shot i).vol_smul openΩ (hf.smul_left (hw.slice k)) (q k)).symm.trans
        ((pic i).vol_congr fun y _ => by rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm (q k)])
    _ = _ := by
      rw [← (shot i).vol_total openΩ hk sub ((hw.mul hq.store).mul (.const hf.reg))
        (fun k => hs.smul (fun y => w k y * q k))]
      refine (pic i).vol_congr fun y hy => ?_
      rw [← h.separate s i x hy, mul_comm _ (f y)]
      exact (congrArg total (funext fun k => mul_comm (w k y * q k) (f y))).trans
        (total_smul ((hw.varies hy).mul hq) (f y))

omit h [HarmonicTransfer.FarApart] in
theorem pull_integral (i) (hf : Source Ω f)
    {G : AsymptoticVector3 → AsymptoticVector3} (hg : Regular G) (j) :
    (pic i).vol Ω (fun y => G ((pic i).Y y) j * f y) =
      spaceIntegral (fun y => (pic i).push Ω f y • G y) j := by
  let H y := f y • G ((pic i).Y y)
  have HH : Source Ω H := hf.smul_right (hg.comp (shot i).regY fun _ _ => trivial)
  have e : (fun y => (pic i).push Ω f y • G y) = (pic i).push Ω H := by
    refine ((shot i).toIsChange openΩ |>.put_unique (fun x hx => ?_) (fun y hy => ?_)).symm
    · rw [(shot i).push_apply openΩ f hx]
    · rw [Shot.OK.push_off f hy, zero_smul]
  rw [e, (shot i).spaceIntegral_push openΩ HH]
  exact ((pic i).vol_congr fun y _ => (mul_comm _ _)).trans
    ((shot i).vol_clm openΩ HH (ContinuousLinearMap.proj j))

/-- Pullback of the physical solver. -/
theorem solve_eq (i) (hf : Source Ω f) (hx : x ∈ Ω) :
    (stripe s R).solve i f x =
      R.solve (time i) ((pic i).push Ω f) ((pic i).Y x) := by
  funext j
  rw [Ribbon.solve, h.exchange s i hf hx j, pull_integral i hf (h.reg i ((pic i).Y x))]
  rfl

theorem stripe_ok : (stripe s R).OK where
  size := s.size.trans (by tfast)
  weight := stripe_weight s
  target := h.stripe_target s
  action i f hf hi hz := by
    have src := source hf (hi.mono inkR)
    have chart := (shot i).toIsChange openΩ
    let F := R.solve (time i) ((pic i).push Ω f)
    obtain ⟨reg, supp, neg⟩ := h.action i _ ((shot i).regular_push openΩ src)
      (chart.inside_put hi).support
      (((shot i).spaceIntegral_push openΩ src).trans hz)
    have reg' : RegularOn ((stripe s R).solve i f) Ω :=
      (reg.comp (shot i).regY fun _ _ => trivial).congr fun _ => h.solve_eq s i src
    have sub := room.work.subset.trans RΩ
    refine ⟨reg', fun x hx hx' => ?_, fun x hx => ?_⟩
    · rw [h.solve_eq s i src hx] at hx'
      obtain ⟨z, hz, e⟩ := supp hx'
      exact (shot i).inj (sub hz) hx e ▸ hz
    have e : (pic i).push Ω ((stripe s R).solve i f) = F :=
      chart.put_unique (fun _ hx => (h.solve_eq s i src hx).symm)
        fun _ hy => by_contra fun ne => hy (image_mono sub (supp ne))
    rw [← (shot i).jacobianWithin_push openΩ reg' hx, e]
    exact (neg _).trans ((shot i).push_apply openΩ _ hx)

end KernelReady

theorem has_ribbon :
    ∃ (κ : Type) (_ : Index κ) (c : Ribbon κ), c.OK := by
  obtain ⟨κ, _, ⟨s⟩⟩ := sampler (B := cost 552) (by tfast)
  obtain ⟨R, h⟩ := has_kernel
  exact ⟨κ, inferInstance, stripe s R, h.stripe_ok s⟩

end

section

/-!
## Cutting the edge pieces

By Render we can make stress using the ribbon applied to the
local term (Newtonian stress plus many rank-one stresses
bundled together) and the ribbon applied to the rank-one term
(one more rank-one stress). Here we work componentwise in force
and solve, and with an arbitrary stress profile J as multiplier
(which will incorporate transport and cutoff later).
-/

variable {σ : Leg}

theorem Makes.congr {S T} {Z} (h : Makes σ S Z)
    (e : ∀ i f, RegularOn f Ω → EqOn (T i f) (S i f) b.dom) : Makes σ T Z where
  store _ hf := (h.store _ hf).congr fun i => e i _ (hf.slice i)
  holds i f hf := (h.holds i f hf).congr (e i f hf.reg)
  emits := h.emits.congr (fun i f hf => (reduce_nat σ).congr (e i f hf.reg))
    (fun i f hf _ hp => congrArg (· + _) ((coil_duct σ).congr (e i f hf.reg) hp))

variable [Projection]

theorem Makes.join {S T} (h : Makes σ S 0) (k : Makes σ T 0) : Makes σ (S + T) 0 := by
  simpa using h.add k

variable [HarmonicTransfer.FarApart]

theorem Makes.sum {α : Type} {I : Finset α}
    {f : α → Map AsymptoticMatrix3} (h : ∀ i ∈ I, Makes σ (f i) 0) :
    Makes σ (fun j g p => ∑ i ∈ I, f i j g p) 0 := by
  classical
  induction I using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Makes.base .zero
  | @insert i I hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.join (ih h.2)

namespace Edge
variable [ScatterTheory]
variable {w : Node → Input}
variable {κ : Type} [Index κ] {c : Ribbon κ}
variable (hc : c.OK) (hw : Mask σ.mask w (cost 650))
include hc hw

/-- First apply the ribbon to a purely spatial masked input. -/
theorem static {J} (hJ : Shape σ id v.R J (cost 655)) (j : Fin 3) :
    Makes σ (fun i f p => c.solve i (fun y => w i y ⬝ᵥ f y) p.2 j • J i p) 0 := by
  have a := (address_newt j).one (hw.mono (by tfast)) (hJ.mono (by tfast))
  have fst : Change (Prod.fst : Node × κ → Node) := Change.id.fst
  have m := (hw.pull fst).modify (hc.weight.smul (hw.bill.pull fst))
    (fun _ _ e => by rw [e, smul_zero])
  have s := (hJ.pull fst).modify ((hc.target.apply j).static.smul (hJ.bill.pull fst))
    (fun _ _ e => by rw [e, smul_zero])
  have b' := address_vol.render ⟨hc.size.trans (by tfast), m.mono (by tfast)⟩
    (s.mono (by tfast))
  refine (a.join b').congr fun i f hf p hp => ?_
  have hs : Source Ω (fun y => w i y ⬝ᵥ f y) := (hw.source i).dot_right hf
  simp only [Ribbon.solve, Pi.add_apply, add_smul]
  rw [← total_smul_const (hc.varies_terms i hs hp.2 j)]
  unfold roll tone dye
  simp only [frozen, smul_smul, smul_dotProduct, Ribbon.coeff, smul_eq_mul]

theorem component {J : Node → FieldOn AsymptoticMatrix3} (hJ : Bill web J (cost 650))
    (hs : ∀ i, b.Holds v.R (J i))
    {h : Node → 𝓡 → 𝓡} (hh : Chime σ h (cost 650))
    {H : Node → FieldOn 𝓡} (hH : Shape σ id r.ink H (cost 650))
    (j : Fin 3) :
    Makes σ (fun i f p => c.solve i
      (fun y => (w i y ⬝ᵥ f y) * h i p.1 + pay i (w i) f * H i (p.1, y)) p.2 j • J i p) 0 := by
  have m : Shape σ id v.R (fun i p => h i p.1 • J i p) (cost 655) :=
    ⟨(hh.clock.smul hJ).mono (by tfast), fun i => (hs i).smul _,
      fun i t ht hn _ _ => by rw [hh.waits i t ht hn, zero_smul]⟩
  have k : Shape σ id v.R (fun i p => c.solve i (slice (H i) p.1) p.2 j • J i p) (cost 660) := by
    have hq := hc.solve_bill hH.bill (fun i => (hH.holds i).mono inkR) j
    refine ⟨(hq.smul hJ).mono (by tfast), fun i => (hs i).smul _, ?_⟩
    intro i t ht hn x hx
    dsimp only
    rw [Ribbon.OK.zero_of_eq i (f := slice (H i) t) (hH.waits i t ht hn) hx,
      Pi.zero_apply, zero_smul]
  refine ((static hc hw m j).join (address_vol.one (hw.mono (by tfast)) k)).congr ?_
  intro i f hf p hp
  let z y := w i y ⬝ᵥ f y
  have ha : Source Ω z := (hw.source i).dot_right hf
  have hb : Source Ω (slice (H i) p.1) :=
    (payload (hH.bill.tab i).reg ((hH.holds i).mono inkR)).source hp.1
  have eq : (fun y => (w i y ⬝ᵥ f y) * h i p.1 + pay i (w i) f * H i (p.1, y)) =
      h i p.1 • z + pay i (w i) f • slice (H i) p.1 :=
    funext fun y => congrArg (· + _) (mul_comm ..)
  simp only [Pi.add_apply]
  rw [eq, hc.add i _ _ hp.2, hc.smul i ha hp.2, hc.smul i hb hp.2]
  · simp only [pay, Shot.pairs, frozen, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
      smul_smul, mul_comm]
  · exact ha.smul_left (.const _)
  · exact hb.smul_left (.const _)

end Edge

end

section

/-!
## Local-plus-rank-one force is a payload; volume test for balance
-/

variable {σ : Leg} {w : Node → Input} {h : Node → 𝓡 → AsymptoticVector3}
  {H : Node → FieldOn AsymptoticVector3}
variable {A B C : ℝ} {f : Input}

variable (hw : Mask σ.mask w A) (hh : Chime σ h B) (hp : Shape σ id r.ink H C)
variable (i : Node)

include hw hp

theorem cast_holds : b.Holds r.ink (castForce w h H i f) :=
  .of_zero fun _ hx hn => by
    rw [castForce, ((hw.inside i).mono (maskInk σ)).zero_at hx.2 hn, (hp.holds i).zero_at hx hn,
      zero_dotProduct, zero_smul, smul_zero, add_zero]

include hh in
theorem cast_payload (hf : RegularOn f Ω) : b.Payload (castForce w h H i f) :=
  payload ((((hw.source i).dot_right hf).static b.U).reg.smul (hh.clock.tab i).reg |>.add
    ((RegularOn.const _).smul (hp.bill.tab i).reg))
    ((cast_holds hw hp i).mono inkR)

theorem cast_volume (hf : RegularOn f Ω) {t} (ht : t ∈ b.U) :
    (pic i).vol Ω (slice (castForce w h H i f) t) =
      pay i (w i) f • (h i t + (g.shot t).vol Ω (slice (H i) t)) := by
  have s := (hw.source i).dot_right hf
  have z : Source Ω (slice (H i) t) :=
    (payload (hp.bill.tab i).reg ((hp.holds i).mono inkR)).source ht
  refine ((shot i).vol_add openΩ (s.smul_right (.const (h i t)))
    (z.smul_left (.const (pay i (w i) f)))).trans ?_
  rw [smul_add]
  exact congrArg₂ (· + ·)
    ((shot i).vol_clm openΩ s (ContinuousLinearMap.toSpanSingleton 𝓡 (h i t)))
    (((shot i).vol_smul openΩ z _).trans
      (congrArg (_ • ·) (vie.vol_eq board (time_mem i) ht _)))

end

section

/-!
## Transport the row solves into a cutout

Fix the shot `s` at the input node. At each time t, solve the three
components separately for that frozen geometry, giving three
vector fields, the rows of `U`. The answer in current geometry is

  `U (F_t F_s⁻¹)ᵀ`.

This transformation preserves the Piola flux identically.
After a harmless spatial cutoff we can pointwise rewrite this
field as a sum of edge pieces.
-/

namespace Edge

open Matrix Filter

variable {κ : Type} [Index κ]

/-- The three solves. -/
def rows (c : Ribbon κ) (R : Map AsymptoticVector3) : Map AsymptoticMatrix3 :=
  fun i f p => Matrix.of (fun ℓ => c.solve i (fun y => R i f (p.1, y) ℓ) p.2)

variable {σ : Leg} {c : Ribbon κ}
variable {w : Node → Input} {h : Node → 𝓡 → AsymptoticVector3} {H : Node → FieldOn AsymptoticVector3}

variable (hc : c.OK) (hw : Mask σ.mask w (cost 650)) (hh : Chime σ h (cost 650))
variable (hp : Shape σ id r.ink H (cost 650))

include hc hw hh hp in
/-- Make the stress: three row solves times an arbitrary cutoff matrix. -/
theorem fits_rows [HarmonicTransfer.FarApart] [Projection] [ScatterTheory]
    {J : Node → FieldOn AsymptoticMatrix3} (hJ : Bill web J (cost 650))
    (hs : ∀ i, b.Holds v.R (J i)) :
    Makes σ (fun i f p => rows c (castForce w h H) i f p * J i p) 0 := by
  let U := rows c (castForce w h H)
  have fit (ℓ j : Fin 3) :
      Makes σ (fun i f p => U i f p ℓ j • (Matrix.single ℓ j 1 * J i p)) 0 := by
    have n : ‖(Matrix.single ℓ j 1 : AsymptoticMatrix3)‖ = 1 := by
      rw [Matrix.single_eq_of_single_single]
      change ‖(Pi.single ℓ (Pi.single j 1) : Fin 3 → Fin 3 → 𝓡)‖ = _
      rw [Pi.norm_single, Pi.norm_single, norm_one]
    have hi : Chime σ (fun i t => h i t ℓ) (cost 650) :=
      ⟨hh.bill.apply ℓ, fun i t ht hn => by rw [hh.waits i t ht hn]; rfl⟩
    have ph := hp.modify (hp.bill.apply ℓ) (fun _ _ e => by rw [e]; rfl)
    have b' := (Bill.const (Tab.const (Matrix.single ℓ j 1 : AsymptoticMatrix3))).matMul hJ
    rw [n, one_mul] at b'
    exact component hc hw b'
      (fun i => .of_zero fun _ hq hn => by rw [(hs i).zero_at hq hn, mul_zero])
      hi ph j
  refine (Makes.sum (I := Finset.univ) fun ℓ _ =>
    Makes.sum (I := Finset.univ) fun j _ => fit ℓ j).congr ?_
  intro i f _ p _
  change U i f p * J i p = _
  simp only [← smul_mul_assoc, Matrix.smul_single, smul_eq_mul, mul_one, ← Finset.sum_mul]
  exact congrArg (· * J i p) (matrix_eq_sum_single _)

include hc in
theorem rows_action {R : Map AsymptoticVector3} (i f t)
    (hr : RegularOn (slice (R i f) t) Ω)
    (hi : Inside Ω r.ink (slice (R i f) t))
    (zero : (pic i).vol Ω (slice (R i f) t) = 0) :
    Inside Ω r.work (slice (rows c R i f) t) ∧
      ∀ x ∈ Ω, -(pic i).div (slice (rows c R i f) t) x = R i f (t, x) := by
  have s := source hr (hi.mono inkR)
  have act (ℓ) :=
    hc.action i _ (hr.apply ℓ)
      (Inside.of_zero fun _ hx hn => by rw [hi.zero_at hx hn]; rfl)
      (((shot i).vol_clm openΩ s (ContinuousLinearMap.proj ℓ)).trans
        (by rw [zero, map_zero]))
  have reg : RegularOn (slice (rows c R i f) t) Ω :=
    (RegularOn.pi fun ℓ => (act ℓ).1).matrix_of
  refine ⟨Inside.of_zero fun _ hx hn => ?_, fun x hx => ?_⟩
  · ext ℓ j
    exact congrFun ((act ℓ).2.1.zero_at hx hn) j
  · funext ℓ
    rw [← (shot i).sdivAt openΩ hx (reg.regAt (openΩ.isOpen.mem_nhds hx)), Pi.neg_apply,
      MovingDomain.sdivAt, MovingDomain.divAt, (shot i).jacAt hx]
    exact (act ℓ).2.2 x hx

/-- Matrix transporting rows from frozen to current geometry. -/
def belt (i : Node) (p : Event) : AsymptoticMatrix3 :=
  (g.F p * (g.F (time i, p.2))⁻¹)ᵀ

theorem transport {U S : AsymptoticVector3 → AsymptoticMatrix3} (i : Node) {t} (ht : t ∈ b.U)
    (e : ∀ x ∈ Ω, S x = U x * belt i (t, x)) :
    EqOn ((g.shot t).div S) ((pic i).div U) Ω := by
  have d y (hy : y ∈ Ω) : (g.shot t).density y = (pic i).density y :=
    vie.density_eq board ht (time_mem i) hy
  intro x hx
  unfold Shot.div
  rw [d x hx]
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun j _ =>
    cds_congr_nhds (eventually_of_mem (openΩ.isOpen.mem_nhds hx) fun y hy => ?_)
      [asymptoticUnitVec j])
  rw [d y hy, e y hy, mul_assoc, belt, ← transpose_mul]
  have eq : (g.shot t y).F⁻¹ * g.F (t, y) = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (vie.spot _ ⟨ht, hy⟩).det.ne')
  rw [← mul_assoc _ (g.F _), eq, one_mul]
  rfl

include hc in
theorem rules [HarmonicTransfer.FarApart] [Projection] [ScatterTheory] : Rules where
  zero _ := Yields.thread .zero
  add := Yields.add
  reed := Yields.reed
  rank := Yields.rank
  balanced {σ w h H} hw hh hp bal := by
    obtain ⟨χ, m, one⟩ := pad_mask (ι := Node) room.work
    let J i p := χ p.2 • belt i p
    have hJ : Bill web J (cost 650) :=
      (m.bill.static.smul
        ((Bill.const (day.rate.F.restrict sunny_web.box)).matMul
          (freeze (day.rate.invF.restrict sunny_web.box)).static).transpose).mono (by tfast)
    let S i f p := rows c (castForce w h H) i f p * J i p
    have hS := fits_rows hc hw hh hp hJ
      (fun i => .of_zero fun _ hq hn => by unfold J; rw [(m.inside i).zero_at hq.2 hn, zero_smul])
    refine ⟨S, hS, ?_⟩
    rintro i f hf ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨hi, action⟩ := rows_action hc i f t
      (reg_slice (cast_payload hw hh hp i hf.reg).reg (venue.span ht))
      (cast_holds hw hp i t (venue.span ht))
      ((cast_volume hw hp i hf.reg (venue.span ht)).trans (by rw [bal i t ht, smul_zero]))
    refine (congrArg Neg.neg (transport (S := slice (S i f) t) i (venue.span ht) ?_ hx)).trans
      (action x hx)
    intro y hy
    by_cases h : y ∈ r.work
    · change _ * (χ y • _) = _
      rw [(one y h).self_of_nhds, Pi.one_apply, one_smul]
      rfl
    · change slice (rows _ _ _ _) t y * _ = _
      rw [hi.zero_at hy h, zero_mul, zero_mul]

end Edge

end

/-- The primitive rules. -/
public theorem rules [HarmonicTransfer.FarApart] [Projection] [ScatterTheory] :
    Rules := by
  obtain ⟨_, _, _, hc⟩ := has_ribbon
  exact Edge.rules hc

end Spool.Loom

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
