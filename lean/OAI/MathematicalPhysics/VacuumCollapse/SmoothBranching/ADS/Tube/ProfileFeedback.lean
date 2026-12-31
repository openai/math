module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Parametrix.ProfileResonance
import Mathlib.LinearAlgebra.Lagrange

/-!
# Feedback into TT

Continuing the tube parametrix:

* Feed a two-step output (`Detail`, `Tracking`) through the fast
  solver. This gives a correction `row` in TT potential.
* Subtract it, **not** from the two-step output but from the **one**-step.
  This gives an iteration with strict improvement. Here we give the
  absolute and diameter estimates for this device. Later we turn these
  into a fixed point to infinite order.
* We also work out how negligible tests follow from such a fixed point.
  A key issue is that a two-step iteration can settle on a **cycle**,
  whereas we need convergence also at the intermediate step. Our
  feedback formula carefully avoids this: the one-step map preserves TT
  exactly on the slab and the feedback is TT there, so at a fixed point
  modulo negligible errors the feedback is negligible, giving a one-step
  fixed point in the same sense. Moreover this detects negligibility of
  the cokernel test, which was the point of the whole operation.

In the second part we update the soft field and get the refined
variation estimate needed as input to the feedback calculation.
We complete the parametrix in the third part (`station`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Toll.Tactic DecArith FilterAll

open Ultra CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed Fleet

namespace Parametrix
open Broadcast Function
open Lines Rules
local infixl:65 " ⊹ " => stack
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev RowMap := Charge → Fld Fast.Signal →ₗ[ℝ] Fld (CX Pot)

variable [Setup]

def row [UIdx] [Load] (F : RowMap) (z : State) : Hard Pot :=
  fun j => F j (test_cok z j)

def office (a : Hard Pot) : State :=
  (0, fun j => mapC liftA ∘ a j)

def response [UIdx] [Load] (F : RowMap) (y z : State) : State :=
  y - office (row F z)

omit [Setup] in
lemma office_lin : IsLinearMap ℝ office :=
  ⟨fun _ _ => Prod.ext (zero_add _).symm (funext fun _ => funext fun _ =>
     (mapC_lin liftA_lin).map_add _ _),
   fun _ _ => Prod.ext (smul_zero _).symm (funext fun _ => funext fun _ =>
     (mapC_lin liftA_lin).map_smul _ _)⟩

protected lemma Plot.row [Pick] {z : Hy (ℝ → State)} (h : Plot z) (F : Hy RowMap) :
    Plot (fun t => row F (z t)) :=
  h.test_cok.linear (L := fun a j => F j (a j))
    (.of_forall ⟨fun a b => funext fun j => map_add (F j) (a j) (b j),
      fun c a => funext fun j => map_smul (F j) c (a j)⟩)

protected lemma Plot.response [Pick] (F : Hy RowMap) {y z : Hy (ℝ → State)}
    (a : Plot y) (b : Plot z) : Plot (fun t => response F (y t) (z t)) :=
  a.sub ((b.row F).linear (L := office) (.of_forall office_lin))

protected lemma Choir.office {u : Hy (Par → Hard Pot)} (h : Choir u) :
    Flock (fun p => office (u p)) := by
  unfold Choir at h
  exact ⟨.of_forall Family.zero,
    filter_all _ => fun j => ((¡h) j).map (L := mapC liftA) (mapC_lin liftA_lin)⟩

variable {R : Fast.Solver}

section
variable [Ready] [SymAPI] {u v : Hy (Par → State)}

protected lemma Flock.row (h : Flock v) (w : Fast.Works R) :
    Choir (fun p => letI := data p; row (R p) (v p)) := by
  have t := h.test_cok
  unfold Choir at *
  exact filter_all _ => fun j => (¡w.family) j _ ((¡t) j)

protected lemma Flock.response (w : Fast.Works R) (g : Flock u) (h : Flock v) :
    Flock (fun p => letI := data p; response (R p) (u p) (v p)) :=
  g.sub (h.row w).office

end

variable {s : Bool} {k : Hy Charge}

lemma pure_or (h : Ev (k s ≠ 0)) : Pure s k ∨ Ev (¬Solo k) := by
  by_cases g : Ev (Solo k)
  · left
    refine .make (g.mono fun m => m.1) ?_
    filter_upwards [h, g] with _ h g
    obtain ⟨_, u, hu⟩ := g
    obtain rfl := hu.sheet h
    exact hu
  · exact .inr (ev_not.mpr g)

lemma any_pure (k : Hy Charge) : (∃ s, Pure s k) ∨ Ev (¬Solo k) := by
  by_cases g : Ev (k ≠ 0)
  · obtain ⟨s, h⟩ := ev_active_sheet g
    exact (pure_or h).imp (fun m => ⟨s, m⟩) id
  · exact .inr ((ev_not.mpr g).mono fun h ⟨_, _, hu⟩ => h hu.ne)

variable [Pick] {x y z : Hy State}

/-- Prepared output: the two-step estimates including the
speed conclusion. -/
structure Prepared (x z : Hy State) : Prop extends Detail x z where
  tracks : Tracking z

lemma row_zero (w : Fast.Works R) (z : Hy State) (h : Ev (¬Solo k)) :
    Ev (row (R param) z k = 0) := by
  filter_upwards [w.silent, h] with _ f m
  rw [row, f _ k m, LinearMap.zero_apply]

section
variable [Ready] [SymAPI] [EngineAPI] [SepAPI]
namespace Prepared

variable (p : Prepared x z) (w : Fast.Works R)
include p w

lemma effect (h : Pure s k) :
    Fast.Effect s k (test_cok z k) (launch x k) (row (R param) z k) :=
  w.estimates (p.model h p.tracks)

lemma row_price : Chime q 0 (row (R param) z) := by
  intro s k h
  rcases pure_or h with m|m
  · exact (p.effect w m).profile
  · exact Speck.zero.congr ((row_zero w z m).mono Eq.symm)

lemma row_fine (k : Hy Charge) : Ev (Fine (row (R param) z k)) := by
  rcases any_pure k with ⟨_, h⟩|h
  · exact (p.effect w h).profile.fine
  · exact (row_zero w z h).mono fun e => by rw [e]; exact Fine.zero

lemma row_past : Ev (∀ j, past.EqOn (row (R param) z j) 0) := by
  refine ev_forall.mpr (fun k => ?_)
  rcases any_pure k with ⟨_, h⟩|h
  · exact (p.effect w h).on_past
  · exact (row_zero w z h).mono fun e => by rw [e]; intro _ _; rfl

lemma row_fair : Fair (row (R param) z) := by
  have g := p.tight.cok_fair
  refine (p.row_price w).fair ?_ (g.little.post ?_) (p.row_fine w)
  · filter_upwards [w.reality, g.legal] with _ f l
    refine ⟨?_, fun j t => ?_⟩
    · rw [row, l.mean, map_zero]
    · have e : test_cok z (-j) = conjC ∘ test_cok z j := funext (l.reality j)
      rw [row, e, f]
      rfl
  · intro k h
    exact h.mono fun e => by rw [row, e, map_zero]

lemma seat_price : Table 2 1.95 0 (office (row (R param) z)).1 (office (row (R param) z)).2 :=
  ⟨(p.row_fair w).map liftA_lin, .zero, Chime.zero, Chime.zero, Chime.zero, p.row_price w⟩

lemma response_tight (g : Step x y) : Tight (response (R param) y z) := by
  refine Tight.make (g.last.table.sub (p.seat_price w)) ⟨?_, ?_⟩
  · change Ev (past.EqOn (y.1-0) _)
    simp only [sub_zero]
    exact g.last.old.soft
  · filter_upwards [g.last.old.hard, p.row_past w] with _ h l j t ht
    change y.2 j t - mapC liftA (row (R param) z j t) = _
    rw [l j ht, Pi.zero_apply, (mapC_lin liftA_lin).map_zero, sub_zero]
    exact h j ht

variable {x' y' z' : Hy State}

lemma row_gain (p' : Prepared x' z') :
    Chime q (b/100)
      ((row (R param) z - row (R param) z') - (launch x - launch x')) := by
  intro s k h
  rcases pure_or h with m|m
  · have g := p.gap_model m p.tracks p'.toDetail p'.tracks
    have t := p.gap_boost m p.tracks p'.toDetail p'.tracks
    refine ((w.estimates g).gain t).congr (.of_forall ?_)
    intro
    simp only [map_sub, Pi.sub_apply, row]
  · refine Speck.zero.congr ?_
    filter_upwards [row_zero w z m, row_zero w z' m, m] with _ e f a
    simp only [Pi.sub_apply, e, f, launch_no x a, launch_no x' a, sub_self]

end Prepared
end

omit [Pick] in
lemma pot_response [UIdx] [Load] (F : RowMap) (y z : State) :
    pot (response F y z) = pot y - row F z := rfl

/-- The ball at radius parameter t. -/
def Ball (t : ℝ) (x : Hy State) :=
  Table (1.99+t) (1.93+t) t x.1 x.2

variable [Ready]

lemma Tight.diameter {x z : Hy State} (p : Tight x) (p' : Tight z)
    (h : Chime q (b/100) (pot x - pot z)) :
    Ball (b/100) (x-z) := by
  have a := (p.table.sub p'.table).mono
    (show 1.99+b/100 ≤ _ by darith [Setup.b_le])
    (show 1.93+b/100 ≤ _ by darith [Setup.b_le]) le_rfl
  exact ⟨a.toFair, a.soft, a.hardI, a.hardU, a.hardB, h⟩

lemma Prepared.diameter [SymAPI] [EngineAPI] [SepAPI]
    {x' y' z' : Hy State} (p : Prepared x z) (w : Fast.Works R)
    (p' : Prepared x' z') (g : Step x y) (g' : Step x' y') :
    Ball (b/100) (response (R param) y z - response (R param) y' z') := by
  refine (p.response_tight w g).diameter (p'.response_tight w g') ?_
  have h := (g.focus.pot_close.sub g'.focus.pot_close).mono
    (show b/100 ≤ 1 by darith [Setup.b_le])
  refine (h.sub (p.row_gain w p')).congr (.of_forall ?_)
  intro
  simp only [pot_response]
  abel

/-! ## Extracting negligible tests -/

omit [Pick] [Ready] in
lemma Dim.map [FiniteDimensional ℝ E] {f : HF E} {L : E → F}
    (g : IsLinearMap ℝ L) (h : Dim slab f) : Dim slab (L ∘ f) :=
  fun _ => (h _).map g

omit [Pick] [Ready] in
lemma Dim.follow [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : HF (CX E)} {L : HF (E →L[ℝ] F)} (g : Spot slab q 0 L) (h : Dim slab f) :
    Dim slab (fun y => playC (L y) (f y)) := by
  intro v
  toll [g.rate (show q ≤ 2 by unfold q; darith), h v]

omit [Pick] [Ready] in
lemma Reading.tt_complex [UIdx] [Load] {k : Charge} {x : State} {y : V 4}
    (r : Reading k x y) :
    playC (tt k y) (mapC Split.a (strobe x k y)) =
    playC (tt k y) (mapC Split.a (x.2 k y)) := by
  apply note_ext; intro d
  rw [note_play, note_play, note_map _ linear.Split.a, note_map _ linear.Split.a]
  exact r.tt_out d

omit [Pick] [Ready] in
lemma Reading.gauge_complex [UIdx] [Load] {k : Charge} {x : State} {y : V 4}
    (r : Reading k x y) :
    playC (gauge k y) (strobe x k y) = playC (gauge k y) (tones k y) := by
  apply note_ext; intro d
  rw [note_play, note_play]
  exact r.gauge_out d

variable [SymAPI]

section
variable [EngineAPI] [SepAPI]

namespace Prepared

variable (p : Prepared x z) (w : Fast.Works R) (g : Step x y)
include p w

lemma row_tt (k : Hy Charge) : Ev (Fast.PureTT k (row (R param) z k)) := by
  rcases any_pure k with ⟨_, m⟩|m
  · exact (p.effect w m).polarized
  · filter_upwards [row_zero w z m] with _ e
    rw [e]
    exact fun _ _ => play_zero _

include g

lemma row_dim (h : Valid k)
    (a : Dim slab (x.2 k - (response (R param) y z).2 k)) :
    Dim slab (row (R param) z k) := by
  have d := (a.map (mapC_lin linear.Split.a)).follow (h.price SymAPI.tt)
  refine d.eq (p.row_fine w k) ?_
  filter_upwards [p.row_tt w k, g.first.reading h, g.hard] with _ f r e u hu
  have rhs : mapC Split.a ((response (R param) y z).2 k u) =
      mapC Split.a (y.2 k u) - row (R param) z k u := by
    rfl
  beta_reduce
  rw [comp_apply, Pi.sub_apply, (mapC_lin linear.Split.a).map_sub, rhs, e]
  have n := linearRight playC_bi (tt k u)
  rw [n.map_sub, n.map_sub, (r u hu).tt_complex, f u hu, sub_sub_cancel]

lemma hard_exit (h : Valid k)
    (a : Dim slab (x.2 k - (response (R param) y z).2 k)) :
    Dim slab (x.2 k - y.2 k) ∧ Dim slab (test_cok z k) := by
  have d := p.row_dim w g h a
  constructor
  · refine (a.sub (d.map (mapC_lin liftA_lin))).congr (.of_forall ?_)
    intro
    change _ - (_ - (mapC liftA ∘ row (R param) z k)) - _ = _
    rw [sub_sub_eq_add_sub, add_sub_right_comm, add_sub_cancel_right]
  obtain ⟨s, m⟩ := h.hit
  rcases m.split with v|v
  · exact ((p.effect w v).reflects (d.rate 1)).rate 2
  · refine Dim.zero.congr ?_
    filter_upwards [shape k, v] with _ sh hv
    funext u
    rw [test_cok, sh.cok_mixed hv, Pi.zero_apply, Pi.zero_apply]
    exact ((linearLeft playC_bi _).map_zero).symm

end Prepared
end

omit [Pick] [Ready] [SymAPI] in
lemma Dim.untick [FiniteDimensional ℝ E] {f : HF (CX E)} (d : Dim slab f) :
    Dim slab (fun y => -(freq • rotC (f y))) := by
  intro v
  toll [freqSpot.rate (show q ≤ 2 by unfold q; darith), d (v+2)]

lemma Box.cmp_exit (b : Box x) (h : Valid k) (d : Dim slab (x.2 k - strobe x k)) :
    Dim slab (test_cmp x k) := by
  obtain ⟨s, m⟩ := h.hit
  have g := d.follow (h.price SymAPI.gauge)
  refine ((d.neg.add g).untick).eq (b.cmp_price m).fine ?_
  filter_upwards [b.reading h] with _ r u hu
  have n := linearRight playC_bi (gauge k u)
  have e : -(x.2 k u - strobe x k u) + playC (gauge k u) (x.2 k u-strobe x k u) =
      w^2 • rotC (test_cmp x k u) := by
    rw [n.map_sub, (r u hu).gauge_complex, ←n.map_sub, strobe_at]
    abel
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, e, rotC_lin.map_smul, rotC_rot]
  rw [freq, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ wpos.ne'), one_smul, neg_neg]

end Parametrix

/-!
# Updating the soft field

Apply retarded inversion to the soft equation with leading linear part
against the reference solution. The source contains both the nonlinear
terms from the expansion and the correction on prescribed history.

Together with strobing the hard field, this gives one `Step`, improving
the bounds to `Tight`. If the input *already* came from such a step,
we have finer source information. Indeed the borderline current:

* in the history correction, involves the given tones, which taper;
* at this input, involves (modulo smaller terms) only resonant beats
  aligned to the null-square current on each sheet.

So this time we get the improved speed variation from `SoftAPI`. This
is the last ingredient needed for the `Prepared` conditions on two-step
output (in turn enabling the feedback that corrects launch amplitudes).
-/

namespace Parametrix
open Broadcast Function
open Lines Rules
local infixl:65 " ⊹ " => stack

variable [Setup]

section
variable [UIdx] [Load]

def swell (x : State) := (gyre (pitch x) x).1

def send (x : State) : Fld Res :=
  -(bone base ⊹ swell x ⊹ scrap.1)

lemma full_soft (x : State) : (full x).1 = bone x.1 ⊹ swell x := by
  simp only [full, raw, stack, swell, Prod.fst_add, spine_soft]

lemma scrap_soft : scrap.1 = wrap (-badge) (bone base ⊹ swell seed) := by
  change wrap (-badge) (full seed).1 = _
  rw [full_soft]
  rfl

lemma soft_motion (x : State) (v : Fld Split) :
    (err x).1 - (bone v - send x) = bone (x.1 - (base + v)) := by
  simp only [bone_sub, bone_add, send, err, stack, Prod.fst_add, full_soft]
  abel

end

abbrev Desk := Fld Res →ₗ[ℝ] Fld Split

def renew [UIdx] [Load] (D : Desk) (x : State) : State :=
  (base ⊹ D (send x), strobe x)

omit [Setup] in
protected lemma Plot.neg {E : Type} [AddCommGroup E] [Module ℝ E] {x : Hy (ℝ → E)}
    (h : Plot x) : Plot (fun t => -(x t)) := by
  simpa only [zero_sub] using (Plot.const 0).sub h

protected lemma Plot.send [Pick] {x : Hy (ℝ → State)} (h : Plot x) :
    Plot (fun t => send (x t)) :=
  (((Plot.const _).join (h.gyre h.pitch).fst).join (Plot.const _)).neg

protected lemma Plot.renew [Pick] (D : Hy Desk) {x : Hy (ℝ → State)} (h : Plot x) :
    Plot (fun t => renew D (x t)) :=
  ((Plot.const _).join (h.send.linear (L := D) (.of_forall D.isLinear))).prod h.strobe

variable [Ready]

protected lemma Flock.send [SymAPI] {u : Hy (Par → State)} (h : Flock u) :
    Ev (Family (fun p => letI := data p; send (u p))) := by
  have y := (seed_flock.spine seed_flock.pitch).soft
  have g := flock_scrap.soft
  simp only [spine_soft, vary, seed] at y
  simp only [vary] at g
  unfold Parametrix.send stack swell
  exact filter_all _ =>
    (((¡y).add ¡((h.gyre h.pitch).soft)).add ¡g).neg

section
variable [Pick] {x y : Hy State}

lemma Box.send_past [SymAPI] (b : Box x) : Ev (past.EqOn (send x) 0) := by
  have h : Ev (past.EqOn (swell x) (swell seed)) :=
    (b.old.gyre b.pitch_past (b.loose.voice 0) (seed_box.loose.voice 0)).soft
  filter_upwards [h] with _ h
  intro z hz
  simp [send, stack, scrap_soft, wrap, badge_one hz, h hz]
  abel

/-! ## Source accounting

`Short` is a class whose output speed shift has the improved estimate:
quick terms and terms supported early. No quietness requirement on
its constituents.
-/

abbrev Rate (v : ℝ) (f : HF Res) := FogSource q v 1.98 f

def Short (f : HF Res) : Prop :=
  ∃ u v : HF Res, Ev (f = u + v) ∧ Rate 2.5 u ∧ Rate 2 v ∧ Ev (Taper crossing v)

variable {f g : HF Res} {v : ℝ}

omit [Ready] in
lemma Rate.congr (h : Rate v f) (e : Ev (f=g)) : Rate v g :=
  ⟨h.eFog.congr (e.mono (congrArg _)), h.fFog.congr (e.mono (congrArg _)),
    h.gFog.congr (e.mono (congrArg _)), h.hFog.congr (e.mono (congrArg _))⟩

lemma Rate.drop (h : Rate 2.5 f) : Rate 2 f := h.mono (by darith) le_rfl

lemma outerWrap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} {f : HF E} (h : Fog q d v 1.98 f) :
    Fog q d v 1.98 (wrap (-badge) f) := by
  simpa only [add_zero] using! h.bi_spot (reverse_bi biSMul) outer q0

lemma Rate.wrap (h : Rate v f) : Rate v (wrap (-badge) f) :=
  ⟨outerWrap h.eFog, outerWrap h.fFog, outerWrap h.gFog, outerWrap h.hFog⟩

namespace Short

omit [Ready] in
lemma quick (h : Rate 2.5 f) : Short f :=
  ⟨f, 0, .of_forall (add_zero _).symm, h, .zero, .of_forall (fun _ _ => rfl)⟩

omit [Ready] in
lemma early (h : Rate 2 f) (e : Ev (Taper crossing f)) : Short f :=
  ⟨0, f, .of_forall (zero_add _).symm, .zero, h, e⟩

lemma price (h : Short f) : Rate 2 f :=
  let ⟨_, _, l, h, i, _⟩ := h
  Rate.congr (h.drop.add i) (l.mono Eq.symm)

lemma join (h : Short f) (i : Short g) : Short (f ⊹ g) := by
  obtain ⟨_, _, l, a, b, c⟩ := h
  obtain ⟨_, _, m, u, v, t⟩ := i
  refine ⟨_, _, ?_, a.add u, b.add v, ?_⟩
  · filter_upwards [l, m] with _ l m
    beta_reduce at *
    rw [stack, l, m, add_add_add_comm]
  · exact filter_all _ => fun x hx => by rw [Pi.add_apply, (¡c) x hx, (¡t) x hx, add_zero]

protected lemma wrap (h : Short f) : Short (wrap (-badge) f) := by
  obtain ⟨_, _, l, a, b, c⟩ := h
  refine ⟨_, _, ?_, a.wrap, b.wrap, ?_⟩
  · filter_upwards [l] with _ l
    beta_reduce at *
    rw [l]
    exact funext fun _ => smul_add ..
  · exact filter_all _ => fun x hx => by rw [wrap, (¡c) x hx, smul_zero]

end Short

lemma short_base : Short (bone base) := by
  have p : 1.98 ≤ 1.99 - q := by unfold q; darith
  have c : Short (bone calm) :=
    .quick ((bone_source (weakVector given.calmEst.spot)).mono le_rfl p)
  have h (s) : Short (bone (haze s)) := by
    refine .early ((bone_source (haze_profile s)).mono le_rfl p) ?_
    filter_upwards [loaded] with _ L
    exact Taper.bone L.refFine (L.taperHaze s) (L.hazeFine s)
  simp only [base, Fintype.sum_bool, bone_add]
  exact c.join ((h _).join (h _))

lemma spray_price {h : HF Current} (a : Fog q 2 v 1.98 h) :
    Rate v (spray h) := by
  have j : Fog q 2 v 1.98 (spray h) := by
    simpa only [add_zero] using! a.bi_spot (reverse_bi drip_bi) refSpot q0
  refine ⟨?_, ?_, j.map linear.Res.G, j.map linear.Res.H⟩ <;>
    exact Fog.zero.congr (.of_forall (funext fun y => by simp only [comp_apply, spray, drip]; rfl))

lemma curl_price {h : HF (Frm (Two HP))} (a : Fog q 2 v 1.98 h) :
    Rate v (curl ∘ h) :=
  ⟨.zero, .zero, .zero, a.map (L := d₂) linear.d₂⟩

def froth [UIdx] [Load] (s : State) : Fld Res :=
  (curl ∘ grad (knot s).1) ⊹ (eddy s).1

omit [Ready] [Pick] in
lemma split_swell [UIdx] [Load] (s : State) :
    swell s = froth s ⊹ spray (rush s).1 := by
  simp only [swell, gyre, stack, Prod.fst_add, froth]
  rw [add_right_comm]
  rfl

lemma Box.froth_price (b : Box x) : Rate 2.5 (froth x) := by
  have g := grad_fog b.loose.knot_weight.soft
  have c := curl_price (v := 2.5) (g.mono (by push_cast; darith) (by push_cast; unfold q; darith))
  exact c.add (weakSource (b.loose.eddy_weight.soft.mono
    (by push_cast; darith) (by push_cast; darith)))

lemma rush_soft_price (b : Box x) : Fog q 2 2 1.98 (rush x).1 :=
  b.loose.rush_weight.soft.mono (by push_cast; darith) (by push_cast; darith)

lemma Box.swell_price (b : Box x) : Rate 2 (swell x) := by
  simp only [split_swell]
  exact b.froth_price.drop.add (spray_price (rush_soft_price b))

def trickle [Load] : Fld Current :=
  fun y => link (base y).a (kinetic (leg y) (base y).a)

lemma trickle_price : Fog q 2 2.5 1.98 trickle := by
  unfold trickle
  fog [base_profile.aFog, legSpot, q0]

lemma late_trickle : Ev (Taper crossing ((rush seed).1 - trickle)) := by
  filter_upwards [loaded] with _ L
  intro y hy
  simp only [Pi.sub_apply, rush, mix_soft, Pi.add_apply, comp_apply]
  have e : hum link (mapA Split.a seed) (lab seed) 0 y = 0 := by
    rw [hum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (mapA Split.a seed).2 i y = 0 from by
      change mapC Split.a (tones i y) = 0
      rw [L.taperTones i y hy, (mapC_lin linear.Split.a).map_zero]]
    exact (linearLeft (biC_bi link_bi) _).map_zero
  rw [e, Prod.fst_zero, add_zero]
  exact sub_self _

lemma short_spray : Short (spray (rush seed).1) := by
  have e := (rush_soft_price seed_box).sub (trickle_price.mono (by darith) le_rfl)
  refine ⟨_, _, ?_, spray_price trickle_price, spray_price e, ?_⟩
  · exact filter_all _ => by beta_reduce; rw [← spray_lin.map_add, add_sub_cancel]
  · filter_upwards [late_trickle] with _ h
    intro y hy
    beta_reduce at *
    rw [spray, h y hy]
    exact (linearRight drip_bi _).map_zero

lemma short_scrap : Short scrap.1 := by
  simp only [scrap_soft, split_swell]
  exact (short_base.join ((Short.quick seed_box.froth_price).join short_spray)).wrap

lemma Box.source_price (b : Box x) : Rate 2 (send x) :=
  ((short_base.price.add b.swell_price).add short_scrap.price).neg

lemma lead_neg {s : Bool} (h : Soft.Lead s f) : Soft.Lead s (-f) where
  profile := h.profile.neg
  slots := by
    filter_upwards [h.slots] with _ h
    intro y
    change -(f y).E = 0 ∧ -(f y).F = 0
    simp [h]
  aligned := by
    filter_upwards [h.aligned] with _ h
    intro y hy
    obtain ⟨r, e⟩ := h y hy
    exact ⟨-r, show -(f y).H = _ by rw [e, neg_smul]⟩

variable [SymAPI]

lemma Focus.source_directed (h : Focus x y) : Soft.Directed (send y) := by
  have j := spray_price (v := 2.5)
    (h.current_gap.soft.mono (by push_cast; darith) (by push_cast; darith))
  change Rate _ (spray ((rush y).1 - (reson x).1)) at j
  obtain ⟨a, d, l, u, v, t⟩ := (short_base.join (Short.quick (h.tight.froth_price.add j))).join short_scrap
  refine ⟨_, _, _, _, ?_, u.neg, v.neg, ?_, lead_neg (h.input.side_lead _), lead_neg (h.input.side_lead _)⟩
  · filter_upwards [l] with _ l
    simp only [stack, spray_lin.map_sub, spray_pair] at l
    simp only [send, stack, split_swell]
    rw [← neg_add, ← l]
    abel
  · filter_upwards [t] with _ t
    intro z _ hz
    exact neg_eq_zero.mpr (t z hz)

lemma Box.send_quiet (b : Box x) : Ev (Quiet (send x)) :=
  quiet_past (b.source_price.all qpos).fine b.send_past

end

/-! ## Taking a step -/

variable [SymAPI] {D : Soft.Solver}

protected lemma Flock.renew (w : Soft.Works D) {u : Hy (Par → State)}
    (h : Flock u) (b : ∀ [Pick], Box (u param)) :
    Flock (fun p => letI := data p; renew (D p) (u p)) := by
  have q : Ev (∀ p, letI := data p; Quiet (send (u p))) := all_pick (b.send_quiet)
  refine ⟨?_, h.strobe⟩
  exact filter_all _ => (¡rack).base_family.add ((¡w.family) _ ¡h.send ¡q)

variable [Pick] {x y : Hy State}

namespace Box

variable (b : Box x) (w : Soft.Works D)
include b w

lemma soft_price : FogVector q 2 1.95 (D param (send x)) :=
  w.softens b.send_quiet b.send_past b.source_price

lemma soft_past : Ev (past.EqOn (D param (send x)) 0) :=
  filter_all _ => ((¡w.solves) _ ¡b.send_quiet).2.2 ¡b.send_past

lemma step [EngineAPI] [SepAPI] : Step x (renew (D param) x) := by
  refine Step.make b ((base_profile.mono le_rfl (by darith)).add (b.soft_price w)) ?_
  filter_upwards [b.soft_past w] with _ h
  intro z hz
  simp only [stack, Pi.add_apply, h hz, Pi.zero_apply, add_zero]

end Box

/-! ## Speed shift -/

variable {m : ℝ} {u : Hy (V 4)}

lemma shift_calm (s : Bool) (hu : RayCore u) :
    Size 2.8 (Soft.shift s calm u) := by
  have f : FogVector q 2.8 1.99 calm := weakVector given.calmEst.spot
  refine ((drift_fog f s).delta q0 q1 (by push_cast; darith) (by unfold q; darith) s hu).congr ?_
  filter_upwards [loaded, hu.middle.1] with _ L h
  simp only [drift, Soft.shift, L.calmCenter s _ h.1 (transverse_middle _), map_zero, sub_zero]

lemma shift_haze (s t : Bool) (hu : RayCore u) (ht : Ev (Window m (u 0))) :
    Size (2+m) (Soft.shift s (haze t) u) := by
  rcases window_split ht with rfl | ⟨_, h⟩
  · have f : FogVector q 2 2 (haze t) :=
      ⟨(given.hazeI t).fog, (given.hazeU t).fog, (given.hazeB t).fog, (given.hazeA t).fog⟩
    exact ((drift_fog f s).spot q0 q1 (by push_cast; darith) (by darith)).val
      (filter_all _ => ((¡loaded).slab_chart s u).mpr (¡hu.1).1)
  · refine Size.zero.congr ?_
    filter_upwards [loaded, h] with _ L h
    have a : crossing ≤ chart s u 0 := by
      rw [(L.ray s).time]
      exact (le_add_of_nonneg_right (wppos (b/3)).le).trans h
    rw [Soft.shift, L.taperHaze _ _ a, linear.Split.e.map_zero, map_zero]

lemma shift_base (s : Bool) (hu : RayCore u) (ht : Ev (Window m (u 0))) :
    Size (2+m) (Soft.shift s base u) := by
  have p : 2+m ≤ 2.8 := by
    rcases window_split ht with rfl | ⟨rfl, _⟩ <;> darith [Setup.b_le]
  simp only [Soft.shift, base, Fintype.sum_bool, Pi.add_apply, linear.Split.e.map_add, map_add]
  exact ((shift_calm s hu).mono p).add ((shift_haze s true hu ht).add (shift_haze s false hu ht))

lemma Focus.track (w : Soft.Works D) (h : Focus x y) : Tracking (renew (D param) y) := by
  intro s m u hu ht
  have p : Size (2+m)
      (Soft.shift s (D param (send y)) u - Soft.shift s (D param (send y)) (middleRay u)) := by
    rcases window_split ht with rfl | ⟨rfl, l⟩
    · exact (drift_fog (h.tight.soft_price w) s).delta q0 q1 (by push_cast; darith)
        (by unfold q; darith) s hu
    · exact w.variation h.tight.send_quiet h.tight.send_past h.source_directed s hu l
  refine (p.neg.sub (shift_base s hu ht)).congr (.of_forall ?_)
  intro _
  simp only [Soft.shift, renew, slip, stack, Pi.add_apply, heart, comp_apply, drift,
    linear.Split.e.map_add, map_add]
  abel

lemma Step.prepared [EngineAPI] [SepAPI] (w : Soft.Works D) (p : Step x y) :
    Prepared x (renew (D param) y) :=
  ⟨p.detail (p.last.step w), p.focus.track w⟩

/-! ## Soft residual test at an approximate fixed point -/

section
omit [Setup] [Pick] [Ready] [SymAPI]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Still (s : Set (V 4)) (f : Fld E) := Fine f ∧ s.EqOn f 0

namespace Still
open scoped PolyFamily
variable {s : Set (V 4)} {f g : Fld E} {v : Fld F}

lemma add (h : Still s f) (i : Still s g) : Still s (f+g) :=
  ⟨h.1.add i.1, fun x hx => by simp [h.2 hx, i.2 hx]⟩

lemma sub (h : Still s f) (i : Still s g) : Still s (f-g) :=
  ⟨h.1.sub i.1, fun x hx => by simp [h.2 hx, i.2 hx]⟩

lemma pair (h : Still s f) (i : Still s v) : Still s (fun x => (f x, v x)) :=
  ⟨h.1.pair i.1, fun _ hx => Prod.ext (h.2 hx) (i.2 hx)⟩

lemma map [FiniteDimensional ℝ E] {L : E → F} (l : IsLinearMap ℝ L)
    (h : Still s f) : Still s (L ∘ f) :=
  ⟨h.1.map (L := L) l, fun _ hx => by rw [comp_apply, h.2 hx, Pi.zero_apply, l.map_zero]; rfl⟩

lemma jet [Setup] [UIdx] (l : Start s) (h : Still s f) : Still s (parts f) :=
  ⟨h.1.parts, fun _ hx => (l.eq_parts h.1 .zero h.2 hx).trans (funext fun _ => pd_zero)⟩

lemma low_smooth : ContDiff ℝ ∞ (fun x : Split × Split => low₁ x.1 x.2) := by
  poly_fam

protected lemma linT [Setup] [UIdx] {u v : Fld Split} (l : Start s)
    (i : Fine u) (h : Still s v) : Still s (linT u v) := by
  have a : Still s (fun x => ell₁ (u x) (v x)) := by
    refine ⟨i.bi bi.ell₁ h.1, fun x hx => ?_⟩
    simp only [h.2 hx, Pi.zero_apply, (linearRight bi.ell₁ _).map_zero]
  have r : Still s (fun x => low₁ (u x) (v x)) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have p := (i.pair h.1).post (fun _ => low_smooth.contDiffAt)
      simp only [Function.comp_def] at p
      exact p
    simp only [h.2 hx, Pi.zero_apply, (linear.low₁ _).map_zero]
  have x := (h.map linear.Split.I).jet l
  have y := (h.map linear.Split.U).jet l
  have z := (h.map linear.Split.b).jet l
  have p := ((x.pair (y.pair (z.pair (a.jet l)))).map strikeD_lin).add r
  unfold Tube.linT
  simp only [dHigh_strike, comp_def]
  simp only [comp_def] at p
  exact p

end Still
end

lemma Box.returned_quiet (b : Box x) (w : Soft.Works D) :
    Ev (Quiet (linT refSol (D param (send x)) - send x)) := by
  have h : Ev (Still past (linT refSol (D param (send x)) - send x)) :=
    filter_all _ =>
      (Still.linT (¡sound).startPast ¡ref_fine
        ⟨¡((b.soft_price w).all qpos).fine, ¡(b.soft_past w)⟩).sub
        ⟨¡(b.source_price.all qpos).fine, ¡b.send_past⟩
  exact quiet_past (h.mono And.left) (h.mono And.right)

lemma Box.soft_exit [ReductionAPI] (b : Box x) (w : Soft.Works D)
    (d : Dim slab (x.1 - (renew (D param) x).1)) :
    Dim slab (project frame (err x).1) := by
  have e : Ev (Quiet (err x).1) := quiet_past b.err.env.soft.fine b.err_past.soft
  have r := b.returned_quiet w
  refine ReductionAPI.projected_negl e r ?_
    (filter_all _ => ((¡w.solves) _ ¡b.send_quiet).2.1.projected)
  refine Dim.eq ((bone_ghost (d.rate 1)).rate 2)
    (filter_all _ => (¡e).toFine.sub (¡r).toFine) ?_
  filter_upwards [loaded, ((b.soft_price w).all qpos).fine] with _ L h
  intro y hy
  simp only [renew, stack, ← soft_motion, Pi.sub_apply, bone_eq L h hy]

end Parametrix

/-!
# The all-orders parametrix

Iterate the feedback map P:

* renew, renew again;
* keep the first output, except correct its hard potential
  by the retarded response to residual signal at the second output.

This has output diameter better than one in our scaled estimates
on the unit ball. Along any state-space line P is polynomial of
standard degree (why we took total linear extensions). So it also
contracts differences, by ordinary polynomial interpolation!

Iterating and diagonalizing hence gives arbitrary-order approximate
fixed points as one internal family. This makes the projected
tests negligible (including the kinetic signal, since its response
is negligible). Recovery then gives negligible full residual.
-/

namespace Parametrix
open scoped Ultra.Plateau.Tac
open Broadcast Function

section

open Polynomial Filter

variable {E : Type} [AddCommGroup E] [Module ℝ E]

private def basis (n : ℕ) : ℕ → ℝ[X] := Lagrange.basis (Finset.range n) Nat.cast

private lemma recoup (p : ℝ[X]) (n : ℕ) (h : p.natDegree < n) (t : ℝ) :
    p.eval t = ∑ i ∈ Finset.range n, (basis n i).eval t * p.eval (i : ℝ) := by
  have d : p.degree < (Finset.range n).card :=
    lt_of_le_of_lt degree_le_natDegree (by rw [Finset.card_range]; exact_mod_cast h)
  have e := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate Nat.cast_injective.injOn d)
  simpa [Lagrange.interpolate, eval_finsetSum, basis, mul_comm] using e

private lemma Plot.interpolate {f : Hy (ℝ → E)} (h : Plot @f) :
    ∀ᶠ n : ℕ in atTop,
      Ev (∀ t, f t = ∑ i ∈ Finset.range n, (basis n i).eval t • f i) := by
  induction h with
  | term p c =>
    filter_upwards [eventually_gt_atTop p.natDegree] with n hn
    refine .of_forall (fun t => ?_)
    simp only [smul_smul, ← Finset.sum_smul, ← recoup p n hn t]
  | add _ _ a b =>
    filter_upwards [a, b] with n a b
    filter_upwards [a, b] with _ a b t
    simp only [smul_add, Finset.sum_add_distrib, ← a, ← b]
  | congr _ e a =>
    filter_upwards [a] with n a
    filter_upwards [a, e] with _ a e
    rwa [← e]

private lemma varyCost [Setup] {a : ℝ} (ha : 0 ≤ a) {t : Hy ℝ} (ht : Size a t) (p : ℝ[X]) :
    Size a (p.eval t - p.eval 0) := by
  induction p using Polynomial.induction_on with
  | C => simp only [eval_C, sub_self]; exact Size.zero
  | add p q hp hq =>
    simp only [eval_add, add_sub_add_comm]
    exact hp.add hq
  | monomial n c h =>
    let p := C c * X^n
    simp only [pow_succ, ← mul_assoc]
    change Size a ((p*X).eval t - (p*X).eval 0)
    have h' : Size 0 (p.eval t) :=
      ((h.mono ha).add (Size.const (p.eval 0))).congr (.of_forall (sub_add_cancel ..))
    simpa only [eval_mul, eval_X, mul_zero, sub_zero, zero_add] using h'.product ht

lemma Plot.shift [Setup] {f : Hy (ℝ → E)} (h : Plot f)
    {a : ℝ} (ha : 0 ≤ a) {t : Hy ℝ} (ht : Size a t) :
    ∃ (s : Finset ℕ) (coeff : ℕ → Hy ℝ),
      (∀ i, Size a (coeff i)) ∧
        Ev (f t - f 0 = ∑ i ∈ s, coeff i • f i) := by
  obtain ⟨n, l⟩ := h.interpolate.exists
  refine ⟨Finset.range n, _, fun i => varyCost ha ht (basis n i), ?_⟩
  filter_upwards [l] with _ l
  simp only [sub_smul, Finset.sum_sub_distrib, ← l]

end

/-! ## Interpolation estimate in the filtered ball -/

variable [Setup]

section
open scoped RealArith
variable [Ready] [Pick]
variable {x y : Hy State} {a t : ℝ}

namespace Ball

lemma mono (h : Ball t x) (l : a ≤ t) : Ball a x :=
  Table.mono h (by rarith [l]) (by rarith [l]) l

omit [Ready] in
lemma congr (h : Ball t x) (e : Ev (x=y)) : Ball t y :=
  Table.congr h (e.mono (congrArg _)) (e.mono (congrArg _))

omit [Ready] in
lemma zero : Ball t 0 := Table.zero
lemma add (h : Ball t x) (i : Ball t y) : Ball t (x+y) := Table.add h i
lemma sub (h : Ball t x) (i : Ball t y) : Ball t (x-y) := Table.sub h i

lemma scale (h : Ball t x) {c : Hy ℝ} (i : Size a c) : Ball (t+a) (c • x) :=
  (Table.scale h i).mono (by rarith) (by rarith) le_rfl

lemma sum (s : Finset ℕ) (z : ℕ → Hy State) (h : ∀ i, Ball t (z i)) :
    Ball t (∑ i ∈ s, z i) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end Ball

omit [Ready] in
lemma ball_iff : Ball 0 x ↔ Loose x := by simp [Ball, Loose]

omit [Ready] in
lemma Box.ball (h : Box x) : Ball 0 x := ball_iff.mpr h.loose

def apart (x y : State) := x-y

lemma Box.diff (h : Box x) (i : Box y) : Ball 0 (apart x y) := h.ball.sub i.ball

lemma Plot.small {f : Hy (ℝ → State)} (h : Plot f) (ha : 0 ≤ a)
    (p : ∀ r : ℝ, Ball t (f r - f 0)) :
    Ball (t+a) (f (w^a) - f 0) := by
  obtain ⟨s, c, b, e⟩ := (h.sub (Plot.const (f 0))).shift ha (Size.wp a)
  simp only [sub_self, sub_zero] at e
  exact (Ball.sum s _ (fun i => (p i).scale (b i))).congr (e.mono Eq.symm)

def path [UIdx] (a : ℝ) (x y : State) (r : ℝ) :=
  y + r • (w^(-a) • (x-y))

lemma Box.line (h : Box x) (i : Box y) (d : Ball a (apart x y)) (r : ℝ) :
    Box (path a x y r) := by
  have v := ((d.scale (Size.wp (-a))).scale (Size.const r)).mono
    (show 0 ≤ _ by rarith)
  refine ⟨ball_iff.mp (i.ball.add v), ⟨?_, ?_⟩⟩
  · filter_upwards [h.old.soft, i.old.soft] with _ h i
    intro z hz
    simp [path, h hz, i hz]
  · filter_upwards [h.old.hard, i.old.hard] with _ h i
    intro k z hz
    simp [path, h k hz, i k hz]

structure Bounce (t : ℝ) (M : Hy (State → State)) : Prop where
  plot {v : Hy (ℝ → State)} : Plot v → Plot (fun r => M (v r))
  diameter {x y : Hy State} : Box x → Box y → Ball t (apart (M x) (M y))

lemma Bounce.lip {M : Hy (State → State)} (p : Bounce t M)
    (h : Box x) (i : Box y) (ha : 0 ≤ a) (d : Ball a (apart x y)) :
    Ball (t+a) (apart (M x) (M y)) := by
  have l := h.line i d
  have q : Plot (path a x y) := Plot.line _ _
  refine ((p.plot q).small ha (fun r => p.diameter (l r) (l 0))).congr (.of_forall ?_)
  intro _
  simp [apart, path, smul_smul, ← Real.rpow_add wpos]

/-! ## All-orders proximity -/

def NearAll (x : Hy State) : Prop := ∀ a, Ball a x

lemma Bounce.near {M : Hy (State → State)} (p : Bounce 0 M)
    (h : Box x) (i : Box y) (d : NearAll (apart x y)) :
    NearAll (apart (M x) (M y)) :=
  fun a => (p.lip h i (le_max_left 0 a) (d _)).mono (by rw [zero_add]; exact le_max_right ..)

namespace NearAll

lemma env (d : NearAll x) (a : ℝ) : Envelope a x.1 x.2 :=
  Table.envelope (d a) (by darith) (by darith) le_rfl

lemma soft (d : NearAll x) : Dim slab x.1 :=
  Ghost.rate (fun a => (d.env a).soft) 2

lemma hard (d : NearAll x) (k : Hy Charge) : Dim slab (x.2 k) :=
  Ghost.rate (fun a => (d.env a).hard k) 2

open Rules

lemma make (f : Fair x.2) (s : Dim slab x.1)
    (h : ∀ k : Hy Charge, Valid k → Dim slab (x.2 k)) : NearAll x := by
  have c (t) : Chime q t x.2 := by
    refine chime_hit f (fun u k j => Speck.ghost q0 (h k j.valid) ?_ t)
    exact filter_all _ => carried_iff.mp ¡(f.carried k) u ¡j.active
  exact fun _ => ⟨f, weakVector (s.rate q _), (c _).map linear.Split.I,
    (c _).map linear.Split.U, (c _).map linear.Split.b, (c _).map linear.Split.a⟩

end NearAll

end

/-! ## Saturating the estimates -/

section
variable {U : Type}
variable (k : Hy (U → Par)) (x : Hy (U → State))

lemma plateau_little :
    Plateau (fun z : Hy U => LittleRange (x z).2) := by
  have e (p q : Hy ℝ) : p ≺ q ↔ ∀ n : ℕ, ¬ Ev (|q| ≤ ((n:ℝ)+1)*|p|) := by
    refine ⟨fun h _ i => h ⟨_, by positivity, i⟩, ?_⟩
    rintro h ⟨C, _, i⟩
    obtain ⟨n, l⟩ := exists_nat_gt C
    exact h n (i.mono fun i => i.trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
  simp only [LittleRange, e]
  change Plateau _
  plateau

lemma plateau_fair :
    Plateau (fun z : Hy U => letI := Pick.mk (k z); Fair (x z).2) := by
  plateau [plateau_little]

lemma plateau_table {a b c : ℝ} :
    Plateau (fun z : Hy U => letI := Pick.mk (k z); Table a b c (x z).1 (x z).2) := by
  plateau [plateau_fair, plateau_speck, plateau_fogVector]

lemma plateau_box :
    Plateau (fun z : Hy U => letI := Pick.mk (k z); Box (x z)) := by
  plateau [plateau_table]

lemma plateau_ball {a : ℝ} :
    Plateau (fun z : Hy U => letI := Pick.mk (k z); Ball a (x z)) :=
  plateau_table k x

end

/-! ## Fixed point -/

abbrev FamilyState := Hy (Par → State)

structure Club (v : FamilyState) : Prop where
  flock : Flock v
  box [Pick] : Box (v param)

lemma plateau_club : Plateau Club := by
  let p (x : FamilyState) :=
    Flock x ∧ ∀ k : Hy Par, letI := Pick.mk k; Box (x param)
  have h : Plateau p := by plateau [plateau_box]
  refine h.congr fun x => ⟨fun i => ⟨i.1, ?_⟩, fun i => ⟨i.flock, ?_⟩⟩
  · exact i.2 param
  · intro k
    let := Pick.mk k
    exact i.box

section
variable (T : Hy (Par → State → State))

def Defect (a : ℝ) (x : FamilyState) :=
  ∀ k : Hy Par, letI := Pick.mk k; Ball a (apart (x k) (T k (x k)))

lemma plateau_defect (a) : Plateau (Defect T a) := by
  plateau [plateau_ball]

lemma fixed [Ready] {d : ℝ} (hd : 0 < d)
    (send : ∀ x : FamilyState, Club x → Club (fun p => T p (x p)))
    (bounce : ∀ [Pick], Bounce d (T param)) :
    ∃ x : FamilyState, Club x ∧ ∀ [Pick], NearAll (apart (x param) (T param (x param))) := by
  have iter (n : ℕ) : ∃ x : FamilyState, Club x ∧ Defect T (d*n) x := by
    induction n with
    | zero =>
      have h : Club (vary seed) := ⟨seed_flock, seed_box⟩
      rw [Nat.cast_zero, mul_zero]
      refine ⟨_, h, fun k => ?_⟩
      let := Pick.mk k
      exact h.box.diff (send _ h).box
    | succ n ih =>
      obtain ⟨x, h, i⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, add_comm]
      refine ⟨_, send _ h, fun k => ?_⟩
      let := Pick.mk k
      exact bounce.lip h.box (send _ h).box (by positivity) (i k)
  obtain ⟨x, h⟩ := Plateau.diag
    (fun n => plateau_club.and (plateau_defect T (d*n))) (fun n => by
      obtain ⟨y, h, i⟩ := iter n
      refine ⟨y, fun m l => ⟨h, fun k => ?_⟩⟩
      let := Pick.mk k
      exact (i k).mono (mul_le_mul_of_nonneg_left (by exact_mod_cast l) hd.le))
  refine ⟨_, (h 0).1, fun a => ?_⟩
  obtain ⟨n, l⟩ := exists_nat_gt (a/d)
  exact ((h n).2 param).mono ((div_lt_iff₀' hd).mp l).le

end

/-! ## Application to P -/

def cycle [UIdx] [Load] (D : Desk) (R : RowMap) (x : State) :=
  response R (renew D x) (renew D (renew D x))

variable [Ready] [SymAPI] [EngineAPI] [SepAPI]
variable {D : Soft.Solver} {R : Fast.Solver}
variable (d : Soft.Works D) (r : Fast.Works R)

include d

protected lemma Club.renew {x : FamilyState} (h : Club x) :
    Club (fun p => letI := data p; renew (D p) (x p)) :=
  ⟨h.flock.renew d h.box, (h.box.step d).last.toBox⟩

lemma renew_bounce [Pick] : Bounce 0 (renew (D param)) where
  plot h := h.renew _
  diameter h i := (h.step d).last.diff (i.step d).last.toBox

include r

protected lemma Club.cycle {x : FamilyState} (h : Club x) :
    Club (fun p => letI := data p; cycle (D p) (R p) (x p)) where
  flock := (h.renew d).flock.response r ((h.renew d).renew d).flock
  box :=
    let s := h.box.step d
    ((s.prepared d).response_tight r s).toBox

section
variable [Pick]
local notation "C" => renew (D param)
local notation "P" => cycle (D param) (R param)

lemma cycle_bounce : Bounce (b/100) P where
  plot h := (h.renew _).response _ ((h.renew _).renew _)
  diameter h i :=
    let s := h.step d
    let t := i.step d
    (s.prepared d).diameter r (t.prepared d) s t

variable {x : Hy State} (h : Box x) (e : NearAll (apart x (cycle (D param) (R param) x)))
include h e

lemma hard_result (k : Hy Charge) (g : Valid k) :
    Dim slab (x.2 k - (C x).2 k) ∧ Dim slab (test_cok (C (C x)) k) :=
  let s := h.step d
  (s.prepared d).hard_exit r s g (e.hard k)

lemma renew_fixed : NearAll (apart x (C x)) := by
  refine NearAll.make (Table.toFair (h.diff (h.step d).last.toBox))
    ?_ (fun k g => (hard_result d r h e k g).1)
  refine e.soft.congr (.of_forall ?_)
  intro _
  simp only [apart, cycle, response, office, Prod.fst_sub, sub_zero]

lemma pad_result [ReductionAPI] [RA] : Pad (dressed (C (C x))) := by
  have s := h.step d
  have p := s.prepared d
  have hy := s.last.toBox
  have hz := p.tight.toBox
  have m := renew_bounce d
  have n := m.near hy hz (m.near h hy (renew_fixed d r h e))
  apply hz.pad p.layers
  exact ⟨hz.soft_exit d n.soft, fun k g => hz.cmp_exit g (n.hard k),
    fun k g => (hard_result d r h e k g).2⟩

end

lemma solution [ReductionAPI] [RA] :
    ∃ u : Hy (Par → Fld Split), Ev (Family u) ∧ ∀ [Pick], Pad (u param) := by
  obtain ⟨x, h, e⟩ := fixed (fun p => letI := data p; cycle (D p) (R p))
    (div_pos Setup.b_pos (by darith : (0:ℝ) < 100))
    (fun _ h => h.cycle d r) (cycle_bounce d r)
  have z := (h.renew d).renew d
  exact ⟨_, z.flock.dressed z.box, pad_result d r h.box e⟩

end Parametrix

/-- Approximate solution theorem (`Station`). -/
theorem station
    [SepAPI] [SymAPI] [EngineAPI] [ReductionAPI] [RA] [SoftAPI] [FastAPI] :
    Station where
  find_pad := by
    intro _ _
    obtain ⟨_, d⟩ := SoftAPI.solve
    obtain ⟨_, r⟩ := FastAPI.solve
    exact Parametrix.solution d r

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tube.station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
