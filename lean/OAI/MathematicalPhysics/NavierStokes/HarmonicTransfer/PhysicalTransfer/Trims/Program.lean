module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Trims.AlignmentTrimming
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Kick.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.Theory
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Align.Theorem
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Assembly.Playback
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.TwoSiteInterpolation

/-!
# Issuing the trims

The two windows are particular cases of CW playback:
registration is one minus window, placement one plus window
(with main slot paused). We can thus keep their postmaps
as in CW.

This constructs the kit before seeing any user prescription.
After choosing a commission containing these trims, and solving the
Col problem, we apply the playback contracts to obtain the exact
alignment from the kit.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Trims

open Analysis.AsymptoticField Set Metric TwoRegionControl Program Return Transfer Assembly
open Real (exp)
open scoped FastCol FastVJet

section

variable [Scale] [p : Params]

/-!
## Trimming motors

We employ the placement and entry machine from CW, including
their tiny actuators and the recoding map.

Compared with CW's usual placement-registration, we need a
different net diagonal. Hence use the variant with adjustable
last saddle. Then relabel by final position.
-/

/-- Ideal alignment. Label each journey by its position (after
registration) in arrival units. The placement and entry trajectories
must dovetail via `B`, giving exact inverse return as prescribed. -/
def Route (B : ReturnData) (place enter : Wind) : Prop :=
  ∃ F G, Align.Roads place labels (fee 304) F ∧
    Align.Roads enter labels (fee 304) G ∧
    ∀ x ∈ labels, F 0 x = goal x ∧ G 0 x ∈ coveBall ∧ B (G 0 x) = F 1 x ∧ G 1 x = x

section

open Align

abbrev ratio := Nscl / Rc

lemma ratio_pos : 0 < ratio := div_pos Slot.Nscl_pos Slot.Rc_pos

/-- Move from final label to old packed label. -/
def start : AsymptoticVector3 →L[𝓡] AsymptoticVector3 := Nscl⁻¹ • Align.dilate ratio⁻¹

lemma start_goal (x) : start x = goal x := by
  have a : Nscl⁻¹ * ratio = Rc⁻¹ := inv_mul_cancel_left₀ Slot.Nscl_pos.ne' _
  have b : Nscl⁻¹ * ratio⁻¹ ^ 2 = Rc ^ 2 / Nscl ^ 3 := by
    rw [ratio, inv_div, div_pow, ← div_eq_inv_mul, div_div, ← pow_succ]
  rw [start, smul_apply, dilate_apply, inv_inv, smul_add, smul_smul, a, ← map_smul,
    smul_eq_mul, ← mul_assoc, b, vertical_apply]
  ext i
  fin_cases i <;> simp [goal, plane]

lemma finish (x) : dilate ratio (Nscl • start x) = x := by
  rw [start, smul_apply, smul_inv_smul₀ Slot.Nscl_pos.ne']
  simpa only [inv_inv] using dilate_close (inv_ne_zero ratio_pos.ne') x

variable [FarApart]

lemma start_small (x) : ‖start x‖ ≤ ‖x‖ := by
  rw [start, smul_apply]
  trop [dilate_norm ratio⁻¹]

lemma start_maps : MapsTo start labels packed := by
  intro x hx
  rw [labels, mem_closedBall_zero_iff] at hx
  rw [packed, mem_closedBall_zero_iff]
  trop [start_small x, hx]

lemma relabel {v F : Wind} {A} (h : Roads v packed A F) :
    Roads v labels A (fun t x => F t (start x)) where
  ni := h.ni.comp (NearlyInternalOn.id.fst.prod (RegularOn.id.snd.clm start).ni)
    (fun _ hx => ⟨hx.1, start_maps hx.2⟩)
  reg t ht := (h.reg t ht).comp (RegularOn.id.clm start) start_maps
  traj _ hx := h.traj _ (start_maps hx)
  jet t ht x hx := by
    refine (h.jet t ht _ (start_maps hx)).comp_linear start ?_
    intro y hy
    rw [mem_closedBall_zero_iff] at hy ⊢
    exact (start_small y).trans hy
  norm_le t ht _ hx := h.norm_le t ht _ (start_maps hx)

end

lemma motors [FarApart] {l : Shore} (hl : l.Good) :
    ∃ (f : ReturnData → Anchor) (v w : Anchor → Wind), Recodes f l ∧
      Control v (e 183) ∧ Control w (e 183) ∧
      ∀ B, Cove l B → Route B (v (f B)) (w (f B)) := by
  obtain ⟨m, hm⟩ := Align.machine_stretch hl ratio_pos (by trop []) (by trop [])
  refine ⟨_, _, _, hm.recodes, control_placing hm, control_entry hm, ?_⟩
  intro B hB
  obtain ⟨F, G, hF, hG, e⟩ := (hm.success hB).travel
  refine ⟨_, _, relabel hF, relabel hG, ?_⟩
  intro x hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := e _ (start_maps hx)
  exact ⟨h₁.trans (start_goal _), h₂, h₃, h₄.trans (finish _)⟩

/-! ## Attaching the trims

Suppose clips for the two windows, giving alignment through a
particular diagnosis. Then we can actually splice motions for the
windows onto the diagnosis, relabeled, and get a `Passage`.
-/

abbrev cost := fee 316

def Loc (I : Set 𝓡) (F : Wind) : Prop :=
  ∀ t ∈ I, ∀ x ∈ labels, ‖F t x‖ ≤ ‖rSide‖

/-- A trip in one frame. -/
def StagePath (v : Wind) (a z : 𝓡) (f g : Frame) : Prop :=
  a ≤ z ∧ ∃ F, Rides (Icc a z) labels cost v F ∧ Loc (Icc a z) F ∧
    EqOn (F a) f labels ∧ EqOn (F z) g labels

lemma StagePath.join {v a b c f g k} (h : StagePath v a b f g) (h' : StagePath v b c g k) :
    StagePath v a c f k := by
  obtain ⟨ab, F, hF, lF, sF, eF⟩ := h
  obtain ⟨bc, G, hG, lG, sG, eG⟩ := h'
  obtain ⟨H, hH, left, right⟩ := hF.glue hG open_labels (eF.trans sG.symm)
  refine ⟨ab.trans bc, H, hH, ?_, (left a ab).trans sF, (right c bc).trans eG⟩
  intro t ht x hx
  rcases le_total t b with h | h
  · rw [left _ h hx]
    exact lF _ ⟨ht.1, h⟩ x hx
  · rw [right _ h hx]
    exact lG _ ⟨h, ht.2⟩ x hx

variable [FarApart]

/-- Extend the old diagnosis. Think of `k x` as the position entering
the registration window for final label `x`. We just need the two
paths in their respective frames abutting this relabeled diagnosis. -/
lemma splice {l v w c} (d : Diagnoses (fee 266) l v w c) {k}
    (hm : MapsTo k labels coveBall)
    (hr : RegularOn k labels) (hj : Affordable labels (fee 304) k)
    (place : StagePath v tPlace tBack (ofSide ∘ goal) (c.parent tBack ∘ k))
    (enter : StagePath w tEnter 0.021 (c.child tEnter ∘ k) (fun x => rSide • x)) :
    ∃ c, Passage v w c := by
  have p : StagePath v tBack 1 (c.parent tBack ∘ k) (c.parent 1 ∘ k) :=
    ⟨watch.back_one.le, _,
      d.parent.relabel hm hr hj (by trop []) (by trop []) (by trop []),
      (fun t ht _ hx => d.parent_loc t ht _ (hm hx)),
      (fun _ _ => rfl), fun _ _ => rfl⟩
  have q : StagePath w 0 tEnter (c.child 0 ∘ k) (c.child tEnter ∘ k) :=
    ⟨enter_pos.le, _, d.child.relabel hm hr hj (by trop []) (by trop []) (by trop []),
      (fun t ht _ hx => d.child_loc t ht _ (hm hx)),
      (fun _ _ => rfl), fun _ _ => rfl⟩
  obtain ⟨-, F, pf, lf, sf, ef⟩ := place.join p
  obtain ⟨-, G, pg, lg, sg, eg⟩ := q.join enter
  refine ⟨⟨F, G⟩, pf, pg, lf, lg, ?_, fun x hx => eg hx, ?_⟩
  · intro x hx
    change F 1 x = _ • G 0 x
    rw [ef hx, sg hx]
    exact d.issue _ (hm hx)
  · intro x hx
    change toSide (F tPlace x) = _
    rw [sf hx, Function.comp_apply, to_of]

/-! ### Play the trimmed windows -/

/-- Through a clip, following a given road up to postmap. -/
lemma crossing {v F} (h : Align.Roads v labels (fee 304) F)
    {a z w} (k : Core a z v w (e 181))
    {f g} (hf : EqOn (F 0) f labels) (hg : EqOn (F 1) g labels) :
    ∃ p : Bridge (single w) labels nook a z f g, p.Cost (fee 310) := by
  let q := drive h hf hg
  exact ⟨_, k.play_cost (p := q) h.jet (by trop []) (by trop [])⟩

lemma charge : Charge (fee 310) cost := ⟨by trop [], by trop []⟩

variable [Capacity] [HarmCol]

lemma rest {u : Wave degree} (hu : Active tEnter tUnpack u (e 140)) :
    ∃ p : Bridge (single (localWind 0 u)) labels nook tUnpack 0.021 id id,
      p.Cost (fee 310) := by
  refine ⟨.still (by norm_num [tUnpack]) .id ?_ ?_, fun _ _ =>
    Affordable.id (by trop []) (fun x hx => ?_)⟩
  · intro x hx
    change ‖x‖ ≤ wi 0.01
    trop [mem_closedBall_zero_iff.mp hx]
  · intro x _ t ht
    rw [localWind, command, hu.after ht.1, VJet.ceval_zero, smul_zero]
  · trop [mem_closedBall_zero_iff.mp hx]

lemma passage {l v w c} (d : Diagnoses (fee 266) l v w c)
    {b} (hb : Breeze b)
    {place enter : Wave degree}
    (hp : Active tPlace tBack place (e 140))
    (he : Active tEnter tUnpack enter (e 140))
    (hv : ∀ t ∈ Icc tPlace tBack, EqOn (v t) (blown place b t) (toSide ⁻¹' swBall))
    (hw : EqOn w (command enter) (Icc tEnter 0.021))
    {v₀ w₀} (route : Route c.inverse v₀ w₀)
    (kp : Core tPlace tBack v₀ (stream place + b) (e 181))
    (ke : Core tEnter tUnpack w₀ (localWind 0 enter) (e 181)) :
    ∃ c, Passage v w c := by
  obtain ⟨F, G, hF, hG, e⟩ := route
  have g : MapsTo (G 0) labels coveBall := fun x hx => (e x hx).2.1
  have h₀ : (0 : 𝓡) ∈ Align.I := ⟨le_rfl, zero_le_one⟩
  have small : ∀ y ∈ nook, ‖y‖ ≤ 1 := fun _ h => (nook_small h).le
  have pos : 0 < cost := Real.exp_pos _
  refine splice d g (hG.reg _ h₀) (hG.jet _ h₀) ?_ ?_
  · obtain ⟨q, hq⟩ := crossing hF kp (fun x hx => (e x hx).1) (fun _ _ => rfl)
    refine ⟨q.le, slot pSide q.path, ?_, (fun _ ht _ hx =>
      slot_loc _ norm_pSide.le small ht hx), ?_, ?_⟩
    · exact (rides_blown hp hb hq charge Subset.rfl
        (Icc_subset_Icc_left watch.turn_place.le) (fun _ hx => q.traj hx)).switch pos
          fun _ ht => (hv _ ht).mono (tube_side charge ht)
    · intro x hx
      rw [slot, q.start hx]; rfl
    · intro x hx
      rw [slot, q.finish hx, ← (e x hx).2.2.1]
      exact of_to _
  · obtain ⟨q, hq⟩ := crossing hG ke (fun _ _ => rfl) (g := id) (fun x hx => (e x hx).2.2.2)
    obtain ⟨r, hr⟩ := rest he
    let p := q.join r
    have ho : ‖(0 : AsymptoticVector3)‖ ≤ ‖rSide‖ := by trop []
    refine ⟨p.le, slot 0 p.path, ?_, (fun _ ht _ hx => slot_loc _ ho small ht hx), ?_, ?_⟩
    · exact (rides_command he (hq.join hr) charge 0 ho small Subset.rfl
        (fun _ hx => p.traj hx)).switch pos (fun _ ht _ _ => congrFun (hw ht) _)
    · intro x hx
      rw [slot, p.start hx, zero_add]
      exact (d.arrival _ (g hx)).symm
    · intro x hx
      rw [slot, p.finish hx, zero_add]
      rfl

end

/-! ## Programming -/

section
variable [Scale] [p : Params]

variable [Capacity] [FarApart]

/-- Raise and play a low wave. -/
def play (M : Coef 2 →L[𝓡] Coef degree) (m : Low)
    (b : Wind) (a : Anchor) : Wave degree :=
  fun t => M (m ⟨b, a⟩ t)

lemma trim {M : Coef 2 →L[𝓡] Coef degree} (h : ‖M‖ ≤ e 179)
    {l r m} (hm : Responds l r m) : Trim l r (play M m) where
  active hb ha := (hm.active ⟨hb, ha⟩).clm M (by trop []) (by trop [h])
  lip {b b' a a' δ} hb hb' ha ha' hd he t := by
    rw [play, play, ← map_sub]
    have hc : Close ⟨b, a⟩ ⟨b', a'⟩ δ := ⟨⟨hb, ha⟩, ⟨hb', ha'⟩, hd, he⟩
    trop [hm.lip hc t, hc.nonneg, h]

lemma near {l r f} (h : Trim l r f)
    {b a} (hb : Breeze b) (ha : a ∈ anchorBox) (t) :
    ‖f b a t - f 0 0 t‖ ≤ exp (-1e38) := by
  have hz : Breeze 0 := breeze_zero
  exact (h.lip hb hz ha isBox_anchor.zero (hb.dist hz)
    (by rw [sub_zero]; exact anchor_norm ha) t).trans (by trop [])

def right (i : Interp) : Coef 2 →L[𝓡] Coef degree :=
  i.blend.comp (.inr ..)

omit [FarApart] in
lemma right_cost (i : Interp) : ‖right i‖ ≤ e 179 := by
  refine (right i).opNorm_le_bound (by trop []) (fun z => ?_)
  change ‖i.blend (0, z)‖ ≤ _
  trop [i.cost]

variable [HarmCol] [HarmColShift] [Capacity.PortLaw]

/-- Suppression of the placement window. As in CW we blend main
(here silent) and side commands during plus. Use linearity to
pass the residual estimate to time derivatives. -/
lemma suppress (i : Interp) {l r m} (hm : Responds l r m)
    {b a} (hb : Breeze b) (ha : a ∈ anchorBox)
    (t x) (hx : ‖x‖ ≤ scalePowerNorm (0.75 * Ex.ap)) :
    JetBound (closedBall 0 (e 140)⁻¹)
      (fun s => VJet.ceval (play (right i) m b a s) (Rc⁻¹ • x)) t (exp (-p.B 1030)) := by
  let M := (VJet.cevalL (Rc⁻¹ • x)).comp (right i)
  have hM : ‖M‖ ≤ exp (-p.B 1035) := by
    refine M.opNorm_le_bound (by trop []) fun z => ?_
    have a := (eval_main two_le_degree _ _ (i.main (0, z)) x (by trop [hx])).norm
    simp only [Pi.sub_apply, VJet.ceval_zero, sub_zero] at a
    exact a.trans (by trop [])
  have g : Guess.Good ⟨b, a⟩ := ⟨hb, ha⟩
  exact (((hm.active g).weaker_jet (by trop []) t).clm M).mono (by trop [hM])

end

public theorem prepare [HarmTheory] [HarmCol] [HarmColShift] :
    WStep (FarApart Kick.API Capacity.PortLaw Proper) (TrimOperators : Law) := by
  apply Filter.Eventually.of_forall
  intros
  obtain ⟨f, v, w, hf, hv, hw, travel⟩ := motors Proper.shore
  obtain ⟨i⟩ := interpolate fits_degree
  have h : Kick.Rates (e 183) (e 181) := .inr ⟨rfl, rfl⟩
  have hn : ‖(0 : AsymptoticVector3)‖ ≤ ‖rSide‖ := by trop []
  obtain ⟨m, hm, post⟩ := plus (m := 0) (fun _ _ => rfl) i (.ap back_sub_place)
    watch.reset_place.le le_rfl h hv
  obtain ⟨n, hn, pre⟩ := minus two_le_degree (.one enter_lt_unpack norm_unpack_sub_enter)
    hn h hw (.inl le_rfl)
  let k : TrimOperators := ⟨f, play (right i) m, play raise n⟩
  have p := trim (right_cost i) hm
  have q := trim norm_raise hn
  refine ⟨k, hf, p, q, near p, suppress i hm, ?_⟩
  intro v' w' c b a d hb ha he hv hw
  subst a
  let g : Guess := ⟨b, f c.inverse⟩
  exact passage d hb (p.active hb ha) (q.active hb ha) hv hw (travel _ d.cove)
    (post g ⟨hb, ha⟩ _ (fun _ _ => rfl)).some
    (pre g ⟨hb, ha⟩ _ (fun _ _ => rfl)).1.some

/-! ## In the solution -/

public theorem align :
    WStep (FarApart Proper Foundation Echo Returns Law Filled)
      (: Aligned) := by
  apply Filter.Eventually.of_forall
  intros
  have regular_early {t} (ht : t ≤ tBack) :
      regular t = command (Commission.rule.respond Event.wind Event.anchor) t := by
    rw [regular, regularPort_eq_response Echo.agree ht]
    rfl
  obtain ⟨c, -, d, -, e, -⟩ := Returns.diagnoses
  rw [Filled.recode] at e
  have hb := Foundation.breeze
  have ha := Foundation.actuated
  refine ⟨Law.traverse d hb ha e ?_ ?_⟩
  · intro t ht x hx
    rw [Pi.add_apply, Pi.add_apply, regular_early ht.2, blown,
      Foundation.observation t (Icc_subset_Icc_left watch.turn_place.le ht)
        _ (swBall_sub hx),
      smul_inv_smul₀ rSide_ne, source, of_to, Proper.day (watch.reset_place.le.trans ht.1),
      one_smul, add_comm]
    rw [command, command, Filled.place hb ha ht]
  · intro t ht
    rw [regular_early (ht.2.trans (le_trans (by norm_num [tTurn]) turn_lt_back.le))]
    funext x
    rw [command, command, Filled.enter hb ha ht]

end HarmonicTransfer.PhysicalTransfer.Trims

end

end OAI.MathematicalPhysics.NavierStokes
