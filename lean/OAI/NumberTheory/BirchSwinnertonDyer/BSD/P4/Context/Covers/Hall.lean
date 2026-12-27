module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Tune
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Mic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.TasksAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Broad

/-! ## Hall -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Drum Tune Filter
variable {d : Drum C.R (Cab k)} (A : Artist h d)

abbrev weaveNow (w : Key d I → Wrd ↥s) (D : NT (fuel d u) s) :
    Tune h d I :=
  ⟨w,fun i => D.eval i⟩

lemma soft_weaveNow {w : Key d I → Wrd ↥s} {D : NT (fuel d u) s}
    (hc : h.Safe w D) :
    ∀ᶠ P : Pad u s in atTop, Soft (h:=h) u (weaveNow w D) ((weaveNow w D).crest P) :=
  (envelope_tiny (v := u) (ε := ash) Prod.fst hc (.const ..)
    (fun _ => Quiver.tilted _ (slack_pos k).le _)).mono
    fun P b => ⟨fun i => hc.wide.eval i,b.1,over_crest P,b.2⟩

abbrev tick (i : Key d I) : I × Cab k := (i.1,i.2.2)

abbrev floorD (h : C.Covers G s) (n : NT u s) : NT (h.wx u).b.u s :=
  (Scale.cab u k).tau C.R s n

abbrev placed (h : C.Covers G s) (d : Drum C.R (Cab k))
    (w : I × Cab k → Wrd ↥s) (n : NT u s) : Tune h d I :=
  ⟨w ∘ tick, fun i => h.ground u (tick i) n⟩

variable {w : I × Cab k → Wrd ↥s}

abbrev Hall (h : C.Covers G s) (w : I × Cab k → Wrd ↥s) (n : NT u s) :=
  h.Safe w (h.floorD n)

lemma hall_high (hw : (h.wx u).Valid w) :
    ∀ᶠ n in (nominalRays u s).high, h.Hall w n :=
  (((Scale.proper_cab u k).aligned_tau (s:=s) C.R).high.eventually
    (Atlas.wideWith_high _ (hw.ctrl.tab C.model.cost))).mono fun _ w => ⟨hw.ctrl,w⟩

variable {n : NT u s}

lemma hall_step (p : h.Hall w n) (r : J → I) (l : Lin v (u ∘ r)) :
    h.Hall (w ∘ row r) (reindexNT s r l n) :=
  p.pull _ (Scale.Lift.cabRow r l k).actual

lemma place_eval (i : I × Cab k) :
    h.ground u i n = h.place i.2.val (n.eval i.1) :=
  (Scale.cab u k).eval_tau C.R n i

lemma voice (p : h.Hall w n) (sw : Still w) : Voice u A (h.placed d w n) := by
  obtain ⟨N,r⟩ := foam_eventually h n
  filter_upwards [soft_weaveNow (d:=d) (p.pull tick ((Budget.basic_lin (mag u k)).comp tick)),
    Pad.dom_eventually N] with P soft hP
  obtain ⟨x,sx⟩ := sw
  refine ⟨fun e => ⟨?_,.nil ?_⟩,soft⟩
  · change WW.Matched _ (w _) (tilt (w _) _)
    rw [tick,tick,sx,sx,← tilt_zero ((x _).shift _)]
    exact (A.move e.2.2).tilted _ (sub_zero _).symm.le
  · change (A.key e).Touch (h.ground u _ n) (h.ground u _ n + _)
    rw [place_eval,place_eval]
    exact (A.move e.2.2).touch (r e.1 _ ((Twist.evalHom _ e.1).monotone' hP))

lemma safe_unit {D : NT u s} (p : D.Wide) :
    h.Safe (fun _ => 1) D := by
  have hx : WrdCtrl u (fun _ => (1 : Wrd ↥s)) := .const _ _
  refine ⟨hx,?_⟩
  have : hx.tab C.model.cost = 0 := by ext; rfl
  rwa [this]

lemma heart_hall (h : C.Covers G s) (u : I → ℝ) :
    h.Hall (fun _ => 1) (reference C.R u s) :=
  safe_unit ((Scale.cab u k).wide_tau C.R (Twist.wide_base _
    (fun _ => show 0 ≤ mass C.R.ref by simpa using C.R.b_pos.le)))

abbrev center (h : C.Covers G s) (d : Drum C.R (Cab k)) (I : Type) :
    Tune h d I :=
  ⟨fun _ => 1,fun _ => h.pointRef⟩

lemma center_voice (u : I → ℝ) :
    Voice u A (h.center d I) := by
  have w : h.pointRef.Wide := Twist.wide_base _ (by simpa using C.R.b_pos.le)
  filter_upwards [soft_weaveNow (d:=d) (u:=u) (h:=h) (safe_unit (w.const _))] with P soft
  refine ⟨fun e => ?_,soft⟩
  have k := (A.key e).centerFits.cuts.top
  exact ⟨.one,.nil ⟨rfl,rfl,fun a t =>
    (k.match_twist a t).trans (le_add_of_nonneg_right (P.pos_move ..))⟩⟩

abbrev Hatch.casing (g : h.Hatch u) (d : Drum C.R (Cab k)) :
    Case h d I :=
  ⟨g.lock ∘ tick, fun _ => g.parallel ..⟩

/-- The integral pedal agrees on the fine web with the artist's
self-match at the unit. -/
def Artist.Founded (p : d.pedal) :=
  ∀ j (e : d.Ed j), p e.val = (A.test e).pedal

variable (h)

private lemma threshold :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → Real.exp (-j) ≤ Real.exp (-k)/4 := by
  obtain ⟨N,l⟩ := exists_nat_gt (-Real.log (Real.exp (-k)/4))
  exact ⟨N,fun j b => (Real.le_log_iff_exp_le (by positivity)).mp
    (neg_le.mp (l.le.trans (Nat.cast_le.mpr b)))⟩

private abbrev eye {T : Finset ℝ} (sub : s ⊆ T) {r : ℝ} (x : Pixel C.R T r) : Scope h x.U :=
  ⟨realAxes T,x.t,inferInstanceAs (Subsingleton Unit),
    fun i => Finset.mem_map.mpr ⟨i.val,sub i.2,rfl⟩⟩

lemma artist :
    ∃ (d : Drum C.R (Cab k)) (A : Artist h d) (p : d.pedal) (c : d.Listener G),
      A.Founded p ∧ d.Rings c p := by
  obtain ⟨T,sub,t⟩ := h.active
  rw [tasks_eq] at t
  obtain ⟨_,r,rfl⟩ := t
  obtain ⟨N,l⟩ := threshold (k := k)
  let d : Drum C.R (Cab k) := ⟨Pixel.web C.R T r k,N⟩
  have m (j : d.Fine) (e : d.Ed j) :
      Flicker (eye h sub e.val.x) e.val.p e.val.q (grain j) := by
    have eq : (grain j).val = Real.exp (-e.val.x.J) :=
      congrArg (fun i : ℕ => Real.exp (-i)) e.2.symm
    exact ⟨l _ j.2, eq.symm ▸ e.val.x.thin,eq.symm ▸ e.val.near.len,
      fun i => eq.symm ▸ e.val.near.left i (sub i.2)⟩
  exact ⟨d, ⟨fun e => eye h sub e.val.x,m _⟩, fun e => (eye h sub e.x).pedal,
    d.ear (Pixel.cast ..), fun _ _ => rfl,
    fun e => carries_revoice (eye h sub e.x).pedal_nom e.x.agree⟩

end BSD.P4.Context.Covers
end

/-! ## Rise -/

@[expose] public noncomputable section
set_option maxHeartbeats 30000

namespace BSD.P4.Context.Covers

open P6 Motion P2 _root_.CategoryTheory CategoryTheory SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s t z : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable {h : C.Covers G s}

open Filter

lemma gateForest (a : Gate (h.wx u).b ↥s) (ha : a.WF) :
    (h.wx u).Forest false (a.cuts (h.wx u).dial) := by
  cases a with
  | glob => exact Forest.nil
  | arch i _ => exact Forest.mark (i := i) (.pin _)
  | edge i j e => exact Forest.edge ha.1 ⟨e,Ctrl.Capped.of_edge ha.2⟩

variable {w : I × Cab k → Wrd ↥s}

lemma Hall.token {n : NT u s} (p : h.Hall w n) (hv : (h.wx u).Valid w) (hs : Still w) :
    h.Token u w [] n :=
  .model hv hs ((h.wx u).broad_conc (.clear _) hv (by
    change (h.floorD n).WideWith ((h.wx u).margins hv 0)
    have e : (h.wx u).margins hv 0 = hv.ctrl.tab C.model.cost := by
      ext; simp [WX.margins]
    rw [e]
    exact p.wide))

lemma tokens_high (hv : (h.wx u).Valid w) (hs : Still w) :
    ∀ᶠ n in (nominalRays u s).high, h.Token u w [] n :=
  (hall_high hv).mono fun _ p => p.token hv hs

structure Hatch.Live (g : h.Hatch u) (w : I × Cab k → Wrd ↥s) (n : NT u s) : Prop where
  top : h.Hall w n
  bottom : g.ps = [] ∨ ∃ q : Cut (NT u s), g.ps = [(h.tm u).cut q] ∧ h.Hall w (n-q.val)

variable {g : h.Hatch u} {n : NT u s}

lemma live_high (hv : (h.wx u).Valid w) (hc : h.CutsOK g.ps) :
    ∀ᶠ n in (nominalRays u s).high, g.Live w n := by
  have r : g.ps = [] ∨ ∃ c, g.ps = [c] := by
    unfold Hatch.ps
    cases g.gate
    · exact .inl rfl
    · exact .inr ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩
  rcases r with e | ⟨c,e⟩
  · exact (hall_high hv).mono (fun n p => ⟨p,.inl e⟩)
  obtain ⟨q,rfl⟩ := hc c (by simp [e])
  filter_upwards [hall_high hv,
    ((nominalRays u s).high_shift (-q.val)).eventually (hall_high hv)] with n p b
  exact ⟨p,.inr ⟨q,e,sub_eq_add_neg n q.val ▸ b⟩⟩

lemma lives_high {w'} (hv : (h.wx u).Valid w) (hv' : (h.wx u).Valid w')
    (hc : h.CutsOK g.ps) (n₀ : NT u s) :
    ∀ᶠ n in (nominalRays u s).high, g.Live w n ∧ g.Live w' (n+n₀) :=
  (live_high hv hc).and (((nominalRays u s).high_shift n₀).eventually (live_high hv' hc))

open QSlot

lemma Hatch.Live.project (l : g.Live w n) (hv : (h.wx u).Valid w) (hs : Still w)
    (hc : h.CutsOK g.ps) :
    ∃ (x : h.Token u w [] n) (y : h.Token u w g.ps n), IsSplitEpi (x.proj y) := by
  let x := l.top.token hv hs
  have hf : (h.wx u).Forest false g.ps := gateForest _ g.wf
  have v : P2.Corners g.ps (h.tm u n) (Concentrated ((h.wx u).station.X w)) := by
    rcases l.bottom with e | ⟨q,e,b⟩
    · simp only [e,P2.Corners.nil]
      exact x.conc
    rw [e,P2.Corners.cons,P2.Corners.nil,P2.Corners.nil]
    have t := (b.token hv hs).conc
    rw [TMap.sub] at t
    exact ⟨x.conc,t⟩
  have b : (⟨w,g.ps⟩ : (h.wx u).Tray).Blank :=
    ((h.wx u).loose_ord _).blankG hv hf
  exact ⟨x,⟨hv,hs,hc,hf,b.regular.concentrated v⟩,
    (x.rep.rel_send ..).epi.mp (b.regular.isProjection v).epi⟩

open Tune Drum
variable {d : Drum C.R (Cab k)}

lemma Hatch.Live.song (l : g.Live w n) (A : Artist h d) (sw : Still w) :
    Song u A (g.casing d) (h.placed d w n) := by
  refine ⟨voice A l.top sw, ?_⟩
  rcases l.bottom with e | ⟨q,e,b⟩
  · have t p : (g.lock p).ps = [] := by rw [← cuts,e]; rfl
    exact ⟨_,fun _ => ⟨le_rfl,.inl (t _)⟩,voice A l.top sw⟩
  let a := (h.tm u).cut q
  have t (p) : (g.lock p).Notch (h.ground u p (n-q.val)) (h.ground u p n) := by
    refine ⟨ground_mono _ _ _ (sub_le_self _ q.2),
      .inr ⟨(h.mic u p).tm.cut a,?_,?_⟩⟩
    · rw [← cuts,e,List.map_cons,List.map_nil]
    · rw [← ground_eq,← ground_eq, TMap.sub, TMap.sub]
      rfl
  exact ⟨_,fun i => t (tick i),voice A b sw⟩

end BSD.P4.Context.Covers
end

end OAI.NumberTheory.BirchSwinnertonDyer
