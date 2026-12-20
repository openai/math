module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Display
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Pressure
import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Prefix comparison on slot intervals
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]

open Set Transfer

private theorem replay_shift {X : Type*} [Min X] [Len X]
    {vis out : X → Prop} {h v h' v' : Deg X ℝ} {s : ℝ}
    (ih : h'.Same (h.shift s)) (iv : v'.Same (v.shift s))
    (e : Replay vis out h v) :
    Replay vis out h' v' := by
  intro _ _ _ hp hv t m hm c hc ε hε
  obtain ⟨d,hd,r⟩ := e hp hv (t+s) hm hc ε hε
  refine ⟨d,hd,?_⟩
  simp only [Deg.clamped, ih.P_eq, iv.P_eq, Deg.P_shift,
    add_right_comm t m s, sub_add_eq_add_sub t m s]
  exact r

variable (E : Engine)
variable {C A : Type} [Fintype C] [Fintype A] [Nonempty C] [Nonempty A]

private theorem full_whole (y : E.Φ.Link) (c : C → E.Mode) (t) :
    (E.D.D (E.whole y c t)).FullOn (E.S.host C y).full := by
  have f := E.form y c t
  have g := Coh.chart_law E.D
  rw [← f.eta]
  exact ⟨E.whole_good .., g.full f.bundle, fun h => g.le h⟩

private theorem replays (y : E.Φ.Link) (a : A ↪ C) (x) (s) :
    Replays (E.S.host C y)
      (E.D.D (E.whole y (allH (pad a x)) s))
      (E.D.D (E.whole y (allV (pad a x)) s))
      (E.S.Vis C y) (E.packs y (0 : C → E.Mode) 0).Wit where
  full_h := E.full_whole ..
  full_v := E.full_whole ..
  le := (E.law.read a y).visible_le
  sup := (E.law.read a y).visible_sup
  inf := (E.law.read a y).visible_inf
  agree hp hv t := by
    rw [E.whole_pressure (E.atH a x) hp hv, E.whole_pressure (E.atV a x) hp hv]
  replay := by
    rw [packs, Pack.shift_zero]
    exact replay_shift (E.whole_h ..) (E.whole_shift ..) (E.seated.replay y (pad a x))

variable [IntervalTheorems]
variable {E}

private theorem Live.distance {a : A ↪ C} {p : E.P C}
    (h : E.Live p a) {u v} (hu : E.Regular p a u) (hv : E.Regular p a v) (le : u ≤ v) (x) (s) :
    (E.D.D (E.obj p (allH (pad a x)) s)).PrefixDistance
      (E.D.D (E.obj p (allV (pad a x)) s)) (E.Vis p) (E.pack p 0 0).Wit u v := by
  have hd := E.atH a x
  have hf := E.atV a x
  have d := h.sliced hd s
  have f := h.sliced hf s
  have du := h.reg hd hu s
  have fu := h.reg hf hu s
  have r := E.replays p.y a x s
  have i := IntervalTheorems.replayInside r (p.s.pull_mono le)
    hu.vis.2 hv.vis.2 (d.pull du) (d.pull (h.reg hd hv s))
    (f.pull fu) (f.pull (h.reg hf hv s))
  intro t
  dsimp only
  intro b hb out ε he
  have w := h.pack (E.atBlank a) (fun _ => trivial) 0
  obtain ⟨z,hz,vz,k⟩ := i t (p.s.pull b) ⟨p.s.pull_mono hb.1,p.s.pull_mono hb.2⟩
    ((w.pull_iff (hb.2.trans hv.1)).mpr out) ε he
  have l := h.slice.pull_push ((p.s.lo_le_pull _).trans hz.1) (hz.2.trans (p.s.pull_le_hi _))
  refine ⟨p.s.push z, ⟨?_,?_⟩, ⟨h.slice.push_le z, by rw [l]; exact vz⟩, ?_⟩
  · rw [← h.slice.push_pull hu.1]
    exact p.s.push_mono hz.1
  · rw [← h.slice.push_pull hv.1]
    exact p.s.push_mono hz.2
  · refine le_trans ?_ (k.trans (add_le_add_left (add_le_add ?_ ?_) _))
    · rw [d.lo_push_Icc r.full_h.closedLaw du le]
      exact p.s.dist_push_le ..
    · rw [← d.pull_lo_Icc r.full_h.closedLaw du le]
      exact p.s.dist_pull_le ..
    · rw [← f.pull_lo_Icc r.full_v.closedLaw fu le]
      exact p.s.dist_pull_le ..

theorem Letter.prefixes (L : E.Letter) : L.realize.Prefixes L.quat.words L.vis where
  prefixDistance {I} _ _ _ x A {u v} hu hv le := by
    have h := L.frame A
    have w : L.realize.Out A = (E.pack (L.pick A) 0 0).Wit := funext fun _ => propext h.out
    change (L.hor A (combine x)).PrefixDistance
      (L.realize.horizontal A (L.vm (combine x))) _ _ _ _
    rw [h.hor, h.vhor, w]
    exact h.live.distance hu hv le _ _

end OAI.NumberTheory.BSD.RADCOM.C10.Engine
