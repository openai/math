module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Theater
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ActAt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Watch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Spot.SpotDial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Thorough
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pigment
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.SunIso

/-!
# Time equivariance at marked crossings

Representation at nominal d. Crossing and marker cuts scaled,
word syntax still. No assumptions on seam thickness or detection.
Absolute ticks are equivariant after reducing to hard precision
(any pull with moderate hard precision). Relative stripes are
equivariant exactly.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open _root_.CategoryTheory CategoryTheory P2 Time P6 Motion _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {k} {G : EdgeKit C.R.W.arch (Cab k)}
variable {s : Finset ℝ} {I J : Type} {u : I → ℝ} {v : J → ℝ}
variable (h : C.Covers G s)

set_option maxHeartbeats 30000

variable {X : Daylit (h.wx u)} {d : NT u s} {t R}

abbrev StageTheta (X : Daylit (h.wx u)) :=
  Theta (h.edge u) ((h.tm u).functor ⋙ X)

abbrev spotlight (θ : h.StageTheta X)
    (hd : h.tm u d = t) (s : Sample X t R) : Spot G u where
  S := C.RS _
  X := R
  α := θ.actAt hd s

lemma spotlight_pull_lit {Y : Daylit (h.wx v)}
    (θ : h.StageTheta X) (φ : h.StageTheta Y)
    (r : J → I) (hr : Lin v (u ∘ r))
    (S : Txn (Obj.change (C.exactPull s (rowLin k r hr))) (h.step r hr).tm X Y)
    (g : (h.onStep r hr S).Matches (h.pull r hr) θ φ)
    (l : Sunlit X) (l' : Sunlit Y) {x} (m : Marked X x) (m' : Marked Y x)
    (hd : h.tm u d = t) (p : Sample X t R)
    (U : J → Time.Zone) :
    ((h.spotlight θ hd p).pull r hr.poly).Lit (fun i => (l.dial m p (row r i)).p (U i.1)) := by
  let p' : Sample Y ((h.step r hr).tm t) _ := p.viaTxn S
  have eq (i) (V) : (l'.dial m' p' i).p V = (l.dial m p (row r i)).p V := by
    have e := S.viaTxn_send S p p
      (MarkCRT.txn (K := Obj.change (C.exactPull s (rowLin k r hr)))
        l.crt l'.crt m m' ((h.step r hr).sync x) S (fun _ => V) t)
    have c := congrArg ((h.wx v).arch.eval i).map e
    exact c
  refine ⟨p'.send p' ((Γmap (paint Y x (U ∘ Prod.fst))).app _),funext (fun i => ?_),?_⟩
  · exact (l'.see_paint m' p' i (U ∘ Prod.fst)).trans (eq _ _)
  have hd' : h.tm v (reindexNT s r hr d) = (h.step r hr).tm t :=
    hd ▸ (h.step_tm r hr d).symm
  have e : ((h.spotlight θ hd p).pull r hr.poly).α = φ.actAt hd' p' := by
    have a := g.actAt hd hd' rfl rfl p (p.viaTxn S)
    rw [Txn.repIsoTo_rfl,Txn.repIso_viaTxn] at a
    exact (Bimod.square_id_iff _).mp a
  rw [e]
  exact (h.paint_natural φ l'.crt m' U).actAt hd' p' p'

/-- Criterion for drawn: on each reindexing can land on
a sunlit marked slot via step. -/
lemma spotlight_drawn (x : (h.wx u).Tray) (hx : x.Blank) (sx : h.TrayOK x)
    (l : Sunlit ((h.ink u).tray x)) {i} (m : Marked ((h.ink u).tray x) i)
    (stable : ∀ {J : Type} (r : J → I),
      ∃ y : (h.wx (u ∘ r)).Tray, y.Blank ∧ (h.step r (.refl _)).MatchTray x y ∧
      Sunlit ((h.ink _).tray y) ∧ Marked ((h.ink _).tray y) i)
    (hd : h.tm u d = t) (p : Sample ((h.ink u).tray x) t R) :
    (h.spotlight (h.theta u x.w x.ps) hd p).Drawn (l.dial m p) := by
  intro J r U
  obtain ⟨y,hy,e,l',m'⟩ := stable r
  exact h.spotlight_pull_lit _ (h.theta _ y.w y.ps) r (.refl _)
    ((h.inkAlong r (.refl _)).txn hx hy e) (h.theta_step r (.refl _) hx hy e sx)
    l l' m m' hd p U

variable {w : I × Cab k → Wrd ↥s}

lemma ink_tray_marked {W : WX C} (lt : W.b.Light)
    (e : Crossing W) {w} (hw : W.Valid w) (a) :
    Sunlit (W.ink.tray (e.trayAt w a)) ∧ Watches (W.ink.tray (e.trayAt w a)) e.x e.y :=
  let q : e.atDay w a ≅ W.ink.tray (e.trayAt w a) :=
    (W.ink_via.da w (e.trayAt w a).ps).iso
  ⟨(e.sunlit_at lt hw a).of_iso q,(e.watches_at lt hw a).of_iso q⟩

lemma crossing_sunlit (e : Crossing (h.wx u)) (a)
    (hw : (h.wx u).Valid w) :
    Sunlit ((h.ink u).tray (e.trayAt w a)) ∧
    Watches ((h.ink u).tray (e.trayAt w a)) e.x e.y :=
  ink_tray_marked (W := h.wx u) (Log.Budget.light_basic _) e hw a

lemma watch_marked {i x y} (m : Watches X x y) (hi : i = x ∨ i = y) : Marked X i := by
  rcases hi with rfl|rfl
  · exact m.xmark
  · exact m.ymark

abbrev crossSpot (x : (h.wx u).Tray) (hd : h.tm u d = t) (p : Sample ((h.ink u).tray x) t R) :=
  h.spotlight (h.theta u x.w x.ps) hd p

lemma crossing_drawn (e : Crossing (h.wx u)) (a)
    (hw : (h.wx u).Valid w) (sx : h.TrayOK (e.trayAt w a))
    (l : Sunlit ((h.ink u).tray (e.trayAt w a)))
    {i} (m : Marked ((h.ink u).tray (e.trayAt w a)) i) (hi : i = e.x ∨ i = e.y)
    (hd : h.tm u d = t) (p : Sample ((h.ink u).tray (e.trayAt w a)) t R) :
    (h.crossSpot (e.trayAt w a) hd p).Drawn (l.dial m p) := by
  refine h.spotlight_drawn _ (e.blank_at hw a) sx l m ?_ hd p
  intro J r
  let f := h.step (u := u) r (.refl _)
  let b := a.reindex f.r f.linLe.lin
  have hv := f.valid hw
  obtain ⟨l',m'⟩ := h.crossing_sunlit (e.step f) b hv
  exact ⟨_,(e.step f).blank_at hv b,e.match_at f rfl a,l',h.watch_marked m' hi⟩

@[expose] public section
abbrev perform (x : (h.wx u).Tray)
    {d t R} (hd : h.tm u d = t)
    (s : Sample ((h.ink u).tray x) t R) :=
  (h.theta u x.w x.ps).actAt (t₀ := d) (x := R) hd s

private lemma perform_eq (x : (h.wx u).Tray)
    (hd : h.tm u d = t) (p : Sample ((h.ink u).tray x) t R) :
    h.perform x hd p = (h.crossSpot x hd p).α := by
  dsimp only [perform,crossSpot,spotlight]

lemma tick_action (e : Crossing (h.wx u)) (a)
    (hw : (h.wx u).Valid w) (hs : h.TrayOK (e.trayAt w a))
    {x} (hx : x = e.x ∨ x = e.y)
    {d t R} (hd : h.tm u d = t) (s : Sample ((h.ink u).tray (e.trayAt w a)) t R)
    {A : Base C.R.W.arch J} {r : J → I} (p : (h.base u).Change r A)
    (hp : Moderate A.u A.prec) (ht : A.strict = false) :
    (G.edge A).Equivar
      ((p.reindex _).functor.map (s.send s ((Γmap (tick ((h.ink u).tray (e.trayAt w a)) x)).app t)))
      ((G.pull p).edge (h.perform (e.trayAt w a) hd s))
      ((G.pull p).edge (h.perform (e.trayAt w a) hd s)) := by
  have poly := (Log.Budget.basic_lin (mag u k)).poly
  obtain ⟨l,y⟩ := h.crossing_sunlit e a hw
  have m := h.watch_marked y hx
  obtain ⟨_,b,c⟩ := l.around m s
  exact (h.crossing_drawn e a hw hs l m hx hd s).tick h.sums ((l.weighed m s).mono poly)
    (b.moderate.mono poly) c (s.send s ((Γmap (tick _ x)).app _)) (l.see_tick m s) p hp ht

lemma stripe_action (e : Crossing (h.wx u)) (a)
    (hw : (h.wx u).Valid w) (hs : h.TrayOK (e.trayAt w a))
    {d t R} (hd : h.tm u d = t) (s : Sample ((h.ink u).tray (e.trayAt w a)) t R)
    (g : Ticks) :
    (h.edge u).Equivar
      (s.send s ((Γmap (stripe ((h.ink u).tray (e.trayAt w a))
        e.x e.y (fun _ => g))).app t))
      (h.perform (e.trayAt w a) hd s)
      (h.perform (e.trayAt w a) hd s) := by
  have poly := (Log.Budget.basic_lin (mag u k)).poly
  obtain ⟨l,y⟩ := h.crossing_sunlit e a hw
  rw [perform_eq]
  exact (h.crossSpot (e.trayAt w a) hd s).stripe (l.pane y s)
    h.sums C.R.W.finite h.thorough ((l.controlled y s).mono poly)
    (h.crossing_drawn e a hw hs l y.xmark (.inl rfl) hd s)
    (h.crossing_drawn e a hw hs l y.ymark (.inr rfl) hd s)
    g (s.send s ((Γmap (stripe ((h.ink u).tray (e.trayAt w a)) e.x e.y (fun _ => g))).app _))
    (l.see_stripe y (.const _ g) s)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
