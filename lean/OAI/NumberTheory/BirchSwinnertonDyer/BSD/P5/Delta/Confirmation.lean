module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Burst
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ViewerMark

/-!
# Reading an actual band arrow

Confirmation criterion on a Radio. Restoring the cap while identifying
the band and blank coordinates (undo the increase to a chart cap).
Uses the Sailor alignment argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory P2 P3.Stars P4 SharedCat

open Platform

namespace Radio
variable {s : Setting} (r : Radio s) {S T : Venue s.k}
variable {v w : r.P.Word} {ps qs : r.P.Cuts}

abbrev Seat (w : r.P.Word) (ps : r.P.Cuts) (z : r.Tz) :=
  Viewer r.p.forget ((Γ (r.slot w ps)).obj z)

/-- Turn a section viewer into a reader. -/
def bandScope {z x} (a : r.Seat w ps z x) :
    r.Scope (r.bit w ps z) x :=
  ⟨a⟩

lemma gives_bandScope_inc {z z' x y} (e : z ≤ z')
    (a : r.Seat w ps z x) (b : r.Seat w ps z' y) {g}
    (m : a.peer b ((Γ (r.slot w ps)).map (homOfLE e)) = g) :
    (r.bandScope a).Gives (r.bandScope b) (r.inc w ps e) g := m

section Align

variable (h : r.P.Has S.face) (c : ℝ) {a : r.P.W.Cap} (ha : r.Away a)

attribute [local irreducible] Γ Γmap Viewer.peer

/-- Venue stage viewer with away cap. -/
abbrev slip :
    r.Scope (r.bit (r.P.ink S.root c) (r.P.rails S) (r.z S.root a)) (r.raw.obj (S.pin c)) :=
  r.bandScope ((r.P.lays S h c).markChart r.p r.P.v (r.P.hi S) ha.val)

private abbrev box (w : r.P.Word) (ps : r.P.Cuts) (d : r.P.W.T) : r.P.W.Box :=
  ⟨⟨fun _ => w,ps⟩,d⟩

private abbrev scope {d} {A : Dress s.C}
    (b : (r.box w ps d).Film r.P.i A) :
    r.Scope (r.bit w ps (r.tw d)) (r.raw.obj A.raw) :=
  r.bandScope (b.chart r.p)

private lemma gives_align {d} {A : Dress s.C} (m : r.P.Medal w ps A)
    (b : (r.box w ps d).Film r.P.i A) (e : d = r.P.d) (l : r.t ≤ r.tw d) :
    (r.dial m).Gives (r.scope b) (r.inc w ps l) (𝟙 _) := by
  subst d
  rw [inc_id]
  exact (r.dial m).gives_id

attribute [local irreducible] bandScope WX.Box.Film.chart Sonde.tw LegTwist.rectangle

private lemma gives_shore :
    (r.dial (film_stage h c)).Gives (r.slip h c r.away_shore)
      (r.inc _ _ (r.away_shore.le _)) (𝟙 _) := by
  unfold slip
  rewrite [WX.Pose.Lays.markChart_single]
  exact r.gives_align (film_stage h c)
    ((r.P.lays S h c).bandFilm r.P.v r.P.lo (r.P.hi S) r.P.i)
    (r.P.band_d S h c) _

lemma gives_slip :
    (r.dial (film_stage h c)).Gives (r.slip h c ha) (r.inc _ _ (ha.le _)) (𝟙 _) := by
  have q : (r.slip h c r.away_shore).Gives (r.slip h c ha)
      (r.inc _ _ (r.z_mono _ ha.shore)) (𝟙 _) := by
    unfold slip
    apply gives_bandScope_inc
    exact (r.P.lays S h c).peer_markUp r.p r.P.v (r.P.hi S) r.away_shore.val ha.shore ha.val
  have := (r.gives_shore h c).comp q
  rw [inc_inc,Category.id_comp] at this
  exact this

end Align

section Action
variable {z z' : r.Tz}
variable {r} {f : WOp v w}

variable {x y : r.Chip} {a : r.Seat v ps z x} {g : x ⟶ y}

/-- Obtain the action from a band mark peer identity. -/
lemma gives_act {d : r.Seat w ps z' y}
    (b : r.Fee f z z')
    (m : a.peer d ((f.eval r.y (r.cuts ps)).Γ.app z z' b) = g) :
    (r.bandScope a).Gives (r.bandScope d) (r.act f ps b) g := m

lemma gives_res_act {d : r.Seat w qs z' y}
    (k : r.P.Restr ps qs) (b : r.Fee f z z')
    (m : a.peer d
      ((Γmap (r.y.res v (k r.p))).app z ≫
        (f.eval r.y (r.cuts qs)).Γ.app z z' b) = g) :
    (r.bandScope a).Gives (r.bandScope d) (r.res v k z ≫ r.act f qs b) g := by
  change a.peer d (r.gamut.map _) = g
  rw [Functor.map_comp]
  exact m

end Action

variable {c d : ℝ}

abbrev Signal (S T : Venue s.k) (c d) := WOp (r.P.ink S.root c) (r.P.ink T.root d)

def Received (f : r.Signal S T c d) (b : r.P.W.Cap) (m : S.pin c ⟶ T.pin d)
    (ps qs : r.P.Cuts) : Prop :=
  ∀ (a : r.P.Medal _ ps (S.coat c)) (z : r.P.Medal _ qs (T.coat d))
    (k : r.P.Restr ps qs) (fee : r.Fee f r.t (r.z T.root b)) (up : r.t ≤ r.z T.root b) g,
    g ≫ r.inc _ _ up = (r.res (r.P.ink S.root c) k _ ≫ r.act f qs fee) →
    (r.dial a).Gives (r.dial z) g (r.raw.map m)

abbrev Confirms (f : r.Signal S T c d) (b) (m) :=
  r.Received f b m (r.P.cuts S.scene) (r.P.cuts T.scene)

variable (h : r.P.Has S.face) (j : r.P.Has T.face)

theorem confirm {f : r.Signal S T c d} {m : S.pin c ⟶ T.pin d}
    (k : r.P.Restr (r.P.rails S) (r.P.rails T))
    {b} (hb : r.Away b)
    (fee : r.Fee f (r.z S.root r.shore) (r.z T.root b))
    (g : (r.slip h c r.away_shore).Gives (r.slip j d hb)
      (r.res _ k _ ≫ r.act f _ fee) (r.raw.map m)) :
    r.Confirms f b m := by
  rw [Confirms,S.cuts_eq_rails h,T.cuts_eq_rails j]
  intro _ _ _ _ _ _ paid
  have v := (r.gives_slip h c _).comp g
  rw [Category.id_comp,inc_res_assoc,inc_act,← paid] at v
  exact v.suffix (r.gives_slip j d hb)

theorem reports {f : r.Signal S T c d} {b e}
    (D : r.P.Dispatch T.scene f e b) {m} (k : r.Confirms f b m)
    (u : S.scene.Inc T.scene) (A : Blank T.scene (.lead S.root c)) :
    r.raw.map m = r.raw.map ((S.medal c).res A ≫ D.mail A (T.medal d)) := by
  rw [Functor.map_comp]
  have g := (u.gives_res (S.medal c) A r D.covers).comp (r.gives_take D A (T.medal d))
  exact (k _ _ (u.restr D.covers) (r.fee D) ((r.away D).le _) _
    (by rw [Category.assoc,r.take_inc D]; rfl)).same g rfl

end Radio

namespace Platform.Dispatch

variable {s : Setting} {P : Platform s} {S T : Venue s.k} {c d : ℝ}

/-- Raw identity by all reductions. -/
theorem confirmed {f : WOp (P.ink S.root c) (P.ink T.root d)} {b e}
    (D : P.Dispatch T.scene f e b) {m : S.pin c ⟶ T.pin d}
    (k : ∀ n, (P.receiver n).Confirms f b m)
    (u : S.scene.Inc T.scene) (A : Blank T.scene (.lead S.root c)) :
    m = (S.medal c).res A ≫ D.mail A (T.medal d) := by
  apply s.peek_injective
  rw [s.peek_lift,s.peek_lift]
  exact s.visa.congr (Filter.Eventually.of_forall fun n =>
    (P.receiver n).reports D (k n) u A)

end Platform.Dispatch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
