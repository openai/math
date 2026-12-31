module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Scale.Rowery
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Thread

/-! Scale respects transition matrices; therefore gives stair. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Forms Laurent Laurent.Grid

variable {K : Type} [Field K] {d p m n : ℕ}

open Step QIdeal

namespace Scene.Scale

variable {Y : Over (spec K)} {S : Scene Y} {P : Skin (Idx d) S.B}
  (c : Scale S P)

variable {s : Stamp S.B.left} (e : Gm.Frames s.L P.fam)

/-- Scale lenses read the stamp equation in the first frame. -/
def Focus : Prop := ∀ {n} (w : W d (n+1)), (c.lens w).t =
  (c.tag w).a.capture (Needle.thread s (e.slice (P.fam.meetSlice w 0)))

variable (S) in
abbrev framesE : Gm.Frames (s.L.pull S.j.left) (fam S P) :=
  e.along (S.patch P).hom

variable (α : Δ (m+1) (n+1)) (w : W d (n+1))

abbrev unit : (c.tag w).a.Aˣ :=
  (Gm.test (c.tag w).a.x (ratio e.cocycle α w)).toMul

lemma axis (g : c.Focus e) :
    (c.tag (w ∘ α)).a.res (c.tag w).a (P.face S.π α w) (c.lens (w ∘ α)).t =
      (c.unit e α w).val * (c.lens w).t := by
  rw [g,g]
  unfold Die.res
  rw [Plot.capture_map]
  have h := congrArg (c.tag w).a.capture
    (Needle.thread_eq s (e.slice (P.fam.meetSlice w 0)) (e.slice (P.fam.meetSlice w (α 0))))
  exact h.trans (map_mul (c.tag w).a.capture _ _)

lemma val_k :
    Units.map (c.tag w).q.toMonoidHom (c.unit e α w) =
      (Gm.test (c.tag w).b.x (ratio (framesE S e).cocycle α w)).toMul :=
  Units.ext ((c.tag w).a.capture_map (c.tag w).b.toPlot _
    (ratio e.cocycle α w).toMul.val)

abbrev faceB := (c.tag (w ∘ α)).a.res (c.tag w).a (P.face S.π α w)
abbrev arrowE (S : Scene Y) (P : Skin (Idx d) S.B)
    (α : Δ (m+1) (n+1)) (w : W d (n+1)) :=
  (P.pull S.j).face S.p α w
abbrev faceE := (c.tag (w ∘ α)).b.res (c.tag w).b (arrowE S P α w)
abbrev barE := (c.tag (w ∘ α)).b.bar (c.tag w).b (arrowE S P α w)

lemma sq (x) :
    (c.tag w).q (c.faceB α w x) =
      c.faceE α w ((c.tag (w ∘ α)).q x) := by
  unfold faceB faceE Ticket.q
  rw [Die.res_res,Die.res_res]
  rfl

lemma eye_face (a : bud S P p m) :
    c.eye w (face α a) = c.barE α w (c.eye (w ∘ α) a) :=
  (c.tag (w ∘ α)).b.see_shift (c.tag w).b (arrowE S P α w) (a _)

lemma eye_cross (a : bud S P p m) :
    c.eye w (Step.cross (framesE S e).cocycle α a) =
      dlog (c.tag w).b.f (Units.map (c.tag w).q.toMonoidHom (c.unit e α w)) *
      c.eye w (face α a) := by
  rw [val_k]
  exact read_cross _ α a w (c.tag w).b.x

lemma fits_turn (g : c.Focus e) {x : Table K d (m+1)} {a} (ha : (c.rise p).fits x a) :
    (c.rise p).fits ((grid K d).map α x) (turn (framesE S e).cocycle α a) := by
  intro w
  unfold turn
  simp only [map_add]
  rw [eye_cross,eye_face,eye_face]
  exact Window.Raw.move (W := (c.lens (w ∘ α)).window)
    (ha (w ∘ α)) (c.lens w).window
    ((c.tag _).a.allows (c.tag w).a (P.face S.π α w))
    ((c.tag _).b.allows (c.tag w).b (arrowE S P α w))
    (c.natural α w) (c.sq α w) (c.unit e α w) (c.axis e α w g)

include c in
lemma studio (D : Deck P.fam) : Studio (fam S P) where
  toDeck := D.pull S.j.left
  meet w := (c.tag w).b.affine

lemma stair [Entree] [IsScheme S.E.left] (D : Deck P.fam) (h : 0 < d)
    (g : c.Focus e) :
    (ink K).Stair S.E (s.L.pull S.j.left).cls d :=
  Step.stair (c.studio D) (framesE S e) d (c.root h)
    (fun p hp => Rise.clears (c.rise p) hp _ (fun α _ _ => c.fits_turn e α g))
    (fun _ hp _ => c.high hp)

end Scene.Scale
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
