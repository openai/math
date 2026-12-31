module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Console

/-!
A key calibration with the color image of a plain receipt.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas

open _root_.CategoryTheory DG DG.Brand Hall Carousel

open Bill
set_option backward.isDefEq.lazyProjDelta false

variable {K : DGCat.{0}} {M : Type}
namespace Record

variable {V W : Venue Bill.Index} {N : Medal Bill.Index}
    [Stable V.O] [Stable V.C] [Stable W.O] [Stable W.C] [Stable N.O] [Stable N.C]
    {X : Panel V N} {Y : Panel W N} {c : Clapper M K}
variable {t : ℚ} {L : Passport N.venue W}
    {a : Act K V.A W.A} {b : Act K V.O W.O} (D : Record X Y c t L a b)

/-- Color comparison word. -/
def playback : Brand (Enh V.A W.C) :=
  pre X.book.m (pre (Medal.read (X.g t) X.book) D.left) *
    post L.c (Medal.solo (X.g t) X.book)⁻¹ *
    pre (X.g t).a L.blue⁻¹

lemma playback_eq :
    post Y.book.p (pre (X.g t).a D.plain * post D.trip (Medal.solo (X.g t) X.book))⁻¹ *
      pre (L.comp (X.g t)).a Y.book.left =
    D.playback := by
  have z := (D.stanza.comp D.g_stanza D.fit).color
  rw [map_one,mul_one] at z
  have m := (eq_mul_inv_iff_mul_eq.mpr z.symm)
  rw [m,map_inv]
  unfold playback
  simp only [Passport.comp,post_comp,Medal.solo,map_inv,map_mul]
  group

def afterplay : Brand (Enh V.A W.C) :=
  post Y.book.p (vertex c.dst D.stop.plain)⁻¹ * pre (a.h.obj c.dst) Y.book.left

lemma calibration (hy : Y.book.Fits) (f : c.src ⟶ c.dst) :
    Across D.playback D.afterplay
      (postMap Y.book.p (preMap X.book.m (D.root.pay f)))
      (postMap W.j (D.color.pay f)) := by
  have p := D.invoice.plain_pay D.stops (D.stanza.comp D.g_stanza D.fit) f
  have q := post_natural hy.left (D.color.pay f)
  rw [← playback_eq,afterplay,map_inv,map_inv]
  exact p.symm.trans (q.adapt (postMap_postMap ..) .refl)

variable (d : Stop K X.book X.book) (h : Act K V.O V.O)

/-- Last-leg comparison. -/
@[instance_reducible] def leftIso :
    D.trip.h ⋙ Y.book.p.h ≅ L.c.h := by
  have leg : D.left.Fits (Y.book.p.comp D.trip) L.c := by
    have t : D.left.Fits (Y.book.p.comp D.trip) (L.c.comp N.venue.C.eta) := D.stanza.left
    rw [DGCat.Obj.comp_eta] at t
    exact t
  exact NatIso.ofComponents (fun u => (leg.vertex u).iso) fun {_ _} f => by
    have a := vertex_natural leg f
    rw [DGCat.Obj.comp_h_map] at a
    exact a.comm

lemma sig_leftIso (u) : sig (D.leftIso.app u) = vertex u D.left := Fits.sig_iso _

/-- Single-wire calibration.
`root`: from lens plain reading into the guild wire.
`add`: from color wire to the color image of the plain wire.
`cue`: from the lead on the plain wire to the receipt source.
Route `λ` from lead(c) on lens color to image of receipt.
-/
def inColor (X : Panel V N) (t : ℚ) (z : V.A.Obj)
    (root : Brand N.A.Obj) (add : Brand N.C.Obj) : Brand N.C.Obj :=
  (vertex z (Medal.solo (X.g t) X.book))⁻¹ * push N.j root * add⁻¹

include D in
lemma inColor_fits (z : V.A.Obj) {u : N.A.Obj} {v : N.C.Obj} {root : Brand N.A.Obj}
    {add : Brand N.C.Obj} (r : root.Fits ((X.g t).a.ob z) u) (j : add.Fits v (N.j.ob u)) :
    (inColor X t z root add).Fits ((X.cast.H.Γ t).obj (X.book.m.ob z)) v :=
  ((D.g_stanza.plain.vertex z).symm.trans (r.push N.j)).trans j.symm

def path (z : V.A.Obj) (u : N.A.Obj) (root : Brand N.A.Obj) (add : Brand N.C.Obj)
    (cue : Brand W.A.Obj) : Brand W.C.Obj :=
  sig (D.leftIso.app ((X.cast.H.Γ t).obj (X.book.m.ob z))) *
    push L.c (inColor X t z root add) *
    (push L.c add * (vertex u L.blue)⁻¹ * push W.j cue)

lemma path_eq (z : V.A.Obj) {u : N.A.Obj} {root : Brand N.A.Obj}
    (r : root.Fits ((X.g t).a.ob z) u) (add : Brand N.C.Obj) (cue : Brand W.A.Obj) :
    D.path z u root add cue = vertex z D.playback * push W.j (push L.a root * cue) := by
  simp only [path,inColor,sig_leftIso,playback,map_mul,map_inv,vertex_pre,vertex_post]
  have k := naturality D.fit.blue r
  rw [push_comp,push_comp] at k
  change push W.j (push L.a root) * vertex u L.blue =
    vertex ((X.g t).a.ob z) L.blue * push L.c (push N.j root) at k
  rw [eq_mul_inv_iff_mul_eq.mpr k]
  group
  rfl

lemma hears (hy : Y.book.Fits) (z : V.A.Obj) {u : N.A.Obj} {root : Brand N.A.Obj}
    (r : root.Fits ((X.g t).a.ob z) u) (add : Brand N.C.Obj)
    {cue : Brand W.A.Obj} {m : M} {v w : W.A.Obj} {cash : v ⟶ w}
    {δ : Brand W.A.Obj}
    (note : Across (push L.a root * cue) δ
      (atV (D.color.pay (c.cue ≫ c.tap m)) z) cash) :
    Across (D.path z u root add cue) (vertex z D.afterplay * push W.j δ)
      (Y.cast.left.map ((D.duo d h).stage.β.app (X.book.m.ob z)) ≫
        Y.cast.left.map (((D.duo d h).stage.tap m).app (X.book.m.ob z)))
      (W.j.h.map cash) := by
  rw [D.path_eq z r, ← Y.cast.left.map_comp]
  have p := (D.calibration hy (c.cue ≫ c.tap m)).vertex z
  rw [atV_postMap,atV_preMap,atV_postMap] at p
  have q := p.trans (note.push W.j)
  rw [← D.root.pay_comp, atV_comp] at q
  exact q

end Record
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas
