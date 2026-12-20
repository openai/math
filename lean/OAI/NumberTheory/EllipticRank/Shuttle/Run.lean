module
public import OAI.NumberTheory.EllipticRank.Shuttle.Send

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi
variable {z : Input} {r : Zoom z} {m : Mill z} {M : Mill r.high}

namespace Shuttle
variable {c : Chute r m M}
variable {X Y Z T : M.C.Obj} {x y v t : m.C.Obj}
variable {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
variable (p : Shuttle c X x) (q : Shuttle c Y y) (k : Shuttle c Z v)

variable (R : (X ×ₕ Y).Sub)

theorem send_dom :
    p.send R.dom = ((p.prod q).send R).dom := by
  simp only [Obj.Sub.dom,Descends.push_eq_image]
  exact (Knot.fst p q).image R

theorem send_range :
    q.send R.range = ((p.prod q).send R).range := by
  simp only [Obj.Sub.range,Descends.push_eq_image]
  exact (Knot.snd p q).image R

theorem send_relImage (U : X.Sub) :
    q.send (R.relImage U) = ((p.prod q).send R).relImage (p.send U) := by
  simp [Obj.Sub.relImage, send_range p q]

theorem send_relPreimage (V : Y.Sub) :
    p.send (R.relPreimage V) = ((p.prod q).send R).relPreimage (q.send V) := by
  simp [Obj.Sub.relPreimage, send_dom p q]

private theorem vert_eq {G : Scale} {κ : Sig G} {C : HX G κ} {X Y : C.Obj} (R : (X ×ₕ Y).Sub) :
    R.vert = R.relImage ⊥ := by ext; simp [hx_mem]

theorem send_vert : q.send R.vert = ((p.prod q).send R).vert := by
  rw [vert_eq,vert_eq,send_relImage p q,send_bot]

/-- Shuttling relations takes graph to graph. -/
theorem graph_ok (h : R.IsGraph ⊤) : ((p.prod q).send R).IsGraph ⊤ := by
  simp only [Obj.Sub.isGraph_iff, leAt_top] at h ⊢
  rw [←send_dom p q, ←send_vert p q, ←p.send_top, ←q.send_bot]
  exact ⟨p.send_mono h.1,q.send_mono h.2⟩

/-- Transfer morphisms by shuttling the graph. Below we show identity, composite and sum
preservation. -/
def run (f : X ⟶ₕ Y) : x ⟶ₕ y := ⟨_,p.graph_ok q _ f.isGraph⟩

theorem send_graph (f : X ⟶ₕ Y) :
    (p.prod q).send f.graph = (p.run q f).graph := rfl

theorem send_image (f : X ⟶ₕ Y) (U : X.Sub) :
    q.send (f.image U) = (p.run q f).image (p.send U) := p.send_relImage q _ _

theorem send_preimage (f : X ⟶ₕ Y) (V : Y.Sub) :
    p.send (f.preimage V) = (p.run q f).preimage (q.send V) := p.send_relPreimage q _ _

private theorem graph_eq {G : Scale} {κ : Sig G} {C : HX G κ} {X Y : C.Obj} (f : X ⟶ₕ Y) :
    f.graph = ((Hom.id _).pair f).image ⊤ := by
  ext; simp [hx_mem,Obj.El.ext_iff]

/-- Criterion useful for spelled maps. Also a stepping stone to `run_comp`. -/
theorem Knot.run {p : Shuttle c X x} {q : Shuttle c Y y} {f g} (h : p.Knot q f g) :
    p.run q f = g := by
  apply Hom.graph_injective
  rw [←send_graph, graph_eq, graph_eq, ((id p).pair h).image, send_top]

private theorem after_eq {G : Scale} {κ : Sig G} {C : HX G κ} {X Y Z : C.Obj}
    (R : (X ×ₕ Y).Sub) (S : (Y ×ₕ Z).Sub) :
    S.after R =
    ((Hom.fst X _).pair ((Hom.snd Y Z).comp (Hom.snd ..))).image
      (((Hom.fst X _).pair ((Hom.fst Y Z).comp (Hom.snd ..))).preimage R ⊓
        (Hom.snd ..).preimage S) := by
  ext a
  simp [hx_mem,Obj.El.ext_iff]

  constructor
  · rintro ⟨y,hy⟩
    refine ⟨a.fst.pair (y.pair a.snd),?_⟩
    simpa using hy
  · rintro ⟨x,hx,h,h'⟩
    refine ⟨x.snd.fst,?_⟩
    rw [←h,←h',Obj.El.eta]
    exact hx

theorem Knot.preimage {p : Shuttle c X x} {q : Shuttle c Y y} {f g} (h : p.Knot q f g) (V : Y.Sub) :
    p.send (f.preimage V) = g.preimage (q.send V) := by rw [send_preimage p q, h.run]

theorem send_after (S : (Y ×ₕ Z).Sub) :
    (p.prod k).send (S.after R) = ((q.prod k).send S).after ((p.prod q).send R) := by
  have h := Knot.snd p (q.prod k)
  have g := Knot.fst p (q.prod k)
  rw [after_eq,after_eq,(g.pair ((Knot.snd q k).comp h)).image,send_inf,
    (g.pair ((Knot.fst q k).comp h)).preimage, h.preimage]

theorem run_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    p.run k (g.comp f) = (q.run k g).comp (p.run q f) :=
  Hom.graph_injective (p.send_after q k _ _)

@[simp] theorem run_id : p.run p (Hom.id _) = Hom.id _ := (Knot.id _).run

@[simp] theorem run_zero : p.run q 0 = 0 := (Knot.zero ..).run

@[simp] theorem run_fst : (p.prod q).run p (Hom.fst _ _) = Hom.fst _ _ :=
  (Knot.fst ..).run

@[simp] theorem run_snd : (p.prod q).run q (Hom.snd _ _) = Hom.snd _ _ :=
  (Knot.snd ..).run

@[simp] theorem run_eval (i : I) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    (p.pow I).run p (Hom.eval (fun _ => X) i) = Hom.eval (fun _ => x) i :=
  (Knot.eval ..).run

@[simp] theorem run_pair (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) :
    p.run (q.prod k) (f.pair g) = (p.run q f).pair (p.run k g) := by
  have h0 := p.run_comp (q.prod k) q (Hom.fst ..) (f.pair g)
  rw [show (Hom.fst ..).comp (f.pair g) = f from Hom.ext fun _ => by simp, run_fst] at h0
  have h1 := p.run_comp (q.prod k) k (Hom.snd ..) (f.pair g)
  rw [show (Hom.snd ..).comp (f.pair g) = g from Hom.ext fun _ => by simp, run_snd] at h1
  rw [h0,h1]
  exact Hom.ext fun _ => by simp

@[simp] theorem run_add (f g : X ⟶ₕ Y) :
    p.run q (f + g) = p.run q f + p.run q g := by
  rw [show f + g = (Hom.fst Y Y + Hom.snd _ _).comp (f.pair g)
    from Hom.ext fun _ => by simp,
    p.run_comp (q.prod q),
    run_pair, ((Knot.fst q q).add (Knot.snd q q)).run]
  exact Hom.ext fun _ => by simp

end Shuttle
end OAI.NumberTheory.EllipticRank.FQ
