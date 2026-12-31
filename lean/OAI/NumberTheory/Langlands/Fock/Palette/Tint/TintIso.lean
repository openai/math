module

public import OAI.NumberTheory.Langlands.Fock.Palette.TintLift
public import OAI.NumberTheory.Langlands.Fock.Through

/-! The tint comparisons, as ordinary isomorphisms. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock.Palette.Tint

open _root_.CategoryTheory DG

variable {V : Type} {wire : V → V → Type}
    {A B D : DGCat.{0}} {b : Palette wire B}
    {E : Ac.{0}} {X : Type} {tick : X → X → Type}
    {w : Wallpaper E wire tick} {j : E ⥤ A.Obj}
    {π : Enh B D} {m} {f : w.Move m} {M : Bia A D D}

variable (q : (b.push π).Tint j f M)

def hue (x i) : M.obj (j.obj x) (π.ob (b.obj i)) ≅ π.ob (b.obj (f.dest x i)) :=
  (q.link x i).iso

theorem change {x y i k} (g : Mor x y) (a : wire i k) :
    Through (q.hue x i) (q.hue y k)
      (M.map (j.map g.cat) (π.h.map (b.arr a)))
      (π.h.map (b.arr (f.send g a))) := by
  apply Cord.eq
  rw [hue, hue, ← Cord.seq_cord, ← Cord.seq_cord, (q.link ..).iso_cord, (q.link ..).iso_cord]
  exact q.nat g a

theorem fixed (x) {i k} (a : wire i k) :
    Through (q.hue x i) (q.hue x k)
      ((M.left (j.obj x)).h.map (π.h.map (b.arr a)))
      (π.h.map (b.arr (f.send (aid x) a))) := by
  rw [← M.map_left, ← j.map_id x]
  exact q.change (aid x) a

theorem loop {x y i} (g : Mor x y) (a : wire i i) (h : b.arr a = 𝟙 _) :
    Through (q.hue x i) (q.hue y i)
      ((M.right (π.ob (b.obj i))).h.map (j.map g.cat))
      (π.h.map (b.arr (f.send g a))) := by
  have t := q.change g a
  rw [h, π.h.map_id] at t
  rw [← M.map_right]
  exact t

/-- With faithful display, mere liftability implies natural liftability
on all the wires (not just steps). -/
theorem Lifts.wires {F : Bia A B B} {p : Projection π π F M} (h : q.Lifts p)
    (faith : ∀ x i k, Function.Injective
      (fun g : F.obj (j.obj x) (b.obj i) ⟶ b.obj k => π.h.map g)) :
    ∃ e : ∀ x i, F.obj (j.obj x) (b.obj i) ≅ b.obj (f.dest x i),
    ∀ {x y i k} (g : Mor x y) (a : wire i k),
      Through (e x i) (e y k) (F.map (j.map g.cat) (b.arr a)) (b.arr (f.send g a)) := by
  choose u l route using h
  refine ⟨fun x i => (l x i).iso, fun {x y i k} g a => ?_⟩
  apply faith
  apply Cord.eq
  change π.route (cord (_ ≫ _)) = π.route (cord (_ ≫ _))
  rw [← Cord.seq_cord, ← Cord.seq_cord, (l ..).iso_cord, (l ..).iso_cord,
    π.route_seq _ _ (l y k).src.symm, π.route_seq _ _ (l x i).tgt,
    route, route, ← Cord.seq_assoc]
  have s : π.route (cord (F.map (j.map g.cat) (b.arr a))) ≫ₛ p.atPair (j.obj y) (b.obj k) =
      p.atPair (j.obj x) (b.obj i) ≫ₛ M.twin (seedArrow j g) ((b.push π).line a) :=
    p.nat (seedArrow j g) (b.line a)
  rw [s, Cord.seq_assoc, q.nat, Cord.seq_assoc]
  rfl

end OAI.NumberTheory.Langlands.Fock.Palette.Tint
