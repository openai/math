module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.ChallengeExact
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sheet.Gild
public import OAI.NumberTheory.Langlands.Ac.Quiver.Abel
public import OAI.NumberTheory.Langlands.DG.StableDiag

/-!
# Positive sums and quotients

Two special relations on the positive diagrams, and their interaction with
Challenge operations.

* A direct sum tests as a direct sum.
* A short exact sequence whose first two terms are realized gives a realization
  of the last term, with an extension also after testing. For this we don't
  have to lift abelian data to an enhanced short exact sequence. Lift the first
  map into the homotopy-category representations and take a Challenge-compatible
  cone; by testing on grid vertices it has the expected diagram.

Thus all mesh crossing and subdivision comparisons can proceed on the ordinary
diagrams, a single binary sequence at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG LatticeModifications

namespace Sheet
open DG.Graph.Rep

variable {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
  {K : Shape} (p : Sheet G T) (r : Rees.Curtain T K)
  {C D : DGCat.{0}}

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

section Sum

open Limits

omit [Preadditive T] in
private lemma twin_plot {A : Ac.{0}} (X Y : p.Q.cat A) :
    Twin (p.plot (bip X Y)) (p.plot X) (p.plot Y) :=
  ⟨p.plotMap bip.fst, p.plotMap bip.snd, fun v =>
    ⟨(bip.inl (X := p.Q.eval v X) (Y := p.Q.eval v Y)).cat, bip.inr.cat,
     bip.inl_fst .., bip.inl_snd .., bip.inr_fst .., bip.inr_snd .., bip.total ..⟩⟩

private lemma twin_window {x y z : G.Rep (Diag K D)} (t : Twin z x y) :
    Twin ((p.window r _).obj z) ((p.window r _).obj x) ((p.window r _).obj y) := by
  obtain ⟨f,g,h⟩ := t
  refine ⟨(p.window r _).map f,(p.window r _).map g, fun v => ?_⟩
  rw [window_app, window_app]
  exact (h v.i).map (vert D (r.vertex v.t)).h

variable {p r}

lemma Draw.sum {H : Heart} {X Y : p.Q.cat H.C} {A : Mint H}
    {x y : G.Rep (Diag K A.metal.C)}
    (d : p.Draw r X A x) (e : p.Draw r Y A y)
    {q : Challenge G} (h : q.OK) :
    ∃ z, p.Draw r (bip X Y) A z ∧ Nonempty (q.val z ≅ q.val x ⊞ q.val y) := by
  obtain ⟨z,t,i⟩ := h.sum x y
  exact ⟨z,(twin_window p r t).iso ((twin_plot p X Y).post A.up) d.some e.some,i⟩

end Sum

section Cone

variable {D : TriCat.{0}}

private lemma close_triangle {x y z z' : G.Rep D} {f : x ⟶ y} {g : y ⟶ z} {g' : y ⟶ z'}
    (t : ∀ i, D.tri (f.app i) (g.app i))
    (t' : ∀ i, D.tri (f.app i) (g'.app i))
    (cancel : ∀ i j (a b : z'.obj i ⟶ z'.obj j), g'.app i ≫ a = g'.app i ≫ b → a = b) :
    Nonempty (z ≅ z') := by
  choose c hc using fun i => (t i).cone_iso (t' i)
  refine ⟨isoMk c ?_⟩
  intro i j e
  rw [← cancel_epi (c i).inv, Iso.inv_hom_id_assoc]
  apply cancel
  calc
    _ = g.app i ≫ z.map e ≫ (c j).hom := by rw [← hc i]; simp
    _ = _ := by rw [← g.naturality_assoc, hc, g'.naturality]

private lemma complete_square {x y z x' y' z' : G.Rep D}
    {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'}
    (a : x ≅ x') (b : y ≅ y') (hf : f = a.hom ≫ f' ≫ b.inv)
    (t : ∀ i, D.tri (f.app i) (g.app i))
    (t' : ∀ i, D.tri (f'.app i) (g'.app i))
    (cancel : ∀ i j (a b : z'.obj i ⟶ z'.obj j), g'.app i ≫ a = g'.app i ≫ b → a = b) :
    Nonempty (z ≅ z') := by
  refine close_triangle (g := b.inv ≫ g) ?_ t' cancel
  intro i
  refine (t i).of_iso (isoAt a i) (isoAt b i) (.refl _) ?_ ?_
  · exact congrArg (·.app i)
      (show f ≫ b.hom = a.hom ≫ f' from by rw [hf]; simp)
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg (·.app i)
      (show g = b.hom ≫ b.inv ≫ g from by simp)

end Cone

private lemma tri_window [Stable D] {x y z : G.Rep (Diag K D)}
    {f : x ⟶ y} {g : y ⟶ z}
    (t : ∀ i, (K ⤇ D).triCat.tri (f.app i) (g.app i)) (v : p.Node) :
    D.triCat.tri (((p.window r _).map f).app v) (((p.window r _).map g).app v) := by
  rw [window_app,window_app]
  exact (vert D (r.vertex v.t)).exact (t _)

variable {p r} [Linear ℚ T]

lemma Draw.step {H : Heart} {X Y Z : p.Q.cat H.C} {A : Mint H}
    {x y : G.Rep (Diag K A.metal.C)}
    (d : p.Draw r X A x) (e : p.Draw r Y A y)
    {q : Challenge G} (h : q.OK) (c : p.Clear r) {u} (m : A.Good u)
    {f' : Mor X Y} {g' : Mor Y Z} (s : ShortExactA f' g') :
    ∃ z, p.Draw r Z A z ∧ (K ⤇ A.metal.C).triCat.ext (q.val x) (q.val y) (q.val z) := by
  let a := d.some
  let b := e.some
  obtain ⟨f,hf⟩ := (c.bijective (d.pale.quiet e.pale)).surjective
    (a.hom ≫ (postF A.up).map (p.plotMap f') ≫ b.inv)
  obtain ⟨z,g,t,ex⟩ := h.cone f
  have sy v := m.exact (p.Q.short_iff.mp s v)
  refine ⟨z,complete_square (D := A.metal.C.triCat)
    (g' := (postF A.up).map (p.plotMap g')) a b hf (tri_window p r t) ?_ ?_,ex⟩
  · intro v
    exact Cuts.shortExact_iff.mp (sy v)
  · intro v w i j he
    let Yv := A.lift (p.Q.eval v Z)
    let Yw := A.lift (p.Q.eval w Z)
    exact (sy v).epic.cancel
      (g := Mor.heart (X := Yv) (Y := Yw) i)
      (g' := Mor.heart (X := Yv) (Y := Yw) j) |>.mp he

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
