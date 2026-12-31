module

public import OAI.NumberTheory.Langlands.DG.Quot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShuttleSouvenir
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Bight
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ReclaimIdle
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Retitling

Section over a slot inventory can (under a souvenir hypothesis)
be retitled: still a direct seal with new price schedule and tester,
if pairs of cell prices can be squeezed together at some new price.
Uses reclaiming from a raw-cell presentation. Works directly for
the literal plate graph.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Dock

set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S}

open Shuttle

variable (b : Dock z F L)

abbrev Rest := relief (fun _ : Idle => True)

abbrev Souvenir (s : ℕ → ℕ) :=
  Shuttle.Souvenir (z.hedge F L) z.v b.sec (G := Rest) b.gen (0 : Idle) s

structure Titled : Prop where
  ready : b.Ready
  up : b.mode.up
  gift : ∃ s, b.Souvenir s

abbrev planOf {J : Type} (p : J → (F → ℂ)) : J → Price b.D.triCat :=
  fun i => b.price (p i)

variable {T : DGCat.{0}} [Stable T] {J : Type}
    (p : J → (F → ℂ)) (q : J → Price T.triCat)
    (u : Enh b.D T)

@[instance_reducible] def title :
    Seal {
      K := (z.plate F L).graph.shape
      T := T
      eval := u.comp b.batch.diag
      I := J
      price := q
    } where
  S := b.D
  gen := b.batch.diag
  test := u
  price := b.planOf p

variable {b p q u}

abbrev engraving (b : Dock z F L) :=
  engrave (z.hedge F L) z.v (b.gen.row (G := (z.hedge F L).grove.graph) (H := Rest) (0 : Idle))

private theorem relaunch [RoofLaw] {s : ℕ → ℕ} (h : b.Souvenir s)
    (short : Bight (b.planOf p) b.batch)
    {D : DGCat.{0}} [Stable D] {P : J → Price D.triCat}
    (X : (z.plate F L).graph.Rep D.Obj)
    (α : Enh D b.D) (e : X.post α.h ≅ b.batch)
    (d : ∀ i, (P i).Display (b.price (p i)) α.h) :
    ∃ (k : Enh (cpx (Raw (z.hedge F L) z.v)) D)
      (G : (z.plate F L).graph.Rep (cpx (Raw (z.hedge F L) z.v)).Obj),
      Nonempty (α.comp k ≅ b.engraving) ∧ Nonempty (G.post k.h ≅ X) := by
  have n : Bight (b.planOf p) b.gen := by
    intro a t
    obtain ⟨x, rfl⟩ := (z.nameEquiv F L).surjective a
    obtain ⟨y, rfl⟩ := (z.nameEquiv F L).surjective t
    exact short x y
  let Y := X.pre (z.tab F L)
  let g : Y.post α.h ≅ b.gen := Bow.widenIso _ _ e
  have ns := n.pull d g
  have rest : RestEdge Y := by
    intro x y f
    apply ns.faithful d
    rw [α.h.map_id]
    exact RestEdge.of_iso h.rest g x y f
  let a : Rest.Obj := (0 : Idle)
  have : Subsingleton Rest.Obj := inferInstanceAs (Subsingleton Idle)
  let row : (Y.row a).post α.h ≅ b.gen.row a :=
    Graph.Rep.isoPre g (Graph.row _ _ a)
  obtain ⟨k, rk, w⟩ := h.read.lift h.hinged (fun x y => n (x, a) (y, a)) d row
  let Z := restExtend ((caught (z.hedge F L) z.v).post (cpx.ι _)) Rest
  refine ⟨k, Z.pre (z.names F L), w, ?_⟩
  obtain ⟨i⟩ := ((restExtend_rest ((caught (z.hedge F L) z.v).post (cpx.ι _)) Rest).post k.h).row
    rest a rk.some
  exact ⟨Graph.Rep.isoPre i (z.names F L)⟩

variable [SealLaw] [RoofLaw]

theorem Titled.retitle
    (h : b.Titled)
    (ne : Nonempty J)
    (safe : ∀ i, p i ∈ F.cone.tube)
    (complete : ∀ i, (q i).DirectComplete)
    (display : ∀ i, (b.price (p i)).Display (q i) u.h)
    (short : Bight (b.planOf p) b.batch) :
    (b.title p q u).Spec .direct := by
  obtain ⟨s, hs⟩ := h.gift
  obtain ⟨i⟩ := ne
  have starts : (b.title p q u).Starts .direct :=
    ⟨⟨Iso.refl _⟩, (display i).reflectsIsomorphisms, display, fun j =>
      ⟨fun _ => (h.ready.complete _ (safe j)).direct h.up, False.elim⟩⟩
  refine starts.rebase (fun i => ⟨fun _ => complete i, False.elim⟩)
    trivial i (hs.whole (safe i)) (fun _ x => Price.StrongSeq.finite x) ?_
  intro t _ α e d
  change α.comp t.gen ≅ b.batch.diag at e
  obtain ⟨w⟩ := sketch_iso.mp ⟨e⟩
  rw [ReadsRaw.comp_sketch, Graph.Rep.sketch_diag] at w
  obtain ⟨k, G, z, v⟩ := relaunch hs short t.gen.sketch α w d
  refine ⟨k, G.diag, z, sketch_iso.mpr ?_⟩
  rw [ReadsRaw.comp_sketch, Graph.Rep.sketch_diag]
  exact v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Dock
