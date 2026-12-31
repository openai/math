module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Replate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Board
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sheet.Window
import OAI.NumberTheory.Langlands.BUP.Assemble
import OAI.NumberTheory.Langlands.UltraStable
import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Compatibility of replating with drawing

Use resolution to show all coordinates are in the bulk, and as usual
obtain the graph representation in the pre-category by pointwise assembly.
Window coordinates coincide with the replated diagram, simply by checking
before taking the quotient.
-/

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Replate

open _root_.CategoryTheory DG LatticeModifications
open DG.Graph.Rep

variable {G : DG.Graph} {K : Shape} {I : Type} {U : UFrame I}

section

variable {C : I → DGCat.{0}} (L : BUP U C)

lemma isoRep (x y : G.Rep L.pre.Obj)
    (h : ∀ i, x.post (L.eval i).h ≅ y.post (L.eval i).h) : Nonempty (x ≅ y) := by
  choose a e using fun v => L.pre_iso_exists (X := x.obj v) (Y := y.obj v)
    (fun i => isoAt (h i) v)
  refine ⟨isoMk a fun f => L.pre_hom_ext fun i => ?_⟩
  rw [(L.eval i).h.map_comp, (L.eval i).h.map_comp, e, e]
  exact (h i).hom.naturality f

lemma assemble (x : ∀ i, G.Rep (Diag K (C i)))
    (h : ∀ v k, L.Bulk (fun i => ((x i).obj v).ob k)) :
    ∃ w : G.Rep (Diag K L.pre),
      ∀ i, Nonempty (w.post ((L.eval i).enh.post K).h ≅ x i) := by
  let z (v) := L.assemble (fun i => (x i).obj v) (h v)
  let e (v i) : (L.look i).h.obj (z v) ≅ (x i).obj v :=
    eqToIso (L.assemble_proj _ _ i)
  choose a ea using fun v t (f : G.edge v t) =>
    L.hom_exists (f := z v) (g := z t)
      (fun i => (e v i).hom ≫ (x i).map f ≫ (e t i).inv)
  refine ⟨⟨z, fun f => a _ _ f⟩, fun i => ?_⟩
  rw [Strict.enh_post, Strict.enh_h]
  refine ⟨isoMk (fun v => e v i) fun {v t} f => ?_⟩
  change (L.look i).h.map (a v t f) ≫ (e t i).hom = _
  rw [ea, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end

variable {T : Type} [SmallCategory T] [Preadditive T] {p : Sheet G T}
    {r : Rees.Curtain T K} (b : Replate U p.Q)

/-- Raw diagram in the pre-category. -/
def wire : p.grid.Rep b.L.pre.Obj where
  obj v := b.raw (p.Q.dot v)
  map e := b.rawMap (p.Q.jump ⟨_,_,e⟩)

omit [Preadditive T] in
def wireIso (i) :
    b.wire.post (b.L.eval i).h ≅ (p.plot (b.Y i)).post (b.A i).up :=
  isoMk (fun _ => Iso.refl _) fun e =>
    (Category.comp_id _).trans ((b.eval_rawMap (p.Q.jump ⟨_,_,e⟩) i).trans
      (Category.id_comp _).symm)

variable (x : ∀ i, G.Rep (Diag K (b.M i).C))
  (d : ∀ i, p.Draw r (b.Y i) (b.A i) (x i))

include d

lemma bulk_rep [Linear ℚ T] (hp : p.Clear r) (v k) :
    b.L.Bulk (fun i => ((x i).obj v).ob k) := by
  obtain ⟨n,hn⟩ := hp.single v
  have s := (Metal.matchesNow U b.M).bulk_stable
  refine (hn _).generates (Diag.pi (fun i => (x i).obj v)) _ s (fun t h => ?_) k
  let j : p.Node := ⟨v,t,h⟩
  refine s.via_iso ?_ (b.bulk (p.Q.dot j))
  exact DGCat.piIso fun i => (isoAt (d i).some j).symm

lemma reads_wire (w : G.Rep (Diag K b.L.pre))
    (z : ∀ i, Nonempty (w.post ((b.L.eval i).enh.post K).h ≅ x i)) :
    Nonempty ((p.window r _).obj w ≅ b.wire) := by
  refine isoRep _ _ _ (fun i => ?_ ≪≫ (b.wireIso i).symm)
  let a := p.windowPost r w (b.L.eval i).enh
  have a' :
      (p.window r _).obj (w.post ((b.L.eval i).enh.post K).h) ≅
      ((p.window r _).obj w).post (b.L.eval i).h := by
    rw [← Strict.enh_h]
    exact a
  exact a'.symm ≪≫ (p.window r _).mapIso (z i).some ≪≫ (d i).some

public theorem medal [Linear ℚ T] [U.CI] [BUP.Law] (hp : p.Clear r) :
    ∃ w : G.Rep (Diag K b.L.pre),
      (∀ i, Nonempty (w.post ((b.L.eval i).enh.post K).h ≅ x i)) ∧
      p.Draw r b.issue (foil b.eg) (w.post (b.L.q.post K).h) := by
  obtain ⟨w,z⟩ := assemble _ x (b.bulk_rep x d hp)
  exact ⟨w,z,⟨p.windowPost r w b.L.q ≪≫ isoPost (b.reads_wire x d w z).some _⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Replate
