module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Slice
public import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Coho
public import OAI.NumberTheory.Langlands.AG.Dormant.Euler
public import OAI.NumberTheory.Langlands.AG.KoszETensor

/-!
# Bare classes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Mesh BComplex

lemma Mesh.MD.pair_qi {k : Type} [CommRing k] {X : Mesh k} {L M N : MD X}
    {f : L ⟶ M} {g : M ⟶ N}
    (h : ∀ ⦃A⦄ (x : X.pt A), Function.Injective (f.app x) ∧
      Function.Exact (f.app x) (g.app x) ∧ Function.Surjective (g.app x)) :
    ∃ q : pair f ⟶ N.single 0, CD.QI q := by
  have e {A} (x : X.pt A) : BComplex.SES ((f.single 0).app x) ((g.single 0).app x) :=
    ses_single (h x).1 (h x).2.1 (h x).2.2 0
  exact ⟨⟨fun x => (e x).q,fun a => rel_ext (fun _ => g.nat a _)⟩,fun _ x => (e x).qi⟩

namespace Dormant.Sleep

open Space Mesh

variable {k : Type} [Field k]
variable {X Y : Room k} {A B : CommAlgCat.{0} k}


variable [AtlasInput k] [ChartedAPI k] [ChartedExtra k] [MeshAPI k]

lemma bare {P : X.Gen} {M : EQC X.gd} (m : Clad X M)
    {q : P.val.net ⟶ M.net.single 0} (e : CD.QI q) : Bare X P M := by
  have eqv (i) : Nonempty ((coho P.val i).net ≅ (M.net.single 0).H i) :=
    let ⟨f⟩ := iso_net P i
    have b : MD.Bij (q.H i) := fun _ x => e x i
    ⟨f ≪≫ b.iso⟩
  obtain ⟨f⟩ := eqv 0
  let a := EQC.ofNetIso (can X) (f ≪≫ (M.net.bij_unit 0).iso.symm)
  have v i (h : i ≠ 0) : Van (coho P.val i) := by
    obtain ⟨g⟩ := eqv i
    have z : ((M.net.single 0).H i).Vanish := CD.vanish_single h
    exact van_net (can X) (fun _ x _ => (MD.isoApp g x).injective ((z x _).trans (z x _).symm))
  refine ⟨?_,⟨a⟩,v⟩
  intro i
  obtain rfl|h := eq_or_ne i 0
  · exact clad_iso a.symm m
  · exact clad_van (v i h)

lemma line (h : Set.univ ⊆ X.cap) (L : ELine X.gd) :
    ∃ P, Bare X P L.sheaf ∧ bill X P = WK.enlarge h (WK.LE L) :=
  ⟨⟨WPerf.line L,(WPerf.supp_univ _).mono h⟩,
    bare (clad_line h L) (q := 𝟙 (L.sheaf.net.single 0))
      (fun _ _ => (isEqv_id _).qi),
    (WK.enlarge_of ..).symm⟩

lemma slice (L : ELine X.gd) (s : EStamp X.gd)
    (h : s.supp ⊆ X.cap) {d} (hd : X.Haze d) (hs : s.supp ⊆ d)
    {M} (m : Slice M L s) :
    ∃ P, Bare X P M ∧
      bill X P = WK.mul Set.inter_subset_right (WK.LE L) (WK.koszE s h) := by
  let f := times s L.sheaf
  let P := WPerf.pair f.md (L.mul s.L).bun L.bun
  have p : P.Supp X.cap := by
    intro A fld x q c
    let := fld.toField
    apply WPerf.isZero_pair
    apply times_bij
    intro z
    rw [Subsingleton.elim z q]
    exact fun b => c (h b)
  refine ⟨⟨P,p⟩,?_,?_⟩
  · have b := slice_clad h hd hs m
    obtain ⟨g,t⟩ := m
    obtain ⟨q,e⟩ := MD.pair_qi (f := f.md.net) (g := g.md.net)
      (fun _ x => ⟨times_inj hd hs x.val x.property,t.exact _,t.onto _⟩)
    exact bare b (q := q) e
  · rw [WK.mul_comm _ Set.inter_subset_left,WK.LE,WK.koszE,WK.mul_of]
    symm
    have e : ((WPerf.koszE s).tensor (WPerf.line L)).Iso P :=
      WPerf.tensor_pair (EQC.cross (EQC.tensorComm ..)) (EQC.cross (EQC.tensorLid _))
        _ _ (fun _ _ _ _ => rfl)
    exact WK.of_iso e _ p

end OAI.NumberTheory.Langlands.AG.Dormant.Sleep
