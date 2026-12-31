module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Strand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Pearl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Shines.Orbit

/-! # Walking a Moon pulse -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications DG Emission Supply PIT Cuisine Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type}
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F G : Face} {m : S.Records} {n : T.Records}
  {h : Perch x U F G m} {h' : Perch y V F G n}

variable [GeneralizedBooleanAlgebra M]
  {c : Trolley h M} {c' : Trolley h' M} {v : h.seed} {p : h.tX.Packet}
  {v' : h'.seed} {p' : h'.tX.Packet}

namespace Rod
open Bench Bandstand

variable {r R : Thread.Coast x.waters} {a b : Aglet I}
  {Z : DGCat.{0}} {θ : hall U x F m ⟶ Z} {s : Scanner Z}
  {H : Heart} {B : Bandstand s H} {k : Flute x U F m s.high H}
  {A : Cache.Tour B θ k}

theorem through_walk (sun : Shines U x F m)
    (hr : x.Sounding U r) (hR : x.Sounding U R) (d : ∀ᶠ i in U.f, Disjoint (r i) (R i))
    (st : Antennas.StrictTour A)
    (p : Batch (x.machine m).N) (pb : ∃ z, ∀ᶠ i in U.f, (x i).bench.rank ((x.machine m).value p i) ≤ z)
    (w : Freight.Tour (Leap (x.machine m)) a b)
    {ξ : Qty} (nodes : w.Nodes (fun a => Live U x F m a ∧ a.width = ξ))
    (uses : w.All (fun f => f.Rises U R))
    (valid : (w.map Leap.jump).Valid (k.tube.mount (Tube.haulTour p))) :
    let ha := nodes.ends.1.1
    let hb := nodes.ends.2.1
    let X : Cord U x := ⟨(x.machine m).value p, pb⟩
    let Y := tUnit _ ⊗ₒ X
    ∃ j : ha.littoral .direct hr ≅ hb.littoral .direct hr,
      (A.line (seed ha Y)).Matches (A.line (seed hb Y)) (θ.h.map (j.hom.app Y))
        ((w.map Leap.jump).eval _ valid).hom := by
  let X : Cord U x := ⟨(x.machine m).value p, pb⟩
  let Y := tUnit _ ⊗ₒ X
  induction w with
  | atom f =>
    obtain ⟨j, jh⟩ := sun.step hr hR d nodes.1.1 nodes.2.1
      (nodes.1.2.trans nodes.2.2.symm) f uses
    refine ⟨j, ?_⟩
    obtain ⟨g, e, m⟩ := jh X
    have rd := (A.reads_iff A).mp (st.reads g)
    erw [e, m] at rd
    exact rd
  | symm _ ih =>
    obtain ⟨j, m⟩ := ih nodes uses valid
    exact ⟨j.symm, Line.Matches.inv (i := θ.h.mapIso (DG.Graph.Rep.isoAt j Y)) m⟩
  | trans _ _ ih ih' =>
    obtain ⟨i, l⟩ := ih nodes.1 uses.1 valid.1
    obtain ⟨j, r⟩ := ih' nodes.2 uses.2 valid.2
    have mat := l.comp r
    erw [← Functor.map_comp] at mat
    exact ⟨i ≪≫ j, mat⟩
end Rod

open Bench Rod

theorem Pearl.strike {d : Trolley h M} {r R : Thread.Coast h.ey.waters}
    (k : Pearl c d v p R) (sun : Shines U h.ey G m)
    (hr : h.ey.Sounding U r) (hR : h.ey.Sounding U R)
    (disj : ∀ᶠ i in U.f, Disjoint (r i) (R i))
    (eq : c.Ω = d.Ω) (b : c.Backing) (b' : d.Backing)
    (l : Luff c v p) (l' : Luff d v p) (μ : M) :
    ∃ (j : l.core.littoral .direct hr ≅ l'.core.littoral .direct hr)
      (z : l.tgt ≅ l'.tgt),
      l.arrow μ ≫ z.hom = j.hom.app l.payload ≫ l'.arrow μ := by
  have nodes : k.walk.Nodes (fun a => Live U h.ey G m a ∧ a.width = c.moon.width) :=
    k.nodes.mono fun _ e =>
      ⟨⟨⟨e.1.1.usage, e.1.1.width⟩, e.1.2⟩, ⟨e.2.1.usage, e.2.1.width⟩, e.2.2⟩
  obtain ⟨j, mat⟩ := through_walk sun hr hR disj k.strict (Trolley.wx (x := x) h v p)
    l.wax.2 k.walk nodes k.uses k.valid
  erw [k.iso] at mat
  have P := l.paid k.A b k.high
  rw [eq] at P
  exact ⟨j, Anchors.closeBoth _ _ _ <|
    Anchors.square _ _ _ _ P (l'.paid k.A b' k.high') k.pulse _ mat μ⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
