module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament.PersistAccessor

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
variable {P : Places} {o : Ornament P}

theorem persistence (o : Ornament P) : Persistence o.mark :=
  persists_iff.mp o.persists

theorem On.dense {G : Rig} {S : HSystem P G} (h : o.On S) : o.On S.dense :=
  ⟨o.persistence.dense h.1, fun L hL => S.denseEmb.gen.obeys (h.2 L hL)⟩

theorem On.zoom {G : Rig} {S : HSystem P G} (h : o.On S) (r : ℝ) : o.On (S.zoom r) :=
  ⟨o.embed (S.zoomEmb rfl) h.1, fun L hL => (S.valEmb rfl).gen.obeys (h.2 L hL)⟩

theorem On.ul {I : Type} [Nonempty I] {G : I → Rig} {S : ∀ i, HSystem P (G i)}
    (l : Ultrafilter I) (h : ∀ i, o.On (S i)) :
    o.On (HSystem.ul l S) :=
  ⟨o.persistence.ul l (fun i => (h i).1),
   fun L hL => HSystem.obeys_ul (.of_forall fun i => (h i).2 L hL)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
