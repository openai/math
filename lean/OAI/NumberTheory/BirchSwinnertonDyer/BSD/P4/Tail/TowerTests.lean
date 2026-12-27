module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pointwise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Tower tests for filtered tail systems

Insertion test on the annulus and separation with guard, from
pointwise data on a diagram of towers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Functor Limits Opposite Filter

namespace BSD.P4.Tail

open P3.Stars SharedCat

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {C : Type*} [Category* C] [Abelian C]

def towerStep {J : Type*} [Category* J] (D : J ⥤ Tower C) {d : ℝ} (hd : 0 ≤ d) :
    D ⋙ Sys.towerShift d ⟶ D where
  app i := Sys.towerTr hd (D.obj i)
  naturality _ _ f := NatTrans.ext (funext fun _ => ((D.map f).naturality _).symm)


lemma tower_insert [LinearOrder ι] (D : Subtype p ⥤ Tower C) {ℓ : ℝ} {bw : ι → ℝ}
    (h : ∀ t, ∃ (Y : Subtype p ⥤ C) (g : D ⋙ (evaluation _ _).obj (op t) ⟶ Y),
      (∀ i, IsSES ((D.obj i).map (homOfLE
        (show t ≤ t + 1 from le_add_of_nonneg_right zero_le_one)).op) (g.app i)) ∧
      AcyclicInsert Y ℓ bw) :
    AcyclicInsert ((D ⋙ Sys.q) ⋙ Sys.gr) ℓ bw := by
  let f := towerStep D zero_le_one
  have : Mono f :=
    (NatTrans.mono_iff_mono_app _).mpr fun i =>
      (NatTrans.mono_iff_mono_app _).mpr fun t =>
        ((h t.unop).choose_spec.choose_spec.1 i).mono
  have s := IsSES.cokernel f
  have inserts : AcyclicInsert (cokernel f) ℓ bw := by
    refine AcyclicInsert.of_pointwise fun t => ?_
    obtain ⟨Y, g, hg, ins⟩ := h t.unop
    let E := (evaluation _ C).obj t
    have s₁ : IsSES (whiskerRight f E) g := IsSES.of_app hg
    have s₂ : IsSES (whiskerRight f E) (whiskerRight (cokernel.π f) E) :=
      IsSES.of_app fun i => (s.app i).map E
    exact ins.transport (s₁.isCokernel.coconePointUniqueUpToIso s₂.isCokernel)

  let π : D ⋙ Sys.q ⟶ (D ⋙ Sys.q) ⋙ Sys.gr :=
    { app _ := Sys.grπ _
      naturality _ _ _ := Sys.grπ_naturality _ }
  have s₁ : IsSES (whiskerRight f Sys.q) (whiskerRight (cokernel.π f) Sys.q) :=
    IsSES.of_app fun i => (s.app i).map Sys.q
  have s₂ : IsSES (whiskerRight f Sys.q) π := by
    refine IsSES.of_app fun i => ?_
    have := (s₁.app i).mono
    exact IsSES.cokernel _
  exact (inserts.post Sys.q).transport
    (s₁.isCokernel.coconePointUniqueUpToIso s₂.isCokernel)

lemma guard_q {s t : Square (Tower C)} (f : s ⟶ t)
    (h : ∀ᶠ r in atTop, Guard (((evaluation _ _).obj (op r)).mapSquare.map f)) :
    Guard (Sys.q.mapSquare.map f) := by
  rw [Guard.map_iff, ← Sys.q.map_zero, ← Sys.q.map_zero, Sys.q_map_eq_iff, Sys.q_map_eq_iff]
  exact ⟨h.mono (fun _ hr => ((Guard.map_iff _ f).mp hr).1),
    h.mono (fun _ hr => ((Guard.map_iff _ f).mp hr).2)⟩

lemma tower_guard (D : Subtype p ⥤ Tower C)
    (c : BinaryCut ι G) (hc : c.Within p) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ᶠ r in atTop,
      Guard (cutMap c hc (whiskerRight (towerStep D hd) ((evaluation _ C).obj (op r))))) :
    Guard (trSquare hd (cutSquare c hc (D ⋙ Sys.q))) := by
  change Guard (cutMap c hc (whiskerLeft (D ⋙ Sys.q) (Sys.trNat hd)))
  refine guard_cut_factor c hc _
    (whiskerLeft D (Sys.shiftQ d).hom)
    (whiskerRight (towerStep D hd) Sys.q)
    (guard_q (cutMap c hc (towerStep D hd)) h) ?_
  exact fun _ => (Category.id_comp _).symm

end BSD.P4.Tail

end OAI.NumberTheory.BirchSwinnertonDyer
