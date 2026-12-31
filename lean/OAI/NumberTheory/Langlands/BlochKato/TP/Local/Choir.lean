module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixed.FixedStage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack

/-!
# Stage interface for chime production
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}


namespace Local

/-- Elements are sums of images from cycles in wide twists, intertwining all
light actions seen through guards. -/
def Reach (wide : D → Prop) (e : ℕ → ℝ →+o D) (l : ∀ i, Lit p F (e i)) : Prop :=
  ∀ (K : Set D), K.Finite → F.Reg K →
    ∀ d (x : F.slot K d),
      ∃ (ι : Type) (_ : Fintype ι) (t : ι → D)
        (f : ∀ j, (F.slot K (t j)).cycles 0 →ₗ[R] F.slot K d)
        (y : ∀ j, (F.slot K (t j)).cycles 0),
        (∀ j, wide (t j)) ∧
        ∑ j, f j (y j) = x ∧
        ∀ j i, (∃ u ≥ 0, F.Guard K (e i u)) →
          ∀ (src : F.Seen (e i) K (t j)) (tgt : F.Seen (e i) K d) z v,
          f j ((((l i).act src z).cycles 0) v) =
            ((l i).act tgt z).f (f j v)

def Chimes.Reachable
    {B : Spools R D} {n : ℕ → Pin →+o D} {G : ℕ → Globe}
    {C : Carillon B n G} (L : Chimes C) (wide : D → Prop) : Prop :=
  ∀ p [Fact p.Prime] M (h : PPrimary p M),
    Reach (B.F M) wide _ (L.clock p M h).lit

end Local
end OAI.NumberTheory.Langlands.BlochKato.TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local
open Studio Studio.Lens

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

/-- Compatibility of arithmetic actions with Lens on the ambient. -/
def Sync (V : Fixed K) {G} (C : Carillon V.stage.spools (tack K) G) : Prop :=
  ∀ i M x, ∃ f : Module.End V.E.R (V.M M), Lens.map f = (C.act i M).run x

/-- Chimes exist when the Frame and actor inputs are in place. -/
structure Choir : Prop where
  chamber {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [MeasurableSpace K] [BorelSpace K]
      (V : Fixed K) {G} (C : Carillon V.stage.spools (tack K) G) :
    V.stage.Primed →
    (∀ U, (V.stage.F U).Reveals (baseScore K)
      ((V.P.bar V.b).sat (V.X U)) (T V.E.R (V.M U)).id) →
    (∀ i, (G i).Works) →
    Sync V C →
    ∃ L : Chimes C, L.Reachable V.stage.bed.Wide

theorem Choir.chimes (h : Choir) (V : Fixed K) {G} (C : Carillon V.stage.spools (tack K) G) :
    V.stage.Primed →
    (∀ U, (V.stage.F U).Reveals (baseScore K)
      ((V.P.bar V.b).sat (V.X U)) (T V.E.R (V.M U)).id) →
    (∀ i, (G i).Works) →
    Sync V C →
    Nonempty (Chimes C) := by
  intro p r w s
  obtain ⟨L,-⟩ := h.chamber V C p r w s
  exact ⟨L⟩
