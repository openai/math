module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.CargoPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Rosette

/-!
# Comparing genuine projections

At each board and dressing of depths with native victory, any secure
map hitting the raw test will do for the fixed-depth comparison.
This is how we cover any of the genuine projected maps.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open _root_.Filter

section

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {g : Gaze E X} {v : Vial E} {F : Submodule E.R v.full} {Δ : Type}

/-- The projected map, seen as a projection into full test. -/
def AimedAt (g : Gaze E X) (p : v.Parcel X Δ) (F : Submodule E.R v.full) : Prop :=
  ∃ r : RayAt X Δ (v.fill F), Aimed g r ∧ ∀ x i j, (r x i j).val = p x i j

theorem Secure.aimedAt {p : v.Parcel X Δ} (s : Secure g v p)
    (gc : g.Clear) (fit : v.raw ≤ F) : AimedAt g p F := by
  let σ (_ : Unit) := v.fill F
  let r : Ray X Δ σ := fun _ ↦
    LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
      (LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ p).codRestrict F
        (fun x ↦ fit (s.raw x i j))
  have lead : Leads g (pure ()) σ r := by
    intro d ε _
    rw [eventually_pure]
    refine (E.h_mono ?_ Set.Subset.rfl).trans ((s.leak d).trans bot_le)
    intro x hx
    exact LinearMap.mem_ker.mpr (funext fun i ↦ funext fun j ↦
      congrArg Subtype.val (congrFun (congrFun (LinearMap.mem_ker.mp hx) i) j))
  exact ⟨r (), lead.aimed gc, fun _ _ _ ↦ rfl⟩

namespace Gallery

def Accredited (G : Gallery E) (g : Gaze E X) (Δ : Type) (r w : ℕ) : Prop :=
  ∀ᶠ b in FIN.boards, ∀ y, ∀ᶠ i in depths,
    Accord g Δ (G.display b y i) G.exam w r ∧
    ∀ p : (G.vial b i.1).Parcel X Δ, Secure g _ p → AimedAt g p (G.test b y i)

theorem Victory.accredited {G : Gallery E} {r w : ℕ} {z : ℝ}
    (v : G.Victory g Δ r w) (gc : g.Clear) (tag : G.Value r z) :
    G.Accredited g Δ r w := by
  filter_upwards [v, tag.good] with b vb tb
  intro y
  filter_upwards [vb y, tb y] with i vi ti
  exact ⟨vi, fun _ s ↦ s.aimedAt gc ti.1⟩

end Gallery

end

open Studio CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {z : Zenith R c.χ A e}
  {S : Finset VPlace} {tr : Routes c S} {a : Axes A.b}
  {f : Orb z.sound c.q S} {d₀ : Dress e tr}
  {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {m : I → Mode c J} {r : ℕ}

theorem Triumph.accredited (t : Triumph True r m z tr a f d₀) :
    (d₀.main.gallery A.T a).Accredited (f.gaze a c.R) Δ r (total m) :=
  t.victory.accredited (f.clear a _) t.venture.offer.toValue

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
