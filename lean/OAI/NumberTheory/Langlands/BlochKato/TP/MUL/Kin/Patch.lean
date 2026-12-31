module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Plaid
public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Floatpost.BuoyLine

/-!
Detecting operator identities via patches (flat floating charts with a mesh).
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Studio.Fabric Filter

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {Λ : Type} [Ring Λ] {F : Fabric Λ (HD I K)}

structure Patch (F : Fabric Λ (HD I K)) (D : Set (HD I K)) extends
    F.Chart Floatpost.pole D where
  mesh : Mesh K

def patches (F : Fabric Λ (HD I K)) (D : Set (HD I K)) : Filter (Patch F D) :=
  (F.charts Floatpost.pole atTop D).bind fun c => atTop.map (Patch.mk c)

variable {D : Set (HD I K)} {P : Patch F D} {x y : ℕ}

section
omit [Stabilizers K] [SecondCountableTopology K] [HasContact K]
lemma eventually_patches {r : Patch F D → Prop} :
    (∀ᶠ P in patches F D, r P) ↔
    ∀ᶠ c in F.charts Floatpost.pole atTop D, ∀ᶠ m in atTop, r ⟨c,m⟩ := Iff.rfl

def Patch.buoy (P : Patch F D) (x : ℕ) := (P.s x).buoy

abbrev Tile (P : Patch F D) := Duet P.T

lemma Tile.covers (t : Tile P x y) :
    F.Covers {mark x (P.buoy x).pole, mark y (P.buoy y).pole} P.L := by
  apply Covers.ofGuards
  rintro _ (rfl|h) _
  · exact P.sees t.left
  · rw [Set.mem_singleton_iff.mp h]; exact P.sees t.right

lemma tile_eventually (ne : x ≠ y) : ∀ᶠ P in patches F D, Tile P x y :=
  eventually_patches.mpr <|
    ((chart_axis x).and (chart_axis y)).mono fun _ h => .of_forall fun _ => ⟨ne,h.1,h.2⟩

end

lemma Hall.eligible (H : Hall F) {E : HS I K} (ne : x ≠ y) (nn : 0 ≤ E) (sh : E.Short) :
    ∀ᶠ P in patches F D,
      HEligible (seam x y E) (mark x (P.buoy x).pole) (mark y (P.buoy y).pole) ∨
      HEligible (seam x y E) (mark y (P.buoy y).pole) (mark x (P.buoy x).pole) :=
  eventually_patches.mpr <|
    (chart_pair (Floatpost.legible H.fleetline ne nn sh) ne).mono
      fun _ h => .of_forall fun _ => h

theorem Hall.check (H : Hall F) (bare : Bare (hRoad I K) D)
    {r} {f g : F.Op F D r}
    (h : ∀ᶠ P in patches F D, f.restrict P.down = g.restrict P.down) : f = g := by
  apply ChartFaithful.compare H.faithful bare
  exact (eventually_patches.mp h).mono fun _ hm => hm.exists.choose_spec

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
