module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Gazette.Shoal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsWarp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Strong
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Archive
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Spools.SpoolsOp

/-!
# Landing on the wires
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Filter Studio Scale Fabric
open scoped Classical Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {I : Batch}

abbrev weekly (s : Stage K) (p : ℕ) [Fact p.Prime] (S : Finset (Place ℚ)) :
    Gazette K s.E p :=
  ⟨s.spools.warp p, S⟩

open Armor

def weeklyPeel (s : Stage K) (T : Zoom s.E) (I : Batch) (p : ℕ) [Fact p.Prime]
    (S : Finset (Place ℚ)) :
    Peel T I (pairCell s p) (weekly s p S).F Bool where
  sp n := s.spools.spokes (digit p (height p n)) Bool

variable {s : Stage K} {T : Zoom s.E} {p : ℕ} [Fact p.Prime] {S : Finset (Place ℚ)}
  {J : Type} [Fintype J] [DecidableEq J] {ρ : AbsGal ℚ → Matrix J J ℤ_[p]}
  {v : Roll (T.fleet (vaults s p I)) J}

local notation "g" => weekly s p S
local notation "L" => weeklyPeel s T I p S

lemma weekly_land (hs : Strong s) (hρ : Sound ρ S) (h : Archive s T S ρ v) :
    ∃ m, (g).Tarnish ρ m ∧ (g).Landing L v m := by
  have main (x y : ℕ) (a : Seam K) :
      ∃ f : ∀ n, Matrix J J (((g).F n).Op ((g).F n) {seam x y a} ((g).cost x n)),
        ∀ (_ : x ≠ y) (ha : Postcard a),
        (∀ᶠ n in uf.f, Tinted (height p n) ρ (f n)) ∧
        ∀ i j, (L).Images (Gazette.bar_cart ha x y) (draw_tax S x)
          (v.move x y (HS.const I a) (tax S x) i j) (fun n => f n i j) := by
    by_cases e : x ≠ y ∧ Postcard a
    swap
    · exact ⟨0, fun h₁ h₂ => (e ⟨h₁,h₂⟩).elim⟩
    obtain ⟨u,f,_,_,ink,tint⟩ := h e.1 e.2
    refine ⟨f, fun ne ha => ⟨tint.mono fun _ t => t.2,
      fun i j => ⟨_, ink i j, ?_⟩⟩⟩
    obtain ⟨_,_,ah⟩ := ha
    filter_upwards [tint] with n t b
    exact t.1.natural t.2 (hs.spark _) hρ ne ah (((L).sp n).pr _ b) i j
      (add_zero _).le (zero_add _).le
  choose m hm using main
  exact ⟨m, fun x y ne a ha => (hm x y a ne ha).1, fun x y ne a ha => (hm x y a ne ha).2⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
