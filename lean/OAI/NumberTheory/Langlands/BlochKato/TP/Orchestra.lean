module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Chevron
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Spark
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Law
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Guard
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMore

/-!
# Ordinary scalar assumptions for transporting coated operators

We gather the ordinary movement equations' hypotheses with a
coarse existence statement. The latter pays some multiple of the
stamp on the target end. (This is not the stronger, controlled
existence input needed to build coats.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Local Fabric Armor

namespace ENV

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  (X : Warp R (Paint K))
  (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) (D : Finset (Place ℚ))

structure Orchestra : Prop where
  sound : Sound ρ D
  clips (m) : Clips (p^m) (X.F m)
  spark (m) : Spark (X.F m)
  echo (m) : Echo (X.F m)
  chevron (m) : Chevron (X.F m)
  edge (m) {x y} {E : Seam K} (ne : x ≠ y) (h : Neat E) : (X.F m).Silent {seam x y E}
  stamp (m) {x y} {E : Seam K} (ne : x ≠ y) (h : Neat E) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} (tariff K D a x 1)),
      Tinted m ρ V

variable {X ρ D}

structure Score (ρ : AbsGal ℚ →* Matrix I I ℤ_[p]) {m x y : ℕ} {E : Seam K} {d : Paint K}
    (V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} d)) : Prop where
  nn : 0 ≤ d
  snd : d.2 = 0
  tint : Tinted m ρ V

theorem Orchestra.music (o : Orchestra X ρ D) (m) {x y} {E : Seam K} (ne : x ≠ y) (h : Neat E) :
    ∃ d, ∃ V : Matrix I I ((X.F m).Op (X.F m) {seam x y E} d), Score ρ V := by
  obtain ⟨a,ha,V,hV⟩ := o.stamp m ne h
  exact ⟨_,V, tariff_nonneg ha zero_le_one, rfl, hV⟩

end ENV

namespace Studio.Fabric

variable {R P S : Type} [Ring R]
  [AddCommGroup P] [AddCommGroup S]
  [Lattice P] [PartialOrder S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
  {F G : Fabric R (Twist P S)} {K : Set (Twist P S)}

theorem Spokes.silent {ι : Type} [Fintype ι] (s : F.Spokes G ι)
    (h : F.Silent K) : G.Silent K :=
  fun d hd => (h d hd).imp fun _ ⟨g,i⟩ => ⟨s.monic g,i⟩

theorem Probe.OK.silent_singleton {e b} {u : F.Probe G e b} (p : u.OK)
    {c} (hc : 0 ≤ c) (h : F.Silent {c}) : G.Silent {c} :=
  fun d hd => (h d hd).imp fun _ ⟨g,i⟩ => ⟨p.monic_singleton hc g,i⟩

end Studio.Fabric

namespace ENV

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}

namespace Coat

variable {x y : ℕ} {E : Seam K}
    {ax cx ay cy l h b : ℝ} {r : Paint K}

theorem Price.neat (e : O.Price D x y E ax cx ay cy l h b r) : Neat E :=
  Armor.neat e.sash

theorem Crew.edge (c : O.Crew ρ D) (o : Orchestra X ρ D)
    (m) (ne : x ≠ y) (e : Neat E) (z A C) :
    ((T.patch z A C).F m).Silent {seam x y E} :=
  ((c.ok z A C).good m).silent_singleton (seam_nonneg e.nonneg)
    (((X.F m).powSpokes I).silent (o.edge m ne e))

end Coat
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
