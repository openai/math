module
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
public import OAI.NumberTheory.BSD.C07.Trial.Cross
import OAI.NumberTheory.BSD.C04.Packet.Frob
import OAI.NumberTheory.BSD.Central.Arith.Selector

/-!
# Round trips preserve packets

For a round trip crossing to the band offset by i and back, if the
inserted endomorphism preserves packets of one depth at every label, so
does the composite. This is at a place with a fixed duration, for a
restriction family with the arithmetic sector relabeling law.

For a given packet we can work sector by sector in a finite splitting such
that Frobenius relabeling of the packet in question is uniform on each sector.
-/

public noncomputable section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual

namespace OAI.NumberTheory.BSD

private theorem map_trip {A : AC} {v : A.BarePlace}
    {ι : Type} [Fintype ι] {w : ι → A.BarePlace} (h : v.Splits w)
    {X Y Z : A.Bundle} {t : ℝ} {U : (v.R t X).Cut} {W : (v.R t Z).Cut}
    {a : v.R t X ⟶ₒ v.R t Y} {b : v.R t Y ⟶ₒ v.R t Z}
    {f : v.R t Y ⟶ₒ v.R t Y}
    (hm : ∀ i, ∃ V : (v.R t Y).Cut,
      ((w i).sel _ ∘ₒ a).map U ≤ V ∧ f.map V ≤ V ∧ ((w i).sel _ ∘ₒ b).map V ≤ W) :
    (b ∘ₒ f ∘ₒ a).map U ≤ W := by
  apply Hom.map_le.mpr
  intro x hx
  apply (h.mem_iff W _).mpr
  intro i
  obtain ⟨V, ha, hf, hb⟩ := hm i
  have v₀ : (w i).sel _ (a x) ∈ V := Hom.map_le.mp ha hx
  have v₂ : (w i).sel _ (b (f ((w i).sel _ (a x)))) ∈ W :=
    Hom.map_le.mp hb (Hom.map_le.mp hf v₀)
  refine Hom.mem_map.mpr ⟨_, v₂, ?_⟩
  have cut {N : A.Bundle} (g : v.R t N ⟶ₒ (w i).R t Z) (z) :
      g ((w i).sel _ z) = g z :=
    DFunLike.congr_fun (((h.branch i).selector (v.isLocal_red t _)).right
      ((w i).isLocal_red t _) g) z
  exact (cut (N := Z) (v.down ..) _).trans
    (cut (N := Y) (v.down .. ∘ₒ b ∘ₒ f) _)

namespace ArithSys

variable {S : ArithSys} {E : Geo} {p : Nat.Primes}

private theorem invertSector {x : S.A.BarePlace} {g g' : Dyad} {i : ℤ}
    (h : S.FrobTest E p i x g g') : S.FrobTest E p (-i) x g' g := by
  obtain ⟨_, _, _, _, rfl, h⟩ := h
  exact S.frobTest_spot h.symm

/-- A sector splitting allowing Frobenius relabeling at a given label. -/
theorem exists_sectorRelabel (S : ArithSys) (hp : E.Good p) (i : ℤ) (g : Dyad) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → S.A.BarePlace),
      (S.place p).Splits w ∧ ∀ k, ∃ g', S.FrobTest E p i (w k) g g' := by
  obtain ⟨n, hn⟩ := Dyad.exists_mem_grid g
  have h (x : Dyad) : x ∈ Set.range (Dyad.ofGrid n) ↔ (2^n : ℕ) • x = 0 := by
    rw [← Dyad.grid_iff_smul]
    exact ⟨by rintro ⟨y,rfl⟩; exact y.2, fun h => ⟨⟨_,h⟩, rfl⟩⟩
  obtain ⟨ι, _, w, hs, ht⟩ :=
    S.exists_splits_frobTest hp (by positivity) (Dyad.ofGrid_injective n) h
  refine ⟨ι, inferInstance, w, hs, fun k => ?_⟩
  obtain ⟨_, hτ⟩ := ht k i
  exact ⟨_, hτ ⟨_,hn⟩⟩

end ArithSys

namespace PacketLawOne

variable {S : ArithSys} {E : Geo}
variable {X : RDiag S.A (goodPrimes E)}
variable {a : ℝ} {y : (B : Box) → (w : ℝ) → Dyad → ℝ → (X.slot B w).Cutᵒᵈ}
variable {B C D : Box} {t w d : ℝ} {i : ℤ} {p : goodPrimes E}

theorem roundTrip (h : PacketLawOne (S.goodEnv E) (S.relabel E) X a y)
    (ht : 0 < t) (hc : CrossAt p i t B C) (hd : CrossAt p (-i) t C D)
    {f : (S.place p).R t (X.slot C w) ⟶ₒ (S.place p).R t (X.slot C w)}
    (hf : ∀ g, f.map ((S.place p).spec t _ (ofDual (y C w g d))) ≤
      (S.place p).spec t _ (ofDual (y C w g d))) (g : Dyad) :
    (X.roundTrip (S.place p) t B C D w f).map
      ((S.place p).spec t _ (ofDual (y B w g d))) ≤
        (S.place p).spec t _ (ofDual (y D w g d)) := by
  obtain ⟨_, _, _, hs, hg⟩ := S.exists_sectorRelabel p.2 (-i) g
  apply map_trip hs
  intro k
  obtain ⟨g', hg'⟩ := hg k
  have hj := ArithSys.invertSector hg'
  rw [neg_neg] at hj
  exact ⟨_, h.cross p ht hc w hj d, hf g', h.cross p ht hd w hg' d⟩

end PacketLawOne
end OAI.NumberTheory.BSD
