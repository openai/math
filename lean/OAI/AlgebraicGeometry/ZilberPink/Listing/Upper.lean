module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Candidates

/-!
# Upper approximation to amplitude

If we can recognize (semidecide) special points, we can also
recognize special subvarieties using density and our finite list
of candidates. That lets us certify upper bounds for amplitude.

Compare plan. Here we do the search over points as a search over
singletons, using the same format as elsewhere (`Set` tasks).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open Groups (FI)

variable (T : Tile)

def recognizePointTask [ERep T.I] [Easy T.I] : ETask :=
  INPUT p : Set (T.Pow 1), ALL (_ : p ⊆ T.base 1) (_ : ZI p) (_ : p.Finite),
    semi (T.special 1 p)

def lowerTask [ERep T.I] [Easy T.I] : ETask :=
  INPUT (Y : Set (T.Pow 1)) (d : ℕ), ALL (_ : ZI Y) (_ : ZC Y) (_ : Y ⊆ T.base 1),
    semi (d ≤ T.a Y)

variable {T} (hs : T.Spec)
include hs

lemma zero_iff {Z : Set (T.Pow 1)} (i : ZI Z) (c : ZC Z) (sub : Z ⊆ T.base 1) :
    T.a Z ≤ dimZ Z ↔ T.special 1 Z := by
  have u := hs.sp i sub
  exact ⟨fun h => ((hs.irr u).eq_of_dimZ i.nonempty c (subset_specialClosure _) h) ▸ u,
    fun h => dimZ_mono (hs.minimal h subset_rfl)⟩

-- Here candidates may be arbitrary; test just the proper closed ones.

lemma point_criterion {Z : Set (T.Pow 1)} (i : ZI Z) (c : ZC Z) (sub : Z ⊆ T.base 1)
    {l : Finset (Set (T.Pow 1))} (hl : ∀ W, Optimal (T.special 1) Z W → W ∈ l) :
    T.special 1 Z ↔
      ∃ p : {p // Coded p}, p.1 ⊆ T.base 1 ∧ p.1 ⊆ Z ∧ ZI p.1 ∧ p.1.Finite ∧
        T.special 1 p.1 ∧ ∀ W ∈ l, ZC W → W ⊂ Z → ¬ p.1 ⊆ W := by
  constructor
  · intro h
    let bad := l.filter (fun W => ZC W ∧ W ⊂ Z)
    have cb W (hW : W ∈ bad) := (Finset.mem_filter.mp hW).2.1
    have ns : ¬ {x ∈ Z | T.special 1 {x}} ⊆ ⋃ W ∈ bad, W := by
      intro k
      have sub' := zcl_minimal k (zc_biUnion bad.finite_toSet cb)
      rw [hs.dense h] at sub'
      obtain ⟨W,hW,s⟩ := i.subset_biUnion bad.finite_toSet cb sub'
      exact (Finset.mem_filter.mp hW).2.2.2 s
    obtain ⟨x,⟨xz,hx⟩,n⟩ := not_subset.mp ns
    exact ⟨⟨{x}, ⟨zk_singleton, hs.defined hx⟩⟩, singleton_subset_iff.mpr (sub xz),
      singleton_subset_iff.mpr xz, zi_singleton,
      finite_singleton x, hx, fun W hW cW s k =>
      n (mem_iUnion₂.mpr ⟨W, Finset.mem_filter.mpr ⟨hW,cW,s⟩, k rfl⟩)⟩
  · rintro ⟨p,-,pz,pi,-,hp,n⟩
    obtain ⟨W,o,pw,d⟩ := exists_optimalFor (amplitude_stable (T.special 1)) pi pz
    rcases o.subset.eq_or_ssubset with rfl | s
    · have k := (zero_iff hs pi (hs.closed hp) (pz.trans sub)).mpr hp
      apply (zero_iff hs i c sub).mp
      unfold Tile.a at *
      omega
    · exact (n W (hl W o) (o.zc c) s pw).elim

section
variable [ERep T.I] [Easy T.I]
variable (hb : T.Bounded) (hp : Can (recognizePointTask T))
include hb hp

lemma semi_special :
    Can (INPUT Z, ALL (_ : ZI Z) (_ : ZC Z) (_ : Z ⊆ T.base 1), semi (T.special 1 Z)) := by
  have := eff_base hs
  unfold recognizePointTask at hp
  eff_intro Z i c sub
  eff_obtain l h := (can_base hs hb) Z c.zlc sub
  · eff
  rw [point_criterion hs i c sub h]
  eff

lemma semi_upper :
    Can (INPUT (Y : Set (T.Pow 1)) (d : ℕ), ALL (_ : ZI Y) (_ : Y ⊆ T.base 1), semi (T.a Y ≤ d)) := by
  have := eff_base hs
  have := semi_special hs hb hp
  eff_intro Y d i s
  eff_semi_via ∃ Z : {Z // Coded Z}, ZI Z.1 ∧ ZC Z.1 ∧ Z.1 ⊆ T.base 1 ∧ Y ⊆ Z.1 ∧
    T.special 1 Z.1 ∧ dimZ Z.1 ≤ d
  · eff
  · constructor
    · rintro ⟨_,_,_,_,yz,sp,h⟩
      exact (dimZ_mono (hs.minimal sp yz)).trans h
    · intro h
      have sp := hs.sp i s
      exact ⟨⟨_,⟨(hs.closed sp).zk, hs.defined sp⟩⟩,hs.irr sp,hs.closed sp,hs.sub sp,
        subset_specialClosure _,sp,h⟩

lemma can_amplitude (hl : Can (lowerTask T)) : Can (amplitudeTask T) := by
  have := semi_upper hs hb hp
  unfold lowerTask at hl
  eff_intro Y i c s
  eff_obtain d h : FIND d, T.a Y ≤ d ∧ d ≤ T.a Y
  · eff_search
    · exact ⟨_,le_rfl,le_rfl⟩
    · eff
    · eff
  eff_via d
  · eff
  · exact h.2.antisymm h.1

end
end OAI.AlgebraicGeometry.ZilberPink.Listing
