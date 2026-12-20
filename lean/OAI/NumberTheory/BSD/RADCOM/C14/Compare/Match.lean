module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Second
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Column
import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Zones

/-!
# Choosing Frobenius pairing with matching coordinates

Use a fixed sufficiently large finite dyadic grid; at sufficiently
large primes the columns match even modulo p (as opposed to the
maximal ideal). This handles the congruences in the remaining
horizontal test.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Compare
open LitMult Filter

variable {E : Curve} {p : Nat.Primes}

/-- Column match on every sector and pair of labels used. -/
@[expose] public def Pairing.Match (R : Pairing E.dyadic p) (q : ℕ) : Prop :=
  ∀ g ∈ R.labels, ∀ S ∈ R.sectors, ∀ v ∈ S, ∀ d : Coord,
    Matches v q (d.label (R.g g S).val) (d.label g.val)

private lemma residue (g : E.Point KB) (v : Abs (some p)) (d : Coord)
    (hu : UnitDen v (d.label g)) :
    v.abs (brkt (column (d.label (E.gal v.frob g))) (column (d.label g) ^ p.val)) < 1 := by
  rw [show d.label (E.gal v.frob g) =
    (d.label g).map v.frob.toRingHom from d.label_map v.frob.toRingHom _]
  have hb := hu.column true
  revert hb
  cases d.label g with
  | none =>
    intro _
    simp [brkt, zero_pow p.prop.ne_zero]
  | some x =>
    intro hb
    rw [brkt, ← neg_sub, AbsoluteValue.map_neg]
    simpa using (v.isFrob_frob x hb)

private lemma grid_choice (E : Curve) :
    ∃ s : Finset E.dyadic, Enough s ∧
    ∀ᶠ p in cofinite, ∃ u : Finset (Zone (some p)), u.sup id = ⊤ ∧
      ∀ g ∈ s, ∀ S ∈ u, ∃ g' ∈ s, S.Sends 1 g g' := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (3 / δ) (by norm_num : (1 : ℝ) < 2^2)
  have hn := E.grid_le_dyadic n
  let i : E.grid (2^n) ↪ E.dyadic := ⟨AddSubgroup.inclusion hn, AddSubgroup.inclusion_injective _⟩
  refine ⟨Finset.univ.map i, ?_, ?_⟩
  · rw [Enough,Finset.card_map,Finset.card_univ,E.card_grid]
    push_cast
    rw [pow_right_comm]
    exact (div_le_iff₀ δ_pos).mp h.le
  · filter_upwards [E.eventually_zones _ hn] with p hp
    obtain ⟨u,cov,e⟩ := hp
    refine ⟨u,cov,fun g hg S hS => ?_⟩
    obtain ⟨f,hf⟩ := e S hS
    obtain ⟨z,-,rfl⟩ := Finset.mem_map.mp hg
    exact ⟨i (f z),Finset.mem_map_of_mem i (Finset.mem_univ _),hf z⟩

public theorem pairing (E : Curve) :
    ∀ᶠ p in cofinite, ∃ R : Pairing E.dyadic p, R.Correct ∧ R.Match p.val ∧
      (Pairing.plain p R.labels).Match 1 := by
  obtain ⟨s,hs,grid⟩ := grid_choice E
  have low : ∀ᶠ p in cofinite, ∀ g ∈ s, ∀ (d : Coord) (v : Abs (some p)),
      UnitDen v (d.label g.val) :=
    s.eventually_all.mpr fun _ _ => eventually_all.mpr fun _ => cofinite_unitDen _
  have high : ∀ᶠ p in cofinite, ∀ g ∈ s, ∀ g' ∈ s, ∀ (d : Coord) (v : Abs (some p)),
      E.gal v.frob g.val = g'.val → Matches v p.val (d.label g'.val) (d.label g.val) := by
    refine s.eventually_all.mpr fun g hg => s.eventually_all.mpr fun g' _ =>
      eventually_all.mpr fun d => ?_
    filter_upwards [low, cofinite_matches (d.label g'.val) (d.label g.val)] with p l m v e
    apply m
    rw [← e]
    exact residue _ _ _ (l _ hg d v)
  filter_upwards [grid,low,high] with p gr l h
  obtain ⟨u,cov,e⟩ := gr
  choose! f mem sends using e
  refine ⟨⟨s,u,f⟩, ⟨hs,cov,sends⟩, ?_, ?_⟩
  · intro g hg S hS v hv d
    exact h g hg _ (mem g hg S hS) d v
      (zpow_one v.frob ▸ sends g hg S hS v hv)
  · intro g hg _ _ v _ d
    exact (l g hg d v).refl

end OAI.NumberTheory.BSD.RADCOM.Compare
