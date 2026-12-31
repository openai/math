module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

/-! # Slots and short exact sequences -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
open DC Function

variable {R : Type} [Ring R]

open Studio

/-- An address in a fabric. -/
@[ext] structure Post (D : Type) where
  cut : Set D
  twist : D

variable {D : Type} [AddCommGroup D] [PartialOrder D]
  {F : Fabric R D}

abbrev Post.slot (p : Post D) (F : Fabric R D) := F.slot p.cut p.twist

abbrev Inc (F : Fabric R D) (p q : Post D) : Prop := F.To p.cut p.twist q.cut q.twist

/-- A short exact sequence with incidence maps. -/
structure Pinch (F : Fabric R D) (x y z : Post D) : Prop where
  fst : Inc F x y
  snd : Inc F y z
  ses : SES fst.map.f snd.map.f

variable [IsOrderedAddMonoid D] {K : Set D} {a b : D}

lemma pinch_cut (h : F.Monic K a) (d : D) :
    Pinch F ⟨K,d-a⟩ ⟨K,d⟩ ⟨insert a K,d⟩ where
  fst := F.to_up K (sub_le_self _ h.nonneg)
  snd := F.to_res (Set.subset_insert ..) _
  ses := h.ses d

variable (F)

omit [IsOrderedAddMonoid D] in
lemma to_den {L : Set D} {d e : D} (h : d ≤ e)
    (hc : ∀ c ∈ K, 0 ≤ c → ∃ b ∈ L, 0 ≤ b ∧ d-c ≤ e-b) :
    F.To K d L e := by
  refine ⟨F.mono h, F.den_le fun c ck cn => ?_⟩
  obtain ⟨b,bl,bn,g⟩ := hc c ck cn
  exact (F.mono g).trans (F.le_den bl bn e)

lemma to_insert {d e : D} (h : d ≤ e) (hb : 0 ≤ b) (le : d-a ≤ e-b) :
    F.To (insert a K) d (insert b K) e := by
  refine to_den F h ?_
  rintro c (rfl | ck) cn
  · exact ⟨b,.inl rfl,hb,le⟩
  exact ⟨c,.inr ck,cn,sub_le_sub h le_rfl⟩

/-- `exact_cut` with spelled-out left twist. -/
lemma exact_cut_from (K) (ha : 0 ≤ a) (d x) (h : x ≤ d) (e : x = d-a) :
    Exact (F.up K h).f (F.cut K a d).f := by
  subst x; exact F.exact_cut K ha d

variable {F}

/-- Exact sequence for partitioning a paid interval into two subintervals. -/
lemma pinch_pair (h : F.Monic K a) (hb : 0 ≤ b) (d : D) :
    Pinch F ⟨insert b K,d-a⟩ ⟨insert (a+b) K,d⟩ ⟨insert a K,d⟩ := by
  have nn := add_nonneg h.nonneg hb
  have u := sub_le_self d h.nonneg
  have e := sub_sub d a b
  have f := to_insert F (K := K) u nn e.le
  have g := to_insert F (K := K) le_rfl h.nonneg
    (show d - (a+b) ≤ d - a from e ▸ sub_le_self _ hb)
  have q x : f.map.f ((F.cut K b (d-a)).f x) =
      (F.cut K (a+b) d).f ((F.up K u).f x) := by
    unfold Fabric.cut Fabric.res Fabric.up
    rw [Fabric.To.map_trans, Fabric.To.map_trans]
  have r x : g.map.f ((F.cut K (a+b) d).f x) = (F.cut K a d).f x := by
    unfold Fabric.cut Fabric.res
    rw [Fabric.To.map_trans]
  suffices t : SES f.map.f g.map.f from ⟨f,g,t⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x,rfl⟩ := F.cut_surj K b (d-a) x
    rw [q] at hx
    have p := sub_le_self (d-a) hb
    obtain ⟨z,hz⟩ := (exact_cut_from F K nn d _ (p.trans u) e _).mp hx
    rw [← F.up_up K p u] at hz
    exact (F.exact_cut K hb _ _).mpr ⟨z,h.inj d hz⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨x,rfl⟩ := F.cut_surj K (a+b) d x
      rw [r] at hx
      obtain ⟨y,rfl⟩ := (F.exact_cut K h.nonneg d x).mp hx
      exact ⟨_,q y⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := F.cut_surj K b (d-a) y
      rw [q, r]
      exact (F.exact_cut K h.nonneg d _).mpr ⟨_,rfl⟩
  · intro x
    obtain ⟨x,rfl⟩ := F.cut_surj K a d x
    exact ⟨_,r x⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
