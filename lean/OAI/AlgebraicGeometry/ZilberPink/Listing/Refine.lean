module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Optimality
public import OAI.AlgebraicGeometry.ZilberPink.Listing.Components

/-!
# Refining a list

A partial list is allowed to consist just of candidates and upper bounds on
their defects. But suppose we guarantee coverage — every optimum occurs and
with its *exact* defect. The list can then be refined to the exact answer.
We can also find the special closures without further bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

variable {S : Type} [Var S] (special : Set S → Prop)

def Sound (X : Set S) (l : Finset (Set S × ℕ)) : Prop :=
  ∀ p ∈ l, ZI p.1 ∧ p.1 ⊆ X ∧ defect special p.1 ≤ p.2

def Covers (X : Set S) (l : Finset (Set S × ℕ)) : Prop :=
  ∀ Z, Optimal special X Z → (Z, defect special Z) ∈ l

def ExactList (X : Set S) (l : Finset (Set S × ℕ)) : Prop :=
  ∀ Z d, (Z,d) ∈ l ↔ Optimal special X Z ∧ defect special Z = d

def refineList (l : Finset (Set S × ℕ)) :=
  l.filter fun p => ∀ q ∈ l, p.1 ⊆ q.1 → q.2 ≤ p.2 → p = q

def exactTask [QForm S] [Code S] : ETask :=
  INPUT X, ALL _ : ZLC X, FIND l, ExactList special X l

variable {special} {X : Set S} {l : Finset (Set S × ℕ)}

lemma refine_exact (hs : Sound special X l) (hc : Covers special X l) :
    ExactList special X (refineList l) := by
  intro Z d
  rw [refineList, Finset.mem_filter]
  constructor
  · rintro ⟨hz,h⟩
    obtain ⟨hi,hx,hd⟩ := hs _ hz
    obtain ⟨W,hw,k,e⟩ := exists_optimalFor (amplitude_stable special) hi hx
    rw [← defect_cast, ← defect_cast, Int.ofNat_le] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h _ (hc W hw) k (e.trans hd))
    exact ⟨hw,rfl⟩
  · rintro ⟨ho,rfl⟩
    refine ⟨hc Z ho, ?_⟩
    rintro ⟨W,d⟩ hw (hsub : Z ⊆ W) (hle : d ≤ defect special Z)
    obtain ⟨hi,hx,(hd : defect special W ≤ d)⟩ := hs _ hw
    rcases hsub.eq_or_ssubset with rfl | lt
    · rw [le_antisymm hd hle]
    · have i := ho.lt_of_ssubset (amplitude_stable _) hi hx lt
      rw [← defect_cast, ← defect_cast, Int.ofNat_lt] at i
      exact (i.not_ge (hd.trans hle)).elim

lemma special_iff (hs : SpecialSpec special) :
    special X ↔ ZC X ∧ Optimal special X X ∧ defect special X = 0 := by
  constructor
  · intro h
    refine ⟨hs.closed _ h, (comp_self.mpr (hs.irr _ h)).optimalFor _, ?_⟩
    exact Nat.sub_eq_zero_of_le (dimZ_mono (hs.minimal h subset_rfl))
  · rintro ⟨c,opt,h⟩
    have k := hs.sp opt.irr
    rwa [(hs.irr _ k).eq_of_dimZ opt.nonempty c (subset_specialClosure _)
      (Nat.sub_eq_zero_iff_le.mp h)]

variable [QForm S] [Code S]

lemma can_exact_of_cover
    (h : Can (INPUT X, ALL _ : ZLC X, FIND l, Sound special X l ∧ Covers special X l)) :
    Can (exactTask special) := by
  eff_intro X hx
  eff_obtain l hl := h X hx
  · eff
  eff_use refineList l
  · unfold refineList; eff
  · exact refine_exact hl.1 hl.2

lemma eff_special (hs : SpecialSpec special) (h : Can (exactTask special)) : Eff special := by
  eff_intro X
  eff_cases hx : ZC X
  · eff
  · eff_obtain l hl := h X hx.zlc
    · eff
    rw [special_iff hs, and_iff_right hx, ← hl]
    eff
  · eff_false
    exact fun sp => hx (hs.closed _ sp)

lemma can_specialClosure (hs : SpecialSpec special) (hd : ∀ W, special W → Defined W)
    (h : Can (exactTask special)) :
    Can (INPUT (Z : Set S) (d : ℕ), ALL (_ : ZI Z) (_ : defect special Z = d),
      getE (specialClosure special Z)) := by
  have := eff_special hs h
  eff_intro Z d hi hz
  have he : dimZ Z + d = amplitude special Z := by
    rw [← hz, defect]
    exact Nat.add_sub_of_le (dimZ_le_amplitude _)
  eff_obtain W hW : FIND W : {W // Coded W},
      special W.1 ∧ Z ⊆ W.1 ∧ dimZ W.1 = dimZ Z + d
  · eff_search
    · have k := hs.sp hi
      exact ⟨⟨_, ⟨(hs.closed _ k).zk, hd _ k⟩⟩, k, subset_specialClosure _, he.symm⟩
    · eff
    · eff
  eff_via W.1
  · eff
  · exact (hs.eq_specialClosure_iff hW.1 hi hW.2.1).mpr (hW.2.2.trans he).le

end OAI.AlgebraicGeometry.ZilberPink.Listing
