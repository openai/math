module

public import OAI.GroupTheory.Langlands.GC.Orders
public import OAI.GroupTheory.Langlands.GC.GlobalBr
public import OAI.GroupTheory.Langlands.GC.Enlarge
public import OAI.GroupTheory.Langlands.GC.Criterion

/-!
# Base trivial Kummer lines over a number field
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

class Sampling : Prop where
  samples (K : Type) [Field K] [NumberField K] : Samples K

/-- Rich, detecting places. -/
structure Mark (p : ℕ) (S : Finset (Place K)) : Prop extends Rich p S where
  one {A : GMod (GS S)} :
    Line p A → Finite (A.H 1) → Injective ((GS.locs S).locH A 1)

theorem mark [Sampling] (p : ℕ) [Fact p.Prime] :
    ∀ᶠ S : Finset (Place K) in atTop, Mark p S := by
  filter_upwards [rich p,detect_lines (Sampling.samples K) p] with S h k
  exact ⟨h,k⟩

private theorem pow_ratio
    {p : ℕ} {U A B : Type} [CommGroup U] [AddCommGroup A] [AddCommGroup B]
    (i : A →+ Additive U) (q : Additive U →+ B)
    (hi : Injective i) (hq : Surjective q)
    (ei : Exact i (p • ·)) (eq : Exact (p • ·) q) :
    Fredholm.powQ p U = Nat.card B / (Nat.card A : ℝ) := by
  let t : U →* U := powMonoidHom p
  let g : U →* Multiplicative B := q.toMultiplicative
  have r : t.range = g.ker := Subgroup.ext fun x ↦ (eq (.ofMul x)).symm
  let f (x : A) : t.ker := ⟨(i x).toMul,(ei _).mpr ⟨x,rfl⟩⟩
  have b : Bijective f := by
    refine ⟨fun _ _ e ↦ hi (Additive.toMul.injective (congrArg Subtype.val e)),fun x ↦ ?_⟩
    obtain ⟨y,hy⟩ := (ei (.ofMul x.val)).mp x.prop
    exact ⟨y,Subtype.ext (congrArg Additive.toMul hy)⟩
  change (t.range.index : ℝ) / Nat.card t.ker = _
  rw [← Nat.card_congr (Equiv.ofBijective f b), r, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective g hq).toEquiv]
  rfl

variable {p : ℕ} [Fact p.Prime] {S : Finset (Place K)} {A : GMod (GS S)}

theorem Rich.count (h : Rich p S) (l : Line p A) (c : KSeq p (Out.abs A)) :
    Nat.card (A.H 1) = p ^ S.card := by
  have := l.disc
  have b := h.base c
  have e := pow_ratio (b.ι l.triv) b.π (b.ι_inj _) b.π_surj (b.exact_ι _) b.exact_π
  rw [h.ratio,l.card,eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne p)),← pow_succ,
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Finset.card_pos.mpr h.toAmple.nonempty))] at e
  exact_mod_cast e.symm

variable [CFT.LocalFormation] [CFT.BrauerInjection]

theorem Rich.two (h : Rich p S) [DiscreteTopology A] {m r} [NeZero m] (e : m ∣ p ^ r)
    (c : KSeq m (Out.abs A)) :
    Injective ((GS.locs S).locH A 2) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply h.inf_two e c
  apply c.br_inj
  rw [map_zero,map_zero]
  apply Br.loc_detect
  intro v
  have k : A.resH (GS.loc S v) 2 x = 0 := by
    by_cases hv : v ∈ S
    · exact congrFun hx ⟨v,hv⟩
    · exact h.toAmple.loc_zero (fun y ↦ ⟨m,NeZero.ne _,c.kills y⟩) v hv x
  rw [Br.loc,AddMonoidHom.comp_apply,← c.res_br,A.resH_comp,k]
  exact map_zero ((invariant _).comp ((c.res v.loc).i.H 2))

theorem Mark.detect (h : Mark p S) (l : Line p A) (c : KSeq p (Out.abs A)) :
    Detected (GS.locs S) A := by
  have := l.disc
  exact ⟨h.one l (Nat.finite_of_card_ne_zero (by rw [h.toRich.count l c]; exact NeZero.ne _)),
    h.toRich.two (show p ∣ p^1 by simp) c⟩

end OAI.GroupTheory.Langlands.GC
