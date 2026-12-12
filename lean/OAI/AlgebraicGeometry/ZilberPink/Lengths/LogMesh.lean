module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Enlargement
public import OAI.AlgebraicGeometry.ZilberPink.Lengths.Synchronization

/-!
# Transactions on a logarithmic mesh

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds VolumeComparison PriceSelection Groups Grid Transport Filter Nonstandard

def count (k : ℝ) := ⌊Real.log k⌋₊ + 1
def step (a b k : ℝ) (i : Fin (count k)) := max a (min b (i / Real.log k : ℝ))
def meshPoint (a b k β : ℝ) := ∃ i, β = step a b k i

lemma in_bounds {a b k β : ℝ} (le : a ≤ b) (h : meshPoint a b k β) :
    β ∈ Set.Icc a b := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨le_max_left ..,max_le le (min_le_left ..)⟩

lemma close_beat {a b k x : ℝ} (hk : 1 < k) (ha : 0 ≤ a) (hb : b ≤ 1)
    (ax : a ≤ x) (xb : x ≤ b) :
    ∃ β, meshPoint a b k β ∧ 0 ≤ x - β ∧ x - β ≤ (Real.log k)⁻¹ := by
  have pos := Real.log_pos hk
  let i := ⌊x * Real.log k⌋₊
  have ilt : i < count k := Nat.lt_succ_of_le <| Nat.floor_mono
    (mul_le_of_le_one_left pos.le (xb.trans hb))
  refine ⟨_,⟨⟨i,ilt⟩,rfl⟩,?_⟩
  have le : i / Real.log k ≤ x :=
    (div_le_iff₀ pos).mpr (Nat.floor_le (mul_nonneg (ha.trans ax) pos.le))
  simp only [step,min_eq_right (le.trans xb)]

  refine ⟨sub_nonneg.mpr (max_le ax le), ?_⟩
  have ge : x ≤ i / Real.log k + (Real.log k)⁻¹ := by
    rw [← one_div, ← add_div]
    exact (le_div_iff₀ pos).mpr (Nat.lt_floor_add_one _).le
  linarith [le_max_right a (i / Real.log k)]

namespace Call
variable {I : Type} {L : Leaf I} {d : PacketField L} {k : ℝ}

def MeshAgreement (c : Call d k) (a b C : ℝ) : Set (SampleChoice d k) :=
  ⋂ i, c.Common (step a b k i) C

lemma MeshAgreement.common {c : Call d k} {H : SampleChoice d k} {a b C β : ℝ}
    (h : H ∈ c.MeshAgreement a b C) (hβ : meshPoint a b k β) : H ∈ c.Common β C := by
  obtain ⟨i,rfl⟩ := hβ
  exact Set.mem_iInter.mp h i

lemma transaction_all {c : Call d k} (v : c.Valid)
    {α a b C : ℝ} (ab : a ≤ b) (hi : b ≤ 1)
    (pay : ∀ β ∈ Set.Icc a b, c.Paid α β)
    (hc : 1 ≤ C) :
    HasCostBound (count k * (2 * c.charge α a C)) (c.MeshAgreement a b C) := by
  unfold MeshAgreement
  convert HasCostBound.iInter (X := Fin (count k)) (p := 2*c.charge α a C)
    (R := fun i => c.Common (step a b k i) C) (fun i =>
      let w := in_bounds (k := k) ab ⟨i,rfl⟩
      transaction v (pay _ w) w.1 (w.2.trans hi) hc) using 1
  rw [Fintype.card_fin]

end Call

section
variable [M : World] [Arith M] {S : Scale} (g : S.Good)

abbrev OnMesh (S : Scale) (β : ★ ℝ) :=
  ☆(meshPoint ⬡(S.b₀) ⬡(S.b₁) ⬡(S.k) β)

include g in
lemma thresholds : 0 ≤ S.b₀ ∧ S.b₀ ≤ S.b₁ ∧ S.b₁ ≤ 1 :=
  ⟨(pos_of_st_pos ((by norm_num : (0:ℝ) < 7/10).trans g.floor)).le,
   (g.b₀.lt_of_st_lt g.b₁ g.interval).le,
   (g.b₁.lt_of_st_lt Limited.one (by simpa using g.upper)).le⟩

end

lemma beat_onto :
    ∀ᵂ M, ∀ (S : Scale) (_ : S.Good),
      ∀ y ∈ Set.Ioo (st S.b₀) (st S.b₁),
      ∃ β, β ∈ Set.Icc S.b₀ S.b₁ ∧ OnMesh S β ∧ Limited β ∧ st β = y := by
  eventually M =>
  intro S g y hy
  obtain ⟨x,l,rfl⟩ := exists_st y
  have ax := (g.b₀.lt_of_st_lt l hy.1).le
  have xb := (l.lt_of_st_lt g.b₁ hy.2).le
  have hk := g.k.one_lt
  have t := thresholds g
  obtain ⟨β,b,p,j⟩ : ∃ β, OnMesh S β ∧ 0 ≤ x - β ∧ x - β ≤ (sLog S.k)⁻¹ := by
    transfer [hk,t, ax, xb]
    exact close_beat hk t.1 t.2.2 ax xb
  have bound : S.b₀ ≤ β ∧ β ≤ S.b₁ := by
    transfer [t,b]
    exact in_bounds t.2.1 b
  have m := g.b₁.of_le ((thresholds g).1.trans bound.1) bound.2
  exact ⟨_,bound,b,m,((st_eq_iff_tiny_sub l m).mpr (g.k.log.inv.of_le p j)).symm⟩

open SafeBudget

private lemma totalCharge_safe :
    ∀ᵂ M, ∀ (P : ★ Settings) (t : ★ ℝ) (m : ★ ℕ) (C : ★ ℝ),
      Safe P → SafeBill t → Standard m → SafeBill C → SafeBill ☆(P.fare t m C) := by
  eventually M =>
  intro P t m C h₁ h₂ h₃ h₄
  refine (congrArg SafeBill ?_).mp
    (‡(Budgeted.binary Settings.totalCharge_budgeted) P ☆(t,m,C) h₁ ⟨?_,?_,?_⟩)
  · transfer; rfl
  · refine (congrArg SafeBill ?_).mp h₂
    transfer; rfl
  · refine (congrArg Standard ?_).mp h₃
    transfer; rfl
  · refine (congrArg SafeBill ?_).mp h₄
    transfer; rfl

private lemma low :
    ∀ᵂ M, ∀ (S : Scale) (_ : S.Good) (f : ★ ℝ) (_ : SafeBill f),
      Tiny (☆((count ⬡(S.k) : ℝ)) * (2 * (f * S.k ^ (1 + S.α - 2*S.b₀)))) := by
  eventually M =>
  intro S g f hf
  let x := 1 + S.α - 2*S.b₀
  have l₂ : Limited (2 : ★ ℝ) := Limited.ofNat _
  have l : Limited x := (Limited.one.add g.α).sub (l₂.mul g.b₀)
  have hx : st x < 0 := by
    unfold x
    rw [(Limited.one.add g.α).st_sub (l₂.mul g.b₀), Limited.one.st_add g.α, l₂.st_mul g.b₀]
    simp only [st_one, st_ofNat]
    linarith [g.gap]
  let c := ☆((count ⬡(S.k) : ℝ))
  have cp : 0 ≤ c := by unfold c; transfer; positivity
  have hc : Subpower S.k c := by
    apply (g.k.subpower_log.add (Subpower.one g.k) g.k).of_le
    have hk := g.k.one_le
    unfold c
    transfer [hk]
    simp only [count, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact Nat.floor_le (Real.log_nonneg hk)
  have pos := RealAPI.rpow_nonneg g.k.nonneg x
  have co := (hf.limited.subpower g.k).cost.mul (l.cost_rpow g.k) hf.nonneg g.k
  have co' := (l₂.subpower g.k).cost.mul co (by norm_num) g.k
  exact (hc.cost.mul co' cp g.k).tiny (by simpa)
    (mul_nonneg cp (mul_nonneg (by norm_num) (mul_nonneg hf.nonneg pos))) g.k

section
variable [M : World] [Arith M] {S : Scale} {d : PacketFields S}

abbrev Request (d : PacketFields S) := ★(Call d ⬡(S.k))

def ReadyRequest (b : Request d) :=
  ☆(b.Valid) ∧ Safe ☆(b.P) ∧ SafeBill ☆((b.t:ℝ)) ∧ Standard ☆(b.c.M) ∧
  ☆(∀ β ∈ Set.Icc ⬡(S.b₀) ⬡(S.b₁), b.Paid ⬡(S.α) β)

def Released (b : Request d) (H : InternalChoices S d) :=
  ∀ (n : ℕ), ∀ (C : ★ ℝ), C = n + 1 →
    ∀ β, OnMesh S β → ☆(H ∈ b.Common β C)

end

lemma release :
    ∀ᵂ M, ∀ (S : Scale) (_ : S.Good) (d : PacketFields S) (b : Request d) (_ : ReadyRequest b),
      ∀ᶠ H in costFilter d, Released b H := by
  eventually M =>
  intro S g d b h
  unfold Released
  rw [eventually_countable_forall]
  intro n
  let C := (n : ★ ℝ) + 1
  have hc : 1 ≤ C := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have bill := ‡totalCharge_safe _ _ _ _ h.2.1 h.2.2.1 h.2.2.2.1
    (SafeBill.of_one_le hc ((Limited.natCast _).add Limited.one))
  have tiny := ‡low S g _ bill
  have paid := h.2.2.2.2
  have valid := h.1
  have bounds := thresholds g
  filter_upwards [negligibleCost_mem d tiny (E := ☆(b.MeshAgreement ⬡(S.b₀) ⬡(S.b₁) C)) (by
    transfer [hc,valid,bounds,paid]
    exact Call.transaction_all valid bounds.2.1 bounds.2.2 paid hc)] with H wave
  intro c he β hb
  change c = C at he
  subst c
  transfer [wave,hb]
  exact Call.MeshAgreement.common wave hb

end OAI.AlgebraicGeometry.ZilberPink.Lengths
