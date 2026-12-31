module

public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Tailor

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Fleet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt

/-!
# Building fleets over small cuts

Given vanishing positive ranks and degree per rank tending to zero
in neutral rows, cut there and repeat by a neutral tensorand (integer
rank sufficient). The output rows have a finite-rank neutral limit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith
open Filter hiding map_top
open scoped _root_.Topology

variable {R : Arith} [Ambient R]

private lemma ballast (n : ℕ) : ∃ X : R.Bundle, X.Neutral ∧ X.rank = n := by
  induction n with
  | zero => exact ⟨_, Bundle.Neutral.zero R, by rw [Nat.cast_zero]; exact R.rank_zero⟩
  | succ n ih =>
    obtain ⟨X,hx,h⟩ := ih
    exact ⟨_, hx.bip NeutralTensor.unit, by rw [Nat.cast_succ, ← h, ← R.rank_unit]; exact R.rank_bip ..⟩

variable {A : Row R.B} {u : A.bdl.Cut}

lemma exists_tailor : ∃ t : ℝ → R.Bundle, Tailor t := by
  choose t ht h using fun x : ℝ => ballast (R := R) ⌈x⌉₊
  refine ⟨t, fun x pos => ⟨ht x,?_⟩⟩
  rw [h]
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one pos.le).le⟩

lemma stock (hu : A.bdl.Rational u) (hp : 0 < rk u)
    {t : ℝ → R.Bundle} (ht : Tailor t) {b} (hb : 0 < b) :
    ∃ c : Sieve u, Tagged c.toCrop t b ∧ b / rk u ≤ c.repeatHom.scale ∧
      c.repeatHom.scale ≤ b / rk u + 1 := by
  let X := t (b / rk u)
  obtain ⟨hX,lo,hi⟩ := ht (div_pos hb hp)
  obtain ⟨V,hv⟩ := Bundle.exists_isSat_iff.mpr hu
  have hf := hv.1.trans u.range_incl.symm
  let U := A.bdl.sub V u.incl u.incl_monic hf
  let c : Sieve u := {
    row := U.row hp
    tensor := X.row ((div_pos hb hp).trans_le lo)
    i := V.incl
    sat := ⟨V.incl_monic, by rw [V.range_incl]; exact hv.2⟩
    neutral := hX
    range := (congrArg Mor.range (A.bdl.sub_map V _ _ hf)).trans u.range_incl
  }
  refine ⟨c,?_,?_⟩
  · rfl
  · rw [c.repeatScale]
    exact ⟨lo,hi⟩

lemma Sieve.keel (c : Sieve u) :
    c.out.bdl.rank = c.repeatHom.scale * rk u := by
  have h := c.repeatHom.rk_apply ⊤
  rw [map_top, RankIcc.rk_eq, rk_bot, sub_zero, Sb.rk_top] at h
  exact h

variable [ChargeTensorAPI]

lemma Sieve.keel_deg (c : Sieve u) :
    (c.out.bdl.deg : EReal) = ↑c.repeatHom.scale * A.bdl.d u := by
  have h := c.repeat_degree ⊤
  rw [map_top, Bundle.d_top] at h
  exact h

lemma Sieve.keep (c : Sieve u) (ha : A.bdl.Neutral) (z) :
    c.out.bdl.d z ≤ 0 := by
  obtain ⟨y,hy⟩ := c.repeat_opt ⊤ 0
  have h : c.out.bdl.d z ≤ c.out.bdl.d (c.repeatHom y) := by simpa using hy z
  rw [c.repeat_degree] at h
  exact h.trans (mul_nonpos_of_nonneg_of_nonpos
    (EReal.coe_nonneg.mpr c.repeatHom.scale_nonneg) (ha.2 _))

variable {I : Type} {U : UFrame I} {S : Arith}

omit [ChargeTensorAPI] in
private lemma ballast_le (X : S.Bundle) : X.tiltSup [] 0 ≤ 0 ↔ ∀ z, X.d z ≤ 0 := by
  simp [Bundle.tiltSup]

theorem outfit (p : Passage U (fun _ => R) S) {A : I → Row R.B} {u : ∀ i, (A i).bdl.Cut}
    (ha : ∀ᶠ i in U.f, (A i).bdl.Neutral)
    (hu : ∀ i, (A i).bdl.Rational (u i))
    (hp : ∀ i, 0 < rk (u i))
    (small : Tendsto (fun i => rk (u i)) U.f (𝓝 0))
    (cheap : Tendsto (fun i => (A i).bdl.d (u i) * ↑((rk (u i))⁻¹)) U.f (𝓝 0))
    (r : ℝ) (hr : 0 < r) {t} (ht : Tailor t) :
    ∃ F : Fleet p u, (∀ i, Tagged (F.harvest i) t r) ∧ F.Y.rank = r ∧ F.Y.Neutral := by
  choose c tagged lo hi using fun i => stock (hu i) (hp i) ht hr
  let X i := (c i).out.bdl
  have rank : Tendsto (fun i => (X i).rank) U.f (𝓝 r) := by
    have h := small.const_add r
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun i => ?_) (fun i => ?_)
    · rw [show (X i).rank = _ from (c i).keel]
      exact (div_le_iff₀ (hp i)).mp (lo i)
    · rw [show (X i).rank = _ from (c i).keel, ← le_div_iff₀ (hp i),
        add_div, div_self (hp i).ne']
      exact hi i
  have deg : Tendsto (fun i => (X i).deg) U.f (𝓝 0) := by
    rw [← EReal.tendsto_coe]
    have h := cheap.prodMk_nhds (EReal.tendsto_coe.mpr rank)
    have h' := ((EReal.continuousAt_mul (by simp) (by simp) (by simp) (by simp)).tendsto.comp h)
    rw [zero_mul] at h'
    rw [EReal.coe_zero]
    refine h'.congr fun i => ?_
    dsimp only [Function.comp, X]
    rw [mul_assoc, (c i).keel, ← EReal.coe_mul, mul_comm (c i).repeatHom.scale,
      inv_mul_cancel_left₀ (hp i).ne', (c i).keel_deg]
    exact mul_comm ..
  have le : ∀ᶠ i in U.f, (X i).tiltSup [] 0 ≤ 0 :=
    ha.mono fun i hi => (ballast_le _).mpr ((c i).keep hi)
  have ui : UI U X := by
    refine ⟨⟨_, rank.eventually (ge_mem_nhds (lt_add_one r))⟩,
      fun ε he => ⟨0, le.mono fun _ hi => hi.trans (EReal.coe_nonneg.mpr he.le)⟩,
      fun ε he => ⟨0, ?_⟩⟩
    filter_upwards [le, deg.eventually (le_mem_nhds (neg_neg_of_pos he))] with i hi hi'
    rw [neg_zero, zero_mul, add_zero]
    exact hi.trans (EReal.coe_nonneg.mpr (neg_le_iff_add_nonneg.mp hi'))
  let b := p.bridge ui
  exact ⟨⟨c,_,b⟩, tagged, tendsto_nhds_unique b.tendsto_rank rank, tendsto_nhds_unique b.tendsto_deg deg,
    (ballast_le _).mp (le_of_tendsto (b.tendsto_tiltSup_nil tendsto_const_nhds) le)⟩

attribute [local instance] Bridge.cohWide Bridge.cohMid

variable [U.CI] [Full S] {p : Passage U (fun _ => R) S}
  {A : I → Row R.B} {u : ∀ i, (A i).bdl.Cut} (F : Fleet p u)

omit [ChargeTensorAPI] in
lemma Fleet.level (h : F.Y.Neutral) : F.localDegree.Neutral := by
  constructor
  · intro z
    by_cases hz : F.localDegree z = ⊥
    · rw [hz]
      exact bot_le
    obtain ⟨t,rfl⟩ := F.keeping.visible _ hz
    rw [← F.keeping.cost]
    exact h.nonpos _
  · have hc := F.keeping.cost ⊤
    rw [map_top, map_top, Bundle.d_top, h.deg, EReal.coe_zero] at hc
    exact hc.symm

omit [ChargeTensorAPI] [Full S] in
lemma Fleet.window_rank : rk (⊤ : F.Window) = F.Y.rank := by
  have h := F.plank.src.rk_apply ⊤
  have h' := F.plank.dst.rk_apply ⊤
  rw [map_top, RankSpan.src_scale] at h
  rw [map_top, RankSpan.dst_scale, Sb.rk_top] at h'
  exact h.trans h'.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
