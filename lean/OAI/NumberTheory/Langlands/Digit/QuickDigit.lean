module

public import OAI.NumberTheory.Langlands.Jensen.Quick
public import OAI.NumberTheory.Langlands.Digit.MovesBound
public import OAI.NumberTheory.Langlands.Digit.WideMotion
public import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # Motion controls -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Digit

open Filter Topology Jensen BLine

variable {p : ℕ} [Fact p.Prime]
local notation "Gr" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

variable [API]

theorem PresentedOn.quick {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
    {U : Gr → DShell p D} (h : PresentedOn S V U)
    (ho : IsOpen V) (hs : V ⊆ S.region) {J : Type*} (F : Filter J) :
    Quick F V (fun _ y z => (physical p D).dSq (U y) (U z)) where
  bound := by
    obtain ⟨a,b,hb⟩ := h.bounded
    have w (z) (hz : pt z ∈ V) := ((hb z hz).mono le_rfl (le_max_right a b)).window (h.isShell hz)
    exact ⟨_,.of_forall fun _ _ hz _ hy =>
      (w _ hy).dSq_mass_bound (w _ hz) (le_max_left ..)⟩
  equi z hz _ hε := (buds_fronds (h.locallyConstant hs ho hz)).mono fun _ k =>
    .of_forall fun _ => k.mono fun _ e hy => (physical_dSq_zero_of_eqOn (h.isShell hy) e).trans_le hε.le

variable {L : ℕ → Type} [∀ i, AddCommGroup (L i)] [∀ i, Finite (L i)] [∀ i, PPower p (L i)]
  {U : Tilt p (Cp p) → OShell p L} {s : Scale} [s.Rate L]

local notation "g" i:max => physical p (L i)

namespace WideMovesOn

omit [s.Rate L] in
theorem controls (h : WideMovesOn s S V U) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ i in s.l, ∀ z, pt z ∈ V → ∀ y, pt y ∈ V →
      (g i).rank (U y i) (U z i) / s.den i ≤ c * s.ratio L i ∧
      (g i).dSq (U y i) (U z i) / s.den3 i ≤ c * ((g i).rank (U y i) (U z i) / s.den i) := by
  obtain ⟨a,b,h⟩ := h.shows
  let m := max a b
  have am : a ≤ m := le_max_left ..
  refine ⟨2*(m-a), by linarith, ?_⟩
  filter_upwards [h,s.pos_n,s.pos,s.pos_den,s.pos_den3] with i h n pos d t z hz y hy
  have w (z) (hz : pt z ∈ V) := ((h.betweenOn hz).mono le_rfl
    (mul_le_mul_of_nonneg_left (le_max_right a b) n.le)).window (h.presented.isShell hz)
  have k := mul_le_mul_of_nonneg_left am n.le
  constructor
  · have r := add_le_add ((w y hy).gap_le (w z hz)) ((w z hz).gap_le (w y hy))
    rw [max_eq_left (sub_nonneg.mpr k), mass_physical] at r
    refine (div_le_div_of_nonneg_right r d.le).trans ?_
    unfold Scale.den Scale.ratio
    apply le_of_eq
    field_simp
    ring
  · refine (div_le_div_of_nonneg_right ((w y hy).dSq_upper (w z hz) k) t.le).trans ?_
    unfold Scale.den3 Scale.den
    apply le_of_eq
    field_simp
    ring

theorem rank_bound (h : WideMovesOn s S V U) :
    ∃ M : ℝ, ∀ᶠ i in s.l, ∀ z, pt z ∈ V → ∀ y, pt y ∈ V →
      (g i).rank (U y i) (U z i) / s.den i ≤ M := by
  obtain ⟨c,_,k⟩ := h.controls
  refine ⟨c*s.rate L + 1, ?_⟩
  have a : ∀ᶠ i in s.l, c*s.ratio L i ≤ c*s.rate L + 1 :=
    ((s.tendsto_rate L).const_mul c) (ge_mem_nhds (by linarith))
  exact (k.and a).mono fun _ ⟨k,a⟩ _ hz _ hy => (k _ hz _ hy).1.trans a

end WideMovesOn

theorem BranchMovesOn.quick_rank (h : BranchMovesOn s S V U) :
    Quick s.l V (fun i y z => (g i).rank (U y i) (U z i) / s.den i) where
  bound := WideMovesOn.rank_bound (.inr h)
  equi z hz ε hε := (h.fronds z hz).mono fun _ hd =>
    (hd ε hε).mono fun _ k => k.mono fun _ h _ => h

theorem BranchMovesOn.quick_cost (h : BranchMovesOn s S V U) :
    Quick s.l V (fun i y z =>
      dist ((g i).cost (U y i) / s.den i) ((g i).cost (U z i) / s.den i)) := by
  apply h.quick_rank.mono
  obtain ⟨_,_,_,_,k⟩ := h.shows
  filter_upwards [k,s.pos_den] with i k d z hz y hy
  have w := k.showsOn.presented
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos d]
  exact div_le_div_of_nonneg_right ((g i).abs_cost_sub_le (w.isShell hy) (w.isShell hz)) d.le

theorem WideMovesOn.quick (h : WideMovesOn s S V U) :
    Quick s.l V (fun i y z => (g i).dSq (U y i) (U z i) / s.den3 i) := by
  obtain ⟨c,c0,k⟩ := h.controls
  obtain ⟨m,l⟩ := h.rank_bound
  rcases h with h|h
  · refine ⟨⟨c*m,?_⟩,?_⟩
    · exact (k.and l).mono fun _ ⟨k,l⟩ _ hz _ hy =>
        (k _ hz _ hy).2.trans (mul_le_mul_of_nonneg_left (l _ hz _ hy) c0)
    · intro z hz ε hε
      obtain ⟨_,hw,t⟩ := h.equicont z hz ε hε
      exact (buds_fronds hw).mono fun _ d => t.mono fun _ a => d.mono fun y hy _ => (a y hy).le
  exact (h.quick_rank.mul_lim (.of_forall fun _ => c0) tendsto_const_nhds).mono
    (k.mono fun _ k _ hz _ hy => (k _ hz _ hy).2)

end OAI.NumberTheory.Langlands.Digit
