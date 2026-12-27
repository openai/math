module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.ViaPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology
open Behavior


namespace Endgame

variable (B : Basin)
variable {S : Finset Nat.Primes}

section

open Chart

local notation "O" => region (1/2)

def Matches (A : AV ℚ) (P : ℂ → ℝ) : Prop :=
  AtomicOn P O ∧ AEOn P (fun z => log ‖A.euler.L z‖) (O ∩ {z | 1/2 < z.re})

variable {A X Y : AV ℚ} {P Q Px Py : ℂ → ℝ}

lemma matches_of_realizes (h : Realizes P A.euler.L (1/2)) : Matches A P :=
  ⟨h.atomic.mono (subset_univ _), h.matches_log.mono inter_subset_right⟩

lemma matches_of_basin (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    Matches A (R B A S) :=
  matches_of_realizes (euler_av B A hs ha).restored

lemma Matches.central (hp : Matches A P) (hq : Matches A Q) {r v}
    (h : CentralGerm Q r v) : CentralGerm P r v := by
  have hp0 : (0 : ℂ) ∈ O := zero_mem_region (by norm_num)
  have ho : IsOpen O := isOpen_region (by norm_num)
  have hn : (O ∩ (O ∩ {z | 1/2 < z.re})).Nonempty := by
    rw [← inter_assoc, inter_self]
    exact (isPathConnected_region_inter (by norm_num) _).nonempty
  have hc : IsPreconnected O :=
    (isPathConnected_region (by norm_num)).isConnected.isPreconnected
  have he : AEOn P Q O := hp.1.identity hq.1 ho hc (ho.inter (isOpen_half _))
    hn (hp.2.trans hq.2.symm)
  exact ⟨hp.1 _ hp0, (hp.1.residue_congr ho he hp0).trans h.order,
    (hp.1.regular_congr ho he hp0).trans h.value⟩

/-- The intrinsic shift: allowed to choose the system (in particular,
including the calibrating pair) for this step. -/
private lemma intrinsic : ∃ d : AV ℚ → ℝ,
    (∀ X Y, X.toGS.GeomIsogenous Y.toGS → d X = d Y) ∧
    (∀ A P, Matches A P → CentralGerm P A.rank (log A.B + d A)) := by
  obtain ⟨C⟩ := Basin.nonempty
  refine ⟨fun A => C.degree A.toGS, fun _ _ h => C.degree_eq_of_geom h, fun A P h => ?_⟩
  obtain ⟨S,hs,ha⟩ := entry_exists A
  exact h.central (matches_of_basin C hs ha) (central_germs_via_pair C A hs ha).2

private lemma shift_ap {d} (h : CentralGerm P A.rank (log A.B + d)) :
    Tendsto (fun z => P z - log A.B - A.rank * log ‖z‖) (ap 0) (𝓝 d) := by
  have h' := (h.atomic.tendsto_regular.mono_left
    (le_inf (ap_le_nhds _) (ap_le_ae _))).sub_const (log A.B)
  rw [h.value, h.order, add_sub_cancel_left] at h'
  exact h'.congr fun z => by rw [sub_zero, sub_right_comm]

theorem arbitrary_pair (hp : Matches A P) (hx : Matches X Px) (hy : Matches Y Py)
    (hr : X.rank ≠ Y.rank) (hg : X.toGS.GeomIsogenous Y.toGS) {q}
    (by_pair : Tendsto
      (fun z => P z - log A.B - A.rank / ((X.rank : ℝ) - Y.rank) *
        ((Px z - log X.B) - (Py z - log Y.B))) (ap 0) (𝓝 q)) :
    CentralGerm P A.rank (log A.B + q) := by
  obtain ⟨d,hiso,h⟩ := intrinsic
  have ha := h _ _ hp
  have hxy := (shift_ap (h _ _ hx)).sub (shift_ap (h _ _ hy))
  rw [hiso X Y hg, sub_self] at hxy
  have ht := (shift_ap ha).sub (hxy.const_mul (A.rank / ((X.rank : ℝ) - Y.rank)))
  rw [mul_zero, sub_zero] at ht
  have hn : (X.rank : ℝ) - Y.rank ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  have he : q = d A := tendsto_nhds_unique by_pair
    (ht.congr fun z => by field_simp; ring)
  rwa [he]

lemma relative_germ (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    CentralGerm (R B A S) A.rank (log A.B + B.degree A.toGS) := by
  obtain ⟨X,Y,hx,hy,hr,hg⟩ := pair_exists hs
  exact arbitrary_pair (matches_of_basin B hs ha)
    (matches_of_basin B hs hx) (matches_of_basin B hs hy) hr hg
    (degree_by_pair B A hs ha hx hy hr hg)

lemma Matches.value (hp : Matches A P) :
    B.degree A.toGS = regular P 0 - log A.B := by
  obtain ⟨_,hs,ha⟩ := entry_exists A
  rw [(hp.central (matches_of_basin B hs ha) (relative_germ B hs ha)).value,
    add_sub_cancel_left]

/-- In particular, given the data in `arbitrary_pair`, apply this to
the germ computed there: the discrepancy is q. -/
lemma Matches.delta (hp : Matches A P) {q}
    (g : CentralGerm P A.rank (log A.B + q)) (i : ℚ →+* AlgebraicClosure ℚ) :
    B.δ (A.bc i) = q := by
  rw [B.δ_bc_rat, hp.value B, g.value, add_sub_cancel_left]

end

theorem degree_eq_regular (A : AV ℚ) {P} (h : Realizes P A.euler.L (1/2)) :
    B.degree A.toGS = regular P 0 - log A.B :=
  (matches_of_realizes h).value B

theorem global_relative (A : AV ℚ) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) :
    Global (R B A S) A.euler.L (1/2) A.rank (A.B * exp (B.degree A.toGS)) := by
  have := sha_finite A
  refine global_of_base A (CentralGerm.base ?_ (mul_pos A.B_pos (exp_pos _)) hs ha) hs ha
  rw [log_mul A.B_ne_zero (exp_pos _).ne', log_exp]
  exact relative_germ B hs ha

/-- Elliptic degree, given elliptic BSD up to sign. -/
theorem degree_of_goal {E : EC ℚ} (g : Goal E) : B.degree E.toGS = 0 := by
  obtain ⟨_,hs,ha⟩ := entry_exists E
  have h := (euler_av B E hs ha).restored
  apply (goal_iff ⟨hs,(entry_ell _ _).mp ha⟩ ?_ (.inr (calibrated_via_pair B hs))).mp g
  rw [← surface B E hs ha]
  exact h


variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

theorem global_relative_nf (hs : Guarded S)
    (ha : Entry S (A.res ℚ).toGS.primary) :
    Global (R B (A.res ℚ) S) A.euler.L (1/2) A.rank
      (A.B * exp (B.degree (A.res ℚ).toGS)) := by
  have h := (global_relative B _ hs ha).toBase
  rw [A.B_res] at h
  exact global_of_base _ (base_of_res A h) hs ha

theorem exists_global_relative :
    ∃ P, Global P A.euler.L (1/2) A.rank
      (A.B * exp (B.degree (A.res ℚ).toGS)) :=
  let ⟨_,hs,ha⟩ := entry_exists (A.res ℚ)
  ⟨_,global_relative_nf B A hs ha⟩

/-- Positive case by the arriving statement. -/
theorem positive_relative (h : ZeroFree A.euler.L) :
    HasLead A.euler.L A.rank ((A.B * exp (B.degree (A.res ℚ).toGS) : ℝ) : ℂ) :=
  let ⟨_,hg⟩ := exists_global_relative B A
  hg.toArriving.positive h (av_pos A)

local notation "Ω" => AlgebraicClosure ℚ

theorem leading_geometric (i : K →+* Ω) :
    let v := A.B * exp (Module.finrank ℚ K * B.δ (A.bc i))
    Arriving A.euler.L (1/2) A.rank v ∧
      (ZeroFree A.euler.L → HasLead A.euler.L A.rank v) := by
  rw [B.δ_bc]
  obtain ⟨_,hg⟩ := exists_global_relative B A
  exact ⟨hg.toArriving,positive_relative B A⟩

theorem discrepancy_eq_iff (i : K →+* Ω) {d : ℝ} :
    Rule A.euler.L A.rank A.B (Module.finrank ℚ K * d) ↔ d = B.δ (A.bc i) := by
  have := sha_finite_numberField A
  rw [(leading_geometric B A i).1.rule_iff, mul_div_cancel_left₀ _ A.B_ne_zero,
    log_exp,mul_right_inj' (by exact_mod_cast Module.finrank_pos.ne')]


/-- Discrepancy rule on geometric presentations. -/
def Discrepancy (δ : AV Ω → ℝ) : Prop :=
  ∀ (X : AV Ω) {K : Type} [Field K] [NumberField K] [Places K]
    (i : K →+* Ω) (A : AV K), ((A.bc i).toGS ≅ X.toGS) →
      Rule A.euler.L A.rank A.B (Module.finrank ℚ K * δ X)

theorem discrepancy_iff (δ) : Discrepancy δ ↔ δ = B.δ := by
  constructor
  · intro hd
    funext X
    obtain ⟨L,_,_,Y,i,⟨e⟩⟩ := GeoWeight.descends X
    let := Places.canonical L
    exact ((discrepancy_eq_iff B Y i).mp (hd _ i Y e)).trans
      (B.δ_eq_of_isogenous (.of_iso e))
  · rintro rfl X _ _ _ _ i Y e
    exact (discrepancy_eq_iff B Y i).mpr (B.δ_eq_of_isogenous (.of_iso e.symm))

end Endgame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
