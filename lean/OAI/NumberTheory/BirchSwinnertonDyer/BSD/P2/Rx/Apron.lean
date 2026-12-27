module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Allowance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx.PolyBasic


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx

open SharedCat Filter

/-- Allowance payable with room to spare in both widths after subtracting `P`. -/
@[expose]
public def Apron (P : Rx) (D : Pole × Pole) : Prop :=
  ∃ (hp : P.seam.Smooth) (a b : ℝ), Allowance (⟨P.seam,hp⟩ : Seam) a b ∧
    P.mu + a < D.1.width ∧ P.nu + b < D.2.width

public theorem Apron.clear {P D} (h : Apron P D) : P.Clear D := by
  obtain ⟨hp,a,b,⟨t, ht, rfl, rfl⟩,hx,hy⟩ := h
  have hn i : 0 ≤ (t.minus i).toProfile := ht.minus_nonneg i
  have he i : (P.seam + (t.minus i).toProfile).IsNull := by
    rw [add_comm]; exact ht.minus_packet i
  refine ⟨_,_,hn false,(t.minus false).smooth,hn true,(t.minus true).smooth,?_,he _,he _,?_⟩
  · apply le_antisymm _ (le_inf (hn _) (hn _))
    intro z
    rw [Profile.inf_apply, min_le_iff]
    exact (ht.apart_parts z).imp
      (fun h => (ht.minus_le_part _ z).trans h.le)
      (fun h => (ht.minus_le_part _ z).trans h.le)
  · rw [Seam.mass_rev] at hy
    have hb : (t.minus false).toProfile + (t.minus true).toProfile ≤ t.total.toProfile :=
      add_le_add (ht.minus_le_part false) (ht.minus_le_part true)
    simp only [Wide,mu_add,nu_add,mu_ofSeam,nu_ofSeam,add_assoc,
      ← Profile.mu_add, ← Profile.nu_add]
    exact ⟨(add_le_add le_rfl (Profile.mu_mono hb)).trans_lt hx,
      (add_le_add le_rfl (Profile.nu_mono hb)).trans_lt hy⟩

public theorem apron_of_decayNorm (F : Level) :
    ∃ (k : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ (P : Rx) (D : Pole × Pole), P.seam.Smooth → P.seam.AtLevel F →
        P.mu + M * P.seam.decayNorm (1/4) k < D.1.width →
        P.nu + M * P.seam.decayNorm (1/4) k < D.2.width →
        P.Apron D := by
  obtain ⟨k,M,hM,h⟩ := Seam.exists_allowance_le F
  refine ⟨k,M,hM.le,fun P D hp hf hx hy => ?_⟩
  obtain ⟨a,b,hab,ha,hb⟩ := h ⟨_,hp⟩ hf
  exact ⟨hp,a,b,hab,(add_le_add le_rfl ha).trans_lt hx,(add_le_add le_rfl hb).trans_lt hy⟩

/-! ## Combining representatives -/

namespace Banks

variable {ι : Type*} [Fintype ι]

open P1.Room

def chip (p : Seam) (b u : Bool) : Seam :=
  p.panel 0 (Seam.swIndex b) u

-- Four common banks, disjoint even for the two directions at each index.
theorem separate {b u d v} {t : ℝ} (h : t ∈ bank 0 (Seam.swIndex b) u)
    (k : t ∈ bank 0 (Seam.swIndex d) v) : b = d ∧ u = v := by
  constructor
  · by_contra! hd
    have : Seam.swIndex b ≠ Seam.swIndex d := by
      cases b <;> cases d <;> first | decide | exact (hd rfl).elim
    have := bank_sep this h k
    norm_num at this
  · have hh := (bank_near h).1
    have kk := (bank_near k).1
    cases u <;> cases v <;> first | rfl | exfalso; simp at hh kk; linarith

variable (p : ι → Seam) (c : ι → ℝ)

def pile (b u : Bool) : Seam :=
  ∑ i, c i • chip (p i) b u

variable {p c}

lemma pile_support {z : TimeAxis} {b u} (h : pile p c b u z ≠ 0) :
    z.t ∈ bank 0 (Seam.swIndex b) u := by
  by_contra! hn; apply h
  simp only [pile, Seam.toProfile_sum, Profile.sum_apply, Seam.toProfile_smul,
    Profile.smul_apply]
  exact Finset.sum_eq_zero (fun i _ => mul_eq_zero_of_right _ (by
    by_contra g
    exact hn (Seam.panel_support g)))

variable (p c)

lemma pile_packet (b u) :
    pile p c b u - ∑ i, c i • p i ∈ nulls Seam := by
  simp only [pile, ← Finset.sum_sub_distrib, ← smul_sub]
  exact (nulls Seam).sum_mem fun i _ => Seam.smul_mem_nulls _ (Seam.panel_nulls ..)

lemma pile_nonneg (hc : 0 ≤ c) (b u) : 0 ≤ pile p c b u :=
  Finset.sum_nonneg fun i _ => smul_nonneg (hc i) (Seam.panel_nonneg _ _ _ _)

def switch : SwitchPair Seam :=
  ⟨fun b => pile p c b false, fun b => pile (-p) c b true⟩

lemma switch_support {z : TimeAxis} (b) (h : (switch p c).part b z ≠ 0) :
    ∃ u, z.t ∈ bank 0 (Seam.swIndex b) u := by
  change pile p c b false z + pile (-p) c b true z ≠ 0 at h
  by_cases h₁ : pile p c b false z = 0
  · rw [h₁,zero_add] at h
    exact ⟨_,pile_support h⟩
  exact ⟨_,pile_support h₁⟩

lemma switch_fits (hc : 0 ≤ c) : (switch p c).Fits (∑ i, c i • p i) where
  plus_nonneg b := pile_nonneg _ _ hc b false
  minus_nonneg b := pile_nonneg _ _ hc b true
  plus_packet b := pile_packet _ _ _ false
  minus_packet b := by simpa [switch] using pile_packet (-p) c b true
  apart_parts z := by
    by_contra! h
    obtain ⟨_,h₁⟩ := switch_support p c false h.1
    obtain ⟨_,h₂⟩ := switch_support p c true h.2
    cases (separate h₁ h₂).1

lemma total_mono (d : ι → ℝ) (h : c ≤ d) :
    (switch p c).total ≤ (switch p d).total := by
  have e q b u : pile q c b u ≤ pile q d b u :=
    Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (h i) (Seam.panel_nonneg _ _ _ _)
  exact add_le_add (add_le_add (e _ _ _) (e _ _ _)) (add_le_add (e _ _ _) (e _ _ _))

lemma mass_bound (f : Profile →ₗ[ℝ] ℝ) (C : ℝ) (hc : ∀ i, c i ∈ Set.Icc 0 C) :
    f (∑ i, c i • (p i).toProfile) ≤ ∑ i, C * |f (p i)| := by
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
    (le_abs_self _) (hc i).1).trans (mul_le_mul_of_nonneg_right (hc i).2 (abs_nonneg _))

lemma list_nonneg (C : ℝ) :
    ∀ᶠ D in wideRects, ∀ (P : Rx) (c : ι → ℝ),
      (∀ i, c i ∈ Set.Icc 0 C) →
      P.seam = ∑ i, (c i) • (p i).toProfile →
      P.x.width ≤ C → P.y.width ≤ C →
      P.Apron D := by
  let v := (switch p (fun _ => C)).total
  filter_upwards [eventually_widths_gt ((∑ i, C * |(p i).mu|) + C + v.mu)
    ((∑ i, C * |(p i).nu|) + C + v.nu)] with D hw
  intro P c hc he hx hy
  let s := ∑ i, (c i) • p i
  have hs : P.seam = s.toProfile := by simp [he,s]
  have hp : P.seam.Smooth := hs ▸ s.smooth
  let t := switch p c
  have ht : t.total.toProfile ≤ v.toProfile := total_mono p c _ (fun i => (hc i).2)
  refine ⟨hp,_,_,⟨t,?_,rfl, Seam.mass_rev _⟩,?_,?_⟩
  · rw [show (⟨P.seam,hp⟩ : Seam) = s from Seam.toProfile_injective hs]
    exact switch_fits _ _ fun i => (hc i).1
  · rw [mu,he]
    exact (add_le_add (add_le_add (mass_bound p c Profile.muLinear _ hc) hx)
      (Profile.mu_mono ht)).trans_lt hw.1
  · rw [nu,he]
    exact (add_le_add (add_le_add (mass_bound p c Profile.nuLinear _ hc) hy)
      (Profile.nu_mono ht)).trans_lt hw.2

end Banks

/-- Uniform thresholds for any bounded linear combinations (negative coefficients
allowed), with arbitrary bounded-mass pins. -/
public theorem apron_list {ι : Type*} [Fintype ι] (p : ι → Profile)
    (hp : ∀ i, (p i).Smooth) (C : ℝ) :
    ∀ᶠ D in wideRects, ∀ (P : Rx) (c : ι → ℝ),
      (∀ i, |c i| ≤ C) →
      P.seam = ∑ i, (c i) • p i →
      P.x.width ≤ C → P.y.width ≤ C →
      P.Apron D := by
  let s i : Seam := ⟨_,hp i⟩
  let q (b : ι → Bool) i := if b i then s i else -s i
  filter_upwards [eventually_all.mpr fun b => Banks.list_nonneg (q b) C] with D h
  intro P c hc he hx hy
  refine h (fun i => decide (0 ≤ c i)) P (fun i => |c i|) (fun i => ⟨abs_nonneg _,hc i⟩)
    (he.trans (Finset.sum_congr rfl (fun i _ => ?_))) hx hy
  simp only [q,decide_eq_true_eq]
  split
  · rw [abs_of_nonneg ‹_›]
  · rw [abs_of_neg (not_le.mp ‹_›), Seam.toProfile_neg, neg_smul_neg]

public theorem eventually_apron (P : Rx) (hp : P.seam.Smooth) :
    ∀ᶠ D in wideRects, P.Apron D :=
  (apron_list (fun _ : Unit => P.seam) (fun _ => hp)
    (max 1 (max P.x.width P.y.width))).mono fun _ h =>
    h P (fun _ => 1) (fun _ => by rw [abs_one]; exact le_max_left ..) (by simp)
      (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rx
