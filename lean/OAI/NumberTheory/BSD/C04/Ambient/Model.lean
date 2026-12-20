module

public import OAI.NumberTheory.BSD.C04.Ambient.Relax
public import OAI.NumberTheory.BSD.C04.Canon.CA
public import OAI.NumberTheory.BSD.C04.High
public import OAI.NumberTheory.BSD.C04.Sector
import OAI.NumberTheory.HeckeWeil.AR.Angle

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.C02 Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C04

namespace Sector

variable (v : Sector) (K : NF)

/-- Average over the places in a sector, as a positive linear map.
Preserves constants when the sector base is contained in `K`. -/
def avg : (K.Pl → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ w ∈ v.group K, K.wt w * f w) / v.weight
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' t f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_div_assoc, Finset.mul_sum]
    simp_rw [mul_left_comm t]

lemma avg_apply (f : K.Pl → ℝ) :
    v.avg K f = (∑ w ∈ v.group K, K.wt w * f w) / v.weight := rfl

lemma avg_mul (f : K.Pl → ℝ) :
    v.avg K f * v.weight = ∑ w ∈ v.group K, K.wt w * f w :=
  div_mul_cancel₀ _ v.weight_pos.ne'

variable {K}

lemma avg_const (h : v.F ≤ K) (b) : v.avg K (fun _ => b) = b := by
  rw [avg_apply, ← Finset.sum_mul, v.sum_wt_group h, mul_div_cancel_left₀ _ v.weight_pos.ne']

lemma avg_le {f g : K.Pl → ℝ} (h : ∀ w ∈ v.group K, f w ≤ g w) :
    v.avg K f ≤ v.avg K g :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (h w hw) (K.wt_pos w).le)
    v.weight_pos.le

lemma avg_mono : Monotone (v.avg K) := fun _ _ h => v.avg_le fun w _ => h w

end Sector

namespace CA

variable {K : NF} (A : CA K)

lemma ht_nonneg (x) : 0 ≤ A.ht x := A.ar.ht_nonneg _

lemma ht_submod : Submod A.ht := A.ar.ht_submod

lemma ht_bot : A.ht ⊥ = 0 := A.ar.ht_bot

lemma ht_top : A.ht ⊤ = 0 := A.ar.ht_top

lemma isSpec (w) : IsSpec (A.spec w) := A.ar.isSpec _

variable (v : Sector)

/-- Average local gap, in component units. -/
def sectorGap (d : ℝ) (x y : A.L) : ℝ :=
  v.avg K (fun w => gap (A.spec w x d) (A.spec w y d))

/-- Average overlap, in component units. -/
def sectorOverlap (d : ℝ) (x y : A.L) : ℝ :=
  v.avg K (fun w => len (A.spec w x d ⊓ A.spec w y d))

lemma isLocalGap (h : v.F ≤ K) : IsLocalGap (A.sectorGap v) :=
  IsLocalGap.average _ v.avg_mono (v.avg_const h) (fun w => (A.isSpec w).isLocalGap)

lemma sectorOverlap_eq (h : v.F ≤ K) (d x y) :
    A.sectorOverlap v d x y = max d 0 * len x - A.sectorGap v d x y := by
  rw [sectorOverlap, sectorGap, ← v.avg_const h (max d 0 * len x), ← map_sub]
  refine congrArg _ (funext fun w => ?_)
  rw [Pi.sub_apply, gap_eq, (A.isSpec w).len_all, sub_sub_cancel]

end CA

variable {ι : Type} {K : ι → NF}

/-- Parameters for a scaled, restricted limit. -/
structure ModelParams (u : Ultrafilter ι) (A : ∀ i, CA (K i)) (k s : ι → ℝ)
    (C : ∀ i, (A i).L) : Prop where
  exhausts : Exhausts u K
  k_pos (i) : 0 < k i
  s_pos (i) : 0 < s i
  bound : IsBoundedUnder (· ≤ ·) u (fun i => k i * len (C i))
  small : Tendsto (fun i => (↑(k i * s i) : WithTop ℝ) * (A i).ht (C i)) u (𝓝 0)

/-- Such a limit and the component-to-limit data. -/
structure AmbientModel (u : Ultrafilter ι) (A : ∀ i, CA (K i)) (k s : ι → ℝ)
    (C : ∀ i, (A i).L) extends ModelParams u A k s C where
  a : Ambient.{1} Sector
  r : RLim u k (fun i => Set.Iic (C i)) a.L
  ht_le {x : ∀ i, Set.Iic (C i)} {b} :
    Tendsto (fun i => (↑(k i * s i) : WithTop ℝ) * (A i).ht (x i)) u (𝓝 b) →
    a.ht (r.lim x) ≤ b
  ht_opt (z) : ∃ x, r.lim x = z ∧
    Tendsto (fun i => (↑(k i * s i) : WithTop ℝ) * (A i).ht (x i)) u (𝓝 (a.ht z))
  tendsto_gap (v d) (x y : ∀ i, Set.Iic (C i)) :
    Tendsto (fun i => k i * s i * (A i).sectorGap v (d / s i) (x i) (y i)) u
      (𝓝 (a.localGap v d (r.lim x) (r.lim y)))

/-- No restriction or score scaling. -/
abbrev FirstModel (u : Ultrafilter ι) (A : ∀ i, CA (K i)) (k : ι → ℝ) :=
  AmbientModel u A k (fun _ => 1) (fun _ => ⊤)

/-- The good-cut hypothesis in the second family. -/
structure GoodCuts (u : Ultrafilter ι) (A : ∀ i, CA (K i)) (s : ι → ℝ)
    (C : ∀ i, (A i).L) : Prop where
  s_pos (i) : 0 < s i
  len_pos (i) : 0 < len (C i)
  finite (i) : (A i).ht (C i) ≠ ⊤
  small : Tendsto (fun i => (↑(s i / len (C i)) : WithTop ℝ) * (A i).ht (C i)) u (𝓝 0)

/-- Rank scaling for a final mass m on the restriction. -/
abbrev SecondModel (u : Ultrafilter ι) (A : ∀ i, CA (K i)) (m : ℝ) (s : ι → ℝ)
    (C : ∀ i, (A i).L) :=
  AmbientModel u A (fun i => m / len (C i)) s C

variable {u : Ultrafilter ι} {A : ∀ i, CA (K i)} {k s : ι → ℝ} {C : ∀ i, (A i).L}

lemma GoodCuts.modelParams (h : GoodCuts u A s C) (he : Exhausts u K) (m : ℝ) (hm : 0 < m) :
    ModelParams u A (fun i => m / len (C i)) s C where
  exhausts := he
  k_pos i := div_pos hm (h.len_pos i)
  s_pos := h.s_pos
  bound := ⟨m, eventually_map.mpr (.of_forall fun i => (div_mul_cancel₀ m (h.len_pos i).ne').le)⟩
  small := by
    have ht := h.small.wtMul hm.le
    rw [mul_zero] at ht
    refine ht.congr fun i => ?_
    rw [← mul_assoc, ← WithTop.coe_mul, ← mul_div_assoc, div_mul_eq_mul_div]

theorem ModelParams.nonempty [UFree u] (h : ModelParams u A k s C) :
    Nonempty (AmbientModel u A k s C) := by
  let L : ι → Type 1 := fun i => Set.Iic (C i)
  let c (i) (x : L i) := (↑(k i * s i) : WithTop ℝ) * (A i).ht x
  let g (v : Sector) (i) (d : ℝ) (x y : L i) := s i * (A i).sectorGap v (d / s i) x y
  have hg (v) : ∀ᶠ i in u, IsLocalGap (g v i) := (h.exhausts v.F).mono fun i hi =>
    (((A i).isLocalGap v hi).scale (h.s_pos i)).restrict (C i)
  have hs (i) := (mul_pos (h.k_pos i) (h.s_pos i)).le
  have hc (i x) : 0 ≤ c i x := WT.mul_nonneg (hs i) ((A i).ht_nonneg _)
  have ht : RLim.Tight u c := .of_lower 0 (.of_forall hc)
  have p : RLim.Params u k L := .rank (L := L) (.of_forall fun i => (h.k_pos i).le) h.bound
  obtain ⟨⟨L', r⟩⟩ := p.nonempty_target
  have nn (x) : 0 ≤ r.gamma c x := by
    obtain ⟨y, -, hy⟩ := r.gamma_opt ht x
    exact ge_of_tendsto hy (.of_forall fun _ => hc ..)
  let a : Ambient Sector := {
    L := L'
    ht := r.gamma c
    ht_nonneg := nn
    ht_submod := r.gamma_submod ht (.of_forall fun i x y => by
      unfold c
      rw [← WT.mul_add, ← WT.mul_add]
      exact WT.mul_le (hs i) ((A i).ht_submod x y))
    ht_lsc := r.gamma_lsc ht
    ht_bot := by
      refine le_antisymm ?_ (nn _)
      rw [← r.lim_bot]
      refine r.gamma_le ht (tendsto_const_nhds.congr fun i => ?_)
      change 0 = _ * (A i).ht ⊥
      rw [(A i).ht_bot, mul_zero]
    ht_top := by
      refine le_antisymm ?_ (nn _)
      rw [← r.lim_top]
      exact r.gamma_le ht h.small
    localGap := fun v => r.limGap (g v)
    isLocalGap := fun v => r.isLocalGap_limGap (hg v)
  }
  exact ⟨⟨h, a, r, r.gamma_le ht, r.gamma_opt ht, fun v d x y =>
    (r.tendsto_limGap (hg v) d x y).congr fun _ => (mul_assoc ..).symm⟩⟩

def ModelParams.model [UFree u] (h : ModelParams u A k s C) : AmbientModel u A k s C :=
  Classical.choice h.nonempty

/-- Canonical first model. -/
def firstModel [UFree u] (he : Exhausts u K) (A : ∀ i, CA (K i))
    (k : ι → ℝ) (hk : ∀ i, 0 < k i)
    (hb : IsBoundedUnder (· ≤ ·) u (fun i => k i * total (A i).L)) :
    FirstModel u A k :=
  ModelParams.model ⟨he, hk, fun _ => zero_lt_one, hb, by
    refine tendsto_const_nhds.congr fun i => ?_
    rw [(A i).ht_top, mul_zero]⟩

/-- Canonical second model. -/
def secondModel [UFree u] (he : Exhausts u K)
    (h : GoodCuts u A s C) (m : ℝ) (hm : 0 < m) : SecondModel u A m s C :=
  (h.modelParams he m hm).model


namespace AmbientModel

variable (M : AmbientModel u A k s C)

lemma total_lim :
    Tendsto (fun i => k i * len (C i)) u (𝓝 (total M.a.L)) := M.r.tendsto_top

lemma tendsto_overlap (v d) (x y : ∀ i, Set.Iic (C i)) :
    Tendsto (fun i => k i * s i * (A i).sectorOverlap v (d / s i) (x i) (y i)) u
      (𝓝 (M.a.overlap v d (M.r.lim x) (M.r.lim y))) := by
  refine (((M.r.tendsto_len x).const_mul (max d 0)).sub (M.tendsto_gap v d x y)).congr' ?_
  filter_upwards [M.exhausts v.F] with i hi
  rw [(A i).sectorOverlap_eq v hi, mul_sub, len_Iic]
  have e : s i * max (d / s i) 0 = max d 0 := by
    rw [mul_max_of_nonneg _ _ (M.s_pos i).le, mul_div_cancel₀ _ (M.s_pos i).ne', mul_zero]
  rw [← e]
  ring

lemma exists_ht_lim (x : ∀ i, Set.Iic (C i)) :
    ∃ b, M.a.ht (M.r.lim x) ≤ b ∧
      Tendsto (fun i => (↑(k i * s i) : WithTop ℝ) * (A i).ht (x i)) u (𝓝 b) := by
  have h := ultra_tendsto (U := u) (f := fun i => (↑(k i * s i) : WithTop ℝ) * (A i).ht (x i))
    ⟨0, eventually_map.mpr (.of_forall fun i =>
      WT.mul_nonneg (mul_nonneg (M.k_pos i).le (M.s_pos i).le) ((A i).ht_nonneg _))⟩
      ⟨⊤, .of_forall fun _ => le_top⟩
  exact ⟨_, M.ht_le h, h⟩

lemma ht_le_of {x : ∀ i, Set.Iic (C i)} {b : ι → WithTop ℝ} {z}
    (hb : Tendsto b u (𝓝 z))
    (h : ∀ᶠ i in u, (↑(k i * s i) : WithTop ℝ) * (A i).ht (x i) ≤ b i) :
    M.a.ht (M.r.lim x) ≤ z := by
  obtain ⟨_, h', ht⟩ := M.exists_ht_lim x
  exact h'.trans (le_of_tendsto_of_tendsto ht hb h)

end AmbientModel


namespace AmbientModel

variable (M : FirstModel u A k)

def r₁ : RLim u k (fun i => (A i).L) M.a.L where
  lim x := M.r.lim (fun i => ⟨x i, le_top⟩)
  surj z := ⟨fun i => M.r.rep z i, M.r.lim_rep _⟩
  lim_inf x y := M.r.lim_inf (fun i => ⟨x i, le_top⟩) (fun i => ⟨y i, le_top⟩)
  lim_sup x y := M.r.lim_sup (fun i => ⟨x i, le_top⟩) (fun i => ⟨y i, le_top⟩)
  tendsto_len x := M.r.tendsto_len (fun i => ⟨x i, le_top⟩)
  nonneg := M.r.nonneg

lemma ht_le₁ {x : ∀ i, (A i).L} {b}
    (h : Tendsto (fun i => (k i : WithTop ℝ) * (A i).ht (x i)) u (𝓝 b)) :
    M.a.ht (M.r₁.lim x) ≤ b := by
  refine M.ht_le (x := fun i => ⟨x i, le_top⟩) ?_
  simpa only [mul_one] using h

lemma ht_opt₁ (z) : ∃ x, M.r₁.lim x = z ∧
    Tendsto (fun i => (k i : WithTop ℝ) * (A i).ht (x i)) u (𝓝 (M.a.ht z)) := by
  obtain ⟨x, hx, ht⟩ := M.ht_opt z
  exact ⟨fun i => x i, hx, by simpa only [mul_one] using ht⟩

lemma ht_le_of₁ {x : ∀ i, (A i).L} {b : ι → WithTop ℝ} {z}
    (hb : Tendsto b u (𝓝 z)) (h : ∀ᶠ i in u, (k i : WithTop ℝ) * (A i).ht (x i) ≤ b i) :
    M.a.ht (M.r₁.lim x) ≤ z := by
  refine M.ht_le_of (x := fun i => ⟨x i, le_top⟩) hb ?_
  simpa only [mul_one] using h

lemma exists_ht_lim₁ (x : ∀ i, (A i).L) :
    ∃ b, M.a.ht (M.r₁.lim x) ≤ b ∧
      Tendsto (fun i => (k i : WithTop ℝ) * (A i).ht (x i)) u (𝓝 b) := by
  obtain ⟨b, hb, ht⟩ := M.exists_ht_lim (fun i => ⟨x i, le_top⟩)
  exact ⟨b, hb, by simpa only [mul_one] using ht⟩

lemma tendsto_gap₁ (v d) (x y : ∀ i, (A i).L) :
    Tendsto (fun i => k i * (A i).sectorGap v d (x i) (y i)) u
      (𝓝 (M.a.localGap v d (M.r₁.lim x) (M.r₁.lim y))) := by
  simpa only [mul_one, div_one, r₁] using
    M.tendsto_gap v d (fun i => ⟨x i, le_top⟩) (fun i => ⟨y i, le_top⟩)

lemma tendsto_overlap₁ (v d) (x y : ∀ i, (A i).L) :
    Tendsto (fun i => k i * (A i).sectorOverlap v d (x i) (y i)) u
      (𝓝 (M.a.overlap v d (M.r₁.lim x) (M.r₁.lim y))) := by
  simpa only [mul_one, div_one, r₁] using
    M.tendsto_overlap v d (fun i => ⟨x i, le_top⟩) (fun i => ⟨y i, le_top⟩)

lemma total_eq₂ {m : ℝ} (S : SecondModel u A m s C) : total S.a.L = m := by
  refine tendsto_nhds_unique S.total_lim (tendsto_const_nhds.congr fun i => ?_)
  have h := S.k_pos i
  exact (div_mul_cancel₀ _ (fun h0 => by rw [h0, div_zero] at h; exact lt_irrefl _ h)).symm

end AmbientModel

end OAI.NumberTheory.BSD.C04
