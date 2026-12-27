module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Distinguish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Finite

/-!
# Separation across all pages
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page

open Complex Filter Set Topology
open scoped ComplexOrder

open BSD.Common

public structure Archive : Prop where
  page {P : Page} : P ∈ Pages → ∃ E : EC ℚ, E.page = P

namespace Archive

variable [EC.HalfPlane] (h : Archive) {P Q : Page}
include h

public theorem series (hp : P ∈ Pages) : P.Series := by
  obtain ⟨E,rfl⟩ := h.page hp
  exact E.page_series

private theorem first (hp : P ∈ Pages) (hq : Q ∈ Pages) (hne : P ≠ Q) :
    P.First Q := by
  apply (h.series hp).first_of_mismatch (h.series hq)
  obtain ⟨E,rfl⟩ := h.page hp
  obtain ⟨F,rfl⟩ := h.page hq
  by_contra! he
  exact hne (E.page_of_m F he)

private theorem finite_high {b : ℝ} (hb : 0 < b) :
    Set.Finite {Q ∈ Pages | b ≤ Q.first} := by
  obtain ⟨N,hN⟩ := EC.first_small b hb
  apply (EC.finite_bounded N).subset
  rintro P ⟨hp,hf⟩
  obtain ⟨E,rfl⟩ := h.page hp
  exact ⟨E,lt_of_not_ge (fun he => (hN E he).not_ge hf),rfl⟩

public theorem finite (n : ℕ) (C : ℝ) (hn : 0 < n) :
    Set.Finite {P ∈ Pages | ‖P.c (2*n)‖ ≤ C} := by
  let M := n*C + |tail 0 (2*n) / 2|
  have hc : Continuous (fun b:ℝ => b^(2*n) * M) := by fun_prop
  have he : ∀ᶠ b in 𝓝[>] (0:ℝ), b^(2*n) * M < 1 :=
    eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 0).eventually
      (gt_mem_nhds (by rw [zero_pow (by omega), zero_mul]; norm_num)))
  obtain ⟨b,hb,hb0⟩ := (he.and eventually_mem_nhdsWithin).exists
  change 0 < b at hb0
  apply (h.finite_high hb0).subset
  rintro P ⟨hp,hp'⟩
  refine ⟨hp,le_of_not_gt (fun hl => hb.not_ge (((h.series hp).high hl.le hn).trans ?_))⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply ((h.series hp).S_le hn).trans
  unfold M; gcongr

variable {b T : ℝ} (hp : P ∈ Pages)
include hp

private def pool (P : Page) (b : ℝ) := {Q ∈ Pages | P ≠ Q ∧ b ≤ Q.first}

omit hp in
private theorem pool_fin (hb : 0 < b) : (pool P b).Finite :=
  (h.finite_high hb).subset (fun _ g => ⟨g.1,g.2.2⟩)

private theorem in_pool (hb : b < P.first) (hq : Q ∈ Pages)
    (hne : P ≠ Q) (hd : b ≤ P.disc Q) : Q ∈ pool P b := by
  refine ⟨hq,hne,?_⟩
  by_contra! hf
  obtain ⟨hf0,hm⟩ := (h.series hq).least.1
  apply hm
  rw [← (h.first hp hq hne).same _ ⟨hf0,hf.trans_le hd⟩]
  exact (h.series hp).before hf0 (hf.trans hb)

private structure Scene (P : Page) (b T : ℝ) (W : Page) : Prop where
  pos : 0 < b
  before : b < P.first
  below : b < T
  mem : W ∈ pool P b
  eq : P.disc W = T
  max (Q : Page) : Q ∈ pool P b → P.disc Q ≤ T
  min (Q : Page) : Q ∈ pool P b → P.disc Q = T → P.jump W T ≤ P.jump Q T

private theorem setup (h0 : ∃ Q ∈ Pages, P ≠ Q) :
    ∃ b T W, Scene P b T W := by
  obtain ⟨Q,hq,hne⟩ := h0
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min (h.series hp).least.1.1 (h.first hp hq hne).pos)
  obtain ⟨hf,hd⟩ := lt_min_iff.mp hb'
  have mem := h.in_pool hp hf hq hne hd.le
  have fin : (pool P b).Finite := h.pool_fin hb
  obtain ⟨R,hR,hmax⟩ := Set.exists_max_image _ P.disc fin ⟨Q,mem⟩
  let T := P.disc R
  obtain ⟨W,hW,hmin⟩ := Set.exists_min_image {X ∈ pool P b | P.disc X = T}
    (fun X => P.jump X T) (fin.subset (fun _ => And.left)) ⟨R,hR,rfl⟩
  exact ⟨b,T,W,hb,hf,hd.trans_le (hmax Q mem),hW.1,hW.2,hmax,
    fun X hx he => hmin X ⟨hx,he⟩⟩

variable {W : Page} (s : Scene P b T W)
include s

private theorem Wleast :
    IsLeast {t | 0 < t ∧ P.m t ≠ W.m t} T := by
  rw [← s.eq]
  exact h.first hp s.mem.1 s.mem.2.1

private theorem Wsame (t : ℝ) (ht : t ∈ Ioo 0 T) : P.m t = W.m t :=
  (h.first hp s.mem.1 s.mem.2.1).same t (by rwa [s.eq])

private theorem Wpos : 0 < P.jump W T := by
  rw [← s.eq]; exact (h.first hp s.mem.1 s.mem.2.1).jump_pos

private theorem height : IsLeast {t | P.cutsOff t} T := by
  refine ⟨⟨s.pos.trans s.below,fun Q hq he => ?_⟩,fun t g => ?_⟩
  · by_contra hne
    have f := h.first hp hq hne
    have hd : T < P.disc Q :=
      lt_of_not_ge (fun hl => f.1.2 (he _ ⟨f.pos,hl⟩))
    exact hd.not_ge (s.max Q (h.in_pool hp s.before hq hne (s.below.trans hd).le))
  · by_contra! hl
    exact s.mem.2.1 (g.2 W s.mem.1 (fun x hx => h.Wsame hp s x ⟨hx.1,hx.2.trans_lt hl⟩))

private theorem size : IsLeast (P.jumpsAt T) (P.jump W T) := by
  refine ⟨⟨W,s.mem.1,h.Wsame hp s,(h.Wleast hp s).1.2,rfl⟩,?_⟩
  rintro d ⟨Q,hq,he,hne,rfl⟩
  have hneq : P ≠ Q := fun e => hne (e ▸ rfl)
  have f := h.first hp hq hneq
  have eq : P.disc Q = T := le_antisymm
    (f.2 ⟨s.pos.trans s.below,hne⟩) (le_of_not_gt (fun hl => f.1.2 (he _ ⟨f.pos,hl⟩)))
  exact s.min Q (h.in_pool hp s.before hq hneq (eq.symm ▸ s.below.le)) eq

omit h hp s [EC.HalfPlane] in
private theorem amplify (hb : 0 < b) (hlt : b < T) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, ∀ x, c ≤ scale b n * x → K ≤ scale T n * x := by
  have hl : Tendsto (fun n : ℕ => (T/b)^(2*n) * c) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hb).mpr hlt)).comp
      (tendsto_atTop_mono (fun n => show id n ≤ 2*n by dsimp; omega) tendsto_id)
      ).atTop_mul_const hc
  filter_upwards [hl.eventually (eventually_ge_atTop K)] with n hn x hx
  apply hn.trans
  calc
    _ ≤ (T/b)^(2*n) * (scale b n * x) :=
      mul_le_mul_of_nonneg_left hx (by have := hb.trans hlt; positivity)
    _ = _ := by unfold scale; rw [div_pow]; field_simp

private theorem outside (K : ℝ) :
    ∀ᶠ n in atTop, ∀ X ∈ Pages, P ≠ X → X ∉ pool P b →
      K ≤ scale T n * P.gap X n := by
  filter_upwards [(h.series hp).low s.pos s.before, eventually_gt_atTop 0,
    amplify s.pos s.below K (by norm_num : (0:ℝ)<1/2)] with n hn hn0 ha X hx hne hno
  apply ha
  have high := (h.series hx).high (b := b)
    (le_of_not_gt (fun hl => hno ⟨hx,hne,hl.le⟩)) hn0
  rw [scale,mul_comm (n:ℝ),mul_assoc,(h.series hp).gap_eq (h.series hx) hn0]
  apply le_trans _ (mul_le_mul_of_nonneg_left (neg_le_abs _) (pow_nonneg s.pos.le _))
  linarith

private theorem uniform :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∀ Q ∈ pool P b,
      ∀ᶠ n in atTop, |scale (P.disc Q) n * P.gap Q n - P.jump Q (P.disc Q)| ≤ θ^n := by
  choose! g hg hrate using (fun Q (hq : Q ∈ pool P b) =>
    pair_rate (h.series hp) (h.series hq.1) (h.first hp hq.1 hq.2.1))
  obtain ⟨Y,hy,hmax⟩ := Set.exists_max_image _ g (h.pool_fin s.pos) ⟨W,s.mem⟩
  refine ⟨_,hg Y hy,fun Q hq => ?_⟩
  filter_upwards [hrate Q hq] with n hn
  exact hn.trans (pow_le_pow_left₀ (hg Q hq).1.le (hmax Q hq) _)

private theorem inside {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hq : Q ∈ pool P b)
    (hr : ∀ᶠ n in atTop, |scale (P.disc Q) n * P.gap Q n - P.jump Q (P.disc Q)| ≤ θ^n) :
    ∀ᶠ n in atTop, P.jump W T - θ^n ≤ scale T n * P.gap Q n := by
  rcases (s.max Q hq).eq_or_lt with eq|hlt
  · rw [eq] at hr
    filter_upwards [hr] with n hn
    linarith [(abs_le.mp hn).1, s.min Q hq eq]
  have f := h.first hp hq.1 hq.2.1
  have hc := half_pos f.jump_pos
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2
  filter_upwards [hr,amplify f.pos hlt (P.jump W T) hc,
    lim.eventually (ge_mem_nhds hc)] with n hn ha he
  exact (sub_le_self _ (pow_nonneg hθ.1.le _)).trans (ha _ (by linarith [(abs_le.mp hn).1]))

omit s in
public theorem separation (h0 : ∃ Q ∈ Pages, P ≠ Q) : P.Separation := by
  obtain ⟨b',T',Y,sc⟩ := h.setup hp h0
  obtain ⟨θ,hθ,he⟩ := h.uniform hp sc
  refine ⟨_,_,h.height hp sc,h.size hp sc,_,hθ,?_⟩
  have fin : (pool P b').Finite := h.pool_fin sc.pos
  have low := fin.eventually_all.mpr (fun X hx => h.inside hp sc hθ hx (he X hx))
  have high := he Y sc.mem
  rw [sc.eq] at high
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2
  filter_upwards [low,high,h.outside hp sc (2*P.jump Y T'),
    lim.eventually (gt_mem_nhds (h.Wpos hp sc)), eventually_gt_atTop 0]
    with n hl hh ho hn hn0
  obtain ⟨X,hx,hmin⟩ := Set.exists_min_image _ (fun X => P.gap X n) fin ⟨Y,sc.mem⟩
  have hs : 0 < scale T' n := by
    have := sc.pos.trans sc.below; unfold scale; positivity
  have le := mul_le_mul_of_nonneg_left (hmin Y sc.mem) hs.le
  have hh' := (abs_le.mp hh).2
  refine ⟨P.gap X n,?_,⟨⟨X,hx.1,hx.2.1,rfl⟩,?_⟩,?_⟩
  · exact pos_of_mul_pos_right ((sub_pos.mpr hn).trans_le (hl X hx)) hs.le
  · rintro _ ⟨Z,hz,hzne,rfl⟩
    change _ ≤ P.gap Z n
    by_cases hm : Z ∈ pool P b'
    · exact hmin Z hm
    apply le_of_mul_le_mul_left _ hs
    linarith [ho Z hz hzne hm]
  · change |scale T' n * P.gap X n - _| ≤ _
    rw [abs_le]
    constructor <;> linarith [hl X hx]

end Archive
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page
