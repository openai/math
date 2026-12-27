module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Packed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Ledger.Frame.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Small
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.CapacityPi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers

/-!
# Monotone completion of bounded height
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

universe u
open Vol Probe Probe.RAb SharedCat QForm
open scoped ENNReal
namespace Ledger

variable {P : Probe.{u}} [P.Saturated]
variable {X Y Z W : QForm P}
attribute [local irreducible] Frac.functor

open Filter Topology RAb.Part
namespace Frame
variable (b : Frame X)

theorem shadow_div (A : Subobject X) (n : ℕ) :
    (shadow A).preimage (Frac.mult none n • 𝟙 _) = shadow A := by
  rw [shadow_ker, ← preimage_comp, Preadditive.nsmul_comp, Category.id_comp]
  have hm := A.quot.local_generic n
  rw [show Frac.mult none n • (genericMap A.proj) =
    genericMap A.proj ≫ (Frac.mult none n • 𝟙 _) from by
      rw [Preadditive.comp_nsmul, Category.comp_id]]
  rw [← Subobject.part_kernel, kernelSubobject_comp_mono, Subobject.part_kernel]

omit [P.Saturated] in
theorem local_quot (N : Subobject X.generic)
    (inv : ∀ n, N.part.preimage (Frac.mult none n • 𝟙 _) = N.part) :
    Frac.IsLocal none N.quot := by
  intro n
  have := X.local_generic n
  have c : N.proj ≫ (Frac.mult none n • 𝟙 _) =
      (Frac.mult none n • 𝟙 _) ≫ N.proj := by
    rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]
  have : Epi (N.proj ≫ (Frac.mult none n • 𝟙 _)) := by rw [c]; infer_instance
  have := epi_of_epi N.proj (Frac.mult none n • 𝟙 _)
  have : Mono (Frac.mult none n • 𝟙 N.quot) := by
    rw [← Subobject.kernel_eq_bot_iff]
    apply Subobject.pull_injective N.proj
    rw [← Subobject.kernel_comp, c, Subobject.kernel_comp, N.kernel_proj, Subobject.pull_proj_bot]
    apply Subobject.part_injective
    rw [Subobject.part_pull, inv]
  exact isIso_of_mono_of_epi _

open scoped ZeroObject in
theorem reflect (N : Subobject X.generic)
    (closed : ∀ n, N.part.preimage (Frac.mult none n • 𝟙 _) = N.part)
    (fin : h b.L.part N.part ≠ ⊤) :
    ∃ B, rationalCut B = N ∧ m.r.size B = m.r X := by
  obtain ⟨F,e,he,_,le⟩ := b.integral
  let f := seed F ≫ genericMap e ≫ N.proj
  have small : LCFinite (Limits.image f) := by
    change h ⊤ (⊥ : (Limits.image f).Part) ≠ ⊤
    rw [← image_top (factorThruImage f), ← h_im (image.ι f),
      ← image_comp, image.fac]
    dsimp only [f]
    rw [image_comp, image_comp, ← Subobject.part_image, ← Subobject.part_push,
      le, h_image, ← Subobject.part_kernel, N.kernel_proj]
    exact fin
  let G := Form.of (0 : Limits.image f ⟶ 0) small.isForm
  let p : F ⟶ G := Form.homMk (factorThruImage f) 0 (by rw [comp_zero]; exact (comp_zero).symm)
  have loc := local_quot N closed
  let j : G.toQ.generic ⟶ N.quot := Frac.desc loc (image.ι f)
  have fac : seed G ≫ j = image.ι f := Frac.ι_desc ..
  have : Mono (seed G ≫ j) := by rw [fac]; exact (inferInstance : Mono (image.ι f))
  have : Mono (seed G) := mono_of_mono _ j
  have : Epi (seed G) := small.epi_frac _
  have : IsIso (seed G) := isIso_of_mono_of_epi _
  have : Mono j := by rw [← IsIso.inv_hom_id_assoc (seed G) j]; infer_instance
  let q := inv e ≫ Form.homQ p
  have w : genericMap q ≫ j = N.proj := by
    rw [← cancel_epi (genericMap e), ← Category.assoc, ← genericMap_comp,
      show e ≫ q = Form.homQ p from IsIso.hom_inv_id_assoc ..]
    apply Frac.hom_ext loc
    change seed F ≫ _ = f
    rw [← src_seed_assoc, fac, show Form.srcMap p = _ from Form.srcMap_homMk ..]
    exact image.fac f
  refine ⟨kernelSubobject q, ?_, ?_⟩
  · rw [cut_kernel, ← kernelSubobject_comp_mono _ j]
    exact (congrArg (fun t => kernelSubobject t) w).trans N.kernel_proj
  · have z : QForm.rank.rk q = 0 :=
      (rk_eq_zero_arch q).mpr ((isZero_zero _).eq_of_tgt ..)
    have g := QForm.rank.size_kernel_add_rk q
    rw [z, add_zero] at g
    exact g

lemma h_L {A : Subobject X} (full : m.r.size A = m.r X) :
    h b.L.part (shadow A) = ENNReal.ofReal (b.height.one A) := by
  have r := (m.full_iff A).mpr full
  rw [shadow_ker, ← h_image, ← Subobject.part_push,
    (b.integral.push A.proj).full r, Subobject.part_top,
    b.height.one_full full, Mass.real_eq, ENNReal.ofReal_toReal (m.small r)]
  rfl

lemma height_val {A : Subobject X} (full : m.r.size A = m.r X) :
    b.height.one A = (h b.L.part (shadow A)).toReal := by
  rw [b.h_L full, b.height.one_full full, ENNReal.toReal_ofReal (m.e.nonneg _)]

section

variable (A : ℕ → Subobject X)
variable (mo : Monotone A)
variable (bd : ∃ K : ℝ, ∀ i, b.height.one (A i) ≤ K)
variable (rk : Tendsto (fun i => m.r.size (A i)) atTop (𝓝 (m.r X)))

include rk in
lemma upper (M : X.generic.Part) (le : ∀ i, shadow (A i) ≤ M) (t : ℝ) {ε : ℝ}
    (he : 0 < ε) :
    ∀ᶠ i in atTop, (h (b.box t) M).toReal ≤ b.height.one (A i) + ε := by
  let s := (ε/2)/(1 + m.r X)
  have p : 0 < 1 + m.r X := add_pos_of_pos_of_nonneg zero_lt_one (m.r.nonneg X)
  have hs : 0 < s := div_pos (half_pos he) p
  obtain ⟨r,budget,hr⟩ := ((b.budget_shift hs (Height.shrink hs)).and
    (eventually_ge_atTop (t + 1/s))).exists
  have l := ((tendsto_const_nhds (x := m.r X)).sub rk).const_mul (r+b.c)
  rw [sub_self, mul_zero] at l
  filter_upwards [l.eventually (gt_mem_nhds (half_pos he))] with i hi
  change (r+b.c) * _ < _ at hi
  refine le_trans (b := b.gap ⊤ (A i) (r + -(1/s))) ?_ ?_
  · refine ENNReal.toReal_mono (b.gap_fin _ _ _) ?_
    rw [region_top]
    exact h_mono (b.box_mono (by linarith)) (le i)
  · rw [height_one]
    have e : s * (1 + m.r X) = ε/2 := div_mul_cancel₀ _ p.ne'
    linarith only [hi, budget (A i), e]

include b in
theorem continuity {B : Subobject X} (h : ∀ i, A i ≤ B)
    (e : shadow B = ⨆ i, shadow (A i))
    (mono : Monotone A)
    (J : Subobject X)
    (hex : ∀ᶠ i in atTop, J ≤ A i)
    (r : m.r.size J = m.r.size B) :
    Tendsto (fun i => m.e ((A i).grade B)) atTop (𝓝 0) := by
  obtain ⟨i, hi⟩ := hex.exists
  have le := hi.trans (h i)
  have l : Tendsto (fun i => m.e (J.grade (A i))) atTop (𝓝 (m.e (J.grade B))) := by
    have fin := m.small (X := J.grade B) (by rw [m.r_grade le, r, sub_self])
    simp only [Mass.real_eq]
    apply (ENNReal.tendsto_toReal fin).comp
    simp only [← charge]
    rw [e, h_iSup]
    exact tendsto_atTop_iSup (fun _ _ he => h_mono_left (shadow_mono (mono he)) _)
  rw [← sub_self (m.e (J.grade B))]
  refine (tendsto_const_nhds.sub l).congr' ?_
  filter_upwards [hex] with i hi
  have s : m.r.size (A i) = m.r.size B :=
    le_antisymm ((m.fin _).size_mono (h i)) (r ▸ ((m.fin _).size_mono hi))
  linarith [b.dev_drop _ _ le r, b.dev_drop _ _ hi (r.trans s.symm), b.dev_drop _ _ (h i) s]

theorem shadow_le_iff (S T : Subobject X) : shadow S ≤ shadow T ↔ S ≤ T :=
  Subobject.part_le_iff.trans (cut_le_iff S T)

include mo bd rk in
theorem complete :
    ∃ B, Closure b.height A B := by
  let N := ⨆ i, rationalCut (A i)
  have mn : Monotone fun i => rationalCut (A i) :=
    fun _ _ h => (cut_le_iff ..).mpr (mo h)
  have en : N.part = ⨆ i, shadow (A i) :=
    Subobject.part_iSup _ mn.directed_le
  have inv : ∀ n, N.part.preimage (Frac.mult none n • 𝟙 _) = N.part := by
    intro n
    rw [en, preimage_iSup]
    exact iSup_congr (fun _ => shadow_div ..)
  have u := b.upper A rk N.part (by rw [en]; exact le_iSup _)
  have ex : h b.L.part N.part = ⨆ t, h (b.box t) N.part := by
    rw [← h_iSup, box_exhaust]
  have fin : h b.L.part N.part ≠ ⊤ := by
    obtain ⟨K, hK⟩ := bd
    rw [ex]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K + 1)) (iSup_le fun t => ?_)
    obtain ⟨i,hi⟩ := (u t zero_lt_one).exists
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top (b.box_fin t)
      (h_anti_right _ (bot_le (a := N.part))))]
    exact ENNReal.ofReal_le_ofReal (hi.trans (add_le_add (hK i) le_rfl))
  obtain ⟨B,g,full⟩ := b.reflect N inv fin
  have e : shadow B = ⨆ i, shadow (A i) := by rw [shadow, g, en]
  have le (i) : A i ≤ B := by
    rw [← shadow_le_iff, e]
    exact le_iSup (fun i => shadow (A i)) i
  refine ⟨B, le, full, ?_, ?_, ?_⟩
  · intro T hp
    rw [← shadow_le_iff, e]
    exact iSup_le fun i => shadow_mono (hp i)
  · intro ε he
    have l : Tendsto (fun t => h (b.box t) N.part) atTop (𝓝 (h b.L.part N.part)) :=
      ex.symm ▸ tendsto_atTop_iSup (fun _ _ h => h_mono_left (b.box_mono h) _)
    obtain ⟨t, ht⟩ := (((ENNReal.tendsto_toReal fin).comp l).eventually
      (lt_mem_nhds (sub_lt_self _ (half_pos he)))).exists
    change _ < (h (b.box t) N.part).toReal at ht
    filter_upwards [u t (half_pos he)] with i hi
    rw [b.height_val full, shadow, g]
    linarith only [ht,hi]
  · intro j T hT r
    refine b.continuity (fun i => A i ⊓ T)
      (fun i => inf_le_inf_right T (le i)) ?_ (fun _ _ h => inf_le_inf_right T (mo h))
      (A j) ((eventually_ge_atTop j).mono (fun _ h => le_inf (mo h) hT)) ?_
    · simp only [shadow_inf, e, iSup_inf_eq]
    · exact le_antisymm ((m.fin _).size_mono (le_inf (le j) hT))
        (r.symm ▸ (m.fin _).size_mono inf_le_right)

end

lemma h_pull (M : Subobject X.generic) :
    h b.L.part M.part = h ⊤ (M.pull b.L.arrow).part := by
  rw [Subobject.part_pull, ← h_image, ← Subobject.part_image, b.L.image_arrow]

theorem intersect (A : ℕ → Subobject X) (mo : Antitone A)
    (bd : ∃ K : ℝ, ∀ i, b.height.one (A i) ≤ K)
    (rk : ∀ i, m.r.size (A i) = m.r X) :
    ∃ B, Intersection b.height A B := by
  let N := ⨅ i, rationalCut (A i)
  have en : N.part = ⨅ i, shadow (A i) := Subobject.part_iInf _
  have inv : ∀ n, N.part.preimage (Frac.mult none n • 𝟙 _) = N.part := by
    intro n
    rw [en, preimage_iInf]
    exact iInf_congr (fun _ => shadow_div ..)
  have ex : h b.L.part N.part = ⨆ i, h b.L.part (shadow (A i)) := by
    dsimp only [N]
    simp only [shadow, b.h_pull, Subobject.pull_iInf]
    exact h_top_iInf_seq _ (fun i j hij => Subobject.pull_mono _ ((cut_le_iff ..).mpr (mo hij)))
  have fin : h b.L.part N.part ≠ ⊤ := by
    obtain ⟨K, hK⟩ := bd
    rw [ex]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K)) (iSup_le fun i => ?_)
    rw [b.h_L (rk i)]
    exact ENNReal.ofReal_le_ofReal (hK i)
  obtain ⟨B,g,full⟩ := b.reflect N inv fin
  have e : shadow B = ⨅ i, shadow (A i) := by rw [shadow, g, en]
  refine ⟨B, ?_, full, ?_, ?_⟩
  · intro i
    rw [← shadow_le_iff, e]
    exact iInf_le (fun i => shadow (A i)) i
  · intro T hp
    rw [← shadow_le_iff, e]
    exact le_iInf fun i => shadow_mono (hp i)
  · have l : Tendsto (fun i => h b.L.part (shadow (A i))) atTop (𝓝 (h b.L.part N.part)) := by
      rw [ex]
      exact tendsto_atTop_iSup (fun _ _ h => h_anti_right _ (shadow_mono (mo h)))
    rw [b.height_val full, shadow, g]
    exact ((ENNReal.tendsto_toReal fin).comp l).congr (fun i => (b.height_val (rk i)).symm)

/-! ## Digit recovery cost -/

variable {k : ℕ} (hk : (2:ℝ) ≤ k)
open Real

include hk in
theorem pow_box {U : P.C} {x : X.generic U} {t : ℝ}
    (hx : b.box t x) (n : ℕ) : b.box (t+n*log k) ((k^n) • x) := by
  have go (j : ℕ) : b.L.part (j • x) ∧ b.g.ball (exp t * j) (j • X.toArch x) := by
    induction j with
    | zero => rw [zero_smul, zero_smul]; exact ⟨Part.zero _, Part.zero _⟩
    | succ j ih =>
      rw [succ_nsmul, succ_nsmul, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact ⟨b.L.isGroup_part.add ih.1 hx.1, b.g.add_mem (by positivity) (by positivity) ih.2 hx.2⟩
  refine ⟨(go _).1, ?_⟩
  rw [preimage_apply, X.toArch.app_nsmul, ball,
    Real.exp_add, exp_nat_mul, exp_log (by linarith), ← Nat.cast_pow]
  exact (go _).2

include hk in
theorem sum_box {U : P.C} {t : ℝ} {n : ℕ} (x : Fin n → X.generic U)
    (hx : ∀ i, b.box t (x i)) :
    b.box (t+n*log k) (∑ i, (k^i.val) • x i) := by
  have add {s} {x y : X.generic U} (hx : b.box s x) (hy : b.box s y) :
      b.box (s + log k) (x+y) := by
    refine ⟨b.L.isGroup_part.add hx.1 hy.1, ?_⟩
    rw [preimage_apply, X.toArch.app_add]
    have e := b.g.add_mem (Real.exp_pos s).le (Real.exp_pos s).le hx.2 hy.2
    apply Part.mono_mem (b.g.ball_mono _) e
    rw [Real.exp_add, exp_log (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left hk (Real.exp_pos s).le]
  induction n with
  | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; exact Part.zero _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    exact add (ih _ (fun i => hx i.castSucc)) (b.pow_box hk (hx (.last n)) n)

variable (D : X.model.src.Part)

variable (k)

def pile (n : ℕ) : (RAb.pi (fun _ : Fin n => X.model.src)) ⟶ X.generic :=
  (∑ i : Fin n, (k^i.val : ℕ) • proj _ i) ≫ seed X.model

omit [P.Saturated] in
theorem pile_apply (n : ℕ) {U : P.C} (x : (RAb.pi (fun _ : Fin n => X.model.src)) U) :
    pile k n x = seed X.model (∑ i, (k^i.val : ℕ) • x i) := by
  rw [pile, RAb.comp_apply, RAb.sum_apply]
  simp only [RAb.nsmul_apply, proj_apply]

variable {k}

include hk in
theorem pack {D' : X.model.src.Part} {t : ℝ}
    (le : D' ≤ D) (ht : D' ≤ (b.box t).preimage (seed X.model))
    {n : ℕ} {A B : Subobject X} (test : radixTest X D k n A B) :
    n * h (D'.image (seed X.model)) (shadow B) ≤
      ENNReal.ofReal (b.gap ⊤ A (t+n*log k)) := by
  let E := Part.pi (fun _ : Fin n => D')
  have bound : E.image (pile k n) ≤ b.box (t+n*log k) := by
    rw [image_le_iff]
    intro U x hx
    rw [pile_apply, RAb.apply_sum]
    simp only [(seed X.model).app_nsmul]
    exact b.sum_box hk _ (fun i => ht ((Part.pi_apply ..).mp hx i))
  let R := fun _ : Fin n => (shadow B).preimage (seed X.model)
  have step : E ⊓ (shadow A).preimage (pile k n) ≤ Part.pi R := by
    intro U x hx
    rw [Part.pi_apply]
    have w := hx.2
    rw [preimage_apply, pile_apply] at w
    exact test x (fun i => le ((Part.pi_apply ..).mp hx.1 i)) w
  calc
    _ = h E (Part.pi R) := by rw [h_image]; simp [E, R, h_pi_finite]
    _ ≤ h E (E ⊓ (shadow A).preimage (pile k n)) := h_anti_right _ step
    _ ≤ _ := by
      rw [h_inf_self, ← h_image, ← h_box]
      exact h_mono_left bound _

variable (lat : b.L = imageSubobject (seed X.model))
  (F : Set X.model.src.Part) (gen : (⨆ D ∈ F, D).span = ⊤)

include lat gen in
theorem costly (A : Subobject X) (pos : 0 < m.e A.quot) :
    ∃ D ∈ F, ∃ t D', D' ≤ D ∧ D' ≤ (b.box t).preimage (seed X.model) ∧
      h (D'.image (seed X.model)) (shadow A) ≠ 0 := by
  by_contra! cheap
  have incl : (⨆ D ∈ F, D) ≤ (shadow A).preimage (seed X.model) := by
    refine iSup₂_le fun D mem => ?_
    have e : (b.L.part).preimage (seed X.model) = ⊤ := by
      apply top_unique
      rw [← image_le_iff_le_preimage, lat, Subobject.part_image]
    have d : ⨆ t, D ⊓ (b.box t).preimage (seed X.model) = D := by
      rw [← inf_iSup_eq, ← preimage_iSup, box_exhaust, e, inf_top_eq]
    rw [← d]
    refine iSup_le (fun t => ?_)
    rw [← image_le_iff_le_preimage]
    exact h_eq_zero.mp (cheap D mem _ _ inf_le_left inf_le_right)
  rw [shadow, ← Subobject.part_pull, ← Part.span_le, gen,
    ← Subobject.push_le_iff_le_pull, Subobject.push_top, cut_proj,
    Subobject.image_le_kernel_iff] at incl
  have z : A.proj = 0 := by
    apply genericMap_injective
    exact Frac.hom_ext A.quot.local_generic (by rw [incl, genericMap_zero, comp_zero])
  have zero : IsZero A.quot := by
    rw [IsZero.iff_id_eq_zero, ← cancel_epi A.proj, z, zero_comp, zero_comp]
  exact pos.ne' (m.e.zero zero)

include lat gen in
theorem digitCost (A : Subobject X) (full : m.r.size A = m.r X) (pos : 0 < m.e A.quot) :
    ∃ D ∈ F, ∀ k : ℕ, 2 ≤ k → ∃ c K : ℝ, 0 < c ∧ ∀ (n : ℕ) (S T : Subobject X),
      A ≤ T → radixTest X D k n S T →
      n * c ≤ n * ((m.r X - m.r.size S) * log k + m.e (A.grade T)) + K + b.height.one S := by
  obtain ⟨D, mem, t₀, D', l, ht, cost⟩ := b.costly lat F gen A pos
  refine ⟨D,mem,fun k hk => ?_⟩
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have logpos : 0 < log k := log_pos (by linarith)
  let E := D'.image (seed X.model)
  have fin (B : Subobject X) : h E (shadow B) ≠ ⊤ :=
    ne_top_of_le_ne_top (b.box_fin t₀) (h_mono (image_le_iff_le_preimage.mpr ht) bot_le)
  obtain ⟨s, hs⟩ := eventually_atTop.mp b.budget
  obtain ⟨t, hts, htt, hn⟩ := ((eventually_ge_atTop s).and
    ((eventually_ge_atTop t₀).and (eventually_ge_atTop (-b.c)))).exists
  have hc : 0 ≤ t + b.c := by linarith
  refine ⟨(h E (shadow A)).toReal, (t + b.c)*m.r X + (1 + m.r X) * log 2,
    ENNReal.toReal_pos cost (fin A), ?_⟩
  intro n S T le test
  have tr := h_triangle E (shadow T) (shadow A)
  rw [charge] at tr
  have tr' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin T,
    m.small (by rw [m.r_grade le, full, m.full_of_le le full, sub_self])⟩) tr
  rw [ENNReal.toReal_add (fin T) (m.small
      (by rw [m.r_grade le, full, m.full_of_le le full, sub_self])),
    ← Mass.real_eq] at tr'
  refine (mul_le_mul_of_nonneg_left tr' (Nat.cast_nonneg n)).trans ?_
  have p : (n : ℝ≥0∞) * h E (shadow T) ≤ ENNReal.ofReal (b.gap ⊤ S (t+n*log k)) :=
    b.pack hk' D l (ht.trans (preimage_mono _ (b.box_mono htt))) test
  have p' := ENNReal.toReal_mono ENNReal.ofReal_ne_top p
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal
    (by unfold gap; exact ENNReal.toReal_nonneg)] at p'
  have bd := hs (t+n*log k) (hts.trans (le_add_of_nonneg_right (by positivity))) S
  rw [← height_one] at bd
  linarith only [bd,p', mul_nonneg hc (m.r.size_nonneg S)]

end Frame

end Ledger

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
