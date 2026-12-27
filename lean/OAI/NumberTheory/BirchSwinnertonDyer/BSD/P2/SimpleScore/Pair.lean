module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Single

/-!
# The two-score law from intersection masses

Here we don't even require a modular lattice.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat
open scoped Classical

variable {L K : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
variable (f g : SimpleScore L) (b : L → ℝ)

lemma pair_product (φ ψ : ℝ → ℝ) :
    f.pair g b (fun z => φ z.1 * ψ z.2) =
      f.law (fun u => g.localLaw b u ψ) φ := by
  rw [pair_def,FiniteLaw.sum_apply, f.law_eval _ f.grid_grid]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [FiniteLaw.map_apply]
  dsimp only
  rw [FiniteLaw.eval_const_mul]
  unfold jump localLaw slab
  rw [law_sub_fn,FiniteLaw.sub_apply,mul_comm]

lemma pair_rect (x y : ℝ) :
    f.pair g b (fun z => if x ≤ z.1 ∧ y ≤ z.2 then 1 else 0) =
      b (f.level x ⊓ g.level y) - b ⊥ := by
  have h := pair_product f g b (fun t => if x ≤ t then 1 else 0)
    (fun t => if y ≤ t then 1 else 0)
  rw [law_tail,localLaw_tail,localLaw_tail,inf_comm] at h
  rw [inf_bot_eq,sub_self,sub_zero] at h
  rw [← h]
  exact FiniteLaw.eval_congr _ (fun z => by by_cases hx : x ≤ z.1 <;> simp [hx])

lemma FiniteLaw.ext_rect {E F : FiniteLaw (ℝ × ℝ)} (h : ∀ x y,
    E (fun z => if x ≤ z.1 ∧ y ≤ z.2 then 1 else 0) =
      F (fun z => if x ≤ z.1 ∧ y ≤ z.2 then 1 else 0)) :
    E = F := by
  apply ext_tail
  rintro ⟨x,y⟩
  simpa only [Prod.le_def] using h x y

lemma pair_slice (x : ℝ) (ψ : ℝ → ℝ) :
    f.pair g b (fun z => if x ≤ z.1 then ψ z.2 else 0) =
      g.localLaw b (f.level x) ψ := by
  have h := pair_product f g b (fun t => if x ≤ t then 1 else 0) ψ
  rw [law_tail] at h
  simpa using h

lemma pair_fst_eval (φ : ℝ → ℝ) :
    f.pair g b (fun z => φ z.1) = f.law b φ := by
  simpa [localLaw_total,law_sub_fn,law_const_fn] using pair_product f g b φ (fun _ => 1)

lemma pair_snd_eval (φ : ℝ → ℝ) :
    f.pair g b (fun z => φ z.2) = g.law b φ := by
  simpa [law_total] using pair_product f g b (fun _ => 1) φ

lemma pair_total : f.pair g b (fun _ => 1) = b ⊤ - b ⊥ :=
  (pair_fst_eval f g b (fun _ => 1)).trans (law_total ..)

lemma pair_constant (c) : f.pair g b (fun _ => c) = (b ⊤ - b ⊥) * c := by
  rw [FiniteLaw.eval_const, pair_total]

lemma pair_swap : f.pair g b = (g.pair f b).map Prod.swap := by
  apply FiniteLaw.ext_rect
  intro x y
  rw [pair_rect,FiniteLaw.map_apply]
  rw [inf_comm, ← pair_rect]
  exact FiniteLaw.eval_congr _ (fun _ => if_congr and_comm rfl rfl)

lemma pair_swap_eval (φ) :
    f.pair g b φ = g.pair f b (fun z => φ (z.2,z.1)) := by
  rw [pair_swap,FiniteLaw.map_apply]
  rfl

section Linearity

lemma pair_const_fn (r : ℝ) : f.pair g (fun _ => r) = 0 := by
  apply FiniteLaw.ext_rect
  simp [pair_rect]

lemma pair_add_fn (c : L → ℝ) : f.pair g (fun x => b x + c x) = f.pair g b + f.pair g c := by
  apply FiniteLaw.ext_rect
  intro x y
  simp only [pair_rect,FiniteLaw.add_apply]
  ring

lemma pair_sub_fn (c : L → ℝ) : f.pair g (fun x => b x - c x) = f.pair g b - f.pair g c := by
  apply FiniteLaw.ext_rect
  intro x y
  simp only [pair_rect,FiniteLaw.sub_apply]
  ring

lemma pair_mul_fn (r : ℝ) : f.pair g (fun x => r * b x) = r • f.pair g b := by
  apply FiniteLaw.ext_rect
  simp [pair_rect,mul_sub]

lemma pair_neg_fn : f.pair g (fun x => -b x) = - f.pair g b := by
  simpa using pair_mul_fn f g b (-1)

lemma pair_sum_fn {ι : Type*} (s : Finset ι) (c : ι → L → ℝ) :
    f.pair g (fun x => ∑ i ∈ s, c i x) = ∑ i ∈ s, f.pair g (c i) := by
  apply FiniteLaw.ext_rect
  simp [pair_rect,Finset.sum_sub_distrib]

end Linearity

lemma pair_eval_left {s} (hs : f.Grid s) (φ) :
    f.pair g b φ = ∑ x ∈ s, g.law (f.slab b x) (fun y => φ (x,y)) := by
  rw [pair_def,FiniteLaw.sum_apply]
  simp_rw [FiniteLaw.map_apply]
  have sub {t} (ht : f.Grid t) :
      ∑ x ∈ f.jumps, g.law (f.slab b x) (fun y => φ (x,y)) =
      ∑ x ∈ t, g.law (f.slab b x) (fun y => φ (x,y)) := by
    apply Finset.sum_subset (f.grid_iff.mp ht)
    intro x _ hx
    have he : f.level x = f.strict x := by simpa [mem_jumps] using hx
    have h : f.slab b x = fun _ => 0 := by funext; simp [slab,he]
    simp [h,law_const_fn]
  rw [← sub f.grid_grid, sub hs]

lemma pair_eval {s t} (hs : f.Grid s) (ht : g.Grid t) (φ) :
    f.pair g b φ = ∑ x ∈ s, ∑ y ∈ t, g.jump (f.slab b x) y * φ (x,y) := by
  rw [pair_eval_left _ _ _ hs]
  exact Finset.sum_congr rfl fun _ _ => g.law_eval _ ht _

lemma pair_on : (f.pair g b).On (f.jumps ×ˢ g.jumps) := by
  intro φ ψ h
  simp only [pair_eval_left _ _ _ f.jumps_grid]
  exact Finset.sum_congr rfl fun _ hx =>
    g.law_on _ fun _ hy => h _ (Finset.mem_product.mpr ⟨hx,hy⟩)

lemma pair_eval_congr {φ ψ : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, φ (x,y) = ψ (x,y)) :
    f.pair g b φ = f.pair g b ψ :=
  pair_on _ _ _ fun _ hz => h _ (Finset.mem_product.mp hz).1 _ (Finset.mem_product.mp hz).2

lemma slab_mono {b : L → ℝ} (hb : IsVol b) (x) : Monotone (f.slab b x) := by
  intro u v huv
  rw [slab_eq _ _ hb.modular,slab_eq _ _ hb.modular]
  exact sub_le_sub (hb.mono (sup_le_sup le_rfl (inf_le_inf huv le_rfl))) le_rfl

lemma pair_mono {b : L → ℝ} (hb : IsVol b) {φ ψ : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, φ (x,y) ≤ ψ (x,y)) :
    f.pair g b φ ≤ f.pair g b ψ := by
  simp only [pair_eval_left _ _ _ f.jumps_grid]
  exact Finset.sum_le_sum fun x hx => g.law_mono (f.slab_mono hb x) (h x hx)

lemma pair_nonneg {b : L → ℝ} (hb : IsVol b) {φ : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, 0 ≤ φ (x,y)) :
    0 ≤ f.pair g b φ :=
  (FiniteLaw.eval_zero _).ge.trans (pair_mono _ _ hb h)

lemma pair_map (φ : L → K) (h) (d : K → ℝ)
    (hi : ∀ u v, φ (u ⊓ v) = φ u ⊓ φ v) :
    (f.map φ h).pair (g.map φ h) d = f.pair g (fun u => d (φ u)) := by
  apply FiniteLaw.ext_rect
  simp [pair_rect,h.bot,hi]

lemma pair_pushL (i : BoundedLatticeHom L K) (d : K → ℝ) :
    (f.pushL i).pair (g.pushL i) d = f.pair g (fun u => d (i u)) :=
  pair_map f g _ _ d (map_inf i)

lemma pair_self :
    f.pair f b = (f.law b).map fun x => (x,x) := by
  apply FiniteLaw.ext_rect
  intro x y
  have h : f.level x ⊓ f.level y = f.level (max x y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,inf_eq_right.mpr (f.antitone h)]
    · rw [max_eq_left h,inf_eq_left.mpr (f.antitone h)]
  rw [pair_rect,h,← law_tail,FiniteLaw.map_apply]
  exact FiniteLaw.eval_congr _ (fun _ => if_congr max_le_iff rfl rfl)

lemma pair_const_left (a) :
    (const a).pair g b = (g.law b).map (fun y => (a,y)) := by
  apply FiniteLaw.ext_rect
  intro x y
  by_cases h : x ≤ a <;> simp [pair_rect,h,law_tail]

lemma pair_const_right (a) :
    f.pair (const a) b = (f.law b).map (fun x => (x,a)) := by
  rw [pair_swap,pair_const_left, FiniteLaw.map_map]
  rfl

lemma pair_shift (a c) :
    (f.shift a).pair (g.shift c) b = (f.pair g b).map (fun z => (z.1+a,z.2+c)) := by
  apply FiniteLaw.ext_rect
  intro x y
  rw [pair_rect,level_shift,level_shift,← pair_rect,FiniteLaw.map_apply]
  exact FiniteLaw.eval_congr _ fun _ =>
    if_congr (and_congr sub_le_iff_le_add sub_le_iff_le_add) rfl rfl

lemma pair_shift_left (a) :
    (f.shift a).pair g b = (f.pair g b).map (fun z => (z.1+a,z.2)) := by
  simpa using f.pair_shift g b a 0

lemma pair_shift_right (a) :
    f.pair (g.shift a) b = (f.pair g b).map (fun z => (z.1,z.2+a)) := by
  simpa using f.pair_shift g b 0 a

lemma pair_scale_left {a} (ha : 0 ≤ a) :
    (f.scale a).pair g b = (f.pair g b).map (fun z => (a*z.1,z.2)) := by
  rcases ha.eq_or_lt with rfl|ha
  · ext φ
    rw [scale_zero,zero_eq,pair_const_left,FiniteLaw.map_apply,FiniteLaw.map_apply]
    simp only [zero_mul]
    exact (pair_snd_eval f g b (fun y => φ (0,y))).symm
  apply FiniteLaw.ext_rect
  intro x y
  rw [pair_rect,level_scale _ ha,← pair_rect,FiniteLaw.map_apply]
  exact FiniteLaw.eval_congr _ fun _ =>
    if_congr (and_congr (div_le_iff₀' ha) Iff.rfl) rfl rfl

lemma pair_scale_right {a} (ha : 0 ≤ a) :
    f.pair (g.scale a) b = (f.pair g b).map (fun z => (z.1,a*z.2)) := by
  rw [pair_swap,pair_scale_left _ _ _ ha,pair_swap g f]
  simp only [FiniteLaw.map_map,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk]

lemma pair_scale {a c} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (f.scale a).pair (g.scale c) b = (f.pair g b).map (fun z => (a*z.1,c*z.2)) := by
  rw [pair_scale_left _ _ _ ha,pair_scale_right _ _ _ hc,FiniteLaw.map_map]

section Moments

lemma inner_comm : f.inner g b = g.inner f b := by
  rw [SimpleScore.inner,pair_swap_eval,SimpleScore.inner]
  exact FiniteLaw.eval_congr _ fun _ => mul_comm ..

lemma inner_deg : f.inner g b = f.lovasz (g.deg b) := by
  simpa only [SimpleScore.inner,localLaw_id,law_id] using f.pair_product g b (fun x => x) (fun x => x)

lemma inner_ind_left (u : L) : (ind u).inner g b = g.deg b u := by
  rw [inner_deg,lovasz_ind,deg_bot,sub_zero]

@[simp] lemma inner_self : f.inner f b = f.sq b := by
  simp [SimpleScore.inner,pair_self,SimpleScore.sq,pow_two]

lemma inner_const_left (c) : (const c).inner g b = c * g.lovasz b := by
  rw [inner_deg,lovasz_const,deg_top,deg_bot,sub_zero]

lemma inner_scale_left {c} (hc : 0 ≤ c) :
    (f.scale c).inner g b = c * f.inner g b := by
  rw [inner_deg,lovasz_scale _ _ hc,inner_deg]

lemma inner_scale_right {c} (hc : 0 ≤ c) :
    f.inner (g.scale c) b = c * f.inner g b := by
  rw [inner_comm, inner_scale_left _ _ _ hc,inner_comm]

lemma dsq_expand :
    f.dsq g b = f.sq b + g.sq b - 2 * f.inner g b := by
  unfold dsq SimpleScore.sq SimpleScore.inner
  rw [← pair_fst_eval f g b,← pair_snd_eval f g b,
    ← FiniteLaw.eval_add, ← FiniteLaw.eval_const_mul, ← FiniteLaw.eval_sub]
  exact FiniteLaw.eval_congr _ fun _ => by ring

lemma dsq_comm : f.dsq g b = g.dsq f b := by
  rw [dsq_expand,dsq_expand,add_comm,inner_comm]

lemma gap_comm : f.gap g b = g.gap f b := by
  rw [gap,pair_swap_eval,gap]
  exact FiniteLaw.eval_congr _ fun _ => abs_sub_comm ..

@[simp] lemma dsq_self : f.dsq f b = 0 := by simp [dsq,pair_self]
@[simp] lemma gap_self : f.gap f b = 0 := by simp [gap,pair_self]

protected lemma sq_nonneg {b : L → ℝ} (hb : IsVol b) : 0 ≤ f.sq b :=
  law_nonneg f hb.mono (fun _ _ => _root_.sq_nonneg _)

lemma dsq_nonneg {b : L → ℝ} (hb : IsVol b) : 0 ≤ f.dsq g b :=
  pair_nonneg f g hb (fun _ _ _ _ => _root_.sq_nonneg _)

lemma gap_nonneg {b : L → ℝ} (hb : IsVol b) : 0 ≤ f.gap g b :=
  pair_nonneg f g hb (fun _ _ _ _ => abs_nonneg _)

end Moments

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
