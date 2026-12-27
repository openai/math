module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Apply

/-!
# Distances, calls and Lipschitz bounds for simple scores
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore

open SharedCat
open scoped Classical

variable {L K : Type*} [Lattice L] [BoundedOrder L] [Lattice K] [BoundedOrder K]
variable (f g : SimpleScore L) (b : L → ℝ)

variable {b}

lemma lovasz_mono (hb : Monotone b) : Monotone (fun f => f.lovasz b : SimpleScore L → ℝ) :=
  fun _ _ h => lovasz_le rfl rfl fun x => hb (h x)

lemma lovasz_strictMono (hb : StrictMono b) :
    StrictMono (fun f => f.lovasz b : SimpleScore L → ℝ) := by
  intro f g h
  obtain ⟨a,ha⟩ : ∃ a, f.level a < g.level a := by
    by_contra! hn
    exact h.ne (ext fun a => (h.le a).eq_or_lt.resolve_right (hn a))
  apply sub_pos.mp
  rw [lovasz_sub_lovasz]
  let D (z : L × L) := b z.2 - b z.1
  change 0 < ∫ t, D ((f.prod g).level t)
  rw [← lovasz_eq_integral _ D (sub_self _) (sub_self _)]
  exact lovasz_pos _ _ (sub_self _) (sub_self _)
    (fun x => sub_nonneg.mpr (hb.monotone (h.le x))) (a := a) (sub_pos.mpr (hb ha))

section Superadd

variable [IsModularLattice L] (h : SimpleScore L)

lemma le_lovasz_add (hb : IsSuper b) : f.lovasz b + g.lovasz b ≤ (f+g).lovasz b := by
  have h := lovasz_add_le f g (fun x => -b x) fun x y => by linarith only [hb x y]
  rw [lovasz_neg_fn,lovasz_neg_fn,lovasz_neg_fn] at h
  linarith only [h]

lemma le_inner_add_left (hb : IsVol b) :
    f.inner h b + g.inner h b ≤ (f+g).inner h b := by
  simp only [inner_deg]
  exact le_lovasz_add f g (h.deg_super hb)

lemma le_inner_add_right (hb : IsVol b) :
    f.inner g b + f.inner h b ≤ f.inner (g+h) b := by
  rw [inner_comm f g,inner_comm f h,inner_comm f _]
  exact le_inner_add_left g h f hb

lemma le_deg_add (hb : IsVol b) (u : L) :
    f.deg b u + g.deg b u ≤ (f+g).deg b u := by
  simp only [← inner_ind_left]
  exact le_inner_add_right _ _ _ hb

lemma dsq_triangle (hb : IsVol b) :
    f.dsq h b ≤ 2 * (f.dsq g b + g.dsq h b) := by
  have t := dsq_nonneg (f+h) (g.scale 2) hb
  rw [dsq_expand,sq_add _ _ hb.modular,sq_scale _ (by norm_num),
    inner_scale_right _ _ _ (by norm_num)] at t
  rw [dsq_expand,dsq_expand,dsq_expand,inner_comm g h]
  linarith only [t,le_inner_add_left f h g hb]

lemma dsq_add_le_right (hb : IsVol b) :
    (f+h).dsq (g+h) b ≤ f.dsq g b := by
  have t := (add_le_add (le_inner_add_right f g h hb)
    (le_inner_add_right h g h hb)).trans (le_inner_add_left _ _ _ hb)
  rw [inner_comm h g,inner_self] at t
  rw [dsq_expand,dsq_expand,sq_add _ _ hb.modular,sq_add _ _ hb.modular]
  linarith only [t]

end Superadd

section Lattice
variable [IsModularLattice L]

lemma lovasz_mod (hb : IsMod b) :
    (f ⊓ g).lovasz b + (f ⊔ g).lovasz b = f.lovasz b + g.lovasz b := by
  rw [(Reads.fst.inf Reads.snd).lovasz hb,(Reads.fst.sup Reads.snd).lovasz hb,
    (Reads.fst (g := g)).lovasz hb,(Reads.snd (f := f)).lovasz hb,
    ← FiniteLaw.eval_add,← FiniteLaw.eval_add]
  exact FiniteLaw.eval_congr _ fun _ => min_add_max ..

lemma call_lovasz (hb : IsMod b) (t) :
    f.call g b t = (f ⊔ g.shift t).lovasz b - (g.shift t).lovasz b := by
  rw [(Reads.fst.sup (Reads.snd.shift t)).lovasz hb,
    ((Reads.snd (f := f)).shift t).lovasz hb, ← FiniteLaw.eval_sub]
  unfold call
  exact FiniteLaw.eval_congr _ fun _ => by rw [← max_sub_sub_right,sub_self,sub_add_eq_sub_sub]

lemma call_lovasz' (hb : IsMod b) (t) :
    f.call g b t = f.lovasz b - (f ⊓ g.shift t).lovasz b := by
  rw [call_lovasz _ _ hb]
  linarith only [lovasz_mod f (g.shift t) hb]

lemma call_mono {f f' g g' : SimpleScore L} (hb : IsVol b)
    (hf : f ≤ f') (hg : g' ≤ g) (t) : f.call g b t ≤ f'.call g' b t := by
  apply le_trans (b := f'.call g b t)
  · simp only [call_lovasz _ _ hb.modular]
    exact sub_le_sub (lovasz_mono hb.mono (sup_le_sup hf le_rfl)) le_rfl
  · simp only [call_lovasz' _ _ hb.modular]
    exact sub_le_sub le_rfl (lovasz_mono hb.mono (inf_le_inf le_rfl (shift_mono hg le_rfl)))

lemma call_sup_le (h : SimpleScore L) (hb : IsVol b) (t) :
    (f ⊔ g).call h b t ≤ f.call h b t + g.call h b t := by
  let x := h.shift t
  simp only [call_lovasz _ _ hb.modular]
  have he : f ⊔ g ⊔ x = (f ⊔ x) ⊔ (g ⊔ x) := by
    rw [sup_assoc,sup_assoc,sup_left_comm x g,sup_idem]
  have ht : x.lovasz b ≤ ((f ⊔ x) ⊓ (g ⊔ x)).lovasz b :=
    lovasz_mono hb.mono (le_inf le_sup_right le_sup_right)
  rw [he]
  change _ - x.lovasz b ≤ _ - x.lovasz b + (_ - x.lovasz b)
  linarith only [ht,lovasz_mod (f ⊔ x) (g ⊔ x) hb.modular]

lemma gap_lovasz (hb : IsMod b) :
    f.gap g b = (f ⊔ g).lovasz b - (f ⊓ g).lovasz b := by
  rw [(Reads.fst.sup Reads.snd).lovasz hb,(Reads.fst.inf Reads.snd).lovasz hb,← FiniteLaw.eval_sub]
  unfold gap
  exact FiniteLaw.eval_congr _ fun _ => by rw [max_sub_min_eq_abs,abs_sub_comm]

lemma gap_triangle (h : SimpleScore L) (hb : IsVol b) :
    f.gap h b ≤ f.gap g b + g.gap h b := by
  have h₁ : (f ⊔ h).lovasz b ≤ ((f ⊔ g) ⊔ (g ⊔ h)).lovasz b :=
    lovasz_mono hb.mono (sup_le_sup le_sup_left le_sup_right)
  have h₂ : g.lovasz b ≤ ((f ⊔ g) ⊓ (g ⊔ h)).lovasz b :=
    lovasz_mono hb.mono (le_inf le_sup_right le_sup_left)
  simp only [gap_lovasz _ _ hb.modular]
  linarith only [h₁,h₂,lovasz_mod (f ⊔ g) (g ⊔ h) hb.modular,
    lovasz_mod f g hb.modular, lovasz_mod g h hb.modular,lovasz_mod f h hb.modular]

lemma lovasz_lip (hb : IsMod b) (d : L → ℝ) {m : ℝ}
    (hd : ∀ u v, u ≤ v → |d v - d u| ≤ m * (b v - b u)) :
    |f.lovasz d - g.lovasz d| ≤ m * f.gap g b := by
  have h₁ : Monotone (fun u => m*b u - d u) :=
    fun u v h => by linarith only [(abs_le.mp (hd u v h)).2]
  have h₂ : Monotone (fun u => m*b u + d u) :=
    fun u v h => by linarith only [(abs_le.mp (hd u v h)).1]
  have h {x y : SimpleScore L} (hxy : x ≤ y) :
      |y.lovasz d - x.lovasz d| ≤ m * (y.lovasz b - x.lovasz b) := by
    have a := lovasz_mono h₁ hxy
    have b := lovasz_mono h₂ hxy
    simp only [lovasz_sub_fn,lovasz_add_fn,lovasz_mul_fn] at a b
    exact abs_le.mpr ⟨by linarith only [b], by linarith only [a]⟩
  apply le_trans (abs_sub_le _ ((f ⊔ g).lovasz d) _)
  rw [abs_sub_comm (f.lovasz d)]
  apply (add_le_add (h le_sup_left) (h le_sup_right)).trans
  apply le_of_eq
  rw [← mul_add,gap_lovasz _ _ hb]
  congr 1
  linarith only [lovasz_mod f g hb]

end Lattice

section Bounds

lemma gap_call (b : L → ℝ) :
    f.gap g b = f.call g b 0 + g.call f b 0 := by
  rw [gap,call,call,pair_swap_eval g f,← FiniteLaw.eval_add]
  refine FiniteLaw.eval_congr _ ?_
  rintro ⟨x,y⟩
  simp only [sub_zero]
  rcases le_total x y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),zero_add,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero,
      abs_of_nonneg (sub_nonneg.mpr h)]

lemma gap_sq_le (hb : IsVol b) (ht : b ⊤ ≤ 1) :
    f.gap g b ^ 2 ≤ f.dsq g b := by
  let t := f.gap g b
  have h : 2*t*f.gap g b ≤ f.dsq g b + b ⊤ * t^2 := by
    rw [show b ⊤ * t^2 = f.pair g b (fun _ => t^2) by rw [pair_constant,hb.bot,sub_zero]]
    rw [gap,dsq,← FiniteLaw.eval_const_mul,← FiniteLaw.eval_add]
    apply pair_mono _ _ hb
    intro x _ y _
    dsimp only
    nlinarith only [sq_abs (x-y), _root_.sq_nonneg (t - |x-y|)]
  change 2*t*t ≤ _ at h
  change t^2 ≤ _
  nlinarith only [h, mul_le_mul_of_nonneg_right ht (_root_.sq_nonneg t)]

lemma law_abs_le {φ ψ : ℝ → ℝ} (hb : Monotone b)
    (h : ∀ x ∈ f.jumps, |φ x| ≤ ψ x) : |f.law b φ| ≤ f.law b ψ := by
  apply abs_le.mpr
  rw [← FiniteLaw.eval_neg]
  exact ⟨f.law_mono hb fun _ hx => (abs_le.mp (h _ hx)).1,
    f.law_mono hb fun _ hx => (abs_le.mp (h _ hx)).2⟩

lemma law_abs_le_const (hb : IsVol b) {φ : ℝ → ℝ} {m}
    (h : ∀ x ∈ f.jumps, |φ x| ≤ m) : |f.law b φ| ≤ m * b ⊤ := by
  simpa only [law_constant,hb.bot,sub_zero,mul_comm m] using
    f.law_abs_le hb.mono (ψ := fun _ => m) h

lemma pair_abs_le (hb : IsVol b) {φ ψ : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, |φ (x,y)| ≤ ψ (x,y)) :
    |f.pair g b φ| ≤ f.pair g b ψ := by
  apply abs_le.mpr
  rw [← FiniteLaw.eval_neg]
  exact ⟨pair_mono _ _ hb fun _ hx _ hy => (abs_le.mp (h _ hx _ hy)).1,
    pair_mono _ _ hb fun _ hx _ hy => (abs_le.mp (h _ hx _ hy)).2⟩

lemma pair_abs_le_const (hb : IsVol b) {φ : ℝ × ℝ → ℝ} {m}
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, |φ (x,y)| ≤ m) :
    |f.pair g b φ| ≤ m * b ⊤ := by
  simpa only [pair_constant,hb.bot,sub_zero,mul_comm m] using
    pair_abs_le f g hb (ψ := fun _ => m) h

lemma localLaw_abs_incr (hb : IsVol b) {φ : ℝ → ℝ} {m}
    (h : ∀ x ∈ f.jumps, |φ x| ≤ m) {u v : L} (huv : u ≤ v) :
    |f.localLaw b v φ - f.localLaw b u φ| ≤ m * (b v - b u) := by
  let B : Band L := ⟨u,v,huv⟩
  change |f.localLaw b B.hi φ - f.localLaw b B.lo φ| ≤ m * B.grFn b ⊤
  rw [← B.law_gr_eval _ hb.modular]
  exact law_abs_le_const _ (hb.grFn B) fun _ hx => h _ (f.jumps_gr B hx)

lemma law_lip (hb : IsVol b) (φ : ℝ → ℝ) {m}
    (h : ∀ x ∈ f.jumps, ∀ y ∈ g.jumps, |φ x - φ y| ≤ m * |x-y|) :
    |f.law b φ - g.law b φ| ≤ m * f.gap g b := by
  rw [gap,← pair_fst_eval f g b,← pair_snd_eval f g b,
    ← FiniteLaw.eval_sub, ← FiniteLaw.eval_const_mul]
  exact pair_abs_le _ _ hb h

variable {f g} {m : ℝ}

lemma abs_jump_le (fl : const (-m) ≤ f) (fu : f ≤ const m)
    (x) (hx : x ∈ f.jumps) : |x| ≤ m :=
  abs_le.mpr ⟨le_jump fl hx, jump_le fu hx⟩

lemma deg_abs_incr (hb : IsVol b) (fl : const (-m) ≤ f) (fu : f ≤ const m)
    {u v : L} (huv : u ≤ v) :
    |f.deg b v - f.deg b u| ≤ m * (b v-b u) := by
  rw [← localLaw_id,← localLaw_id]
  exact localLaw_abs_incr f hb (abs_jump_le fl fu) huv

lemma inner_lip [IsModularLattice L] (f g : SimpleScore L) (hb : IsVol b)
    {h : SimpleScore L} (hl : const (-m) ≤ h) (hu : h ≤ const m) :
    |f.inner h b - g.inner h b| ≤ m * f.gap g b := by
  rw [inner_deg,inner_deg]
  exact lovasz_lip f g hb.modular _ fun _ _ => deg_abs_incr hb hl hu

lemma sq_lip (hb : IsVol b) (fl : const (-m) ≤ f) (fu : f ≤ const m)
    (gl : const (-m) ≤ g) (gu : g ≤ const m) :
    |f.sq b - g.sq b| ≤ 2*m * f.gap g b := by
  apply law_lip _ _ hb
  intro x hx y hy
  rw [sq_sub_sq, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add (abs_jump_le fl fu x hx) (abs_jump_le gl gu y hy))

lemma sq_le (hb : IsVol b) (fl : const (-m) ≤ f) (fu : f ≤ const m) :
    f.sq b ≤ m^2 * b ⊤ := by
  unfold SimpleScore.sq
  apply le_trans (le_abs_self _)
  exact law_abs_le_const _ hb fun x hx =>
    (abs_pow ..).le.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_jump_le fl fu x hx) _)

lemma dsq_le (hb : IsVol b) {a}
    (fl : const a ≤ f) (fu : f ≤ const m) (gl : const a ≤ g) (gu : g ≤ const m) :
    f.dsq g b ≤ (m-a)^2 * b ⊤ := by
  unfold dsq
  apply le_trans (le_abs_self _)
  apply pair_abs_le_const _ _ hb
  intro x hx y hy
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_iff.mpr ?_) _
  exact ⟨sub_le_sub (jump_le fu hx) (le_jump gl hy), sub_le_sub (jump_le gu hy) (le_jump fl hx)⟩

end Bounds

section CallCompare

namespace FiniteLaw
variable {E F : FiniteLaw ℝ}

lemma tangent_le_of_call
    (ht : ∀ a, E (fun x => max (x - a) 0) ≤ F (fun x => max (x - a) 0))
    (φ d : ℝ → ℝ) (hφ : ∀ a, 0 ≤ φ a) (hd : ∀ a, 0 ≤ d a)
    (h : ∀ x y, φ x + d x * (y-x) ≤ φ y) :
    E φ ≤ F φ := by
  apply call_compare_nonneg ht hφ
  · intro x y hxy
    exact (le_add_of_nonneg_right (mul_nonneg (hd _) (sub_nonneg.mpr hxy))).trans (h x y)
  intro x y z hxy hyz
  apply le_trans (b := d y)
  · exact (div_le_iff₀ (sub_pos.mpr hxy)).mpr (by linarith only [h y x])
  · exact (le_div_iff₀ (sub_pos.mpr hyz)).mpr (by linarith only [h y z])

lemma exp_le_of_call
    (ht : ∀ a, E (fun x => max (x - a) 0) ≤ F (fun x => max (x - a) 0)) :
    E Real.exp ≤ F Real.exp := by
  apply tangent_le_of_call ht _ Real.exp Real.exp_nonneg Real.exp_nonneg
  intro x y
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, add_sub_cancel] at h
  linarith only [h]

lemma sq_pos_le_of_call
    (ht : ∀ a, E (fun x => max (x - a) 0) ≤ F (fun x => max (x - a) 0)) :
    E (fun x => (max x 0)^2) ≤ F (fun x => (max x 0)^2) := by
  apply tangent_le_of_call ht _ (fun x => 2 * max x 0) (fun _ => by positivity)
    (fun _ => mul_nonneg (by norm_num) (le_max_right ..))
  intro x y
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx]
    simp
  rw [max_eq_left hx]
  linarith only [_root_.sq_nonneg (x - max y 0),mul_le_mul_of_nonneg_left (le_max_left y 0) hx]

end FiniteLaw

variable (b)

/-- Difference law. -/
@[expose] def displacement : FiniteLaw ℝ := (f.pair g b).map fun z => z.1-z.2

lemma displacement_call (t) :
    f.displacement g b (fun x => max (x-t) 0) = f.call g b t := FiniteLaw.map_apply ..

lemma displacement_exp :
    f.displacement g b Real.exp = f.mgf g b := FiniteLaw.map_apply ..

lemma dsq_split :
    f.dsq g b = f.displacement g b (fun x => (max x 0)^2) +
      g.displacement f b (fun x => (max x 0)^2) := by
  simp only [displacement,FiniteLaw.map_apply]
  rw [pair_swap_eval g f,← FiniteLaw.eval_add,dsq]
  refine FiniteLaw.eval_congr _ ?_
  rintro ⟨x,y⟩
  dsimp only
  rcases le_total x y with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring

@[simp] lemma displacement_shift (a) :
    (f.shift a).displacement (g.shift a) b = f.displacement g b := by
  simp [displacement,pair_shift,FiniteLaw.map_map]

@[simp] lemma call_shift (a t) :
    (f.shift a).call (g.shift a) b t = f.call g b t := by
  rw [← displacement_call,displacement_shift,displacement_call]

variable {f g b} {u v : SimpleScore K} {d : K → ℝ}

lemma mgf_le_of_call (h : ∀ t, f.call g b t ≤ u.call v d t) :
    f.mgf g b ≤ u.mgf v d := by
  rw [← displacement_exp,← displacement_exp]
  exact FiniteLaw.exp_le_of_call (by simpa only [displacement_call])

lemma dsq_le_of_call (h : ∀ t, f.call g b t ≤ u.call v d t)
    (h' : ∀ t, g.call f b t ≤ v.call u d t) :
    f.dsq g b ≤ u.dsq v d := by
  rw [dsq_split,dsq_split]
  apply add_le_add <;> apply FiniteLaw.sq_pos_le_of_call <;> simpa only [displacement_call]

lemma gap_le_of_call (h : ∀ t, f.call g b t ≤ u.call v d t)
    (h' : ∀ t, g.call f b t ≤ v.call u d t) :
    f.gap g b ≤ u.gap v d := by
  rw [gap_call,gap_call]
  exact add_le_add (h 0) (h' 0)

lemma mgf_mono [IsModularLattice L] {f' g' : SimpleScore L}
    (hb : IsVol b) (hf : f ≤ f') (hg : g' ≤ g) : f.mgf g b ≤ f'.mgf g' b :=
  mgf_le_of_call (call_mono hb hf hg)

end CallCompare

section Young

private lemma grow (s : Finset ℝ) (P : ℝ → Prop) (hz : P 0)
    (h : ∀ a c, 0 ≤ a → a < c → (∀ x ∈ s, x ≤ a ∨ c ≤ x) → P a → P c) :
    ∃ a, P a ∧ ∀ x ∈ s, x ≤ a := by
  let t := (insert 0 s).filter P
  have h₀ : 0 ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., hz⟩
  let a := t.max' ⟨_,h₀⟩
  have ha : P a := (Finset.mem_filter.mp (t.max'_mem _)).2
  refine ⟨a,ha,?_⟩
  by_contra! hn
  let u := s.filter (a < ·)
  have hu : u.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨_,Finset.mem_filter.mpr hx⟩
  let c := u.min' hu
  obtain ⟨hc,hac⟩ := Finset.mem_filter.mp (u.min'_mem hu)
  have hh : P c := h a c (t.le_max' _ h₀) hac
    (fun x hx => or_iff_not_imp_left.mpr fun hx' => u.min'_le _ (Finset.mem_filter.mpr ⟨hx,not_le.mp hx'⟩)) ha
  exact hac.not_ge (t.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hc,hh⟩))

/-- Young-type estimate obtained by integrating a Fenchel bound.
Midpoint quadrature is exact on a grid containing both jump sets. -/
lemma young {f : SimpleScore L} {g : SimpleScore K}
    {d : K → ℝ} {p : L → ℝ}
    (hb : b ⊥ = 0) (hp : p ⊥ = 0)
    (h : ∀ (u : L) (z : ℝ), 0 ≤ z → p u - z * b u ≤ g.law d (fun x => max (x-z) 0))
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f.lovasz p ≤ (f.sq b + g.sq d) / 2 := by
  let s := f.jumps ∪ g.jumps
  let m (a x : ℝ) := min x a
  let q a x := m a x ^ 2 / 2
  let k a x := x * m a x - q a x
  let P a := f.law p (m a) ≤ f.law b (q a) + g.law d (k a)
  have hz : P 0 := by
    have hm : ∀ x ∈ f.jumps, m 0 x = 0 := fun _ hx => min_eq_right (jump_nonneg hf hx)
    have hq : ∀ x ∈ f.jumps, q 0 x = 0 := fun _ hx => by simp [q,hm _ hx]
    have hk : ∀ x ∈ g.jumps, k 0 x = 0 := fun _ hx => by
      simp [k,q,m,min_eq_right (jump_nonneg hg hx)]
    simp [P,f.law_on p hm,f.law_on b hq,g.law_on d hk]
  have hs : ∀ a c, 0 ≤ a → a < c → (∀ x ∈ s, x ≤ a ∨ c ≤ x) → P a → P c := by
    intro a c ha hac he hP
    let z := (a+c)/2
    have hm : ∀ x ∈ f.jumps, m c x = m a x +
        (c-a)*(if c ≤ x then 1 else 0) := by
      intro x hx
      rcases he _ (Finset.mem_union_left _ hx) with ht|ht
      · simp [m,min_eq_left ht,min_eq_left (ht.trans hac.le),(ht.trans_lt hac).not_ge]
      · simp [m,min_eq_right (hac.le.trans ht),ht]
    have hq : ∀ x ∈ f.jumps, q c x = q a x +
        ((c-a)*z)*(if c ≤ x then 1 else 0) := by
      intro x hx
      rcases he _ (Finset.mem_union_left _ hx) with ht|ht
      · simp [q,m,min_eq_left ht,min_eq_left (ht.trans hac.le),(ht.trans_lt hac).not_ge]
      · simp only [q,m,z,min_eq_right ht,min_eq_right (hac.le.trans ht),_root_.ite_eq_left ht]
        ring
    have hk : ∀ x ∈ g.jumps, k c x = k a x + (c-a)*max (x-z) 0 := by
      intro x hx
      rcases he _ (Finset.mem_union_right _ hx) with ht|ht
      · have hh : x-z ≤ 0 := by dsimp [z]; linarith only [ht,hac]
        simp [k,q,m,min_eq_left ht,min_eq_left (ht.trans hac.le),max_eq_right hh]
      · have hh : 0 ≤ x-z := by dsimp [z]; linarith only [ht,hac]
        rw [max_eq_left hh]
        simp only [k,q,m,z,min_eq_right ht,min_eq_right (hac.le.trans ht)]
        ring
    have h' := mul_le_mul_of_nonneg_left (h (f.level c) z
      (by dsimp [z]; linarith only [ha,hac])) (sub_nonneg.mpr hac.le)
    unfold P at hP ⊢
    rw [f.law_on p hm,f.law_on b hq,g.law_on d hk]
    simp only [FiniteLaw.eval_add,FiniteLaw.eval_const_mul,law_tail,hp,hb,sub_zero]
    linarith only [hP,h']
  obtain ⟨a,ha,he⟩ := grow s P hz hs
  have hm : ∀ x ∈ f.jumps, m a x = x := fun _ hx =>
    min_eq_left (he _ (Finset.mem_union_left _ hx))
  have hq : ∀ x ∈ f.jumps, q a x = x^2/2 := fun _ hx => by simp [q,hm _ hx]
  have hk : ∀ x ∈ g.jumps, k a x = x^2/2 := fun _ hx => by
    simp only [k,q,m,min_eq_left (he _ (Finset.mem_union_right _ hx))]
    ring
  unfold P at ha
  rw [f.law_on p hm,f.law_on b hq,g.law_on d hk,law_id,FiniteLaw.eval_div,
    FiniteLaw.eval_div,← add_div] at ha
  exact ha

end Young

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
