module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Split

/-!
# Masks

On a clopen the mask is the idempotent in the punctured ring given
by splitting. At p-adic precision n, a continuous ℤ_[p]-valued
function acts by a locally constant function. This characterizes
its unital action in the Laurent ring.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
open TopologicalSpace Set

variable {p : Nat.Primes} (h k : EdgeProfile p) (U : Clopens (WeilGroup p))

/-- The mask projector in the punctured ring. -/
def mask : h.Punct :=
  (h.splitP_surj U 1 0).choose

lemma mask_one : h.resP _ (h.restrict_le U) (h.mask U) = 1 :=
  (h.splitP_surj U 1 0).choose_spec.1

lemma mask_zero : h.resP _ (h.restrict_le Uᶜ) (h.mask U) = 0 :=
  (h.splitP_surj U 1 0).choose_spec.2

lemma res_mask_of_subset (le : k ≤ h) (s : k.support ⊆ U) :
    h.resP k le (h.mask U) = 1 := by
  simpa using congrArg ((h.restrict U).resP k (le_restrict.mpr ⟨le,s⟩)) (h.mask_one U)

lemma res_mask_of_disjoint (le : k ≤ h) (s : k.support ⊆ (Uᶜ : Clopens _)) :
    h.resP k le (h.mask U) = 0 := by
  simpa using congrArg ((h.restrict Uᶜ).resP k (le_restrict.mpr ⟨le,s⟩)) (h.mask_zero U)

@[simp] lemma res_mask (le : k ≤ h) : h.resP k le (h.mask U) = k.mask U := by
  apply k.splitP_inj U
  · rw [resP_resP,mask_one,res_mask_of_subset]
    rw [support_restrict]; exact inter_subset_left
  · rw [resP_resP,mask_zero,res_mask_of_disjoint]
    rw [support_restrict]; exact inter_subset_left

lemma mask_of_subset (s : h.support ⊆ U) : h.mask U = 1 := by
  simpa using h.res_mask_of_subset _ _ le_rfl s

lemma mask_of_disjoint (s : h.support ⊆ (Uᶜ : Clopens _)) : h.mask U = 0 := by
  simpa using h.res_mask_of_disjoint _ _ le_rfl s

lemma mask_idempotent : IsIdempotentElem (h.mask U) := by
  apply h.splitP_inj U
  · rw [map_mul,mask_one,mul_one]
  · rw [map_mul,mask_zero,mul_zero]

/-- Clear a masked value using an extension cost. -/
lemma clear_mask (w : h.R) (cw : h.CanExtend U w) (a : h.Punct)
    (ha : h.resP _ (h.restrict_le U) a ∈ range (h.restrict U).toPunct) :
    h.toPunct w * h.mask U * a ∈ range h.toPunct := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨c,pos,neg⟩ := cw b
  exact ⟨c,h.splitP_inj U _ _
    (by rw [map_mul,map_mul,mask_one,mul_one,resP_toPunct,pos,map_mul,hb,resP_toPunct])
    (by rw [map_mul,map_mul,mask_zero,mul_zero,zero_mul,resP_toPunct,neg,map_zero])⟩

/-! ## Continuous masks -/

/-- Local congruence to a function. -/
@[expose] def LocallyMask (n : ℕ) (f : WeilGroup p → ℤ_[p]) (a : h.Laurent) : Prop :=
  ∀ g ∈ h.support, ∃ U : Clopens (WeilGroup p), g ∈ U ∧
    ∀ k le, k.support ⊆ (U : Set _) →
      (p : k.Laurent)^n ∣ h.resL k le a - algebraMap _ _ (f g)

namespace LocallyMask

variable {h k} {a b : h.Laurent} {n : ℕ} {f f' : WeilGroup p → ℤ_[p]}

lemma res (ha : h.LocallyMask n f a) (le : k ≤ h) : k.LocallyMask n f (h.resL k le a) := by
  intro g mg
  obtain ⟨U,m,good⟩ := ha g (support_mono le mg)
  exact ⟨U,m,fun l ll s ↦ by rw [resL_resL]; exact good _ _ s⟩

lemma unique (ha : h.LocallyMask n f a) (hb : h.LocallyMask n f' b)
    (e : ∀ g ∈ h.support, (p : ℤ_[p])^n ∣ f g - f' g) :
    (p : h.Laurent)^n ∣ a - b := by
  refine h.pow_dvdL_of_local _ _ fun g mg ↦ ?_
  obtain ⟨U,m,A⟩ := ha g mg
  obtain ⟨V,m',B⟩ := hb g mg
  refine ⟨U ⊓ V,⟨m,m'⟩,?_⟩
  let k := h.restrict (U ⊓ V)
  have le : k ≤ h := h.restrict_le _
  have d := map_dvd (algebraMap ℤ_[p] k.Laurent) (e g mg)
  rw [map_pow, map_natCast, map_sub] at d
  have s : k.support ⊆ (U : Set _) ∩ V :=
    (support_restrict h _).subset.trans inter_subset_left
  rw [map_sub]
  simpa using dvd_sub (dvd_add (A k le (s.trans inter_subset_left)) d)
    (B k le (s.trans inter_subset_right))

lemma of_dvd_sub (ha : h.LocallyMask n f a) (d : (p : h.Laurent)^n ∣ a - b) :
    h.LocallyMask n f b := by
  intro g mg
  obtain ⟨U,m,A⟩ := ha g mg
  exact ⟨U,m,fun k le s ↦ by
    have D := map_dvd (h.resL k le) d
    rw [map_pow,map_natCast,map_sub] at D
    simpa using dvd_sub (A k le s) D⟩

lemma mono (ha : h.LocallyMask n f a) {m : ℕ} (mn : m ≤ n) : h.LocallyMask m f a := by
  intro g mg
  obtain ⟨U,m,A⟩ := ha g mg
  exact ⟨U,m,fun k le s ↦ dvd_trans (pow_dvd_pow _ mn) (A _ _ s)⟩

lemma const (r : ℤ_[p]) : h.LocallyMask n (fun _ ↦ r) (algebraMap _ _ r) := by
  intro g _
  exact ⟨⊤, trivial, fun _ _ _ ↦ by simp⟩

lemma add (ha : h.LocallyMask n f a) (hb : h.LocallyMask n f' b) :
    h.LocallyMask n (fun g ↦ f g + f' g) (a+b) := by
  intro g mg
  obtain ⟨U,m,A⟩ := ha g mg
  obtain ⟨V,m',B⟩ := hb g mg
  exact ⟨U ⊓ V,⟨m,m'⟩,fun k le s ↦ by
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add (A k le (fun _ mg ↦ (s mg).1)) (B k le (fun _ mg ↦ (s mg).2))⟩

lemma mul (ha : h.LocallyMask n f a) (hb : h.LocallyMask n f' b) :
    h.LocallyMask n (fun g ↦ f g * f' g) (a*b) := by
  intro g mg
  obtain ⟨U,m,A⟩ := ha g mg
  obtain ⟨V,m',B⟩ := hb g mg
  refine ⟨U ⊓ V,⟨m,m'⟩,fun k le s ↦ ?_⟩
  rw [map_mul,map_mul,← sub_add_sub_cancel _ (h.resL k le a * algebraMap _ _ (f' g)), ← mul_sub,
    ← sub_mul]
  exact dvd_add (dvd_mul_of_dvd_right (B k le (fun _ mg ↦ (s mg).2)) _)
    (dvd_mul_of_dvd_left (A k le (fun _ mg ↦ (s mg).1)) _)

lemma glue (pos : (h.restrict U).LocallyMask n f (h.resL _ (h.restrict_le U) a))
    (neg : (h.restrict Uᶜ).LocallyMask n f (h.resL _ (h.restrict_le Uᶜ) a)) :
    h.LocallyMask n f a := by
  intro g mg
  obtain ⟨V,m,onV⟩ : ∃ V : Clopens (WeilGroup p), g ∈ V ∧
      (h.restrict V).LocallyMask n f (h.resL _ (h.restrict_le V) a) := by
    by_cases v : g ∈ U
    · exact ⟨U,v,pos⟩
    · exact ⟨Uᶜ,v,neg⟩
  obtain ⟨W,m',A⟩ := onV g (by rw [support_restrict]; exact ⟨m,mg⟩)
  exact ⟨V ⊓ W,⟨m,m'⟩,fun k le s ↦ by
    simpa using A k (le_restrict.mpr ⟨le,fun _ mg ↦ (s mg).1⟩) (fun _ mg ↦ (s mg).2)⟩

end LocallyMask

private lemma mask_approx (n : ℕ) (f : C(WeilGroup p, ℤ_[p])) :
    ∃ a : h.Punct, h.LocallyMask n f (PComp.of p a) := by
  apply h.local_induction (fun k _ ↦ ∃ a : k.Punct, k.LocallyMask n f (PComp.of p a))
  · exact ⟨0,fun g mg ↦ by simp at mg⟩
  · rintro k _ V ⟨x,hx⟩ ⟨y,hy⟩
    obtain ⟨z,hz,hz'⟩ := k.splitP_surj V x y
    exact ⟨z,.glue V (by simpa [hz]) (by simpa [hz'])⟩
  · intro g _
    have hp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    have hr : 0 < (p : ℝ)^(-(n:ℤ)) := zpow_pos hp _
    refine ⟨⟨_,(IsUltrametricDist.isClopen_closedBall (f g) hr.ne').preimage f.continuous⟩,
      Metric.mem_closedBall_self hr.le,fun k _ s ↦ ⟨algebraMap _ _ (f g), ?_⟩⟩
    intro z mz
    refine ⟨⊤, trivial,fun l le _ ↦ ?_⟩
    have d : (p : ℤ_[p])^n ∣ f g - f z := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
        ← dist_eq_norm, dist_comm]
      exact s mz
    simpa using map_dvd (algebraMap ℤ_[p] l.Laurent) d

lemma mask_exists (f : C(WeilGroup p, ℤ_[p])) :
    ∃ a : h.Laurent, ∀ n, h.LocallyMask n f a := by
  choose b hb using fun n ↦ mask_approx h n f
  obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := pIdeal p h.Laurent) (fun n ↦ PComp.of p (b n))
    (fun {m n} le ↦ by
      simpa [SModEq.sub_mem,mem_pIdeal_pow] using (hb m).unique ((hb n).mono le) (by simp))
  exact ⟨a,fun n ↦ (hb n).of_dvd_sub (by
    simpa [SModEq.sub_mem,mem_pIdeal_pow] using ha n)⟩

variable {h} in
lemma mask_unique {a b : h.Laurent} {f f' : WeilGroup p → ℤ_[p]}
    (ha : ∀ n, h.LocallyMask n f a) (hb : ∀ n, h.LocallyMask n f' b)
    (e : ∀ g ∈ h.support, f g = f' g) : a = b :=
  sub_eq_zero.mp (pHaus p fun n ↦ (ha n).unique (hb n) fun g m ↦ by simp [e g m])

/-- Continuous functions act by masks. -/
def maskCont : C(WeilGroup p, ℤ_[p]) →ₐ[ℤ_[p]] h.Laurent where
  toFun f := (h.mask_exists f).choose
  map_mul' _ _ := mask_unique (mask_exists _ _).choose_spec
    (fun n ↦ ((mask_exists _ _).choose_spec n).mul ((mask_exists _ _).choose_spec n))
    (fun _ _ ↦ rfl)
  map_add' _ _ := mask_unique (mask_exists _ _).choose_spec
    (fun n ↦ ((mask_exists _ _).choose_spec n).add ((mask_exists _ _).choose_spec n))
    (fun _ _ ↦ rfl)
  map_zero' := (mask_unique (mask_exists _ _).choose_spec
    (fun _ ↦ .const 0) (fun _ _ ↦ rfl)).trans (map_zero _)
  map_one' := (mask_unique (mask_exists _ _).choose_spec
    (fun _ ↦ .const 1) (fun _ _ ↦ rfl)).trans (map_one _)
  commutes' r := mask_unique (mask_exists _ _).choose_spec
    (fun _ ↦ .const r) (fun _ _ ↦ rfl)

variable (f : C(WeilGroup p, ℤ_[p]))

lemma maskCont_spec (n : ℕ) : h.LocallyMask n f (h.maskCont f) :=
  (mask_exists h f).choose_spec n

@[simp] lemma resL_maskCont (le : k ≤ h) :
    h.resL k le (h.maskCont f) = k.maskCont f :=
  mask_unique (fun n ↦ (h.maskCont_spec f n).res le) (k.maskCont_spec f) (fun _ _ ↦ rfl)

lemma maskCont_const (r : ℤ_[p]) (e : ∀ g ∈ h.support, f g = r) :
    h.maskCont f = algebraMap _ _ r :=
  mask_unique (h.maskCont_spec f) (fun _ ↦ .const r) e

lemma maskCont_congr (f' : C(WeilGroup p, ℤ_[p])) (e : ∀ g ∈ h.support, f g = f' g) :
    h.maskCont f = h.maskCont f' :=
  mask_unique (h.maskCont_spec f) (h.maskCont_spec f') e

lemma maskCont_mod (n : ℕ) (f' : C(WeilGroup p, ℤ_[p]))
    (e : ∀ g ∈ h.support, (p : ℤ_[p])^n ∣ f g - f' g) :
    (p : h.Laurent)^n ∣ h.maskCont f - h.maskCont f' :=
  (h.maskCont_spec f n).unique (h.maskCont_spec f' n) e

lemma maskCont_mod_const (n : ℕ) (r : ℤ_[p])
    (e : ∀ g ∈ h.support, (p : ℤ_[p])^n ∣ f g - r) :
    (p : h.Laurent)^n ∣ h.maskCont f - algebraMap _ _ r :=
  (h.maskCont_spec f n).unique (.const r) e

lemma maskCont_eq_mask
    (e : ∀ g ∈ h.support, f g = (U : Set _).indicator (fun _ ↦ (1 : ℤ_[p])) g) :
    h.maskCont f = PComp.of p (h.mask U) := by
  apply h.splitL_inj U
  · rw [resL_maskCont,resL_of,mask_one,map_one,maskCont_const _ _ 1 _,map_one]
    rw [support_restrict]; exact fun g m ↦ (e g m.2).trans (indicator_of_mem m.1 _)
  · rw [resL_maskCont,resL_of,mask_zero,map_zero,maskCont_const _ _ 0 _,map_zero]
    rw [support_restrict]; exact fun g m ↦ (e g m.2).trans (indicator_of_notMem m.1 _)

lemma align_maskCont (g : WeilGroup p) (F : C(WeilGroup p, ℤ_[p]))
    (e : ∀ x ∈ h.support, F (x*g) = f x) :
    h.alignEquivL g (h.maskCont f) = (h.align g).maskCont F := by
  obtain ⟨a,ea⟩ := (h.alignEquivL g).surjective ((h.align g).maskCont F)
  rw [← ea]
  suffices ∀ n, h.LocallyMask n f a from
    congrArg _ (mask_unique (h.maskCont_spec f) this (fun _ _ ↦ rfl))
  intro n x mx
  obtain ⟨V,m,H⟩ := (h.align g).maskCont_spec F n (x*g) (by simpa [mem_support] using mx)
  refine ⟨⟨_,V.isClopen.preimage (continuous_id.mul (continuous_const (y := g)))⟩,
    m, fun k le s ↦ ?_⟩
  have bound := H (k.align g) (align_mono le g) (by
    intro y my
    have : y*g⁻¹*g ∈ V := s (show y*g⁻¹ ∈ k.support from my)
    simpa)
  rw [← ea, resL_alignEquivL h k g le, e x mx] at bound
  simpa using map_dvd (k.alignEquivL g).symm bound

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
