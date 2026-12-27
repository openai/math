module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Widget

/-!
# Gauss values and the vertex test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

lemma norm_between (F : Type*) [NontriviallyNormedField F] [IsAlgClosed F]
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) : ∃ x : F, a < ‖x‖ ∧ ‖x‖ < b := by
  obtain ⟨r, hr, hrb⟩ := exists_between hb
  have rpos := ha.trans_lt hr
  obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm F
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ ((one_lt_div rpos).mpr hrb)
  have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hx.asymm (by simpa using hn))
  obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hp
  rw [norm_pow] at hx hn
  have hy : 1 < ‖y‖ := lt_of_not_ge fun h => hx.not_ge (pow_le_one₀ (norm_nonneg _) h)
  have hby : ‖y‖ < b/r := lt_of_not_ge fun h =>
    hn.not_ge (pow_le_pow_left₀ (div_nonneg (ha.trans hb.le) rpos.le) h n)
  obtain ⟨z,hz,hz'⟩ := exists_mem_Ico_zpow rpos hy
  refine ⟨y^(z+1), ?_⟩
  rw [norm_zpow]
  refine ⟨hr.trans hz', ?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans hy).ne']
  exact (mul_le_mul_of_nonneg_right hz (norm_nonneg y)).trans_lt
    ((lt_div_iff₀' rpos).mp hby)

section AC
variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

lemma trans_iff {x : F} : Transcendental K x ↔ ∀ a : K, x ≠ algebraMap K F a := by
  constructor
  · rintro h a rfl; exact h (isAlgebraic_algebraMap _)
  · intro h hx
    have := hx.isIntegral
    obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2
      (⟨x,this⟩ : integralClosure K F)
    exact h a (congrArg Subtype.val ha.symm)

open Polynomial in
@[elab_as_elim] lemma poly_ac_induction {P : K[X] → Prop} (p : K[X])
    (const : ∀ a, P (C a)) (linear : ∀ a, P (X-C a))
    (mul : ∀ x y, P x → P y → P (x*y)) : P p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  apply mul _ _ (const _)
  generalize p.roots = m
  induction m using Multiset.induction_on with
  | empty => simpa using const 1
  | @cons a m ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact mul _ _ (linear _) ih

end AC

section Fresh

variable (q : Nat.Primes)
  {F : Type*} [NormedField F] [IsUltrametricDist F] [NormedAlgebra (Cp q) F]

/-- A generic element for the Gauss norm. -/
def Fresh (x : F) : Prop := Transcendental (kq q) (red x)

lemma Red.fresh_iff {x : F} {r} (h : Red x r) :
    Fresh q x ↔ Transcendental (kq q) r := h.eq ▸ Iff.rfl

variable {q} {x y : F}

lemma Fresh.res (h : Fresh q x) : Transcendental (kq q) (red x) := h

lemma Fresh.norm (h : Fresh q x) : ‖x‖ = 1 := red_ne.mp (by simpa using trans_iff.mp h.res 0)

lemma Fresh.congr (h : Fresh q x) (e : ‖x-y‖ < 1) : Fresh q y :=
  (((red_self h.norm.le).congr e).fresh_iff q).mpr h

lemma Fresh.sub_scalar (h : Fresh q x) (a : Cp q) :
    ‖x - algebraMap _ F a‖ = max 1 ‖a‖ := by
  rcases le_or_gt ‖a‖ 1 with ha|ha
  · rw [max_eq_left ha]
    exact ((red_self h.norm.le).sub ((red_self ha).map_alg F)).norm
      (sub_ne_zero.mpr (trans_iff.mp h.res _))
  · have e : ‖x‖ ≠ ‖-(algebraMap _ F a)‖ := by
      rw [h.norm, norm_neg, norm_algebraMap']; exact ha.ne
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm e,
      h.norm,norm_neg,norm_algebraMap']

lemma Fresh.sub_ge (h : Fresh q x) (a : Cp q) : 1 ≤ ‖x - algebraMap _ F a‖ := by
  rw [h.sub_scalar]; exact le_max_left ..

lemma Fresh.trans (h : Fresh q x) : Transcendental (Cp q) x := by
  rw [trans_iff]
  exact fun a => sub_ne_zero.mp (norm_pos_iff.mp (one_pos.trans_le (h.sub_ge a)))

lemma fresh_of_sub (hx : ‖x‖ ≤ 1)
    (hg : ∀ a : Cp q, ‖a‖ ≤ 1 → 1 ≤ ‖x - algebraMap _ F a‖) : Fresh q x := by
  apply trans_iff.mpr
  intro r e
  obtain ⟨a,ha⟩ := red_lift r
  exact (hg a ha.le).not_gt (((red_self hx).close (ha.map_alg F)).mpr e)

lemma fresh_iff :
    Fresh q x ↔ ∀ a : Cp q, ‖x - algebraMap _ F a‖ = max 1 ‖a‖ :=
  ⟨Fresh.sub_scalar, fun h => fresh_of_sub (by simpa using (h 0).le)
    (fun a _ => by rw [h]; exact le_max_left ..)⟩

lemma Fresh.add (h : Fresh q x) (a : Cp q) (ha : ‖a‖ ≤ 1) :
    Fresh q (x + algebraMap _ F a) := by
  refine fresh_of_sub (NA.add h.norm.le (by rwa [norm_algebraMap'])) fun b _ => ?_
  rw [← sub_sub_eq_add_sub, ← map_sub]
  exact h.sub_ge _

lemma Fresh.inv (h : Fresh q x) : Fresh q x⁻¹ :=
  ((Red.inv (red_self h.norm.le) (red_ne.mpr h.norm)).fresh_iff q).mpr
    (trans_iff.mpr fun a e => trans_iff.mp h.res a⁻¹ (by rw [map_inv₀,← e,inv_inv]))

variable [Algebra ℂ F] [IsScalarTower ℂ (Cp q) F]

lemma fresh_complex :
    Fresh q x ↔ ∀ a : ℂ, ‖x - algebraMap _ F a‖ = max 1 ‖atPlace q a‖ := by
  rw [fresh_iff, (atPlace q).surjective.forall]
  simp_rw [from_arch]

lemma Fresh.trans_complex (h : Fresh q x) : Transcendental ℂ x := by
  rw [trans_iff]
  intro a
  rw [← from_arch q F]
  exact trans_iff.mp h.trans _

end Fresh

namespace Widget
variable {q : Nat.Primes} {L M : Type} [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]

/-- Vertex test, for coordinate s. -/
def Gauss (v : Widget q L) (s : L) : Prop :=
  ∀ a : ℂ, v (s - algebraMap ℂ L a) = max 1 ‖atPlace q a‖

variable {v : Widget q L} {s : L}

lemma Gauss.norm (h : v.Gauss s) : v s = 1 := by simpa using h 0

lemma gauss_pt : v.Gauss s ↔ Fresh q (v.pt s) := by
  rw [fresh_complex]
  simp only [Gauss, ← norm_pt, map_sub, AlgHom.commutes]

lemma Gauss.fresh (h : v.Gauss s) : Fresh q (v.pt s) := gauss_pt.mp h

lemma gauss_of {F : Type} [NormedField F] [NormedAlgebra (Cp q) F] [IsUltrametricDist F]
    [Algebra ℂ F] [IsScalarTower ℂ (Cp q) F] [IsArtinianRing L] (f : L →ₐ[ℂ] F) :
    (of q f).Gauss s ↔ Fresh q (f s) := by
  simp only [Gauss, of_apply, map_sub, AlgHom.commutes, fresh_complex]

lemma gauss_semi {w : Widget q M} {σ : Gq q}
    {H : Type*} [FunLike H L M] [RingHomClass H L M] {f : H} (hf : Above σ f)
    (h : ∀ a, v a = w (f a)) : v.Gauss s ↔ w.Gauss (f s) := by
  rw [Gauss, Gauss]
  conv_rhs => rw [(atGal q σ).surjective.forall]
  simp only [h,map_sub,hf _,norm_atGal]

lemma gauss_twist [IsArtinianRing M] {σ : Gq q}
    {H : Type*} [FunLike H M L] [RingHomClass H M L] {f : H} (hf : Above σ f) {t : M} :
    (v.twist hf).Gauss t ↔ v.Gauss (f t) :=
  gauss_semi hf (v.twist_apply hf)

lemma gauss_comap [IsArtinianRing M] (f : M →ₐ[ℂ] L) {t} :
    (v.comap f).Gauss t ↔ v.Gauss (f t) :=
  gauss_semi (f := f) ((above_one q).mpr f.commutes) (v.comap_apply f)

open Polynomial in
lemma Gauss.poly_eq (h : v.Gauss s) {w : Widget q M} {t} (g : w.Gauss t) (p : ℂ[X]) :
    v (aeval s p) = w (aeval t p) := by
  induction p using poly_ac_induction with
  | const => simp [scalar]
  | linear => simp [h _, g _]
  | mul _ _ h₁ h₂ => simp only [map_mul,h₁,h₂]

lemma split {w : Widget q L} (hne : v ≠ w) : ∃ a, v a < 1 ∧ 1 < w a := by
  have : ∃ a, v a < w a := by
    by_contra! h
    apply hne
    refine ext fun a => (h a).eq_or_lt.elim Eq.symm fun ha => ?_
    have hp := (w.nonneg _).trans_lt ha
    obtain ⟨b,hb⟩ := v.dense.exists_dist_lt (v.pt a)⁻¹ (inv_pos.mpr hp)
    have e : v (1 - a*b) < 1 := by
      rw [dist_eq_norm] at hb
      rw [← norm_pt, map_sub, map_one, map_mul, ← mul_inv_cancel₀
        (norm_pos_iff.mp (by rwa [norm_pt]) : v.pt a ≠ 0), ← mul_sub,
        norm_mul,norm_pt]
      exact (mul_lt_mul_of_pos_left hb hp).trans_eq (mul_inv_cancel₀ hp.ne')
    have g (u : Widget q L) (hu : u (1-a*b) < 1) : u a * u b = 1 := by
      rw [← map_mul, ← norm_pt]
      apply (NA.eq (y := 1) ?_).trans (norm_one)
      rwa [norm_one, norm_sub_rev, ← map_one u.pt, ← map_sub, norm_pt]
    have ew := g w ((h _).trans_lt e)
    have : 0 < v b := pos_of_mul_pos_right ((g v e).symm ▸ one_pos) hp.le
    exact ((mul_lt_mul_of_nonneg_of_pos ha (h b) (w.nonneg _) this).ne
      (ew.trans (g v e).symm)).elim
  obtain ⟨a,ha⟩ := this
  obtain ⟨c,hc,hc'⟩ := norm_between (Cp q) (v.nonneg a) ha
  have hp := (v.nonneg _).trans_lt hc
  refine ⟨a * algebraMap ℂ L ((atPlace q).symm c⁻¹), ?_⟩
  simp only [map_mul, scalar, RingEquiv.apply_symm_apply,norm_inv,
    ← div_eq_mul_inv, div_lt_one hp, one_lt_div hp]
  exact ⟨hc,hc'⟩

open Filter in
lemma splits {s : Set (Widget q L)} (hs : s.Finite) (h : v ∉ s) :
    ∃ a, v a < 1 ∧ ∀ w ∈ s, 1 < w a := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert w s _ hs ih =>
    rw [Set.mem_insert_iff, not_or] at h
    simp only [Set.forall_mem_insert]
    obtain ⟨x,hx,hxs⟩ := ih h.2
    by_cases hw : 1 < w x
    · exact ⟨x,hx,hw,hxs⟩
    obtain ⟨y,hy,hyw⟩ := split h.1
    have : ∀ᶠ n : ℕ in atTop, ∀ u ∈ s, u y < u x ^ n :=
      (eventually_all_finite hs).mpr fun u hu =>
        (tendsto_pow_atTop_atTop_of_one_lt (hxs u hu)).eventually (eventually_gt_atTop _)
    obtain ⟨n, hn, hall⟩ := ((eventually_gt_atTop 0).and this).exists
    refine ⟨x^n + y,(v.add _ _).trans_lt (max_lt ?_ hy), ?_, ?_⟩
    · rw [map_pow]; exact pow_lt_one₀ (v.nonneg _) hx hn.ne'
    · have e : w (x^n) < w y := by
        rw [map_pow]
        exact (pow_le_one₀ (w.nonneg _) (not_lt.mp hw)).trans_lt hyw
      rwa [w.add_eq e.ne, max_eq_right e.le]
    · intro u hu
      have e : u y < u (x^n) := by rw [map_pow]; exact hall u hu
      rw [u.add_eq e.ne', max_eq_left e.le, map_pow]
      exact one_lt_pow₀ (hxs u hu) hn.ne'

end Widget
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
