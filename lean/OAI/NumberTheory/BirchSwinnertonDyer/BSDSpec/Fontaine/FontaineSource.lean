module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Adic

/-!
# Uniqueness of the source in the Fontaine criterion

We show C and A_inf are determined. After C, we'll match A by leg coordinates,
which are injective as a family. Existence just amounts to convergence of digit series.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine
open BSD.Common.Hodge
variable {p : Nat.Primes}

namespace Source
variable (M N : Source p)
attribute [local instance] complete adic

private theorem exists_c : ∃ c : M.C ≃+* N.C, Isometry c ∧ ∀ x, c (M.emb x) = N.emb x := by
  have hu := M.isometry.isUniformInducing
  let f := IsDenseInducing.extendRingHom hu M.dense N.isometry.uniformContinuous
  have hf : Continuous f :=
    (uniformContinuous_uniformly_extend hu M.dense N.isometry.uniformContinuous).continuous
  have he (x) : f (M.emb x) = N.emb x :=
    (hu.isDenseInducing M.dense).extend_eq N.isometry.continuous x
  have hi : Isometry f := by
    intro x y
    refine M.dense.induction_on₂ ?_ (fun a b => ?_) x y
    · exact isClosed_eq ((hf.comp continuous_fst).edist (hf.comp continuous_snd))
        (continuous_fst.edist continuous_snd)
    · rw [he, he, N.isometry.edist_eq, M.isometry.edist_eq]
  have hs : Function.Surjective f := by
    intro y
    exact N.dense.induction_on y hi.isClosedEmbedding.isClosed_range (fun x => ⟨_, he x⟩)
  exact ⟨RingEquiv.ofBijective f ⟨hi.injective, hs⟩,hi,he⟩

def c : M.C ≃+* N.C := (exists_c M N).choose

lemma isometry_c : Isometry (M.c N) := (exists_c M N).choose_spec.1

lemma c_emb (x) : M.c N (M.emb x) = N.emb x := (exists_c M N).choose_spec.2 x

lemma c_unique {e : M.C ≃+* N.C} (he : Isometry e) (h : ∀ x, e (M.emb x) = N.emb x) :
    e = M.c N :=
  RingEquiv.ext fun x => M.dense.induction_on x
    (isClosed_eq he.continuous (M.isometry_c N).continuous)
    (fun y => (h y).trans (M.c_emb N y).symm)

lemma norm_c (x) : ‖M.c N x‖ = ‖x‖ :=
  (M.isometry_c N).norm_map_of_map_zero (map_zero _) _

lemma c_left (x) : N.c M (M.c N x) = x :=
  M.dense.induction_on x
    (isClosed_eq ((N.isometry_c M).continuous.comp (M.isometry_c N).continuous) continuous_id')
    (fun y => by rw [c_emb, c_emb])

private lemma p_ne : (p : M.C) ≠ 0 := by
  rw [← map_natCast M.emb]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma norm_embQ (x : ℚ_[p]) :
    ‖(M.emb.comp (algebraMap _ _)) x‖ = ‖x‖ :=
  (M.isometry.norm_map_of_map_zero (map_zero _) (algebraMap _ _ x)).trans
    (PadicAlgCl.norm_extends _ _)

private lemma p_lt : ‖(p : M.C)‖ < 1 := by
  rw [← map_natCast (M.emb.comp (algebraMap ℚ_[p] _)), norm_embQ]
  exact Padic.norm_p_lt_one

lemma leg_injective {x y : M.A} (h : ∀ n, M.leg n x = M.leg n y) : x = y := by
  refine adic_eq (p : M.A) ?_
  have he (n) : M.leg n (x-y) = 0 := by rw [map_sub, h, sub_self]
  generalize x-y = a at *
  intro m
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    obtain ⟨b,rfl⟩ := M.detect a (fun n => by rw [he, norm_zero]; exact norm_nonneg _)
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih b ?_)
    intro n
    specialize he n
    rw [map_mul, map_natCast] at he
    exact (mul_eq_zero.mp he).resolve_left M.p_ne

open Filter Topology

private lemma leg_cts (v : ℕ → M.A) (x) (hx : ∀ n : ℕ, (p : M.A)^n ∣ x - v n) (i : ℕ) :
    Tendsto (fun n => M.leg i (v n)) atTop (𝓝 (M.leg i x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) M.p_lt)
  obtain ⟨a,ha⟩ := hx n
  rw [dist_comm, dist_eq_norm, ← map_sub, ha, map_mul, map_pow, map_natCast,
    norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (M.integral a i)

private theorem exists_leg (x : M.A) :
    ∃ y : N.A, ∀ i, M.c N (M.leg i x) = N.leg i y := by
  have step (a : M.A) : ∃ (d : M.A) (e : N.A) (r : M.A), a = d + p*r ∧ ∀ i, M.c N (M.leg i d) = N.leg i e := by
    obtain ⟨d,hd,r,hr⟩ := M.digit a
    have hc : Compatible p (fun i => M.c N (M.leg i d)) :=
      ⟨by simpa only [norm_c] using hd.1, fun i => by rw [← map_pow,hd.2]⟩
    obtain ⟨e,he⟩ := N.lift _ hc
    exact ⟨_,_,_,sub_eq_iff_eq_add'.mp hr, fun i => (he i).symm⟩
  choose d e r hr he using step
  let v (n : ℕ) := r^[n] x
  let a (n : ℕ) : M.A := ∑ k ∈ Finset.range n, p^k * d (v k)
  let b (n : ℕ) : N.A := ∑ k ∈ Finset.range n, p^k * e (v k)
  have ha (n : ℕ) : x - a n = p^n * v n := by
    induction n with
    | zero => simp [a,v]
    | succ n ih =>
      have hv : v (n+1) = r (v n) := Function.iterate_succ_apply' ..
      rw [hv, show a (n+1) = a n + p^n * d (v n) from Finset.sum_range_succ _ _,
        ← sub_sub, ih, pow_succ, mul_assoc, ← sub_eq_iff_eq_add'.mpr (hr (v n)), mul_sub]
  obtain ⟨y,hy⟩ := adic_limit (p : N.A) b fun n => by
    simp [b, Finset.sum_range_succ]
  refine ⟨y, fun i => tendsto_nhds_unique ?_ (N.leg_cts b y hy i)⟩
  refine (((M.isometry_c N).continuous.tendsto _).comp
    (M.leg_cts a x (fun n => ⟨_,ha n⟩) i)).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,a,b,map_sum,map_mul,map_pow,map_natCast,he]

private def aFun (x : M.A) : N.A := (exists_leg M N x).choose

private lemma leg_aFun (n : ℕ) (x) : N.leg n (aFun M N x) = M.c N (M.leg n x) :=
  ((exists_leg M N x).choose_spec n).symm

private lemma a_left_aux (x) : aFun N M (aFun M N x) = x :=
  M.leg_injective fun i => by rw [leg_aFun, leg_aFun, c_left]

def aIso : M.A ≃+* N.A where
  toFun := aFun M N
  invFun := aFun N M
  left_inv := a_left_aux M N
  right_inv := a_left_aux N M
  map_mul' x y := N.leg_injective fun i => by simp only [map_mul,leg_aFun]
  map_add' x y := N.leg_injective fun i => by simp only [map_add,leg_aFun]

lemma leg_aIso (n : ℕ) (x) : N.leg n (M.aIso N x) = M.c N (M.leg n x) :=
  leg_aFun ..

lemma a_left (x) : N.aIso M (M.aIso N x) = x :=
  a_left_aux ..

end Source

variable {ζ : ℕ → PadicAlgCl p} (M N : Fontaine p ζ)

def c := M.toSource.c N.toSource

def a := M.toSource.aIso N.toSource

lemma c_emb (x) : M.c N (M.emb x) = N.emb x := Source.c_emb ..

lemma isometry_c : Isometry (M.c N) := Source.isometry_c _ _

lemma leg_a (n : ℕ) (x) : N.leg n (M.a N x) = M.c N (M.leg n x) := Source.leg_aIso ..

lemma a_left (x) : N.a M (M.a N x) = x := Source.a_left ..

lemma a_u : M.a N M.u = N.u :=
  N.toSource.leg_injective fun i => by rw [leg_a, leg_u, c_emb, leg_u]

lemma a_ξ : M.a N M.ξ = N.ξ := by
  rw [M.ξ_eq, N.ξ_eq]
  simp only [map_sum,map_pow,a_u]

lemma compatible_a {x : M.A} (h : Compatible p (fun n => M.leg n x)) :
    Compatible p (fun n => N.leg n (M.a N x)) :=
  ⟨N.integral .., fun n => by dsimp only; rw [leg_a, ← map_pow, h.2, leg_a]⟩

lemma Iso.c_eq (i : Iso M N) : i.c = M.c N :=
  Source.c_unique _ _ i.isometry i.emb

lemma Iso.a_eq (i : Iso M N) : i.a = M.a N :=
  RingEquiv.ext fun x => N.toSource.leg_injective fun n => by rw [leg_a, ← i.leg, c_eq]

/-! ## Density and saturation -/

@[expose] def fP : M.A →+* M.plus := M.f.codRestrict _ M.f_plus

@[expose] def ιP : PadicAlgCl p →+* M.plus := M.ι.codRestrict _ M.ι_plus

lemma val_fP (x) : (M.fP x).val = M.f x := rfl

lemma val_ιP (x) : (M.ιP x).val = M.ι x := rfl

lemma θ_fP (x) : M.θ (M.fP x) = M.leg 0 x := M.θ_f x

lemma θ_ιP (x) : M.θ (M.ιP x) = M.emb x := M.θ_ι x

@[expose] def q : M.plus := M.fP M.ξ

lemma q_ne : M.q ≠ 0 := fun h => M.ξ_ne (congrArg Subtype.val h)

lemma q_dvd (x : M.plus) : M.q ∣ x ↔ M.θ x = 0 := (M.ker_θ x).symm

lemma q_pow_dvd (n : ℕ) (x : M.A) : M.q^n ∣ M.fP x ↔ M.ξ^n ∣ x := by
  refine ⟨fun h => ?_, fun h => by rw [q, ← map_pow]; exact map_dvd _ h⟩
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at h ⊢
    have hd : M.q ∣ M.fP x := (dvd_mul_right ..).trans h
    rw [q_dvd, θ_fP, ker_leg] at hd
    obtain ⟨x,rfl⟩ := hd
    rw [map_mul, ← q, regular_cancel (.of_ne_zero M.q_ne)] at h
    exact mul_dvd_mul_left _ (ih x h)

lemma q_adic : IsAdicComplete (Ideal.span {M.q}) M.plus := M.plus_adic

lemma unit_p : IsUnit (p : M.plus) := by
  rw [← map_natCast M.ιP]
  exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero))

lemma p_ne : (p : M.D) ≠ 0 := by
  rw [← map_natCast M.ι]
  exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)

lemma fractionP (m : ℕ) (a : M.A) :
    ∃ x : M.plus, p^m*x = M.fP a :=
  let ⟨_,h⟩ := (M.unit_p.pow m).dvd (a := M.fP a)
  ⟨_,h.symm⟩

lemma div_mem (x y : M.plus) (hy : y ≠ 0) :
    x.val / y.val ∈ M.plus ↔ y ∣ x := by
  have hy' : y.val ≠ 0 := fun h => hy (Subtype.ext h)
  constructor
  · intro h; exact ⟨⟨_,h⟩, Subtype.ext (mul_div_cancel₀ _ hy').symm⟩
  · rintro ⟨z,rfl⟩
    change y.val * z.val / y.val ∈ _
    rw [mul_div_cancel_left₀ _ hy']
    exact z.property

lemma approxP (x : M.plus) (n : ℕ) :
    ∃ (y : M.plus) (m : ℕ) (a : M.A), M.q^n ∣ x-y ∧ p^m*y = M.fP a := by
  obtain ⟨m,a,h⟩ := M.approx x x.property n
  obtain ⟨y,hy⟩ := M.fractionP m a
  refine ⟨_,_,_,(M.div_mem _ _ (pow_ne_zero n M.q_ne)).mp ?_,hy⟩
  have he := congrArg M.plus.subtype hy
  rw [map_mul,map_pow,map_natCast] at he
  change _ = M.f a at he
  rw [← he,mul_div_cancel_left₀ _ (pow_ne_zero m M.p_ne)] at h
  rw [Subring.coe_pow]
  exact h

lemma extP' {R : Type*} [CommRing R]
    (g h : M.plus →+* R) (w : R)
    (sep : ∀ b, (∀ n : ℕ, w^n ∣ b) → b=0)
    (hw : w ∣ g M.q)
    (he : ∀ a, g (M.fP a) = h (M.fP a)) (x) :
    g x = h x := by
  refine sub_eq_zero.mp (sep _ fun n => ?_)
  obtain ⟨y,m,a,hy,hy'⟩ := M.approxP x n
  have he' : g y = h y := by
    have hp : IsUnit (p : R) := by simpa using M.unit_p.map g
    have h := he a
    simp only [←hy',map_mul,map_pow,map_natCast] at h
    exact (hp.pow m).mul_right_inj.mp h
  rw [← sub_sub_sub_cancel_right _ _ (h y)]
  refine (pow_dvd_pow_of_dvd hw n).trans (dvd_sub ?_ ?_)
  · rw [← he', ← map_sub, ← map_pow]; exact map_dvd g hy
  · rw [show g M.q = h M.q from he _, ← map_sub, ← map_pow]; exact map_dvd h hy

lemma extP (g h : M.plus →+* N.plus)
    (hq : N.q ∣ g M.q)
    (he : ∀ a, g (M.fP a) = h (M.fP a)) :
    ∀ x, g x = h x := by
  have := N.q_adic
  exact M.extP' g h N.q (fun _ => adic_zero _) hq he

lemma fraction (x : M.D) : ∃ u v : M.plus, x = u.val / v.val := by
  obtain ⟨n,hn⟩ := M.invert x
  refine ⟨⟨_,hn⟩,M.q^n,?_⟩
  rw [Subring.coe_pow]
  exact (mul_div_cancel_left₀ x (pow_ne_zero n M.ξ_ne)).symm

lemma isFractionRing : IsFractionRing M.plus M.D :=
  .of_field _ _ M.fraction

lemma extD (g h : M.D →+* N.D)
    (hg : ∀ x ∈ M.plus, g x ∈ N.plus)
    (hh : ∀ x ∈ M.plus, h x ∈ N.plus)
    (hq : g (M.f M.ξ) / N.f N.ξ ∈ N.plus)
    (he : ∀ a, g (M.f a) = h (M.f a)) (x) :
    g x = h x := by
  let g' := (g.comp M.plus.subtype).codRestrict _ (fun x => hg x x.property)
  let h' := (h.comp M.plus.subtype).codRestrict _ (fun x => hh x x.property)
  have hp := M.extP N g' h' ((N.div_mem _ _ N.q_ne).mp hq) (fun a => Subtype.ext (he a))
  have hp' (u : M.plus) : g u = h u := congrArg Subtype.val (hp u)
  obtain ⟨u,v,rfl⟩ := M.fraction x
  rw [map_div₀,map_div₀,hp',hp']

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine
