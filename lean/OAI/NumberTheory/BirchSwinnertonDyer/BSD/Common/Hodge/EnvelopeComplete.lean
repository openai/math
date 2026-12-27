module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.Envelope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.HodgeJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Adic

/-!
# Completeness and universality of envelopes

Use the jet rings, giving a family of seminorms for the Fréchet topology
of B_dR^+. For each n, the image of the raw envelope at jet n is bounded
and contains the unit ball. The wide envelope, characterized by this
membership test at all jets, is closed, and its topology of p-adic powers
is thus complete too. Finally this passes to the p-adic closure
of the raw by the p-saturation property from the previous file.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge

open Filter Topology

variable {p : Nat.Primes} {n : ℕ}

instance BDRPlus.t_complete :
    IsAdicComplete (Ideal.span {t p}) (BDRPlus p) := by
  rw [span_t]
  infer_instance

namespace Jet

lemma ext_plus {x y : BDRPlus p}
    (h : ∀ n, algebraMap _ (Jet p n) x = algebraMap _ (Jet p n) y) : x = y :=
  adic_eq (BDRPlus.t p) (fun n => by rw [← eq_zero, map_sub, h n, sub_self])

lemma lift_compatible (y : ∀ n, Jet p n)
    (h : ∀ n, trunc (Nat.le_succ n) (y (n+1)) = y n) :
    ∃ x : BDRPlus p, ∀ n, algebraMap _ _ x = y n := by
  choose f hf using fun n => Jet.surjective p n (y n)
  obtain ⟨x,hx⟩ := adic_limit (BDRPlus.t p) f fun n => by
    rw [← eq_zero, map_sub, hf, ← h n, ← hf, AlgHom.commutes, sub_self]
  exact ⟨x, fun n => by rw [← hf, ← sub_eq_zero, ← map_sub, eq_zero]; exact hx n⟩

end Jet

namespace BDR

variable {x y : BDR p}

private lemma exists_plusProj (p : Nat.Primes) :
    ∃ f : BDR p →ₗ[PadicAlgCl p] BDRPlus p, ∀ x, f (algebraMap _ _ x) = x := by
  obtain ⟨f,hf⟩ :=
    (IsScalarTower.toAlgHom (PadicAlgCl p) (BDRPlus p) (BDR p)).toLinearMap
    |>.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (BDRPlus.inj p))
  exact ⟨f, DFunLike.congr_fun hf⟩

/-- Unspecified off B_dR^+. -/
@[no_expose] def plusProj : BDR p →ₗ[PadicAlgCl p] BDRPlus p :=
  (exists_plusProj p).choose

lemma plusProj_algebraMap (x : BDRPlus p) : plusProj (algebraMap _ _ x) = x :=
  (exists_plusProj p).choose_spec _

lemma algebraMap_plusProj (hx : x ∈ plus p) : algebraMap _ _ (plusProj x) = x := by
  obtain ⟨x,rfl⟩ := (mem_plus _ _).mp hx
  rw [plusProj_algebraMap]

/-- Projection onto jets; unspecified off B_dR^+. -/
def jet (n : ℕ) : BDR p →ₗ[PadicAlgCl p] Jet p n :=
  (IsScalarTower.toAlgHom _ _ _).toLinearMap.comp plusProj

lemma jet_apply (n : ℕ) (x : BDR p) : jet n x = algebraMap _ _ (plusProj x) := rfl

lemma jet_algebraMap (n : ℕ) (x : BDRPlus p) :
    jet n (algebraMap _ (BDR p) x) = algebraMap _ _ x := by rw [jet_apply, plusProj_algebraMap]

lemma jet_of (n : ℕ) {S : Type*} [CommRing S] [Algebra S (BDRPlus p)]
    [Algebra S (BDR p)] [Algebra S (Jet p n)]
    [IsScalarTower S (BDRPlus p) (BDR p)] [IsScalarTower S (BDRPlus p) (Jet p n)] (x : S) :
    jet n (algebraMap _ (BDR p) x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), jet_algebraMap,
    ← IsScalarTower.algebraMap_apply]

lemma jet_eq_zero (n : ℕ) (hx : x ∈ plus p) : jet n x = 0 ↔ x ∈ fil p n := by
  obtain ⟨x,rfl⟩ := (mem_plus _ _).mp hx
  rw [jet_algebraMap, Jet.eq_zero, mem_fil_nat]

lemma jet_ext (hx : x ∈ plus p) (hy : y ∈ plus p) (h : ∀ n, jet n x = jet n y) : x = y := by
  rw [← algebraMap_plusProj hx, ← algebraMap_plusProj hy, Jet.ext_plus h]

lemma eq_zero_of_fil (h : ∀ n : ℕ, x ∈ fil p n) : x = 0 :=
  jet_ext (fil_plus (h 0)) (plus p).zero_mem
    (fun n => by rw [map_zero, jet_eq_zero n (fil_plus (h n))]; exact h _)

lemma jet_limit (f : ℕ → BDR p) (hf : ∀ n, CauchySeq (fun i => jet n (f i))) :
    ∃ x ∈ plus p, ∀ n, Tendsto (fun i => jet n (f i)) atTop (𝓝 (jet n x)) := by
  choose y hy using fun n => cauchySeq_tendsto_of_complete (hf n)
  obtain ⟨x,hx⟩ := Jet.lift_compatible y (fun n => by
    have h := ((Jet.continuous_trunc p (Nat.le_succ n)).tendsto _).comp (hy (n+1))
    apply tendsto_nhds_unique _ (hy n)
    simpa only [Function.comp_def, jet_apply, AlgHom.commutes] using h)
  exact ⟨algebraMap _ _ x, ⟨x,rfl⟩, fun n => by rw [jet_algebraMap, hx]; exact hy n⟩

lemma jet_smul_p (n m : ℕ) (x : BDR p) :
    jet n ((p : BDR p)^m * x) = (p : ℚ_[p])^m • jet n x := by
  rw [← LinearMap.map_smul_of_tower, Algebra.smul_def, map_pow, map_natCast]

lemma jet_div_p (n m : ℕ) (x : BDR p) :
    jet n (x / (p : BDR p)^m) = ((p : ℚ_[p])^m)⁻¹ • jet n x := by
  rw [← LinearMap.map_smul_of_tower, Algebra.smul_def, map_inv₀, map_pow, map_natCast,
    div_eq_inv_mul]

namespace Exponent

variable (E : Exponent)

lemma jet_wide (hx : x ∈ E.wide p) (n : ℕ) :
    ∃ a : AInf p, algebraMap _ _ a = (p : ℚ_[p])^(E.e (n-1)) • jet n x := by
  obtain ⟨y,-,⟨a,ha⟩,h⟩ :=
    E.trunc_wide n (E.e (n-1)) (fun _ hk => E.mono (by omega)) hx
  have hj := (jet_eq_zero n (fil_plus h)).mpr h
  rw [map_sub, sub_eq_zero] at hj
  exact ⟨a, by rw [hj, ← jet_smul_p, ← ha, jet_of]⟩

lemma norm_jet_wide (hx : x ∈ E.wide p) (n : ℕ) :
    ‖jet n x‖ ≤ (‖(p : ℚ_[p])‖ ^ (E.e (n-1)))⁻¹ := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  rw [← one_div, le_div_iff₀' (pow_pos (norm_pos_iff.mpr hp) _), ← norm_pow,
    ← norm_smul, Jet.unitBall]
  exact E.jet_wide hx n

lemma norm_jet_modWide {m : ℕ} (hx : x ∈ E.modWide p m) (n : ℕ) :
    ‖jet n x‖ ≤ (‖(p : ℚ_[p])‖ ^ (E.e (n-1)))⁻¹ * ‖(p : ℚ_[p])‖ ^ m := by
  rw [← mul_div_cancel₀ x (p_pow_ne_zero p m), jet_smul_p, norm_smul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (E.norm_jet_wide hx n) (by positivity)

lemma wide_limit {f : ℕ → BDR p}
    (hf : ∀ᶠ i in atTop, f i ∈ E.wide p)
    (hx : x ∈ plus p)
    (h : ∀ n, Tendsto (fun i => jet n (f i)) atTop (𝓝 (jet n x))) :
    x ∈ E.wide p := by
  refine E.mem_wide.mpr (fun n => ?_)
  obtain ⟨i,hi,hi'⟩ := (hf.and (Metric.tendsto_nhds.mp (h n) 1 one_pos)).exists
  obtain ⟨y,hy,hy'⟩ := E.mem_wide.mp hi n
  rw [dist_comm, dist_eq_norm] at hi'
  obtain ⟨a,ha⟩ := (Jet.unitBall _).mp hi'.le
  refine ⟨_, (E.raw p).add_mem hy ((E.raw p).algebraMap_mem a), ?_⟩
  have := (jet_eq_zero n (fil_plus hy')).mpr hy'
  rw [map_sub, sub_eq_zero] at this
  rw [← jet_eq_zero n ((plus p).sub_mem hx
      ((plus p).add_mem (E.raw_plus hy) (ainf_mem_plus p a))),
    map_sub, map_add, jet_of, ha, this, add_sub_cancel, sub_self]

lemma modWide_limit {f : ℕ → BDR p} {m : ℕ}
    (hf : ∀ᶠ i in atTop, f i ∈ E.modWide p m)
    (hx : x ∈ plus p)
    (h : ∀ n, Tendsto (fun i => jet n (f i)) atTop (𝓝 (jet n x))) :
    x ∈ E.modWide p m := by
  apply E.wide_limit (f := fun i => f i / (p : BDR p)^m) hf
  · rw [div_eq_mul_inv]
    exact (plus p).mul_mem hx (inv_p_pow_mem_plus ..)
  · intro n
    simp only [jet_div_p]
    exact tendsto_const_nhds.smul (h n)

lemma separated (hx : ∀ m, x ∈ E.modWide p m) : x = 0 := by
  apply jet_ext (E.wide_plus (E.modWide_wide (hx 0))) (plus p).zero_mem
  intro n
  rw [map_zero, ← norm_le_zero_iff]
  have h : Tendsto (fun m : ℕ => (‖(p : ℚ_[p])‖ ^ (E.e (n-1)))⁻¹ * ‖(p : ℚ_[p])‖ ^ m)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (Padic.norm_p_lt_one (p := p))).const_mul ((‖(p : ℚ_[p])‖ ^ (E.e (n-1)))⁻¹)
  exact ge_of_tendsto h (Eventually.of_forall fun m => E.norm_jet_modWide (hx m) n)

lemma complete (f : ℕ → BDR p) (hf : ∀ m, f m ∈ E.env p)
    (h : ∀ m, f (m+1) - f m ∈ E.modWide p m) :
    ∃ x ∈ E.env p, ∀ m, x - f m ∈ E.modWide p m := by
  obtain ⟨x,hx,hlim⟩ := jet_limit f (fun n =>
    cauchySeq_of_le_geometric _ _ (Padic.norm_p_lt_one (p := p)) (fun m => by
      rw [dist_comm, dist_eq_norm, ← map_sub]
      exact E.norm_jet_modWide (h m) n))
  have hmod m : x - f m ∈ E.modWide p m := by
    refine E.modWide_limit (f := fun i => f i - f m) ?_
      ((plus p).sub_mem hx (E.env_plus (hf m))) ?_
    · filter_upwards [eventually_ge_atTop m] with i hi
      induction i, hi using Nat.le_induction with
      | base => simp
      | succ i hi ih =>
        rw [← sub_add_sub_cancel _ (f i)]
        exact (E.modWide p m).add_mem (E.modWide_anti p hi (h i)) ih
    intro n
    simp only [map_sub]
    exact (hlim n).sub_const _
  refine ⟨x,E.mem_env.mpr (fun m => ?_),hmod⟩
  obtain ⟨y,hy,hy'⟩ := E.mem_env.mp (hf m) m
  exact ⟨y,hy,sub_add_sub_cancel x (f m) y ▸ (E.modWide p m).add_mem (hmod m) hy'⟩

end Exponent

namespace IsEnv

variable {E : Exponent} {R : Type*} [CommRing R] [Algebra R (BDR p)] (h : IsEnv p E R)
include h

lemma complete : IsAdicComplete (Ideal.span {(p : R)}) R := by
  rw [isAdicComplete_iff, isHausdorff_span_iff, isPrecomplete_span_iff]
  constructor
  · intro x hx
    exact h.inj (by rw [map_zero]; exact E.separated (fun m => (h.dvd x m).mp (hx m)))
  intro f hf
  obtain ⟨x,hx,hx'⟩ := E.complete (fun m => algebraMap _ _ (f m))
    (fun _ => h.mem _) (fun m => by rw [← map_sub, ← h.dvd]; exact hf m)
  obtain ⟨x,rfl⟩ := (h.env _).mp hx
  exact ⟨x, fun m => by rw [h.dvd, map_sub]; exact hx' m⟩

variable [Algebra R (BDRPlus p)] [IsScalarTower R (BDRPlus p) (BDR p)]
  (n : ℕ) [Algebra R (Jet p n)] [IsScalarTower R (BDRPlus p) (Jet p n)]

lemma jet (x : R) :
    ∃ a : AInf p, algebraMap _ _ a =
      (p : ℚ_[p])^(E.e (n-1)) • algebraMap _ (Jet p n) x := by
  rw [← jet_of]
  exact E.jet_wide (h.wide x) n

lemma norm_jet (x : R) :
    ‖algebraMap _ (Jet p n) x‖ ≤ (‖(p : ℚ_[p])‖ ^ (E.e (n-1)))⁻¹ := by
  rw [← jet_of]
  exact E.norm_jet_wide (h.wide x) n

end IsEnv
end BDR
end BSD.Common.Hodge

/-!
## Universality of the period envelopes

Ring maps out of the envelope into a p-adically complete p-torsion-free
ring correspond to ring maps out of A_inf satisfying divisibility
conditions on powers of ξ. Also prove an extensionality lemma for
bounded maps to the rationalization.
-/

namespace BSD.Common.Hodge

variable {R S : Type*} [CommRing R] [CommRing S]

lemma extend_adic {r : R} {s : S} [IsAdicComplete (Ideal.span {s}) S]
    (G : R → S → Prop)
    (zero : G 0 0)
    (one : G 1 1)
    (add : ∀ {x y a b}, G x a → G y b → G (x+y) (a+b))
    (mul : ∀ {x y a b}, G x a → G y b → G (x*y) (a*b))
    (congr : ∀ {x y a b}, G x a → G y b → ∀ n : ℕ, r^n ∣ x-y → s^n ∣ a-b)
    (approx : ∀ x (n : ℕ), ∃ y a, G y a ∧ r^n ∣ x-y) :
    ∃ f : R →+* S, ∀ {x a}, G x a → f x = a := by
  choose y a hg hd using approx
  have hc x n : s^n ∣ a x (n+1) - a x n := by
    apply congr (hg ..) (hg ..) n
    rw [← sub_add_sub_cancel _ x]
    exact dvd_add ((pow_dvd_pow r n.le_succ).trans (dvd_sub_comm.mp (hd ..))) (hd ..)
  choose f hf using fun x => adic_limit s _ (hc x)
  have eq {x b} (h : ∀ n : ℕ, ∃ z c, G z c ∧ r^n ∣ x-z ∧ s^n ∣ b-c) : f x = b :=
    adic_eq s fun n => by
      obtain ⟨z,c,hg',hd',hb⟩ := h n
      rw [← sub_add_sub_cancel _ c, ← sub_add_sub_cancel _ (a x n) c]
      exact dvd_add (dvd_add (hf x n) (congr (hg x n) hg' n (by
        rw [← sub_add_sub_cancel _ x]; exact dvd_add (dvd_sub_comm.mp (hd x n)) hd')))
        (dvd_sub_comm.mp hb)
  have lifts {x b} (h : G x b) : f x = b := eq fun _ => ⟨_,_,h,by simp⟩
  exact ⟨{
    toFun := f
    map_zero' := lifts zero
    map_one' := lifts one
    map_add' x y := eq fun n => ⟨_,_, add (hg x n) (hg y n),
      by rw [add_sub_add_comm]; exact dvd_add (hd x n) (hd y n),
      by rw [add_sub_add_comm]; exact dvd_add (hf x n) (hf y n)⟩
    map_mul' x y := eq fun n => ⟨_,_, mul (hg x n) (hg y n),
      dvd_mul_sub_mul (hd x n) (hd y n), dvd_mul_sub_mul (hf x n) (hf y n)⟩
  }, fun h => lifts h⟩

namespace BDR.IsEnv

variable {p : Nat.Primes} {E : Exponent} [Algebra (AInf p) R]

private def Graph (f : AInf p →+* S) (x : R) (b : S) : Prop :=
  ∃ (m : ℕ) (a : AInf p), algebraMap _ _ a = (p : R)^m * x ∧ f a = (p : S)^m * b

namespace Graph

variable {f : AInf p →+* S} {x y : R} {c d : S}

private lemma base (a : AInf p) : Graph f (algebraMap _ R a) (f a) :=
  ⟨0, a, by simp⟩

private lemma add (hx : Graph f x c) (hy : Graph f y d) :
    Graph f (x+y) (c+d) := by
  obtain ⟨m,a,ha,ha'⟩ := hx
  obtain ⟨n,b,hb,hb'⟩ := hy
  refine ⟨m+n, (p : AInf p)^n * a + (p : AInf p)^m * b, ?_, ?_⟩ <;>
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, pow_add]
  · rw [ha, hb, mul_add, mul_assoc, mul_assoc, mul_left_comm]
  · rw [ha', hb', mul_add, mul_assoc, mul_assoc, mul_left_comm]

private lemma neg (hx : Graph f x c) : Graph f (-x) (-c) := by
  obtain ⟨m,a,ha,ha'⟩ := hx
  exact ⟨m, -a, by rw [map_neg, ha, mul_neg], by rw [map_neg, ha', mul_neg]⟩

private lemma sub (hx : Graph f x c) (hy : Graph f y d) :
    Graph f (x-y) (c-d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

private lemma mul (hx : Graph f x c) (hy : Graph f y d) :
    Graph f (x*y) (c*d) := by
  obtain ⟨m,a,ha,ha'⟩ := hx
  obtain ⟨n,b,hb,hb'⟩ := hy
  exact ⟨m+n,a*b, by rw [map_mul, ha, hb, pow_add, mul_mul_mul_comm],
    by rw [map_mul, ha', hb', pow_add, mul_mul_mul_comm]⟩

end Graph

variable [Algebra R (BDR p)] [IsScalarTower (AInf p) R (BDR p)] (h : IsEnv p E R)
include h

lemma exists_lift [IsAdicComplete (Ideal.span {(p : S)}) S] (hp : IsRegular (p : S))
    (f : AInf p →+* S) (hf : ∀ n, (p : S)^(E.e n) ∣ f (AInf.xi p 0) ^ n) :
    ∃ g : R →+* S, ∀ x : AInf p, g (algebraMap _ _ x) = f x := by
  have rat (x : R) (hx : algebraMap _ (BDR p) x ∈ E.raw p) : ∃ c, Graph f x c := by
    refine h.raw_induction (P := fun x => ∃ c, Graph f x c) ?_ ?_ hx
    · intro n a
      obtain ⟨c,hc⟩ := hf n
      have : Graph f (h.atom n) c :=
        ⟨_, _, (h.mul_atom n).symm, by rw [map_pow, hc]⟩
      exact ⟨_, this.mul (Graph.base a)⟩
    · rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩
      exact ⟨_,hx.add hy⟩
  have uniq {x : R} {a b} (ha : Graph f x a) (hb : Graph f x b) : a = b := by
    obtain ⟨n,c,hc,hc'⟩ := ha.sub hb
    have : c = 0 := BDR.ainf_injective p (by
      rw [map_zero, IsScalarTower.algebraMap_apply _ R, hc, sub_self, mul_zero, map_zero])
    apply sub_eq_zero.mp
    apply (hp.pow n).left
    change _ * (a-b) = _ * 0
    rw [← hc', this, map_zero, mul_zero]
  have congr {x y : R} {a b} (ha : Graph f x a) (hb : Graph f y b)
      (n : ℕ) (hn : (p : R)^n ∣ x-y) : (p : S)^n ∣ a-b := by
    obtain ⟨z,hz⟩ := hn
    obtain ⟨m,c,hc,-⟩ := ha.sub hb
    have : IsRat (algebraMap _ (BDR p) z) :=
      ⟨m+n,c, by rw [IsScalarTower.algebraMap_apply _ R, hc, hz, ← mul_assoc, ← pow_add,
        map_mul, map_pow, map_natCast]⟩
    obtain ⟨d,hd⟩ := rat z (E.raw_of_wide (h.wide z) this)
    have gh : Graph f ((p : R)^n) ((p : S)^n) := by
      simpa using (Graph.base (R := R) (f := f) ((p : AInf p)^n))
    exact ⟨d, uniq (ha.sub hb) (by rw [hz]; exact gh.mul hd)⟩
  obtain ⟨g,hg⟩ := extend_adic (Graph f (R := R)) ⟨0,0,by simp⟩ ⟨0,1,by simp⟩
    Graph.add Graph.mul congr (fun x n => by
      obtain ⟨y,hy,hy'⟩ := h.approx_raw x n
      obtain ⟨_,hc⟩ := rat y hy'
      exact ⟨_,_,hc,hy⟩)
  exact ⟨g, fun x => hg (Graph.base x)⟩

/-- Extensionality principle; also works if targeting S[1/p] but the images
are bounded, so that the hypothesis on p-adic separation still holds. -/
lemma hom_ext_of (hp : IsRegular (p : S)) (f g : R →+* S)
    (hsep : ∀ z, (∀ n : ℕ, ∃ x, z = (p : S)^n * (f x - g x)) → z = 0)
    (he : ∀ x : AInf p, f (algebraMap _ _ x) = g (algebraMap _ _ x)) :
    f = g := by
  refine RingHom.ext fun x => sub_eq_zero.mp (hsep _ (fun n => ?_))
  obtain ⟨y,⟨z,hz⟩,m,a,ha⟩ := h.approx x n
  have he' : f y = g y := by
    specialize he a
    rw [ha, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast] at he
    exact (hp.pow m).left he
  exact ⟨z, by rw [← sub_add_cancel x y, hz, map_add, map_add, he', add_sub_add_right_eq_sub,
    map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast, mul_sub]⟩

lemma hom_ext [IsHausdorff (Ideal.span {(p : S)}) S] (hp : IsRegular (p : S))
    (f g : R →+* S) (he : ∀ x : AInf p, f (algebraMap _ _ x) = g (algebraMap _ _ x)) :
    f = g :=
  h.hom_ext_of hp f g
    (fun _ h => adic_zero (p : S) fun n => by obtain ⟨_,hn⟩ := h n; exact ⟨_,hn⟩) he

open Filter Topology

lemma hom_ext_bounded {B : Type*} [SeminormedCommRing B] [T0Space B]
    [NormedAlgebra ℚ_[p] B] (f g : R →+* B)
    (hf : ∃ C, ∀ x, ‖f x‖ ≤ C) (hg : ∃ C, ∀ x, ‖g x‖ ≤ C)
    (he : ∀ x : AInf p, f (algebraMap _ _ x) = g (algebraMap _ _ x)) :
    f = g := by
  have hu : IsUnit (p : B) := by
    rw [← map_natCast (algebraMap ℚ_[p] B)]
    exact (Nat.cast_ne_zero.mpr p.2.ne_zero).isUnit.map _
  refine h.hom_ext_of hu.isRegular f g ?_ he
  intro z hz
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  have hlim : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖^n * (C+D)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (Padic.norm_p_lt_one (p := p))).mul_const (C+D)
  apply Inseparable.eq
  rw [Metric.inseparable_iff, dist_zero_right]
  refine (ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)).antisymm (norm_nonneg z)
  obtain ⟨x,rfl⟩ := hz n
  rw [← map_natCast (algebraMap ℚ_[p] B), ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le ..).trans (add_le_add (hC x) (hD x))) (by positivity)

end BDR.IsEnv
end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
