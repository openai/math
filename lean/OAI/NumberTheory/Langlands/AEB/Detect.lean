module

public import OAI.NumberTheory.Langlands.AEB.Model
import OAI.NumberTheory.Langlands.HilbRep.Intertwines.SchurIso

/-!
# Detecting the model

Core of the HC dictionary proof: any centered HC module is the space of
finite vectors in a spectral realization.

1. Pair against each spectral summand to get "projections", intertwining the
   HC operations. No L² assumed for our input forms.
2. Smooth a nonzero input form; the output is L² and nonzero.
   This implies separation of forms by the pairings.
3. Pick a nonzero component of that output; the associated projection must
   be an isomorphism by simplicity. Thus all projections are compatible
   via continuous G-intertwiners.
4. Use separation to see that the output belongs to our module too.
5. Parseval + unitary Schur gives Gram matching for this one form, hence puts
   it in a realization. Now simplicity finishes it.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB.Detect

set_option autoImplicit false

open Filter Topology _root_.MeasureTheory MGL
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)

variable {K : Subgroup (ArchGL n F)}
  {W : Submodule ℂ (MGL n (Adele F) → ℂ)}
  {π π' : UCusp F n}

/-! ### Pairing gives module maps -/

section
variable [HaveHC n F] (hK : MaxCompact K)

include hK in
lemma detect (π : UCusp F n) {x y : π.rep}
    (h : ∀ v : π.rep.ASmooth, ⟪x, π.rep.aVal v⟫_ℂ = ⟪y, π.rep.aVal v⟫_ℂ) : x = y :=
  ext_inner_right ℂ fun z =>
    (HaveHC.dense hK π.base).induction_on z
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
      (fun _ => h _)

variable [HaveBridge n F] (h : HC K W) (hc : Centered W)

omit [HaveHC n F] [HaveBridge n F] in
include h hc in
lemma entry (f : W) : Entry f.val :=
  ⟨h.base f.property, hc _ f.property⟩

include h hc

omit [HaveHC n F] in
lemma sesqui (hπ : π.Centered) (r : CuspRealization π.rep) :
    ∃ L : W →ₗ⋆[ℂ] π.rep.ASmooth →ₗ[ℂ] ℂ, ∀ f v, L f v = pair r f.val v := by
  have I f v := HaveBridge.integrable π hπ r (entry h hc f) v
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun f v => pair r f.val v) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  · intro f g v
    simp only [Submodule.coe_add, pair, Pi.add_apply, map_add, add_mul]
    exact integral_add (I _ _) (I _ _)
  · intro c f v
    simp only [pair, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      map_mul, mul_assoc, integral_const_mul]
  · intro f v w
    simp only [pair, map_add, Pi.add_apply, mul_add]
    exact integral_add (I _ _) (I _ _)
  · intro c f v
    simp only [pair, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← mul_left_comm c, integral_const_mul]

include hK in
lemma projection (π : UCusp F n) (hπ : π.Centered) (r : CuspRealization π.rep) :
    ∃ P : W →ₗ[ℂ] fin K π.rep, Respects (act K) (step K π.rep) P ∧
      ∀ f, Represents r f.val (inc (P f)) := by
  obtain ⟨L, eq⟩ := sesqui h hc hπ r
  have rt (f : W) := HaveBridge.pair_right π hπ r (entry h hc f)
  have get (f : W) : ∃ x : fin K π.rep, ∀ v, L f v = ⟪inc x, π.rep.aVal v⟫_ℂ := by
    obtain ⟨x, hx, he⟩ := HaveHC.represent hK π.base (L f) (by
      intro m hm
      simp only [eq]
      exact HaveBridge.continuous π hπ r (entry h hc f) hm) (by
      refine ((h.fg f).map L).of_le (Submodule.span_le.mpr ?_)
      rintro _ ⟨k, rfl⟩
      refine ⟨_, Submodule.subset_span ⟨k⁻¹, rfl⟩, LinearMap.ext fun v => ?_⟩
      rw [LinearMap.comp_apply, eq, eq]
      change pair r (right _ f.val) _ = _
      rw [rt, Subgroup.coe_inv, map_inv ofArch, inv_inv]
      rfl) (by
      have ht : Tendsto Inv.inv (𝓝 (1 : FinGL n F)) (𝓝 1) := by
        simpa only [inv_one] using continuous_inv.tendsto (1 : FinGL n F)
      filter_upwards [ht.eventually (h.base f.property).level] with k hk
      intro v
      rw [eq, eq]
      have := rt f (k⁻¹).val v
      rw [hk, Subgroup.coe_inv, inv_inv] at this
      exact this.symm)
    exact ⟨⟨x, hx⟩, he⟩
  choose P e using get
  have pair_eq (f : W) v := (eq f v).symm.trans (e f v)
  refine ⟨⟨⟨P, ?_⟩, ?_⟩, ?_, pair_eq⟩
  · intro f f'
    apply inc_injective
    exact detect hK π (fun v => by
      rw [map_add, inner_add_left, ← e, ← e, ← e, map_add]; rfl)
  · intro c f
    change P (c • f) = c • P f
    apply inc_injective
    exact detect hK π (fun v => by
      rw [map_smul, inner_smul_left, ← e, ← e, L.map_smulₛₗ]; rfl)
  · intro i f f' hf
    apply π.rep.aVal_injective
    refine detect hK π (fun v => ?_)
    change ⟪π.rep.aVal (step _ _ i (P f).val), _⟫_ℂ = ⟪inc (P f'), _⟫_ℂ
    rw [← pair_eq, ← hf]
    cases i with
    | rt g _ =>
      rw [act, rt, pair_eq, step, π.rep.aVal_aρ, π.unitary.inner_left, π.rep.aVal_aρ]
      rfl
    | lie X =>
      rw [act] at hf
      have hd : Entry (D X f.val) := hf.symm ▸ entry h hc f'
      rw [act, HaveBridge.pair_D π hπ r (entry h hc f) (h.smooth f.property) X hd, pair_eq]
      exact HaveHC.skew π.base X _ _

end

/-! ### Smoothing, separation -/

variable (d : CuspDecomp n F)
  {f f' : MGL n (Adele F) → ℂ}

lemma represents_proj (i : d.I) (hf : IsAutoL2 f) :
    Represents (d.r i) f (d.proj i f) :=
  fun _ => (d.proj_adjoint _ hf _).symm

section
variable [HaveHC n F] (hK : MaxCompact K)
include hK

lemma proj_smoothing (s : Smoothing K f) (i : d.I) {x}
    (hx : Represents (d.r i) f x) :
    d.proj i s.out = s.op (d.cusp i) x :=
  detect hK _ fun v => ((represents_proj d i s.l2) v).symm.trans
    (s.represents _ (d.centered i) _ x hx v)

/-- Any two forms that agree against all summands are equal. -/
lemma separate [HaveBridge n F] (hf : Entry f) (hf' : Entry f')
    (he : ∀ i v, pair (d.r i) f v = pair (d.r i) f' v) :
    f = f' := by
  by_contra ne
  obtain ⟨s⟩ := HaveBridge.smooth hK.compact
    (HaveBridge.sub hf hf') (sub_ne_zero.mpr ne)
  obtain ⟨i, hi⟩ := d.proj_ne_zero s.l2 s.entry.cusp s.ne
  have hz : Represents (d.r i) (f - f') 0 := by
    intro v
    simp only [pair, Pi.sub_apply, map_sub, sub_mul]
    rw [integral_sub (HaveBridge.integrable _ (d.centered i) _ hf _)
      (HaveBridge.integrable _ (d.centered i) _ hf' _), inner_zero_left]
    exact sub_eq_zero.mpr (he i v)
  exact hi ((proj_smoothing d hK s i hz).trans (s.zero _))

end

/-! ### Putting a form in a realization -/

lemma corr (hf : IsAutoL2 f) (hcusp : IsCuspidal f) (g : G) (j : d.I) :
    HasSum (fun i => ⟪d.proj i f, (d.cusp i).rep.ρ g (d.proj i f)⟫_ℂ) (l2Corr f g) := by
  -- Translations are L² (also follows from compatibility with averages).
  have ht : IsAutoL2 (right g f) := by
    have e := (d.maps_integrals j (μ := Measure.dirac ())
      (integrable_const (1 : ℂ)) (measurable_const (a := g))
      (isCompact_singleton (x := g))
      (Eventually.of_forall (fun _ _ => rfl)) hf).1
    simpa only [one_mul, integral_dirac] using! e
  have hc : IsCuspidal (right g f) := by
    intro a b h ha hb x
    simp only [right_apply, mul_assoc]
    exact hcusp _ _ _ ha hb _
  exact (d.parseval hf hcusp ht hc).congr_fun (fun i =>
    congrArg _ (d.proj_right i hf g).symm)

lemma scale (π π' : UCusp F n) (T : π.rep →L[ℂ] π'.rep)
    (hT : π.rep.Intertwines π'.rep T) (x y : π.rep) :
    ⟪T x, T y⟫_ℂ = (↑(‖T‖ ^ 2) : ℂ) * ⟪x, y⟫_ℂ := by
  by_cases hn : T = 0
  · simp [hn]
  obtain ⟨L, _, h⟩ := hT.exists_isometry π.unitary π'.unitary π.irred hn
  rw [h, h y, inner_smul_left, inner_smul_right, L.inner_map_map, Complex.conj_ofReal,
    Complex.ofReal_pow, sq, mul_assoc]

open scoped ComplexOrder in
/-- If all spectral projections are obtained by continuous
intertwiners from one finite vector, we can already match the form. -/
lemma match_gram [NeZero n] [HaveCuspRealization] (hf : IsAutoL2 f)
    (hc : IsCuspidal f) (hn : f ≠ 0) (π : UCusp F n) (x : fin K π.rep)
    (h : ∀ i, ∃ T : π.rep →L[ℂ] (d.cusp i).rep, π.rep.Intertwines _ T ∧
      d.proj i f = T (inc x)) :
    ∃ r : CuspRealization π.rep, f ∈ space K r := by
  choose T hT eq using h
  obtain ⟨j, hj⟩ := d.proj_ne_zero hf hc hn
  rw [eq] at hj
  have tj : T j ≠ 0 := fun he => hj (by rw [he]; rfl)
  have hx : inc x ≠ 0 := fun he => hj (by rw [he, map_zero])
  let a (i : d.I) : ℂ := ↑(‖T i‖ ^ 2)
  let C g := ⟪inc x, π.rep.ρ g (inc x)⟫_ℂ
  have hs (g) : HasSum (fun i => a i * C g) (l2Corr f g) := by
    refine (corr d hf hc g j).congr_fun (fun i => ?_)
    rw [eq, ← hT i g]
    exact (scale π _ _ (hT i) _ _).symm
  let b := l2Corr f 1 / C 1
  have hb : HasSum a b := by
    have c : C 1 ≠ 0 := by unfold C; rw [map_one]; exact mt inner_self_eq_zero.mp hx
    exact ((hs 1).div_const (C 1)).congr_fun fun i => (mul_div_cancel_right₀ _ c).symm
  have pos : 0 < b :=
    lt_of_lt_of_le (Complex.zero_lt_real.mpr (pow_pos (norm_pos_iff.mpr tj) 2))
      (le_hasSum hb j (fun _ _ => Complex.zero_le_real.mpr (sq_nonneg _)))
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp pos
  let t := Real.sqrt b.re
  have ts : (t : ℂ) ^ 2 = b := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hre.le]
    exact Complex.ext rfl him
  let v := (t : ℂ) • x.val
  have hv : v ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hre).ne')
    (fun he => hx (by change π.rep.aVal x.val = _; rw [he, map_zero]))
  obtain ⟨r, hr⟩ := HaveCuspRealization.realize_witness π hf hc v hv (by
    intro g
    unfold v
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← sq, ts]
    exact (hs g).unique (hb.mul_right (C g)))
  exact ⟨r, v, (fin K π.rep).smul_mem _ x.property, hr⟩

/-! ### Combining -/

variable [HaveHC n F] (hK : MaxCompact K)
include hK

lemma finite_proj (i : d.I) (hf : IsAutoL2 f) (he : Entry f) (hk : KFinite K f) :
    ∃ x : fin K (d.cusp i).rep, inc x = d.proj i f := by
  obtain ⟨v, hv, eq⟩ := HaveHC.lift hK (d.cusp i).base (d.proj i f) (by
    refine ((show (Submodule.span ℂ _).FG from hk).map (d.proj i)).of_le ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, d.proj_right i hf _⟩) (by
    filter_upwards [he.level] with k h
    exact (d.proj_right i hf k.val).symm.trans (congrArg _ h))
  exact ⟨⟨v, hv⟩, eq⟩

/-- From an iso-projection to any other projection. -/
lemma connect (h : HC K W)
    (π π' : UCusp F n) (e : W ≃ₗ[ℂ] fin K π.rep)
    (he : Respects (act K) (step K π.rep) e)
    (P : W →ₗ[ℂ] fin K π'.rep)
    (hP : Respects (act K) (step K π'.rep) P) :
    ∃ T : π.rep →L[ℂ] π'.rep, π.rep.Intertwines _ T ∧
      ∀ w, T (inc (e w)) = inc (P w) := by
  by_cases hn : P = 0
  · subst P
    exact ⟨0, fun _ _ => (map_zero _).symm, fun _ => (map_zero _).symm⟩
  let e' := LinearEquiv.ofBijective P
    (h.simple.bijective (HaveHC.simple hK π'.base) step_zero hP hn)
  obtain ⟨T, ht, ht'⟩ := HaveHC.extend hK π.base π'.base (e.symm.trans e')
    (fun i x y hxy => hP i _ _ (he.symm h.simple.stable i x y hxy))
  refine ⟨T, ht, fun w => ?_⟩
  have := ht' (e w)
  rw [LinearEquiv.trans_apply, e.symm_apply_apply] at this
  exact this

include d in
public theorem model_of_centered
    [HaveBridge n F] [NeZero n] [CuspDecay] [HaveCuspRealization]
    (h : HC K W) (hc : Centered W) : ∃ π, Model K W π 0 := by
  -- Start with a nonzero smoothing output.
  have := h.simple.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨s⟩ := HaveBridge.smooth hK.compact (entry h hc w)
    (fun e => hw (Subtype.ext e))
  choose P hom rep using fun i =>
    projection hK h hc (d.cusp i) (d.centered i) (d.r i)
  have op (i) : d.proj i s.out = s.op _ (inc (P i w)) :=
    proj_smoothing d hK s i (rep i w)
  -- The jth projection of our module must be isomorphic here.
  obtain ⟨j, hj⟩ := d.proj_ne_zero s.l2 s.entry.cusp s.ne
  have nz : P j ≠ 0 := by
    intro he
    apply hj
    rw [op j, he, LinearMap.zero_apply, map_zero, s.zero]
  let e := LinearEquiv.ofBijective (P j)
    (h.simple.bijective (HaveHC.simple hK (d.cusp j).base) step_zero (hom j) nz)
  choose T hT hT' using fun i => connect hK h _ _ e (hom j) (P i) (hom i)
  obtain ⟨x, hx⟩ := finite_proj d hK j s.l2 s.entry s.kfinite
  have ht (i) : T i (inc x) = d.proj i s.out := by
    rw [hx, op j, op i, s.natural _ _ _ (hT i)]
    exact congrArg _ (hT' i w)
  -- By Parseval it's in a model...
  obtain ⟨r, hr⟩ := match_gram d s.l2 s.entry.cusp s.ne (d.cusp j) x
    (fun i => ⟨_, hT i, (ht i).symm⟩)
  -- ... and by separation it's in our module!
  have he : (e.symm x).val = s.out := by
    refine separate d hK (entry h hc _) s.entry (fun i v => ?_)
    rw [rep i _ v, represents_proj d i s.l2 v, ← hT', e.apply_symm_apply, ht]
  have m : Model K (space K r) (d.cusp j) 0 := model_space r
  have eq := h.simple.eq (m.hc hK).simple (he ▸ (e.symm x).property) hr s.ne
  exact ⟨_, eq.symm ▸ m⟩

end OAI.NumberTheory.Langlands.AEB.Detect
