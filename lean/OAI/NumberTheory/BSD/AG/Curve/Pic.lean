module
public import OAI.NumberTheory.BSD.AG.Curve.Relative
import OAI.NumberTheory.BSD.AG.End.FLFMore
import OAI.NumberTheory.BSD.AG.End.Zeros
import OAI.NumberTheory.BSD.AG.Pos.Ample
import OAI.NumberTheory.BSD.AG.Pos.Generated
import OAI.NumberTheory.BSD.AG.Pos.Serre
import OAI.NumberTheory.BSD.AG.Coh.CBC

/-!
# Degree one is represented by a point

Over a good base, degree-one lines are locally point lines;
representing point unique. We choose (locally on base) sections
in weights 1,2,3; the latter two generating the cokernel of
multiplication by the first, hence nowhere zero on its zero locus.
Thus we may apply the Zeros lemma.

-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

namespace Model

open Module Function
open scoped TensorProduct

variable {E : Geo} {m : Model E} {A B K : Type} [CommRing A] [CommRing B] [Field K]

/-! ## Local generator for a rank-one module -/

theorem basis_one {M : Type*} [AddCommGroup M] [Module A M]
    (b : Basis (Fin 1) A M) (x : M) :
    b.repr x 0 • b 0 = x := by
  simpa using b.sum_repr x

theorem local_generator {M : Type*} [AddCommGroup M] [Module A M]
    (h : FLF A M 1) (p : PrimeSpectrum A) :
    ∃ a ∉ p.asIdeal, ∃ x : M, ∀ y : M, ∃ n : ℕ, ∃ c : A, a^n • y = c • x := by
  obtain ⟨a,ha,⟨b⟩⟩ := h.basis_local p
  let S := Submonoid.powers a
  let B := Localization.Away a
  let f := TensorProduct.mk A B M 1
  obtain ⟨⟨x,s⟩,hx⟩ := IsLocalizedModule.surj S f (b 0)
  change (s : A) • b 0 = f x at hx
  refine ⟨a,ha,x,fun y => ?_⟩
  let d := b.repr (f y) 0
  obtain ⟨⟨c,t⟩,hc⟩ := IsLocalization.surj S d
  have hc' : (t : A) • d = algebraMap A B c :=
    (Algebra.smul_def _ _).trans ((mul_comm _ _).trans hc)
  have e : f ((s : A) • (t : A) • y) = f (c • x) := by
    rw [map_smul, map_smul, map_smul, ← hx, smul_comm c]
    congr 1
    rw [← IsScalarTower.algebraMap_smul B c, ← hc', smul_assoc, basis_one]
  obtain ⟨u,hu⟩ := IsLocalizedModule.exists_of_eq (S := S) e
  obtain ⟨n,hn⟩ := (u * (s*t)).property
  refine ⟨n,u*c,?_⟩
  change a^n = _ at hn
  rw [hn, Submonoid.coe_mul, Submonoid.coe_mul, mul_smul, mul_smul, mul_smul]
  exact hu

section
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M]

/-- A local generator survives in a nontrivial base change. -/
theorem generator_survives [Module B N] [Nontrivial N]
    {i : A →+* B} {f : M →ₛₗ[i] N} (hf : BC f)
    {a : A} (ha : IsUnit (i a))
    {x : M} (hx : ∀ y, ∃ n : ℕ, ∃ c : A, a^n • y = c • x) :
    f x ≠ 0 := by
  intro h
  obtain ⟨z,hz⟩ := exists_ne (0 : N)
  have e : (LinearMap.id : N →ₗ[B] N) = 0 := by
    refine hf.hom_ext fun y => ?_
    obtain ⟨n,c,hy⟩ := hx y
    have := congrArg f hy
    rw [map_smulₛₗ, map_smulₛₗ, map_pow, h, smul_zero] at this
    exact (ha.pow n).smul_left_cancel.mp (this.trans (smul_zero _).symm)
  exact hz (LinearMap.congr_fun e z)

variable [Module A N]

/-- Generator modulo the image of i. -/
theorem complement_generator (i : M →ₗ[A] N)
    {m n : ℕ} (h : FLF A M m) (k : FLF A N n) (hr : n-m=1)
    (hi : ∀ p : PrimeSpectrum A, Injective ⇑(i.baseChange p.asIdeal.ResidueField))
    (p : PrimeSpectrum A) :
    ∃ a ∉ p.asIdeal, ∃ t : N, ∀ y : N,
      ∃ (n : ℕ) (c : A) (x : M), i x + c • t = a^n • y := by
  have hc := h.cokernel k hi i.exact_map_mkQ_range i.range.mkQ_surjective
  rw [hr] at hc
  obtain ⟨a,ha,z,hz⟩ := local_generator hc p
  obtain ⟨t,rfl⟩ := i.range.mkQ_surjective z
  refine ⟨a,ha,t,fun y => ?_⟩
  obtain ⟨n,c,eq⟩ := hz (i.range.mkQ y)
  rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub] at eq
  obtain ⟨x,hx⟩ := (i.exact_map_mkQ_range _).mp eq
  exact ⟨n,c,x,eq_sub_iff_add_eq.mp hx⟩

variable [Algebra A B] {M' N' : Type*}
  [AddCommGroup M'] [AddCommGroup N'] [Module B M'] [Module B N']

theorem injective_bc {a : M →ₛₗ[algebraMap A B] M'} (ha : BC a)
    (b : N →ₛₗ[algebraMap A B] N') {i : M →ₗ[A] N} (j : M' →ₗ[B] N')
    (e : ∀ t, b (i t) = j (a t))
    (hj : ∀ t, j t = 0 → t = 0) :
    Injective ⇑(i.baseChange B) := by
  have k := BC.inflate_natural i j e
  intro x y hxy
  refine ha.bijective_inflate.injective ((injective_iff_map_eq_zero _).mpr hj ?_)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply (x := y), k,
    LinearMap.comp_apply, LinearMap.comp_apply, hxy]

end

/-! ## Generation in degree one -/

section

variable {L : Line (m.over (Spec A))}

/-- A section nonzero as a section on every fiber. -/
structure FiberNE (L : Line (m.over (Spec A))) (s : Val (m.over (Spec A))) : Prop where
  isSection : L.Section s
  survives {K : Type} [Field K] (f : A →+* K) : (m.changeBase f).val s ≠ 0

theorem FiberNE.bc {s} (hs : FiberNE L s) (f : A →+* B) :
    FiberNE (L.pull (m.changeBase f)) ((m.changeBase f).val s) :=
  ⟨hs.isSection.pull _, fun g => hs.survives (g.comp f)⟩

variable [CBCAPI] [ClosedAPI] [Smooth E A]

theorem flf_one (h : Has L 1) : FLF A L.Γ 1 :=
  h.flf zero_lt_one

/-- Locally there is a section surviving everywhere. -/
theorem around_fiberNE (h : Has L 1) :
    Around A (fun f => ∃ s, FiberNE (L.pull (m.changeBase f)) s) := by
  refine Around.of_prime fun p hp => ?_
  obtain ⟨a,ha,x,hx⟩ := local_generator (flf_one h) ⟨p,hp⟩
  refine ⟨a,ha,fun {B} _ f hf => ⟨_,x.isSection.pull _,?_⟩⟩
  intro K _ g he
  let F := g.comp f
  have hu : IsUnit (F a) := hf.map g
  have he' : changeΓ L F x = 0 := Subtype.ext he
  have := Smooth.map E F
  let M := L.pull (m.changeBase F)
  have hm : FLF K M.Γ 1 := flf_one (h.bc _)
  have := hm.nontrivial zero_lt_one
  exact generator_survives (bc_clean (h.clean zero_lt_one) F) hu hx he'

theorem FiberNE.generates [IsLocalRing A] (h : Has L 1)
    {s : L.Γ} (hs : FiberNE L s.val) (t : L.Γ) :
    ∃ a : A, t = a • s := by
  let b := (flf_one h).basis
  let c := b.repr s 0
  have es : c • b 0 = s := basis_one b s
  have hu : IsUnit c := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro hz
    have e : changeΓ L (IsLocalRing.residue A) s = 0 := by
      rw [← es, map_smulₛₗ, hz, zero_smul]
    exact hs.survives _ (congrArg Subtype.val e)
  obtain ⟨a,ha⟩ := (hu.dvd : c ∣ b.repr t 0)
  exact ⟨a,(basis_one b t).symm.trans (by rw [ha, mul_comm, mul_smul, es])⟩

omit [CBCAPI] [ClosedAPI] in
theorem PointDiv.fiberNE [CartierAPI]
    {p : Hom (Spec A) m.C} {s} (hs : m.PointDiv p L s) : FiberNE L s := by
  refine ⟨hs.isSection, fun {K} _ f e => ?_⟩
  have := Smooth.map E f
  have := ((hs.bc (Spec.map f)).cartier (good_spec E K)).eq_zero .one
    ((mul_one _).trans e)
  let x : Spec K (LR.of K) := RingHom.id K
  exact one_ne_zero (congrArg (Val.eval (m.origin _ x)) this)

theorem point_inj [CartierAPI] [IsLocalRing A]
    {p q : Hom (Spec A) m.C} {s t}
    (hs : m.PointDiv p L s) (ht : m.PointDiv q L t) :
    p = q := by
  have := fieldAPI
  obtain ⟨a,ha⟩ := FiberNE.generates (s := ⟨s,hs.isSection⟩) hs.has hs.fiberNE ⟨t,ht.isSection⟩
  refine ht.point (Val.ext _ _ fun x => ?_)
  have e : t (m.graph p x) = x a * s (m.graph p x) :=
    congrArg (fun z : L.Γ => z.val (m.graph p x)) ha
  exact e.trans (by rw [(hs.zeros _).mpr rfl, mul_zero]; rfl)

/-! ## Fiberwise injectivity -/

theorem FiberNE.injective {M N : Line (m.over (Spec A))} (e : L + M = N)
    {s} (hs : FiberNE L s) (h : M.Clean A)
    (K : Type) [Field K] [Algebra A K] :
    Injective ⇑((Line.ΓmulEq A e ⟨s,hs.isSection⟩).baseChange K) := by
  subst N
  have := fieldAPI
  have := Smooth.baseChange E A K
  let f := algebraMap A K
  let g := m.changeBase f
  let j := Line.ΓmulEq K (Line.add_pull L M g).symm ⟨_,hs.isSection.pull _⟩
  refine injective_bc (bc_clean h f) (changeΓ (L+M) f) j (fun _ => rfl) (fun t ht => ?_)
  refine Subtype.ext (Classical.byContradiction fun ht' => ?_)
  exact (m.field K).mul_ne (hs.isSection.pull g) t.isSection (hs.survives f) ht'
    (congrArg Subtype.val ht)

/-! ## Local complementary sections -/

/-- Locally on base a line of degree ≥ 2 has a section
nowhere vanishing on the zero locus of s. Use the rank-one
cokernel of multiplication. -/
theorem FiberNE.complement {s} (hs : FiberNE L s) (h : Has L 1)
    {N : Line (m.over (Spec A))} {d : ℤ} (hN : Has N d) (hd : 2 ≤ d) :
    Around A (fun f => ∃ t, (N.pull (m.changeBase f)).Section t ∧
      ∀ p : Point (m.over (Spec _)), IsUnit (s (m.changeBase f p.x)) ∨ IsUnit (t p.x)) := by
  have := fieldAPI
  let M := N - L
  have hM : Has M (d-1) := by
    intro K _ _ _ g
    rw [show M = N - L from rfl, Line.sub_pull, deg_sub, hN g, h g]
  have e : L + M = N := add_sub_cancel _ _
  let i := Line.ΓmulEq A e ⟨s,hs.isSection⟩
  refine Around.of_prime fun P hP => ?_
  obtain ⟨a,ha,t,hz⟩ := complement_generator i (hM.flf (by omega)) (hN.flf (by omega))
    (by omega) (fun _ => hs.injective e (hM.clean (by omega)) _) ⟨P,hP⟩
  refine ⟨a,ha,fun {B} _ f hf => ⟨_, t.isSection.pull _, fun p => ?_⟩⟩
  let q := m.changeBase f p.x
  change IsUnit (s q) ∨ IsUnit (t.val q)
  have ex : ∃ y : N.Γ, IsUnit (y.val q) := by
    obtain ⟨n,u,hu,hcov⟩ := (hN.generated hd).sections
    obtain ⟨j,hj⟩ := hcov ⟨_,q⟩
    exact ⟨⟨_,hu j⟩,hj⟩
  obtain ⟨y,hy⟩ := ex
  obtain ⟨n,c,x,hx⟩ := hz y
  have hu : IsUnit (s q * x.val q + q.1 c * t.val q) := by
    have : s q * x.val q + q.1 c * t.val q = q.1 (a^n) * y.val q :=
      congrArg (fun z : N.Γ => z.val q) hx
    rw [this, map_pow]
    exact ((show IsUnit (q.1 a) from hf.map p.x.1).pow _).mul hy
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hx | hx
  · exact .inl (IsUnit.mul_iff.mp hx).1
  · exact .inr (IsUnit.mul_iff.mp hx).2

/-! ## Zero locus -/

omit [CBCAPI] [ClosedAPI] [Smooth E A] in
theorem of_zero_flf {s} (hs : L.Section s)
    (ha : Affine hs.zeros.space) (hf : FLF A (O hs.zeros.space) 1) :
    ∃ p, m.PointDiv p L s := by
  let f := (Hom.fst _ _).comp hs.zeros.incl
  let g := (Hom.snd _ _).comp hs.zeros.incl
  have hi : f.IsIso := by
    rw [Hom.isIso_iff_reg]
    have h : Bijective (f.reg ∘ Spec.scalar A) := hf.algebraMap_bijective
    exact (Bijective.of_comp_iff _ Spec.scalar_bijective).mp h
  refine ⟨g.comp hi.inv, hs, ?_⟩
  intro R q
  change _ ↔ q.2 = (hi.inv q.1).val.2
  constructor
  · intro h
    let z : hs.zeros.space R := ⟨q,h⟩
    rw [show hi.inv q.1 = z from hi.inv_apply z]
  · intro h
    have he : q = (hi.inv q.1).val := Prod.ext (hi.apply_inv q.1).symm h
    rw [he]
    exact (hi.inv q.1).property

omit [Smooth E A] in
theorem has_nsmul {d : ℤ} (h : Has L d) (n : ℕ) :
    Has (n • L) (n*d) := by
  have := fieldAPI
  intro K _ _ _ g
  rw [Line.nsmul_pull, deg_nsmul, h g]

open Filter

theorem affine_basic {d : ℤ} (h : Has L d) (hd : 0 < d) {s} (hs : L.Section s) :
    Affine hs.basic.space := by
  refine (h.ample hd).affine_basic ?_ hs
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ((has_nsmul h n).clean (by positivity)).acyclic

theorem point_of_sections (h : Has L 1) {s x y} (hs : FiberNE L s)
    (hx : ((2 : ℕ) • L).Section x) (hy : ((3 : ℕ) • L).Section y)
    (hc : ∀ p : Point (m.over (Spec A)), IsUnit (s p.x) ∨ IsUnit (x p.x * y p.x)) :
    ∃ p, m.PointDiv p L s := by
  have := m.qcs_spec A
  have h5 : Has ((2 : ℕ) • L + (3 : ℕ) • L) 5 := by
    rw [← add_nsmul]
    exact has_nsmul h _
  have hL := h.clean zero_lt_one
  have hp : L.Patches := Line.patches_of_H (hL.acyclic 0)
  obtain ⟨ha,hf⟩ := hs.isSection.zeros_flf A hp hx hy
    (affine_basic h5 (by decide) (hx.mul hy)) hc
    1 (flf_one h) ((has_nsmul h 2).flf (by decide))
    (fun K _ _ _ => hs.injective (two_nsmul L).symm hL K)
  exact of_zero_flf hs.isSection ha hf

theorem around_point_aux (h : Has L 1) {s} (hs : FiberNE L s) :
    Around A (fun f => ∃ p t, m.PointDiv p (L.pull (m.changeBase f)) t) := by
  have hx := hs.complement h (has_nsmul h 2) (by decide)
  have hy := hs.complement h (has_nsmul h 3) (by decide)
  refine (hx.and hy).mono ?_
  rintro B _ f ⟨⟨x,hx,hxc⟩,y,hy,hyc⟩
  have := Smooth.map E f
  rw [Line.nsmul_pull] at hx hy
  obtain ⟨p,hp⟩ := point_of_sections (h.bc _) (hs.bc f) hx hy (fun q => by
    rcases hxc q with h | h
    · exact .inl h
    rcases hyc q with h' | h'
    · exact .inl h'
    · exact .inr (h.mul h'))
  exact ⟨p,_,hp⟩

theorem around_point (h : Has L 1) :
    Around A (fun f => ∃ p t, m.PointDiv p (L.pull (m.changeBase f)) t) := by
  refine (around_fiberNE h).trans ?_
  rintro B _ f ⟨s,hs⟩
  have := Smooth.map E f
  exact around_point_aux (h.bc _) hs

end

public theorem picAPI [CBCAPI] [ClosedAPI] [CartierAPI] : PicAPI :=
  ⟨around_point, point_inj⟩

end Model
end OAI.NumberTheory.BSD.AG.Curve
