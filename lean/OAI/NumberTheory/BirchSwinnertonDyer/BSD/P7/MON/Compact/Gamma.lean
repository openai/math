module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Align

/-!
# Compact: Symmetry group and symmetrized Weyl density
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

open Model Equiv

abbrev Iso (n : Type) [Fintype n] := V n ≃ₗᵢ[ℝ] V n

variable {ι : Type*} {K L : Subgroup (G n)} {E : Submodule ℝ (V n)}

omit [DecidableEq n] in
lemma maps_iff (f : Iso n) (h : ∀ a ∈ E, f a ∈ E) (x : V n) :
    f x ∈ E ↔ x ∈ E := by
  refine ⟨fun hx => ?_, h x⟩
  let g : E →ₗ[ℝ] E := f.toLinearEquiv.toLinearMap.restrict h
  have inj : Function.Injective g :=
    fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))
  obtain ⟨a,ha⟩ := (LinearMap.injective_iff_surjective.mp inj) ⟨_,hx⟩
  rw [← show (a : V n) = x from f.injective (congrArg Subtype.val ha)]
  exact a.property

omit [DecidableEq n] in
lemma maps_orth (f : Iso n) (h : ∀ a ∈ E, f a ∈ E) :
    ∀ a ∈ Eᗮ, f a ∈ Eᗮ := by
  intro a ha x hx
  obtain ⟨x,rfl⟩ := f.surjective x
  rw [f.inner_map_map]
  exact ha x ((maps_iff f h x).mp hx)

omit [DecidableEq n] in
def ByPerm (E : Submodule ℝ (V n)) (f : Iso n) : Prop :=
  ∃ p : Perm n, ∀ a ∈ E, f a = pv p a

omit [DecidableEq n] in
lemma ByPerm.mul {f g : Iso n} (hf : ByPerm E f) (hg : ByPerm E g)
    (h : ∀ a ∈ E, g a ∈ E) : ByPerm E (f * g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p*q, fun a ha => ?_⟩
  change f (g a) = _
  rw [hp _ (h a ha), hq _ ha, map_mul]
  rfl

/-- The symmetry condition on the plane. We bound irrelevant freedom
off the plane simply by imposing a permutation condition there too. -/
structure Symmetry (S : Tag E ι) (f : Iso n) : Prop where
  maps : ∀ a ∈ E, f a ∈ E
  perm : ByPerm E f
  perm_orth : ByPerm Eᗮ f
  tag : ∀ a (ha : a ∈ E) i, S i (tOf (maps a ha)) = S i (tOf ha)

namespace Symmetry
variable (S : Tag E ι)

lemma one : Symmetry S 1 where
  maps _ ha := ha
  perm := ⟨1, by rw [map_one]; intros; rfl⟩
  perm_orth := ⟨1, by rw [map_one]; intros; rfl⟩
  tag _ _ _ := rfl

variable {S} {f g : Iso n}

lemma mul (hf : Symmetry S f) (hg : Symmetry S g) : Symmetry S (f * g) where
  maps a ha := hf.maps _ (hg.maps a ha)
  perm := hf.perm.mul hg.perm hg.maps
  perm_orth := hf.perm_orth.mul hg.perm_orth (maps_orth g hg.maps)
  tag a ha i := (hf.tag _ (hg.maps a ha) i).trans (hg.tag a ha i)

lemma plane (hf : Symmetry S f) (a) : f a ∈ E ↔ a ∈ E := maps_iff f hf.maps a

lemma finite (S : Tag E ι) : Finite {f // Symmetry S f} := by
  choose p hp using fun f : {f // Symmetry S f} => f.property.perm
  choose q hq using fun f : {f // Symmetry S f} => f.property.perm_orth
  refine Finite.of_injective (fun f => (p f,q f)) ?_
  intro f g e
  obtain ⟨ep,eq⟩ := Prod.mk.inj e
  apply Subtype.ext
  refine LinearIsometryEquiv.ext (fun a => ?_)
  let b := E.starProjection a
  have hb := E.starProjection_apply_mem a
  have hc : a - b ∈ Eᗮ := Submodule.sub_starProjection_mem_orthogonal _
  rw [← sub_add_cancel a b, map_add, map_add, hq f _ hc, hq g _ hc,
    hp f b hb, hp g b hb, ep, eq]

lemma inv (hf : Symmetry S f) : Symmetry S f⁻¹ := by
  have := finite S
  let u (g : {g // Symmetry S g}) : {g // Symmetry S g} := ⟨_, hf.mul g.property⟩
  have inj : Function.Injective u := fun _ _ e =>
    Subtype.ext (mul_left_cancel (a := f) (congrArg Subtype.val e))
  obtain ⟨g,e⟩ := Finite.surjective_of_injective inj ⟨1, one S⟩
  rw [inv_eq_of_mul_eq_one_right (show f * g.val = 1 from congrArg Subtype.val e)]
  exact g.property

end Symmetry

/-- Ambient finite symmetry group. -/
def Gamma (S : Tag E ι) : Subgroup (Iso n) where
  carrier := {f | Symmetry S f}
  one_mem' := Symmetry.one S
  mul_mem' := Symmetry.mul
  inv_mem' := Symmetry.inv

instance (S : Tag E ι) : Finite (Gamma S) := Symmetry.finite S

namespace Gamma
variable {S : Tag E ι}

lemma symm (g : Gamma S) : Symmetry S g.val := g.property

def perm (g : Gamma S) := (symm g).perm.choose

lemma matches_perm (g : Gamma S) : ∀ a ∈ E, g.val a = pv (perm g) a :=
  (symm g).perm.choose_spec

private lemma onto_T {p : Perm n} (h : ∀ a ∈ E, pv p a ∈ E)
    {s} (hs : s ∈ T E) : act (pm p) s ∈ T E := by
  apply tor_ind (p := fun k => act (pm p) k ∈ T E) hs
  · exact (closed _).preimage (map_continuous _)
  · intro a ha
    rw [← tor_pv]
    exact tor_mem (h a ha)

lemma acts {p : Perm n} (h : ∀ a ∈ E, pv p a ∈ E) (s) :
    act (pm p) s ∈ T E ↔ s ∈ T E := by
  have hi (a) (ha : a ∈ E) : pv p⁻¹ a ∈ E := by
    rw [← maps_iff (pv p) h, map_inv]
    simpa
  refine ⟨fun hs => ?_, onto_T h⟩
  have := onto_T hi hs
  rwa [map_inv, act_inv_act] at this

def turn (g : Gamma S) : T E ≃ₜ* T E :=
  actOn _ (acts (p := perm g) (fun a ha => by
    rw [← matches_perm g a ha]; exact (symm g).maps a ha))

lemma turn_t (g : Gamma S) {a} (ha : a ∈ E) :
    turn g (tOf ha) = tOf ((symm g).maps a ha) :=
  Subtype.ext (show act _ (tor _) = tor _ by rw [matches_perm g a ha, tor_pv])

lemma turn_mul (g h : Gamma S) (s) : turn g (turn h s) = turn (g*h) s := by
  induction s using tor_ind'
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [turn_t, turn_t, turn_t]

lemma sensor_turn (g : Gamma S) (s) : sensor S (turn g s) = sensor S s := by
  refine Prod.ext (spec_act (pm (perm g)) s.val) (funext (fun i => ?_))
  change S i (turn g s) = S i s
  induction s using tor_ind'
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rename_i a ha
    rw [turn_t]
    exact (symm g).tag _ ha _

lemma realize {p : Perm n} (hp : pv p ∈ Gamma S) (s) :
    (turn (S := S) ⟨_,hp⟩ s).val = act (pm p) s := by
  induction s using tor_ind'
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [turn_t]
    exact tor_pv p _

end Gamma

def Saturated (E : Submodule ℝ (V n)) : Prop :=
  ∀ a, (∀ s : ℝ, tor (s • a) ∈ T E) → a ∈ E

lemma Chart.saturated (c : Chart K E) : Saturated E := fun _ => c.sat_of_torus

namespace Gamma

lemma of_all {S : Tag E ι} (h : Saturated E) {p}
    (hp : ∀ s, s ∈ domain S S p) : pv p ∈ Gamma S := by
  have maps (a) (ha : a ∈ E) : pv p a ∈ E := by
    apply h
    intro s
    obtain ⟨t,ht,-⟩ := hp (tOf (E.smul_mem s ha))
    change act _ (tor _) = _ at ht
    rw [← map_smul, tor_pv, ht]
    exact t.property
  refine ⟨maps, ⟨p,fun _ _ => rfl⟩, ⟨p,fun _ _ => rfl⟩, fun a ha i => ?_⟩
  obtain ⟨t,ht,e⟩ := hp (tOf ha)
  rw [e]
  exact congrArg _ (Subtype.ext ((tor_pv p _).trans ht))

lemma generic (S : Tag E ι) (h : Saturated E) :
    Dense {s : T E | ∀ t, sensor S s = sensor S t → ∃ g : Gamma S, turn g s = t} := by
  apply (probing _ (closed_domain S S)).mono
  intro s hs t e
  obtain ⟨p,w,r⟩ := domain_of_eq e
  have a := of_all h (hs p w)
  exact ⟨⟨_,a⟩, Subtype.ext ((realize a s).trans r)⟩

variable (S : Tag E ι) [Fintype (Gamma S)]

def sumOver (w : T E → ℂ) (t : T E) := ∑ g : Gamma S, w (turn g t)

lemma sumOver_turn (w : T E → ℂ) (g : Gamma S) (t) :
    sumOver S w (turn g t) = sumOver S w t :=
  Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun k => congrArg w (turn_mul k g t))

/-- If a reading integrates out a density, its symmetrization vanishes. -/
lemma vanish (hs : Saturated E) {w : T E → ℂ} (cw : Continuous w)
    (h : ∀ H : Reading ι → ℂ, Continuous H →
      mean (fun t => w t * H (sensor S t)) = 0)
    (t : T E) : sumOver S w t = 0 := by
  have av (H) (c : Continuous H) :
      mean (fun t => sumOver S w t * H (sensor S t)) = 0 := by
    simp_rw [sumOver, Finset.sum_mul]
    rw [mean_sum (fun _ _ => by fun_prop)]
    refine Finset.sum_eq_zero (fun g _ => ?_)
    rw [← h H c, ← mean_equiv (turn g)
      (f := fun t => w t * H (sensor S t)) (by fun_prop)]
    simp only [sensor_turn]
  have c : Continuous (sumOver S w) := by unfold sumOver; fun_prop
  refine (generic S hs).induction ?_ (isClosed_eq c continuous_const) t
  intro a ha
  refine fiber_zero (continuous_sensor S) c av a (fun b e => ?_)
  obtain ⟨g,rfl⟩ := ha b e.symm
  exact sumOver_turn ..

end Gamma

namespace Model

variable (m : Model E)

/-- Euclidean-variable Weyl density. -/
def density (x : V n) : ℝ :=
  ∏ α ∈ m.roots, ‖1 - cis ⟪α, x⟫‖

lemma turned (x : V n) {S : Tag E ι} (g : Gamma S) :
    m.weight (Gamma.turn g (tOf (E.starProjection_apply_mem x))) = m.density (g.val x) := by
  let a := g.val (E.starProjection x)
  have ha : a ∈ E := (Gamma.symm g).maps _ (E.starProjection_apply_mem x)
  rw [Gamma.turn_t]
  obtain ⟨r,e⟩ := m.weight_square (tOf ha)
  have nn : ‖m.weight (tOf ha)‖ = r^2 := by
    rw [e, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  change m.weight (tOf ha) = _
  rw [e, ← nn, weight_tOf, norm_prod, density]
  congr 1
  refine Finset.prod_congr rfl (fun α hr => ?_)
  obtain ⟨β,rfl⟩ := g.val.surjective α
  have hb := ((Gamma.symm g).plane β).mp (root_mem hr)
  unfold a
  rw [g.val.inner_map_map, g.val.inner_map_map, real_inner_comm, inner_proj _ hb,
    real_inner_comm]

end Model

lemma Chart.gamma_mirror (c : Chart K E) (x : ι → K →ₜ* ℂ) {α}
    (hr : α ∈ c.m.roots) : mirror α ∈ Gamma (c.tag x) := by
  obtain ⟨p,hp⟩ := mirror_perm hr
  refine ⟨fun _ => mirror_mem (root_mem hr), ⟨p,fun _ h => (hp _ h).symm⟩,
    ⟨1, ?_⟩, fun _ ha i => c.reflect_tag x hr ha i⟩
  intro a ha
  rw [map_one, mirror_apply, ha α (root_mem hr), zero_div, mul_zero, zero_smul, sub_zero]
  rfl

lemma Chart.gamma_span (c : Chart K E) {x : ι → K →ₜ* ℂ} (hx : Function.Surjective x)
    (g : Gamma (c.tag x)) {a} (ha : a ∈ c.m.spanR) :
    g.val a ∈ c.m.spanR := by
  have ae := c.m.spanR_le ha
  rw [c.detect_span hx ((Gamma.symm g).maps a ae)]
  intro i r
  have t := (Gamma.symm g).tag _ (E.smul_mem r ae) i
  refine Eq.trans ?_ (t.trans ((c.detect_span hx ae).mp ha i r))
  exact congrArg _ (Subtype.ext (congrArg tor (g.val.map_smul r a).symm))

variable (c : Chart K E) (d : Chart L E) {x : ι → K →ₜ* ℂ} {y : ι → L →ₜ* ℂ}

lemma span_match (hx : Function.Surjective x) (hy : Function.Surjective y)
    (a : c.tag x = d.tag y) : c.m.spanR = d.m.spanR := by
  ext v
  by_cases h : v ∈ E
  · rw [c.detect_span hx h, d.detect_span hy h, a]
  · exact iff_of_false (fun hv => h (c.m.spanR_le hv)) (fun hv => h (d.m.spanR_le hv))

lemma density_match [CompactSpace K] [CompactSpace L]
    (a : c.tag x = d.tag y) (h : Same x y) [Fintype (Gamma (c.tag x))]
    (v : V n) :
    (∑ g : Gamma (c.tag x), c.m.density (g.val v)) =
      (c.m.mass / d.m.mass) * ∑ g : Gamma (c.tag x), d.m.density (g.val v) := by
  let w (t : T E) := c.m.weight t - ((c.m.mass / d.m.mass : ℝ) : ℂ) * d.m.weight t
  have van : Gamma.sumOver (c.tag x) w (tOf (E.starProjection_apply_mem v)) = 0 := by
    refine Gamma.vanish _ c.saturated (by unfold w; fun_prop) ?_ _
    intro H hc
    simp only [w, sub_mul, mul_assoc]
    rw [mean_sub (by fun_prop) (by fun_prop), mean_mul,
      c.mean_profile x hc, a, d.mean_profile y hc, h H hc, ← mul_assoc,
      ← Complex.ofReal_mul, div_mul_cancel₀ _ d.m.mass_pos.ne', sub_self]
  simp only [Gamma.sumOver, w, turned, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sub_eq_zero, ← Complex.ofReal_sum, ← Complex.ofReal_mul] at van
  exact Complex.ofReal_injective van

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact
