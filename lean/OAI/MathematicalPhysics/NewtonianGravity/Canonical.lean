module

public import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMapDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleScaleBasic
import OAI.MathematicalPhysics.NewtonianGravity.JacobiBasic
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegMap
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

/-!
# Canonical transformations of regularized systems

Common mechanism for linear coordinate changes, rotations, and scalings.
We want them to work also when

* a family extends analytically to a parameter with degenerate Poisson tensor;
* we attach more degrees of freedom to both systems, adding a coupling term
  (as in the tidal systems).

Thus we track the Poisson tensor directly. Once energy and pair projections
are also identified, this yields a morphism in the sense of the regularization
library. We use its passage theorem under the hood.

The convention is that the source may regularize **fewer** modes than the
target. This arises with a remote triple: the exterior pairs must remain
nonsingular. The source domain is defined in part by imposing this extra
clearance.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox FastCoord FastBoxCLM

namespace RegSys

open ContinuousLinearMap
open scoped RealInnerProductSpace

variable {ι κ τ Z : Type} {d : ℕ} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Bijective linear map taking contravariant tensor P to c times Q. -/
structure TensorMap (c : ℝ) (A : Z →L[ℝ] Z)
    (P Q : (Z →L[ℝ] ℝ) →L[ℝ] Z) : Prop where
  bij : Function.Bijective A
  push : ∀ l, A (P (l.comp A)) = c • Q l

variable [Fintype ι] [Fintype κ] [Fintype τ]

/-- A class of canonical transformations with scaling factors.
See module doc. -/
structure CanonicalMap (R : RegSys ι d Z) (S : RegSys κ d Z)
    (ρ : ι → κ) (a b : ℝ) (A : Z →L[ℝ] Z) : Prop where
  source : R.Valid
  target : S.Valid
  inj : Function.Injective ρ
  pos : 0 < a
  ne : b ≠ 0
  tensor : TensorMap (a * b) A R.pois S.pois
  proj : ∀ i, ∃ u : V d →L[ℝ] V d, (∀ v, ‖u v‖ = ‖v‖) ∧
    ∀ z, S.proj (ρ i) (A z) = (a • u (R.q i z), b • u (R.p i z))
  k : ∀ i, S.k (ρ i) = a * b ^ 2 * R.k i
  dom : ∀ z, S.ClearFor ρ (A z) ↔ z ∈ R.dom
  energy : ∀ z, S.H (A z) = b ^ 2 * R.H z

variable {A B : Z →L[ℝ] Z}

namespace TensorMap

variable {c c' : ℝ} {P Q Q' : (Z →L[ℝ] ℝ) →L[ℝ] Z}

lemma one (P : (Z →L[ℝ] ℝ) →L[ℝ] Z) : TensorMap 1 1 P P where
  bij := Function.bijective_id
  push _ := by rw [one_smul]; rfl

lemma comp (h₂ : TensorMap c' B Q Q') (h₁ : TensorMap c A P Q) :
    TensorMap (c * c') (B.comp A) P Q' where
  bij := h₂.bij.comp h₁.bij
  push l := by
    change B (A (P ((l.comp B).comp A))) = _
    rw [h₁.push, map_smul, h₂.push, mul_smul]

lemma of_forms [FiniteDimensional ℝ Z] {Ω Θ : Symp.Bil Z}
    (hΩ : Symp.IsSymp Ω) (hΘ : Symp.IsSymp Θ)
    (hc : c ≠ 0) (he : ∀ x y, Θ (A x) (A y) = c * Ω x y) :
    TensorMap c A Ω.inverse Θ.inverse := by
  have hi : Function.Injective A := by
    intro x y h
    apply hΩ.ext_right
    intro z
    apply mul_left_cancel₀ hc
    rw [← he, ← he, h]
  have hs : Function.Surjective A :=
    A.toLinearMap.injective_iff_surjective.mp hi
  refine ⟨⟨hi, hs⟩, fun l => ?_⟩
  apply hΘ.ext_right
  intro z
  obtain ⟨x, rfl⟩ := hs z
  rw [he, hΩ.apply_inverse, map_smul, smul_apply, hΘ.apply_inverse]
  rfl

/-- Compatible postcomposition (including singular factors). -/
lemma left (h : TensorMap c A P Q) (D : Z →L[ℝ] Z)
    (hd : ∀ z, A (D z) = D (A z)) : TensorMap c A (D.comp P) (D.comp Q) where
  bij := h.bij
  push l := by rw [comp_apply, hd, h.push, map_smul, comp_apply]

lemma smul (h : TensorMap c A P Q) (s : ℝ) : TensorMap c A (s • P) (s • Q) where
  bij := h.bij
  push l := by rw [smul_apply, smul_apply, map_smul, h.push, smul_comm]

lemma push_scaled (h : TensorMap c A P Q) {l l' : Z →L[ℝ] ℝ} {a e : ℝ}
    (hl : ∀ z, l' (A z) = a * l z) (ha : a ≠ 0) (he : c = a * e) :
    A (P l) = e • Q l' := by
  apply smul_right_injective _ ha
  have hcomp : l'.comp A = a • l := ContinuousLinearMap.ext hl
  dsimp only
  rw [← map_smul, ← map_smul, ← hcomp, h.push, he, mul_smul]

end TensorMap

variable {R : RegSys ι d Z} {S : RegSys κ d Z} {T : RegSys τ d Z}
variable {ρ : ι → κ} {μ : κ → τ} {a b c e : ℝ}

omit [Fintype ι] [Fintype κ] in
lemma clearFor_of_surjective (hr : Function.Surjective ρ) (z : Z) :
    S.ClearFor ρ z ↔ z ∈ S.dom :=
  ⟨And.left, fun h => ⟨h, fun j hj => (hj (hr j)).elim⟩⟩

namespace CanonicalMap

variable (h : R.CanonicalMap S ρ a b A)
include h

lemma q_ne (z : Z) (i : ι) : S.q (ρ i) (A z) ≠ 0 ↔ R.q i z ≠ 0 := by
  obtain ⟨u, hu, hp⟩ := h.proj i
  rw [q, hp, smul_ne_zero_iff, and_iff_right h.pos.ne', ← norm_ne_zero_iff, hu, norm_ne_zero_iff]

lemma clearFor {η : Type} (r : η → ι) (z : Z) :
    S.ClearFor (ρ ∘ r) (A z) ↔ R.ClearFor r z := by
  constructor
  · intro hs
    refine ⟨(h.dom _).mp ⟨hs.1, fun j hj => hs.2 j ?_⟩, fun i hi =>
      (h.q_ne z i).mp (hs.2 _ ?_)⟩
    · exact fun ⟨k, hk⟩ => hj ⟨_, hk⟩
    · exact fun ⟨k, hk⟩ => hi ⟨_, h.inj hk⟩
  · intro hr
    have hs := (h.dom _).mpr hr.1
    refine ⟨hs.1, fun j hj => ?_⟩
    by_cases hj' : j ∈ Set.range ρ
    · obtain ⟨i, rfl⟩ := hj'
      exact (h.q_ne z i).mpr (hr.2 i (fun ⟨k, hk⟩ => hj ⟨k, congrArg ρ hk⟩))
    · exact hs.2 j hj'

lemma ordinary {z : Z} : A z ∈ S.ordinary ↔ z ∈ R.ordinary := by
  simpa [RegSys.ordinary, ClearFor] using h.clearFor (η := Empty) Empty.elim z

lemma vec {z : Z} (hz : z ∈ R.ordinary) :
    A (R.vec z) = (a / b) • S.vec (A z) := by
  have h₁ := (h.source.analyticAt_H hz).differentiableAt.hasFDerivAt
  have h₂ := (h.target.analyticAt_H (h.ordinary.mpr hz)).differentiableAt.hasFDerivAt
  apply h.tensor.push_scaled (a := b ^ 2) _ (pow_ne_zero _ h.ne)
  · vector [h.ne]
  · have he : S.H ∘ A = (b ^ 2) • R.H := funext h.energy
    have h₃ := h₂.comp z A.hasFDerivAt
    rw [he] at h₃
    exact DFunLike.congr_fun (h₃.unique (h₁.const_smul (b ^ 2)))

lemma morphism : R.Morphism S ρ a b A where
  source := h.source
  target := h.target
  inj := h.inj
  pos := h.pos
  ne := h.ne
  put i := by
    obtain ⟨u, hu, hp⟩ := h.proj i
    refine ⟨u, hu, put_map_of_linear hp (fun x y => ?_)⟩
    rw [← h.source.canonical, ← h.target.canonical]
    rw [← one_smul ℝ (S.pois _)]
    apply h.tensor.push_scaled _ (mul_ne_zero h.pos.ne' h.ne) (mul_one _).symm
    intro z
    have hi : ∀ v w, ⟪u v, u w⟫ = ⟪v, w⟫ :=
      LinearIsometry.inner_map_map ⟨u.toLinearMap, hu⟩
    simp only [comp_apply, hp, Symp.canon_apply, real_inner_smul_left,
      real_inner_smul_right, hi, q, p]
    vector
  k := h.k
  clear z := (h.dom z).mpr
  energy z _ := h.energy z
  vec _ := h.vec

lemma passOrd_iff [FiniteDimensional ℝ Z] (hr : Function.Surjective ρ) {z w : Z} {t : ℝ} :
    S.PassOrd (A z) (A w) (a / b * t) ↔ R.PassOrd z w t :=
  h.morphism.passOrd_iff hr h.tensor.bij.injective fun z hz =>
    (h.dom z).mp ((clearFor_of_surjective hr _).mpr hz)

lemma then_comp (g : S.CanonicalMap T μ c e B) :
    R.CanonicalMap T (μ ∘ ρ) (c * a) (e * b) (B.comp A) where
  source := h.source
  target := g.target
  inj := g.inj.comp h.inj
  pos := mul_pos g.pos h.pos
  ne := mul_ne_zero g.ne h.ne
  tensor := by
    rw [show c * a * (e * b) = a * b * (c * e) by vector]
    exact g.tensor.comp h.tensor
  proj i := by
    obtain ⟨u, hu, hp⟩ := h.proj i
    obtain ⟨v, hv, gp⟩ := g.proj (ρ i)
    refine ⟨v.comp u, fun x => (hv _).trans (hu _), fun z => ?_⟩
    simp only [comp_apply, Function.comp_apply, gp, q, p, hp, map_smul, mul_smul]
  k i := by rw [Function.comp_apply, g.k, h.k]; vector
  dom z := (g.clearFor ρ _).trans (h.dom z)
  energy z := by rw [comp_apply, g.energy, h.energy]; vector

end CanonicalMap
end RegSys

/-! ### Triple application: change of split -/

namespace Triple.Split

lemma canonical_change (s t : Split) {m : M} (hm : m.Pos) (d : ℕ) :
    (s.reg m d).CanonicalMap (t.reg m d) id 1 1 (s.change t m) where
  source := s.valid hm d
  target := t.valid hm d
  inj := Function.injective_id
  pos := one_pos
  ne := one_ne_zero
  tensor := by
    rw [reg_pois, reg_pois, mul_one]
    apply RegSys.TensorMap.of_forms (isSymp_form d) (isSymp_form d) one_ne_zero
    intro z w
    rw [form_change _ _ hm, one_mul]
  proj u := by
    refine ⟨1, fun _ => rfl, fun z => ?_⟩
    simp only [id_eq, RegSys.q, RegSys.p, one_smul, one_apply_eq_self,
      reg_proj, ContinuousLinearMap.comp_apply, change_change _ _ _ hm]
  k i := by rw [reg_k, reg_k, id_eq, one_pow, mul_one, one_mul]
  dom z := by rw [RegSys.clearFor_of_surjective Function.surjective_id, reg_dom, reg_dom]; simp
  energy z := by rw [reg_H, reg_H, H_change _ _ hm, one_pow, one_mul]

end Triple.Split

/-! ### Triple application: rotations -/

namespace Triple

variable {d : ℕ} {R : V d →L[ℝ] V d}

lemma tensorMap_mapPt (hR : ∀ x, ‖R x‖ = ‖x‖) :
    RegSys.TensorMap 1 (mapPt R) (form d).inverse (form d).inverse := by
  apply RegSys.TensorMap.of_forms (isSymp_form d) (isSymp_form d) one_ne_zero
  intro z w
  rw [form_mapPt hR, one_mul]

variable (s : Split)

namespace Split

lemma reg_proj_mapPt {e : ℕ} (R : V d →L[ℝ] V e)
    (m : M) (t : Split) (z : Pt d) :
    (s.reg m e).proj t (mapPt R z) =
      (R ((s.reg m d).q t z), R ((s.reg m d).p t z)) := by
  simp only [RegSys.q, RegSys.p, reg_proj, ContinuousLinearMap.comp_apply, change_mapPt]
  rfl

lemma canonical_mapPt {m : M} (hm : m.Pos) (hR : ∀ x, ‖R x‖ = ‖x‖) :
    (s.reg m d).CanonicalMap (s.reg m d) id 1 1 (mapPt R) where
  source := s.valid hm d
  target := s.valid hm d
  inj := Function.injective_id
  pos := one_pos
  ne := one_ne_zero
  tensor := by rw [mul_one]; exact tensorMap_mapPt hR
  proj t := ⟨R, hR, fun z => by rw [id_eq, reg_proj_mapPt, one_smul, one_smul]⟩
  k _ := by simp
  dom z := by rw [RegSys.clearFor_of_surjective Function.surjective_id, reg_dom]; simp
  energy z := by rw [reg_H, H_mapPt _ _ hR, one_pow, one_mul]

end Split
end Triple

/-! ### Triple application: changing units -/

namespace Triple

variable {d : ℕ} {u : Scale}

namespace Scale

lemma tensorMap_pt (hu : u.Pos) (d : ℕ) :
    RegSys.TensorMap (u.pos * u.vel) u.pt (form d).inverse (form d).inverse := by
  rw [hu.pos_mul_vel]
  exact RegSys.TensorMap.of_forms (isSymp_form d) (isSymp_form d) hu.action.ne' (form_pt hu)

lemma Pos.pos_div_vel (hu : u.Pos) : u.pos / u.vel = u.time := by
  vector [hu.vel_mul_time, hu.vel]

lemma K_units (hu : u.Pos) (q : Q d) : K (u.vel • q) = u.energy * K q := by
  rw [K_eq, K_eq]
  vector [hu.vel_sq]

end Scale

namespace Split

variable (s t : Split) (m : M) (hu : u.Pos)
include hu

lemma k_units : s.k (u.mass • m) = u.pos * u.energy * s.k m := by
  simp only [k, Pi.smul_apply, smul_eq_mul, Mode.red_smul_mass, Real.sqrt_mul hu.mass.le]
  unfold Scale.pos Scale.length Scale.energy
  vector [hu.speed]

lemma kappa_units : s.kappa (u.mass • m) = u.pos * u.energy * s.kappa m := by
  simp only [kappa, Pi.smul_apply, smul_eq_mul, Mode.red_smul_mass, Real.sqrt_mul hu.mass.le]
  unfold Scale.pos Scale.length Scale.energy
  vector [hu.speed]

lemma writeQ_units (q : Q d) :
    s.writeQ (u.mass • m) q = (Real.sqrt u.mass)⁻¹ • s.writeQ m q := by
  simp only [writeQ_apply, Mode.write_smul_mass _ _ hu.mass, smul_apply, smul_add]

lemma write_pt (z : Pt d) :
    s.write (u.mass • m) (u.pt z) =
      (u.length • (s.write m z).1, u.speed • (s.write m z).2) := by
  simp only [Scale.pt_apply, write_apply, map_smul, writeQ_units _ _ hu]
  unfold Scale.pos Scale.vel
  vector [Real.sqrt_pos_of_pos hu.mass]

lemma changeQ_units : s.changeQ t (u.mass • m) (d := d) = s.changeQ t m := by
  have hr := (Real.sqrt_pos_of_pos hu.mass).ne'
  apply ContinuousLinearMap.ext; intro q
  rw [changeQ_apply, changeQ_apply, writeQ_units _ _ hu]
  rw [readQ_apply, readQ_apply]
  simp only [Mode.read_smul_mass _ _ hu.mass,
    smul_apply, map_smul, inv_smul_smul₀ hr]

lemma change_units : s.change t (u.mass • m) (d := d) = s.change t m := by
  rw [change, change, changeQ_units _ _ _ hu]

lemma change_pt (z : Pt d) :
    s.change t (u.mass • m) (u.pt z) = u.pt (s.change t m z) := by
  rw [change_units _ _ _ hu]
  exact change_scale ..

lemma pt_mem_dom {z : Pt d} : u.pt z ∈ s.dom (u.mass • m) ↔ z ∈ s.dom m := by
  simp only [mem_dom, mem_domQ, Scale.pt_apply, changeQ_units _ _ _ hu, map_smul,
    Prod.smul_snd, smul_ne_zero_iff, and_iff_right hu.pos.ne']

lemma U_units (q : Q d) :
    s.U (u.mass • m) (u.pos • q) = u.energy * s.U m q := by
  rw [U, U, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [changeQ_units _ _ _ hu, map_smul, Prod.smul_snd, k_units _ _ hu, norm_smul,
    Real.norm_of_nonneg hu.pos.le]
  vector [hu.pos]

lemma H_pt (z : Pt d) : s.H (u.mass • m) (u.pt z) = u.energy * s.H m z := by
  simp only [H, Scale.pt_apply, Scale.K_units hu, U_units _ _ hu, mul_sub]

lemma accel_units (q : Q d) :
    s.accel (u.mass • m) (u.pos • q) = (u.vel / u.time) • s.accel m q := by
  rw [accel, accel, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [changeQ_units _ _ _ hu, map_smul, Prod.smul_snd, k_units _ _ hu,
    norm_smul, Real.norm_of_nonneg hu.pos.le]
  rw [← map_smul]
  apply congrArg
  vector [hu.pos, hu.time, hu.vel_sq, hu.vel_mul_time]

lemma vec_pt (z : Pt d) :
    s.vec (u.mass • m) (u.pt z) = u.time⁻¹ • u.pt (s.vec m z) := by
  simp only [vec, Scale.pt_apply, accel_units _ _ hu]
  vector [hu.time, hu.vel_mul_time]

end Split

variable {m : M} {t : ℝ} {z : Pt d}

namespace Split

variable (s : Split) (hm : m.Pos) (hu : u.Pos)
include hm hu

lemma canonical_pt (d : ℕ) :
    (s.reg m d).CanonicalMap (s.reg (u.mass • m) d) id u.pos u.vel u.pt where
  source := s.valid hm d
  target := s.valid (hu.mass_smul hm) d
  inj := Function.injective_id
  pos := hu.pos
  ne := hu.vel.ne'
  tensor := Scale.tensorMap_pt hu d
  proj t := by
    refine ⟨1, fun _ => rfl, fun z => ?_⟩
    simp only [id_eq, reg_proj, ContinuousLinearMap.comp_apply, RegSys.q, RegSys.p,
      one_apply_eq_self, change_pt _ _ _ hu]
    rfl
  k t := by rw [reg_k, reg_k, id_eq, k_units _ _ hu, hu.vel_sq]
  dom z := by rw [RegSys.clearFor_of_surjective Function.surjective_id, reg_dom, reg_dom]; simp
  energy z := by rw [reg_H, reg_H, H_pt _ _ hu, hu.vel_sq]

lemma morphism_pt (d : ℕ) :
    (s.reg m d).Morphism (s.reg (u.mass • m) d) id u.pos u.vel u.pt :=
  (s.canonical_pt hm hu d).morphism

lemma pass_pt_iff {w : Pt d} :
    s.Pass (u.mass • m) (u.time * t) (u.pt z) (u.pt w) ↔ s.Pass m t z w := by
  rw [← hu.pos_div_vel]
  exact (s.canonical_pt hm hu d).passOrd_iff Function.surjective_id

end Split

end Triple
end OAI.MathematicalPhysics.NewtonianGravity
