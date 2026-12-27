module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.RimArc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Pennon

/-! # Applying the arithmetic expansion principle

For a cocycle z admitting log decompositions on tangents via drip, the
sampling formula predicts the log coefficient at a rim arc; if this
must be given by the target form on a separating set, it is given by
that form at good points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

open Cross Pin AlgebraicGeometry _root_.Topology Topology Hodge Function Drop Sing Modular.Geo
open Vista (qq)

variable {p : Nat.Primes} {Y : QP ℚ}

local notation "K" => PadicAlgCl p
local notation "C" => Cp p
local notation "R" => Rift p
local notation "ι" => algebraMap K C
local notation "ladder" => algebraMap C R
local notation "κ" => RingHom.comp ladder ι

variable {Φ : Sea p ≃+* ℂ}

private lemma fix_applies [Y.space.Aff] {x} (hx : Anchored (Y := Y) x)
    (f : InkRing p Y) :
    ∀ᶠ g : Gp p in 𝓝 1, g • applies κ x f = applies κ x f := by
  refine applies_fixed κ f x gustR (fun c => ?_) hx
  filter_upwards [eventually_fixed c] with g hg
  change g • ladder (ι c) = _
  rw [Rift.smul_algebraMap,Cp.smul_algebraMap,hg]; rfl

private lemma fix_theta {x : Y.space.pt (rim p)} (hx : Anchored x)
    (j : Y ⟶ QP.ga ℚ) :
    ∀ᶠ g : Gp p in 𝓝 1, g • Rift.theta (val j x) = Rift.theta (val j x) := by
  filter_upwards [hx] with g hg
  rw [← Rift.theta_smul]
  conv_rhs => rw [← hg,val_map]
  rfl

variable [Y.space.Aff] {z : Gp p → Stack p qq.emb Y}

private lemma Frame.prediction {j : Y ⟶ QP.ga ℚ}
    (F : Frame (intake Φ) j) {d : F.I → K}
    (dy : Y.Dim 1) (h : ∀ g, Flows (z g)) (l : ∀ g, Level (z g) 1)
    (samples : ∀ i, Strain (fun g => F.sample (z g) i) (d i))
    (x) (hx : Anchored x) (w) (pred : Predicts (fun g => plume Φ x (z g)) w) :
    Rift.theta (val j x) * applies κ x (F.sheet d) = applies κ x F.den * w := by
  choose b hb using samples
  refine pred _ _ (Rift.theta (val j x) * ∑ i, applies κ x (F.num i) * ladder (b i)) ?_
  filter_upwards [eventually_all.mpr hb, fix_applies hx F.den,
    eventually_all.mpr fun i => fix_applies hx (F.num i),
    fix_applies hx (F.sheet d),fix_theta hx j] with g hg Dfix Nfix Sfix Tfix
  refine ⟨Dfix,by rw [smul_mul',Tfix,Sfix],?_⟩
  rw [F.interp_rim x dy hx (h g) (l g), F.sheet_applies,
    smul_mul', Tfix, ← mul_sub, mul_assoc, ← mul_add]
  congr 1
  rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg, smul_mul', Nfix, Rift.smul_algebraMap,
    Algebra.smul_def,map_add,map_sub,map_mul]
  simp only [RingHom.comp_apply]
  ring

omit [Y.space.Aff] in
private lemma ink_val {A : Type} [CommRing A] (v : K →+* A) (x) (f : Y ⟶ QP.ga ℚ) :
    applies v x (ink (f.bc (iceK p))) = val f x :=
  applies_ink ..

lemma contains_by_prediction
    (dy : Y.Dim 1) (h : ∀ g, Flows (z g)) (l : ∀ g, Level (z g) 1)
    (strains : ∀ y t, ∃ a, Strain (fun g => (intake Φ).drip (z g) y t) a)
    (r : RatForm Y) (fin : IsFinite r.j.hom.scheme.left)
    {J : Type} (x : J → Y.space.pt (rim p)) (w : J → R)
    (sep : Separates Y ladder x)
    (fix : ∀ j, Anchored (x j))
    (ne : ∀ j, Rift.theta (val r.j (x j)) ≠ 0)
    (exp_ : ∀ j, val r.b (x j) * w j = val r.a (x j) * Rift.theta (val r.j (x j)))
    (pred : ∀ j, Predicts (fun g => plume Φ (x j) (z g)) (w j)) :
    Contains (intake Φ) z r := by
  intro y hy nz t
  obtain ⟨F,Dne⟩ := exists_frame (intake Φ) dy fin y hy
  choose d samples using fun i => strains (F.point i) (F.vector i)
  let f := ink (r.a.bc (iceK p)) * F.den - F.sheet d * ink (r.b.bc (iceK p))
  have van : applies (.id K) y f = 0 := sep.test f (fun j => by
    simp only [f,map_sub,map_mul,ink_val,sub_eq_zero]
    apply mul_left_cancel₀ (ne j)
    have read := F.prediction dy h l samples (x j) (fix j) _ (pred j)
    linear_combination
      - applies κ (x j) F.den * exp_ j - val r.b (x j) * read) y
  simp only [f,map_sub,map_mul,ink_val,sub_eq_zero] at van
  rw [RatForm.eval,RatForm.coeff,(div_eq_div_iff nz Dne).mpr van]
  exact F.strain h l samples y Dne t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
