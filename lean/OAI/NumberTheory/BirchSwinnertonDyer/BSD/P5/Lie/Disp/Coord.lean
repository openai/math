module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
open Common

/-!
# Universal first-order displacement

Given x over an affine, a displacement is a representative on the
whole affine of one logarithm coordinate on the first-order neighborhood
of x = 0. It need only be functorial when the target point is already
infinitesimal.

We describe the closed zero locus via joint injectivity, avoiding scheme
constructions. All rings are in the first universe as in `GS`.
-/

open scoped TensorProduct

section
open Algebra.TensorProduct
variable {R S T : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  [CommRing T] [Algebra ℚ T]

def twin (f g : R →ₐ[ℚ] S) : R ⊗[ℚ] R →ₐ[ℚ] S :=
  lift f g (fun _ _ => Commute.all ..)

@[simp] theorem twin_pure (f g : R →ₐ[ℚ] S) (a b) :
    twin f g (a ⊗ₜ[ℚ] b) = f a * g b := lift_tmul ..

@[simp] theorem twin_L (f g : R →ₐ[ℚ] S) : (twin f g).comp includeLeft = f := by
  ext; simp [includeLeft_apply]

@[simp] theorem twin_R (f g : R →ₐ[ℚ] S) : (twin f g).comp includeRight = g := by
  ext; simp [includeRight_apply]

theorem comp_twin (h : S →ₐ[ℚ] T) (f g : R →ₐ[ℚ] S) :
    h.comp (twin f g) = twin (h.comp f) (h.comp g) := by
  ext <;> simp [AlgHom.comp_assoc]

end


variable (G : GS ℚ)
variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

structure Nullifier (x : G.pts R) where
  T : Type
  [ring : CommRing T]
  [rat : Algebra ℚ T]
  f : R →ₐ[ℚ] T
  van : G.mapPts f x = 0

attribute [instance] Nullifier.ring Nullifier.rat

/-- Ideal of x = 0. -/
def fault (x : G.pts R) : Ideal R :=
  ⨅ h : Nullifier G x, RingHom.ker h.f

variable {G}

theorem fault_le_ker {x : G.pts R} (f : R →ₐ[ℚ] S) (h : G.mapPts f x = 0) :
    fault G x ≤ RingHom.ker f := by
  rw [fault]
  refine iInf_le_of_le (⟨S,f,h⟩ : Nullifier G x) ?_
  exact le_refl _

open Ideal.Quotient

@[simp] theorem fault_zero : fault G (0 : G.pts R) = ⊥ :=
  le_bot_iff.mp (fault_le_ker (AlgHom.id ℚ R) (map_zero _))

variable [G.Separated]

theorem kill (x : G.pts R) :
    G.mapPts (mkₐ ℚ (fault G x)) x = 0 := by
  let I := fault G x
  let j (h : Nullifier G x) := liftₐ I h.f (fun a ha ↦ fault_le_ker _ h.van ha)
  apply G.maps_ext (fun h ↦ (j h).toRingHom) (fun h ↦ (j h).comp_algebraMap)
  · intro u v huv
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [Ideal.Quotient.eq]
    apply Ideal.mem_iInf.mpr
    intro h
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact huv h
  · intro h
    change G.mapPts (j h) _ = G.mapPts (j h) 0
    rw [map_zero, GS.mapPts_mapPts]
    exact h.van

theorem fault_ker (f : R →ₐ[ℚ] S) (x : G.pts R) :
    fault G x ≤ RingHom.ker f ↔ G.mapPts f x = 0 := by
  refine ⟨fun h ↦ ?_, fault_le_ker f⟩
  let g := liftₐ (fault G x) f (fun _ ha ↦ h ha)
  change G.mapPts (g.comp (mkₐ ℚ _)) x = 0
  rw [← GS.mapPts_mapPts, kill, map_zero]

theorem ker_mk (I : Ideal R) : RingHom.ker (mkₐ ℚ I) = I := Ideal.mk_ker

theorem fault_le (x : G.pts R) (I : Ideal R) :
    fault G x ≤ I ↔ G.mapPts (mkₐ ℚ I) x = 0 := by
  rw [←fault_ker, ker_mk]

@[simp] theorem fault_map (f : R →ₐ[ℚ] S) (x : G.pts R) :
    fault G (G.mapPts f x) = Ideal.map f (fault G x) := by
  refine eq_of_forall_ge_iff fun I ↦ ?_
  rw [fault_le, GS.mapPts_mapPts, ← fault_ker, Ideal.map_le_iff_le_comap,
    show RingHom.ker ((mkₐ ℚ I).comp f) = Ideal.comap f (RingHom.ker (mkₐ ℚ I)) from rfl, ker_mk]

theorem fault_match (x : G.pts R) (f g : R →ₐ[ℚ] S) {I : Ideal S}
    (h : ∀ r, f r - g r ∈ I) :
    fault G (G.mapPts f x - G.mapPts g x) ≤ I := by
  rw [fault_le,map_sub,sub_eq_zero,GS.mapPts_mapPts,GS.mapPts_mapPts]
  have e : (mkₐ ℚ I).comp f = (mkₐ ℚ I).comp g :=
    AlgHom.ext fun r ↦ Ideal.Quotient.eq.mpr (h r)
  rw [e]

variable {x y : G.pts R} {I : Ideal R}

theorem fault_add (hx : fault G x ≤ I) (hy : fault G y ≤ I) : fault G (x+y) ≤ I := by
  rw [fault_le] at *
  rw [map_add,hx,hy,add_zero]

@[simp] theorem fault_neg (x : G.pts R) : fault G (-x) = fault G x :=
  eq_of_forall_ge_iff fun _ ↦ by rw [fault_le,fault_le,map_neg,neg_eq_zero]

theorem fault_sub (hx : fault G x ≤ I) (hy : fault G y ≤ I) : fault G (x-y) ≤ I := by
  rw [sub_eq_add_neg]
  exact fault_add hx (by simpa)

theorem fault_nsmul (hx : fault G x ≤ I) (m : ℕ) : fault G (m • x) ≤ I := by
  rw [fault_le] at *
  rw [map_nsmul,hx,smul_zero]

/-- Infinitesimal points with fault ≤ I. -/
def near (G : GS ℚ) [G.Separated] (I : Ideal R) : AddSubgroup (G.pts R) where
  carrier := {x | fault G x ≤ I}
  zero_mem' := by simp
  add_mem' := fault_add
  neg_mem' := by simp

/-- One logarithm coordinate. Only specified on infinitesimal points. -/
structure Differential (G : GS ℚ) where
  apply {R : Type} [CommRing R] [Algebra ℚ R] (x : G.pts R) : R
  functor {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (x : G.pts R) (f : R →ₐ[ℚ] S) (hx : (fault G x)^2 = ⊥) :
    apply (G.mapPts f x) = f (apply x)
  add {R : Type} [CommRing R] [Algebra ℚ R] {I : Ideal R} (hI : I^2 = ⊥)
    {x y : G.pts R} (hx : fault G x ≤ I) (hy : fault G y ≤ I) :
    apply (x+y) = apply x + apply y

namespace Differential

variable (d : Differential G)

def remainder (x : G.pts R) : R ⧸ (fault G x)^2 :=
  d.apply (G.mapPts (mkₐ ℚ _) x)

/-- A displacement function. A lift from the first-order neighbourhood. -/
def val (x : G.pts R) : R :=
  (Ideal.Quotient.mk_surjective (d.remainder x)).choose

omit [G.Separated] in
theorem mk_val (x : G.pts R) :
    mkₐ ℚ ((fault G x)^2) (d.val x) = d.apply (G.mapPts (mkₐ ℚ _) x) :=
  (Ideal.Quotient.mk_surjective (d.remainder x)).choose_spec

theorem map_val (x : G.pts R) (f : R →ₐ[ℚ] S)
    (hf : (fault G (G.mapPts f x))^2 = ⊥) :
    f (d.val x) = d.apply (G.mapPts f x) := by
  rw [fault_map, ←Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker] at hf
  let I := (fault G x)^2
  let g := liftₐ I f (fun _ ha ↦ hf ha)
  change g (mkₐ ℚ I (d.val x)) = d.apply (G.mapPts (g.comp (mkₐ ℚ I)) x)
  rw [mk_val, ←GS.mapPts_mapPts, d.functor _ g]
  rw [fault_map, ←Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, ker_mk]

theorem val_eq (x : G.pts R) (hx : (fault G x)^2 = ⊥) : d.val x = d.apply x := by
  simpa using d.map_val x (.id _ _) (by simpa)

theorem travel (x : G.pts R) (f : R →ₐ[ℚ] S)
    (hf : (fault G (G.mapPts f x))^2 = ⊥) :
    f (d.val x) = d.val (G.mapPts f x) := by
  rw [map_val _ _ _ hf, val_eq _ _ hf]

theorem val_plus (hI : I^2 = ⊥) (hx : fault G x ≤ I) (hy : fault G y ≤ I) :
    d.val (x+y) = d.val x + d.val y := by
  have z {J : Ideal R} (h : J ≤ I) : J^2 = ⊥ := by
    exact le_bot_iff.mp ((Ideal.pow_right_mono h 2).trans hI.le)
  rw [d.val_eq _ (z hx), d.val_eq _ (z hy), d.val_eq _ (z (fault_add hx hy))]
  exact d.add hI hx hy

@[simp] theorem val_zero : d.val (0 : G.pts R) = 0 := by
  simpa using d.val_plus (I := (⊥ : Ideal R)) (x := 0) (y := 0)
    (show (0 : Ideal R)^2 = 0 by simp) (by simp) (by simp)

theorem val_mem (x : G.pts R) : d.val x ∈ fault G x := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change mkₐ ℚ _ _ = 0
  rw [travel, kill, val_zero]
  rw [kill,fault_zero]
  exact zero_pow (by decide)

theorem val_minus (hI : I^2 = ⊥) (hx : fault G x ≤ I) (hy : fault G y ≤ I) :
    d.val (x-y) = d.val x - d.val y := by
  rw [eq_sub_iff_add_eq, ← d.val_plus hI (fault_sub hx hy) hy, sub_add_cancel]

theorem val_nsmul (hI : I^2 = ⊥) (hx : fault G x ≤ I) (m : ℕ) :
    d.val (m • x) = m • d.val x := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, succ_nsmul, d.val_plus hI (fault_nsmul hx _) hx, ih]

private theorem err_mem (x : G.pts R) (l r : R →ₐ[ℚ] S) (y : G.pts S)
    (hy : y = G.mapPts r x - G.mapPts l x) :
    r (d.val x) - d.val y ∈ ((fault G x).map l ⊔ (fault G y)^2 : Ideal S) := by
  let π := mkₐ ℚ ((fault G x).map l ⊔ (fault G y)^2)
  have h : G.mapPts π (G.mapPts l x) = 0 := by
    rw [← fault_ker, ker_mk, fault_map]
    exact le_sup_left
  have h' : (fault G (G.mapPts π y))^2 = ⊥ := by
    rw [fault_map, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, ker_mk]
    exact le_sup_right
  have e : G.mapPts π y = G.mapPts (π.comp r) x := by
    rw [congrArg (G.mapPts π) hy, map_sub, h, sub_zero, GS.mapPts_mapPts]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (_ - _) = 0
  rw [map_sub, sub_eq_zero, d.travel y π h', e]
  rw [e] at h'
  exact d.travel _ _ h'

open Algebra.TensorProduct

/-- First-order Taylor estimate modulo any additive group. Pairing an
increment with a function vanishing along x = 0 suffices.

Indeed, evaluate universal error term at (f,g) and at (f,f) and
subtract, using err_mem. -/
theorem taylor (x : G.pts R) (f g : R →ₐ[ℚ] S) (E : AddSubgroup S)
    (J : Ideal S) (hJ : J^2 = ⊥)
    (h : ∀ a, g a - f a ∈ J)
    (hE : ∀ b ∈ fault G x, ∀ a, f b * (g a - f a) ∈ E) :
    g (d.val x) - d.val (G.mapPts g x - G.mapPts f x) - f (d.val x) ∈ E := by
  let y : G.pts (R ⊗[ℚ] R) := G.mapPts includeRight x - G.mapPts includeLeft x
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (d.err_mem x _ _ y rfl)
  have ev (k : R →ₐ[ℚ] S) (hk : ∀ c, k c - f c ∈ J) :
      twin f k a = k (d.val x) - d.val (G.mapPts k x - G.mapPts f x) := by
    have hy : G.mapPts (twin f k) y = G.mapPts k x - G.mapPts f x := by
      simp [y, GS.mapPts_mapPts]
    have hz : (fault G (G.mapPts (twin f k) y))^2 = ⊥ := by
      rw [hy]
      exact le_bot_iff.mp ((Ideal.pow_right_mono (fault_match x _ _ hk) 2).trans hJ.le)
    have ker : (fault G y)^2 ≤ RingHom.ker (twin f k) := by
      rwa [fault_map, ←Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker] at hz
    rw [← add_zero (twin f k a), ← RingHom.mem_ker.mp (ker hb), ← map_add, eq, map_sub,
      d.travel y _ hz, hy, ← AlgHom.comp_apply, twin_R]
  have e := ev f (by simp)
  rw [sub_self,d.val_zero,sub_zero] at e
  rw [← ev g h, ← e]
  clear eq ev e
  rw [← Submodule.restrictScalars_mem ℚ, Ideal.map_includeLeft_eq] at ha
  obtain ⟨a,rfl⟩ := ha
  induction a with
  | tmul b c =>
    rw [LinearMap.rTensor_tmul, twin_pure, twin_pure, ← mul_sub]
    exact hE _ b.property c
  | add a b ha hb =>
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact E.add_mem ha hb

end Differential
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
