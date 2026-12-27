module
public import Mathlib.Topology.Instances.ZMod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Live

/-!
# Residual finite-level data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB

open Common Common.Hodge

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)} [IsModuleTopology ℚ_[p] V]

lemma rz_zero (a : ℤ_[p]) : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal,
    ← PadicInt.not_isUnit_iff]
  rfl

lemma continuous_rz : Continuous (PadicInt.toZMod (p := p)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  refine continuousAt_const (y := PadicInt.toZMod x) |>.congr ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  symm
  rw [← sub_eq_zero, ← map_sub, rz_zero, ← dist_eq_norm]
  exact hy

variable {c : Coord V} (hc : c.Integral)

def act : Gp p →* Matrix c.ι c.ι ℤ_[p] where
  toFun g := .of fun i j => ⟨_, hc g i j⟩
  map_one' := by
    ext i j
    apply PadicInt.ext
    rw [Matrix.one_apply, Matrix.of_apply]
    change c.ρ 1 i j = _
    rw [c.ρ_one, Matrix.one_apply]
    split <;> rfl
  map_mul' g h := by
    ext i j
    apply PadicInt.ext
    rw [Matrix.mul_apply, Matrix.of_apply]
    change c.ρ (g*h) i j = _
    rw [c.ρ_mul, Matrix.mul_apply,
      PadicInt.coe_sum]
    rfl

@[reducible] def res : CRep (ZMod p) (Gp p) where
  V := c.ι → ZMod p
  ρ := {
    toFun := fun g => (PadicInt.toZMod.mapMatrix (act hc g)).mulVecLin
    map_one' := by rw [map_one, map_one, Matrix.mulVecLin_one]; rfl
    map_mul' := by intros; rw [map_mul, map_mul, Matrix.mulVecLin_mul]; rfl
  }
  cont := by
    refine continuous_pi fun i => ?_
    change Continuous (fun x : Gp p × (c.ι → ZMod p) =>
      ∑ j, PadicInt.toZMod (act hc x.1 i j) * x.2 j)
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_rz.comp ((c.continuous_ρ i j).subtype_mk (fun g => hc g i j))).comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd)

lemma res_ρ (g x i) : (res hc).ρ g x i = ∑ j, PadicInt.toZMod (act hc g i j) * x j := rfl

/-! ## Linear-system formalism -/

section

variable {R S J : Type} [CommRing R] {A : Trio R}

def system (e : A.X1 →ₗ[R] (S → R)) (Y : (J → R) →ₗ[R] A.X2) :
    A.X1 × (J → R) →ₗ[R] A.X2 × (S → R) where
  toFun z := (A.d1 z.1 - Y z.2, e z.1)
  map_add' x y := Prod.ext (by simp; abel) (by simp)
  map_smul' a x := Prod.ext (by simp [smul_sub]) (by simp)

lemma system_apply (e : A.X1 →ₗ[R] (S → R)) (Y : (J → R) →ₗ[R] A.X2) (z) :
    system e Y z = (A.d1 z.1 - Y z.2, e z.1) := rfl

lemma system_bijective {e : A.X1 →ₗ[R] (S → R)} {Y : (J → R) →ₗ[R] A.X2}
    (he : Function.Bijective (fun x : A.Z => e x)) (hY : Function.Bijective (A.q2.comp Y)) :
    Function.Bijective (system e Y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x,t⟩ hx
    have hx1 : A.d1 x = Y t := sub_eq_zero.mp (congrArg Prod.fst hx)
    have hx2 : e x = 0 := congrArg Prod.snd hx
    obtain rfl : t = 0 := hY.injective (by
      rw [map_zero, LinearMap.comp_apply, ← hx1, A.q2_d1])
    rw [map_zero] at hx1
    have h : (⟨x,hx1⟩ : A.Z) = 0 := he.injective (show e x = e 0 from by rw [hx2, map_zero])

    exact Prod.ext (congrArg Subtype.val h) rfl
  · rintro ⟨z,s⟩
    obtain ⟨t,ht⟩ := hY.surjective (-A.q2 z)
    rw [LinearMap.comp_apply, eq_neg_iff_add_eq_zero, ← map_add, A.q2_eq_zero] at ht
    obtain ⟨x,hx⟩ := ht
    obtain ⟨u,hu⟩ := he.surjective (s - e x)
    refine ⟨(u.val + x,t), Prod.ext ?_ ?_⟩
    · change A.d1 (u.val + x) - Y t = z
      rw [map_add, (u.2 : A.d1 u.val = 0), zero_add, hx]
      abel
    · change e (u.val + x) = s
      dsimp only at hu
      rw [map_add, hu, sub_add_cancel]

/-- Data for constructing the model. The map `e` records values in degree 1
and `Y` specifies columns in degree 2. For every `z` and `s`, the equations
`A.d1 x - Y t = z` and `e x = s` have a unique solution `(x, t)`. -/
structure Score (A : Trio R) (S J : Type) where
  e : A.X1 →ₗ[R] (S → R)
  Y : (J → R) →ₗ[R] A.X2
  bij : Function.Bijective (system e Y)

namespace Score
variable (B : Score A S J)

def equiv : (A.X1 × (J → R)) ≃ₗ[R] (A.X2 × (S → R)) :=
  .ofBijective (system B.e B.Y) B.bij

def U : (S → R) →ₗ[R] A.X1 :=
  .comp (.fst ..) (B.equiv.symm.toLinearMap.comp (.inr ..))

def D : (S → R) →ₗ[R] (J → R) :=
  .comp (.snd ..) (B.equiv.symm.toLinearMap.comp (.inr ..))

lemma e_U (s) : B.e (B.U s) = s :=
  congrArg Prod.snd (B.equiv.apply_symm_apply (0,s))

lemma d_U (s) : A.d1 (B.U s) = B.Y (B.D s) :=
  sub_eq_zero.mp (congrArg Prod.fst (B.equiv.apply_symm_apply (0,s)))

lemma solve {x t} (h : A.d1 x = B.Y t) : B.U (B.e x) = x ∧ B.D (B.e x) = t := by
  have H : B.equiv.symm (0,B.e x) = (x,t) :=
    B.equiv.injective (by
      rw [B.equiv.apply_symm_apply]
      exact Prod.ext (sub_eq_zero.mpr h).symm rfl)
  exact ⟨congrArg Prod.fst H, congrArg Prod.snd H⟩

lemma cycle {x} (h : A.d1 x = 0) : B.U (B.e x) = x ∧ B.D (B.e x) = 0 :=
  B.solve (by rw [h, map_zero])

lemma decompose (z : A.X2) : ∃ x t, A.d1 x + B.Y t = z := by
  obtain ⟨⟨x,t⟩,h⟩ := B.bij.surjective (z,0)
  refine ⟨x,-t, ?_⟩
  rw [map_neg, ← sub_eq_add_neg]
  exact congrArg Prod.fst h

@[reducible] def trio : Trio R where
  X0 := A.X0
  X1 := S → R
  X2 := J → R
  d0 := B.e.comp A.d0
  d1 := B.D
  sq x := (B.cycle (A.sq x)).2


def play : Trio.Hom B.trio A where
  f0 := .id
  f1 := B.U
  f2 := B.Y
  comm0 x := (B.cycle (A.sq x)).1.symm
  comm1 := B.d_U

lemma quasi : B.play.Quasi where
  bij0 := by
    have iu : Function.Injective B.play.f1 := Function.LeftInverse.injective B.e_U
    exact ⟨Trio.Map.h0_injective Function.injective_id,
      Trio.Map.h0_surjective Function.surjective_id iu⟩
  bij1 := by
    have iu : Function.Injective B.play.f1 := Function.LeftInverse.injective B.e_U
    refine ⟨Trio.Map.h1_injective Function.surjective_id iu, Trio.Map.h1_surjective ?_⟩
    exact fun z => ⟨⟨_, (B.cycle z.2).2⟩, Subtype.ext (B.cycle z.2).1⟩
  bij2 := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z
      obtain ⟨t,rfl⟩ := B.trio.q2_surjective z
      rw [B.play.h2_q2, A.q2_eq_zero, B.trio.q2_eq_zero]
      rintro ⟨x,hx⟩
      exact ⟨_, (B.solve hx).2⟩
    · intro z
      obtain ⟨z,rfl⟩ := A.q2_surjective z
      obtain ⟨x,t,rfl⟩ := B.decompose z
      refine ⟨B.trio.q2 t, ?_⟩
      rw [B.play.h2_q2, map_add, A.q2_d1, zero_add]
      rfl


end Score

variable {R' : Type} [CommRing R'] {A' : Trio R'} {σ : R →+* R'}

def coeff (σ : R →+* R') : (S → R) →ₛₗ[σ] (S → R') where
  toFun s i := σ (s i)
  map_add' _ _ := funext fun _ => σ.map_add _ _
  map_smul' _ _ := funext fun _ => σ.map_mul _ _

lemma coeff_app (v : S → R) (i) : coeff σ v i = σ (v i) := rfl

namespace Score
variable {B : Score A S J} {B' : Score A' S J}
  {f : Trio.Map σ A A'}

/-- Compatibility with coefficient maps. -/
structure Matches (B : Score A S J) (B' : Score A' S J)
    (f : Trio.Map σ A A') : Prop where
  e (x) : B'.e (f.f1 x) = coeff σ (B.e x)
  Y (t) : f.f2 (B.Y t) = B'.Y (coeff σ t)

namespace Matches
variable (h : B.Matches B' f)

include h

lemma solve (s) :
    B'.U (coeff σ s) = f.f1 (B.U s) ∧ B'.D (coeff σ s) = coeff σ (B.D s) := by
  have hx : A'.d1 (f.f1 (B.U s)) = B'.Y (coeff σ (B.D s)) := by
    rw [f.comm1, B.d_U, h.Y]
  have := B'.solve hx
  rw [h.e, B.e_U] at this
  exact this

def map : Trio.Map σ B.trio B'.trio where
  f0 := f.f0
  f1 := coeff σ
  f2 := coeff σ
  comm0 x := show B'.e (A'.d0 _) = coeff σ (B.e _) by rw [f.comm0, h.e]
  comm1 s := (h.solve s).2


lemma comm : B'.play.comp h.map = f.comp B.play :=
  Trio.Map.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => (h.solve _).1)
    (LinearMap.ext fun _ => (h.Y _).symm)

end Matches
end Score

/-- Form a linear map out of its columns. -/
def columns {X : Type} [AddCommGroup X] [Module R X] [Fintype J] (y : J → X) :
    (J → R) →ₗ[R] X where
  toFun v := ∑ j, v j • y j
  map_add' x y := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Pi.smul_apply, mul_smul, Finset.smul_sum]

lemma columns_apply {X : Type} [AddCommGroup X] [Module R X] [Fintype J] (y : J → X) (v) :
    columns y v = ∑ j, (v j : R) • y j := rfl

end


/-! ## The seed data -/

def eRes {S : Type} (pt : S → (Fin 1 → Gp p) × c.ι) :
    (res hc).liveTrio.X1 →ₗ[ZMod p] (S → ZMod p) where
  toFun x s := x (pt s).1 (pt s).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Residual choice of evaluations and H² representatives. -/
structure Seed where
  S : Type
  J : Type
  [finS : Fintype S]
  [finJ : Fintype J]
  pt : S → (Fin 1 → Gp p) × c.ι
  y : J → (res hc).liveTrio.X2
  bij : Function.Bijective (system (eRes hc pt) (columns y))
  charge : Fintype.card S = Fintype.card c.ι + Fintype.card c.ι + Fintype.card J
  vanish (z : (res hc).Cochain 3) : (res hc).d 3 z = 0 → ∃ x, (res hc).d 2 x = z

attribute [instance] Seed.finS Seed.finJ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.EB
