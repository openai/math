module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Stripe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Et
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Ray
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Winding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType.FiniteCoeffs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerIntegration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SceneOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ResolveAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fields
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Family.Reflex

/-!
# Geometric moment formula

Signed Tate classes are detected by flag periods: by analytic
theory and smooth periods, the kernel lies in the image of cohomology
of a smooth projective compactification. By weights, no Tate classes there.

Finish via the flag period calculations.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

open BSD.Common BSD.Plate Sing CategoryTheory
open Esis Edge
open scoped BSD.Common.Analytic

noncomputable section

attribute [local instance] kiteFact
local notation "qalg" => algebraMap ℚ Qbar

variable {X Y : QP ℚ} {D t : ℕ} [NeZero D] {p : Nat.Primes}
variable {b : Book D t (X.scene here)}

private lemma compactification (X : QP ℚ) :
    ∃ (Y : QP ℚ) (_ : Y.Proj) (j : X ⟶ Y),
      (X.scene here).Window (Y.scene here).toStage (j.pt here) := by
  obtain ⟨Y,hY,_,j,hj,_⟩ := X.exists_snc
    (I:=Empty) (Y:=fun _ => X) (fun i => i.elim) (fun i => i.elim)
  have := hj.isOpen
  refine ⟨Y,hY,j,hj.injective,fun x => ?_⟩
  obtain ⟨u,h⟩ := j.hom.localIso_app x
  exact ⟨u,h.toLocalIso⟩

private lemma no_eigen_in_image {K U V : Type} [Field K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [AddCommGroup V] [Module K V]
    (f : U →ₗ[K] U) (g : V →ₗ[K] V) (r : U →ₗ[K] V) (c : K)
    (hne : ∀ u, f u = c • u → u = 0)
    (comm : ∀ u, g (r u) = r (f u)) (u) (hu : g (r u) = c • r u) : r u = 0 := by
  let q := f - c • LinearMap.id
  have hq : Function.Injective q :=
    (injective_iff_map_eq_zero q).mpr (fun x h => hne x (sub_eq_zero.mp h))
  have hr x : r (q x) = g (r x) - c • r x := by simp [q,comm]
  let k := LinearMap.ker r
  let q' : k →ₗ[K] k := q.restrict (fun x (h : r x = 0) =>
    LinearMap.mem_ker.mpr (by rw [hr,h]; simp))
  have hq' : Function.Surjective q' :=
    q'.surjective_of_injective (fun _ _ h => Subtype.ext (hq (congrArg Subtype.val h)))
  obtain ⟨x,hx⟩ := hq' ⟨q u,LinearMap.mem_ker.mpr (by rw [hr,hu,sub_self])⟩
  exact (hq (congrArg Subtype.val hx) : (x : U) = u) ▸ x.property

private lemma gact_B (j : X ⟶ Y) (g : GalAbs ℚ)
    (A : Type) [CommRing A] [GalTag A] (y) :
    X.gact qalg A g (j.B here A y) = j.B here A (Y.gact qalg A g y) := by
  have h := QP.eventually_gact_B qalg j
  rw [seat_rat,Filter.eventually_top] at h
  exact h g A y

local notation "Lp" => ℚ_[p.val]

private lemma no_compact_tate (hy : Y.Proj) (j : X ⟶ Y)
    (n : ℕ) (hn : n ≠ 0) (x : X.B here Lp)
    (hd : (X.B here Lp).Deg n x)
    (htate : ∀ g, ((cyc ℚ p g).val : Lp)^n • X.gact qalg Lp g x = x)
    (h : ∃ y, j.B here Lp y = x) :
    x = 0 := by
  have : FiniteDimensional Lp (Y.B here Lp) := (Y.finiteType_pt here).finite _ _
  let U := (Y.B here Lp).slice n
  let inc : U →ₗ[Lp] (Y.B here Lp) := ((Y.B here Lp).sliceSubmodule Lp n).subtype
  have : FiniteDimensional Lp U := FiniteDimensional.of_injective inc (fun _ _ => Subtype.ext)
  obtain ⟨g,hg⟩ := Weight.no_tate Y qalg p.val hy (j:=n) (by exact_mod_cast hn)
  obtain ⟨y,hy'⟩ := h
  let u : U := (Y.B here Lp).sliceProj n y
  have hu : j.B here Lp u = x := by
    change j.B here Lp ((Y.B here Lp).part n y) = _
    rw [← DG.Hom.part_apply₀,hy',hd.eq]
  rw [← hu]
  refine no_eigen_in_image ((Y.gact_linear qalg Lp g).slice n)
    (X.gact_linear qalg Lp g).map ((j.B_linear here Lp Lp).map.comp inc)
    ((cycl Lp g).val ^ (-(n:ℤ))) (fun v e => Subtype.ext (hg _ v.property (congrArg Subtype.val e)))
    (fun v => gact_B j g Lp v) u ?_
  change X.gact qalg Lp g (j.B here Lp u) = _ • (j.B here Lp u)
  rw [hu,zpow_neg,zpow_natCast]
  exact (eq_inv_smul_iff₀ (pow_ne_zero n (cycl Lp g).ne_zero)).mpr (htate g)

omit [NeZero D] in
private lemma flag_per {a : (X.scene here).dR} (ha : (X.scene here).dR.Cycle a)
    (M : Label D) :
    bEval (X.pt here) ℂ ((X.scene here).per ((X.scene here).dR.cl a ha)) (pennon b M) =
      boxIntegral ((Room _).pull (X.scene here).toStage (b.flag M) a.val) := by
  let A := (X.scene here).toStage
  have c : (SmCh A).Cycle (sCube (b.smooth_flag M)) := by
    apply forgetCh_injective A
    rw [← DG.Hom.d_apply₀, forgetCh_sCube, map_zero]
    exact flag_cycle b M
  have e : pennon b M = (Ch _).cl _ ((forgetCh A).cycle c) :=
    DG.cl_congr (forgetCh_sCube _).symm
  rw [e]
  exact (A.bEval_per _ ha _ c).trans (integrateRaw_sCube ..)

private lemma extends_per (fam : Family X b) (hD : 4 ≤ D)
    {j : X ⟶ Y} (w : (X.scene here).Window (Y.scene here).toStage (j.pt here))
    (x : X.B here ℂ) (xd : (X.B here ℂ).Deg (t+1 : ℕ) x)
    (xs : ∀ s, (fam.turn s).B here ℂ x = (Signed.sign s : ℤ) • x)
    (hx : ∀ M, bEval _ ℂ x (pennon b M) = 0) :
    ∃ y, j.B here ℂ y = x := by
  obtain ⟨a,hh,hd,sa,rfl⟩ := fam.exists_accent x xd xs
  let A := (X.scene here).toStage
  let B := (Y.scene here).toStage
  rw [A.period_cl hh] at hx
  obtain ⟨g,hg,_,hc⟩ := b.cusp hD a hh.good hh.d
    (by exact_mod_cast hd) sa (fun M => (flag_per hh.cycle M).symm.trans (hx M))
  have hh' := hh.sub (A.holds_d hg)
  have ht : A.Test (a - A.d g) := ⟨hh'.good,hc⟩
  have hj : B.Holds (w.push (a - A.d g)) :=
    ⟨(w.test_push ht).good,(w.push_d ht).symm.trans (by rw [hh'.d,map_zero])⟩
  refine ⟨_, (A.period_pull B hj w.smooth).symm.trans ?_⟩
  rw [w.pull_push,map_sub,A.period_d hg,sub_zero]

theorem detection (fam : Family X b) (hD : 4 ≤ D)
    (x : X.B here Lp) (xd : (X.B here Lp).Deg (t+1 : ℕ) x)
    (xs : ∀ s, (fam.turn s).B here Lp x = (Signed.sign s : ℤ) • x)
    (xt : ∀ g, ((cyc ℚ p g).val : Lp)^(t+1) • X.gact qalg Lp g x = x)
    (hx : ∀ M, bEval _ Lp x (pennon b M) = 0) :
    x = 0 := by
  obtain ⟨Y,hy,j,w⟩ := compactification X
  apply no_compact_tate hy j (t+1) (by omega) x xd xt
  obtain ⟨i⟩ := padic_emb p.val
  let u := i.toRatAlgHom.toLinearMap
  obtain ⟨r,hr⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr i.injective)
  have hxs (s) : (fam.turn s).B here ℂ (bCoeff _ u.toAddMonoidHom x) =
      (Signed.sign s : ℤ) • bCoeff _ u.toAddMonoidHom x := by
    refine (bPull_bCoeff _ _ _).trans ?_
    rw [← map_zsmul,← xs]
  obtain ⟨z,hz⟩ := extends_per fam hD w _ ((bCoeff ..).deg₀ xd) hxs
    (fun M => by rw [bEval_bCoeff,hx,map_zero])
  refine ⟨bCoeff _ r.toAddMonoidHom z,(bPull_bCoeff _ _ _).trans ?_⟩
  change bCoeff _ r.toAddMonoidHom (j.B here ℂ z) = x
  have : r.toAddMonoidHom.comp u.toAddMonoidHom = AddMonoidHom.id Lp :=
    AddMonoidHom.ext (fun x => (DFunLike.congr_fun hr x : _))
  rw [hz,bCoeff_bCoeff,this,bCoeff_id]
  rfl

private lemma coeff_sign {R S : Type} [AddCommGroup R] [AddCommGroup S]
    (u : R →+ S) (f : X ⟶ X) (e : ℤ) {x : X.B here R}
    (h : f.B here R x = e • x) :
    f.B here S (bCoeff _ u x) = e • bCoeff _ u x := by
  refine (bPull_bCoeff _ _ _).trans ?_
  rw [← map_zsmul, ← h]

local notation "Zp" => ℤ_[p.val]
local notation "liftZ" => RingHom.toAddMonoidHom (algebraMap Zp Lp)

private lemma coeff_gal (g : GalAbs ℚ) (n : ℕ) (x : X.B here Zp)
    (h : (cyc ℚ p g).val ^ n • X.gact qalg Zp g x = x) :
    ((cyc ℚ p g).val : Lp)^n • X.gact qalg Lp g (bCoeff _ liftZ x) = bCoeff _ liftZ x := by
  let u := algebraMap Zp Lp
  have e : bCoeff _ liftZ (X.gact qalg Zp g x) =
      X.gact qalg Lp g (bCoeff _ liftZ x) :=
    Dia.extB_gact (Dia.of X) qalg u g x
  have l := bCoeff_semilinear (X.pt here) liftZ u (fun a k => map_mul u a k)
  conv_rhs => rw [← h,l,map_pow,e]
  rfl

local notation "liftQ" => RingHom.toAddMonoidHom (algebraMap ℚ Lp)

/-- Identification via flag periods. -/
private lemma identify (fam : Family X b) (hD : 4 ≤ D)
    (a : X.B here Zp) {A : X.B here ℚ}
    (da : (X.B here Zp).Deg (t+1 : ℕ) a)
    (sa : ∀ k, (fam.turn k).B here Zp a = (Signed.sign k : ℤ) • a)
    (ga : ∀ σ, (cyc ℚ p σ).val ^ (t+1) • X.gact qalg Zp σ a = a)
    {h : Polar.Tile D → ℚ}
    (hA : fam.Ray h A)
    (ha : ∀ M, (bEval _ _ a (pennon b M) : Lp) = ((-psalm t M h : ℚ) : Lp)) :
    bCoeff _ liftZ a = bCoeff _ liftQ A := by
  apply sub_eq_zero.mp
  refine detection fam hD _ ?_ ?_ ?_ ?_
  · exact ((bCoeff ..).deg₀ da).sub ((bCoeff ..).deg₀ hA.deg)
  · intro k
    rw [map_sub,smul_sub,coeff_sign _ _ _ (sa k),coeff_sign _ _ _ (hA.signed k)]
  · intro σ
    rw [map_sub,smul_sub,coeff_gal _ _ _ (ga σ),hA.gal]
  · intro M
    obtain ⟨f,cf,-,fit,per⟩ := hA.fits
    have v := flag_per cf (b:=b) M
    erw [stripe fit M,per,bEval_bCoeff,← Rat.cast_neg] at v
    rw [map_sub]
    change bEval (X.pt here) Lp (bCoeff _ liftZ a) (pennon b M) -
      bEval (X.pt here) Lp (bCoeff _ liftQ A) (pennon b M) = 0
    rw [bEval_bCoeff,bEval_bCoeff,sub_eq_zero,Rat.cast_injective (α:=ℂ) v]
    exact ha M

open Garden Polar

variable {s : Stair p} {g : Smoother s}

local notation "X₀" => vine (s.D 0) t
local notation "fami" => family (s.D 0) t

theorem geometric_moment_impl (r : Shard g) (a : (X₀).B here Zp) {A : (X₀).B here ℚ}
    (da : ((X₀).B here Zp).Deg (t+1 : ℕ) a)
    (sa : ∀ k, ((fami).turn k).B here Zp a = (Signed.sign k : ℤ) • a)
    (ga : ∀ σ, (cyc ℚ p σ).val ^ (t+1) • (X₀).gact qalg Zp σ a = a)
    (h : ∀ n, ∃ j, ∃ h : n ≤ j, ∃ d, r.Film j t here d ∧
      bCoeff _ (PadicInt.toZModPow n).toAddMonoidHom a =
        bCoeff _ (ZMod.castHom (pow_dvd_pow p.val h) _).toAddMonoidHom d)
    (hA : (fami).Ray (bean (t+1) g.c (r.P 0)) A) :
    bCoeff _ (algebraMap Zp ℚ_[p.val]).toAddMonoidHom a =
      bCoeff _ (algebraMap ℚ ℚ_[p.val]).toAddMonoidHom A := by
  refine identify fami (Tall.min _) a da sa ga hA ?_
  intro M
  rw [psalm_bean]
  exact pennon_eval M a h

private def aw (u : X ⟶ QP.gm ℚ) (R : Type) [CommRing R] : X.B here R :=
  -u.B here R ((QP.gmMark here).winding R)

private lemma bCoeff_aw {R S : Type} [CommRing R] [CommRing S]
    (u : X ⟶ QP.gm ℚ) (f : R →+* S) :
    bCoeff _ f.toAddMonoidHom (aw u R) = aw u S := by
  rw [aw,map_neg,← QP.Hom.B_bCoeff,CircleMark.bCoeff_winding,aw]

variable (p)

private lemma bCoeff_inj :
    Function.Injective (bCoeff (X.pt here) liftQ) := by
  obtain ⟨q,hq⟩ := (Algebra.linearMap ℚ Lp).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ Lp).injective)
  exact (((Dia.of X).pt here).coeff_leftInverse liftQ q.toAddMonoidHom
    (fun x => LinearMap.congr_fun hq x)).injective

include p in
private theorem ray_zero_aux {D c : ℕ} [Tall D] {P : Tile D} {a}
    (hc : c.Coprime 6) (hp : c • P ≠ 0) (ha : (family D 0).Ray (bean 1 c P) a) :
    a = -(unit c P).B here ℚ ((QP.gmMark here).winding ℚ) := by
  change a = aw (unit c P) ℚ
  apply bCoeff_inj p
  rw [bCoeff_aw,← bCoeff_aw _ (algebraMap Zp Lp)]
  refine (identify (family D 0) (Tall.min D) _ ?_ ?_ ?_ ha ?_).symm
  · exact (((unit c P).B here _).deg₀ (QP.gmMark here).deg_winding).neg
  · intro k
    have e : k = 1 := by ext i <;> exact Fin.elim0 i
    simp [e,Family.turn]
  · intro σ
    rw [aw,map_neg,smul_neg,gact_B]
    erw [QP.gact_gm_winding qalg Zp (Subsingleton.elim ..),(unit c P).B_linear here Zp Zp]
    rw [smul_smul,pow_one,show cyc ℚ p σ = cycl Zp σ from rfl]
    simp
  · intro M
    rw [psalm_bean, ← bCoeff_aw _ (Int.castRingHom Zp), bEval_bCoeff, aw, map_neg]
    have h := pennon_wind hc hp here M
    rw [← h]
    simp
    rfl

theorem ray_zero_impl {D c : ℕ} [Tall D] {P : Tile D} {a}
    (hc : c.Coprime 6) (hp : c • P ≠ 0) (ha : (family D 0).Ray (bean 1 c P) a) :
    a = -(unit c P).B here ℚ ((QP.gmMark here).winding ℚ) :=
  ray_zero_aux ⟨2,Nat.prime_two⟩ hc hp ha

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment
