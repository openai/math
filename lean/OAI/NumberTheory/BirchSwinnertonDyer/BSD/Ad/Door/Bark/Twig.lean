module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Finite étale algebras on strips: differentiation

Analytic sheets and chain rule.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open Plate

namespace Bark

open Common Sch CategoryTheory in
open scoped Common.Analytic in
lemma analytic_lift {R : Type} [CommRing R] (X : Bark R)
    (f : ℂ → X.S →+* ℂ) (z : ℂ) (hc : ContinuousAt f z)
    (ha : ∀ r, AnalyticAt ℂ (fun w => f w (X.A r)) z) :
    ∀ x, AnalyticAt ℂ (fun w => f w x) z := by
  let u : spec (algebraMap ℤ X.S) ⟶ spec (algebraMap ℤ R) :=
    specMap X.A (Subsingleton.elim _ _)
  have : AlgebraicGeometry.Etale u.scheme.left := (etale_specMap_iff _).mpr X.cov.2
  let g := (specAbsHomeo X.S).symm ∘ f
  apply (analyticPtAt_spec (x := g)).mp
  apply u.analyticPtAt_of_etale
  · exact (specAbsHomeo X.S).symm.continuous.continuousAt.comp hc
  · exact analyticPtAt_spec.mpr ha

private lemma lift_aux {R T : Type} [CommRing R] [CommRing T] (X : Bark R)
    (g : R →+* T) (π : T →+* X.S) (hs : Function.Surjective π)
    (hn : IsNilpotent (RingHom.ker π)) (e : π.comp g = X.A) :
    ∃ f : X.S →+* T, f.comp X.A = g ∧ ∀ s, π (f s) = s := by
  let := g.toAlgebra
  let p : T →ₐ[R] X.S := { π with commutes' := DFunLike.congr_fun e }
  let l := Algebra.FormallySmooth.liftOfSurjective (.id ..) p hs hn
  exact ⟨l.toRingHom,l.comp_algebraMap,Algebra.FormallySmooth.liftOfSurjective_apply (.id ..) p hs hn⟩

private lemma unique_aux {R T V : Type} [CommRing R] [CommRing T] [CommRing V] (X : Bark R)
    (π : T →+* V) (hn : IsNilpotent (RingHom.ker π)) (f g : X.S →+* T)
    (ea : f.comp X.A = g.comp X.A) (ee : ∀ s, π (f s) = π (g s)) : f = g := by
  let := (g.comp X.A).toAlgebra
  let f' : X.S →ₐ[R] T := { f with commutes' := DFunLike.congr_fun ea }
  let g' : X.S →ₐ[R] T := { g with commutes' := fun _ => rfl }
  exact congrArg AlgHom.toRingHom (Algebra.FormallyUnramified.ext' π hn f' g' ee)

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {U : Strip K} (X : Bark U.R)

abbrev C := X.A.comp U.C
abbrev z := X.A U.z

open TrivSqZeroExt

private lemma exists_D :
    ∃ D : X.S →+ X.S,
      (∀ c, D (X.C c) = 0) ∧ D X.z = 1 ∧
      (∀ s t, D (s*t) = s * D t + D s * t) := by
  let π := (fstHom X.S X.S X.S).toRingHom
  let c := (inlHom X.S X.S).comp X.C
  let x : TrivSqZeroExt X.S X.S := (X.z, 1)
  have hu : IsUnit (U.p.eval₂ c x) := by
    rw [isUnit_iff_isUnit_fst]
    change IsUnit (π _)
    rw [Polynomial.hom_eval₂]
    exact U.unit_hom X.A
  let g := U.eval c x hu
  have hg : π.comp g = X.A := by
    apply U.ext
    · intro a; rw [RingHom.comp_apply, Strip.eval_C]; rfl
    · rw [RingHom.comp_apply, Strip.eval_z]; rfl
  obtain ⟨f,hf,ep⟩ := X.lift_aux g π fst_surjective ⟨2,kerIdeal_sq ..⟩ hg
  change ∀ s, fst (f s) = s at ep
  let D : X.S →+ X.S :=
    { toFun := fun a => snd (f a)
      map_zero' := by simp
      map_add' := by simp }
  refine ⟨D,fun a => ?_,?_,fun s t => ?_⟩
  · change snd ((f.comp X.A) (U.C _)) = _
    rw [hf,Strip.eval_C]; rfl
  · change snd ((f.comp X.A) U.z) = _
    rw [hf,Strip.eval_z]; rfl
  · change snd (f _) = _
    rw [map_mul, snd_mul, ep, ep]; rfl

def D : X.S →+ X.S := X.exists_D.choose

lemma D_C (a) : X.D (X.C a) = 0 := X.exists_D.choose_spec.1 a
lemma D_z : X.D X.z = 1 := X.exists_D.choose_spec.2.1
lemma D_mul (s t) : X.D (s*t) = s * X.D t + X.D s * t := X.exists_D.choose_spec.2.2 s t

variable {T : Type} [CommRing T]

private def jet (f : X.S →+* T) (d : X.S → T)
    (dC : ∀ a, d (X.C a) = 0)
    (da : ∀ s t, d (s+t) = d s + d t)
    (dm : ∀ s t, d (s*t) = f s * d t + d s * f t) : X.S →+* TrivSqZeroExt T T where
  toFun s := (f s, d s)
  map_zero' := ext (map_zero f) (by simpa using dC 0)
  map_one' := ext (map_one f) (by simpa using dC 1)
  map_add' s t := ext (map_add f s t) (da s t)
  map_mul' s t := ext (map_mul f s t) (dm s t)

lemma chain (f : X.S →+* T) (d : X.S → T)
    (dC : ∀ a, d (X.C a) = 0)
    (da : ∀ s t, d (s+t) = d s + d t)
    (dm : ∀ s t, d (s*t) = f s * d t + d s * f t)
    (s) : d s = f (X.D s) * d X.z := by
  let g := X.jet f d dC da dm
  let d' s := f (X.D s) * d X.z
  have d'C a : d' (X.C a) = 0 := by unfold d'; rw [D_C,map_zero,zero_mul]
  let g' := X.jet f d' d'C
    (by intros; simp [d', add_mul]) (by intros; unfold d'; rw [D_mul,map_add,map_mul,map_mul]; ring)
  have e : g = g' := by
    refine X.unique_aux (fstHom T T T).toRingHom ⟨2,kerIdeal_sq ..⟩ g g' ?_ fun _ => rfl
    apply U.ext
    · intro a; exact ext rfl ((dC a).trans (d'C a).symm)
    · refine ext rfl ?_
      change d X.z = f (X.D X.z) * _
      rw [D_z, map_one, one_mul]
  exact congrArg snd (DFunLike.congr_fun e s)

lemma D_natural (Y : Bark U.R) (φ : X.S →ₐ[U.R] Y.S) (s) :
    Y.D (φ s) = φ (X.D s) := by
  have hC a : Y.D (φ (X.C a)) = 0 := by
    rw [C, RingHom.comp_apply, φ.commutes]; exact Y.D_C a
  have hz : Y.D (φ X.z) = 1 := by rw [z, φ.commutes]; exact Y.D_z
  have h := X.chain φ.toRingHom (fun t => Y.D (φ t)) hC
    (by simp) (by intros; rw [map_mul,Y.D_mul]; rfl) s
  rw [hz, mul_one] at h
  exact h

open Filter _root_.Topology Topology

lemma deriv_lift (f : ℂ → X.S →+* ℂ) (w : ℂ)
    (h : ∀ s, DifferentiableAt ℂ (fun t => f t s) w)
    (hc : ∀ a, deriv (fun t => f t (X.C a)) w = 0)
    (s : X.S) :
    deriv (fun t => f t s) w = f w (X.D s) * deriv (fun t => f t X.z) w := by
  apply X.chain (f w) (fun x => deriv (fun t => f t x) w) hc
  · intro a b; simp_rw [map_add]; exact deriv_fun_add (h a) (h b)
  · intro a b; simp_rw [map_mul]; rw [deriv_fun_mul (h a) (h b),add_comm]

lemma analytic_at (f : ℂ → X.S →+* ℂ) (w : ℂ) (hc : ContinuousAt f w)
    (hC : ∀ a, AnalyticAt ℂ (fun t => f t (X.C a)) w)
    (hz : AnalyticAt ℂ (fun t => f t X.z) w)
    (s : X.S) : AnalyticAt ℂ (fun t => f t s) w :=
  X.analytic_lift f w hc (U.analytic_hom (f := fun t => (f t).comp X.A) hC hz) s

instance : Module.Free U.R X.S := by
  have : Module.Flat U.R X.S := inferInstance
  infer_instance

lemma zero_of_all_leaf (s : X.S)
    (h : ∀ t (x : X.Leaf (U.atPoint t)), x.1 s = 0) : s = 0 :=
  X.zero_of_eval (Module.finBasis U.R X.S) U.atPoint
    (fun _ hv => U.eq_of_atPoint fun t => (hv t).trans (map_zero _).symm) s h

lemma zero_of_all_trace {I : Type*} [Fintype I] (d : Module.Basis I U.R X.S)
    (s : X.S) (h : ∀ y, X.traceFn d (y*s) = 0) : s = 0 :=
  X.zero_of_all_leaf s fun _ => X.leaf_zero_of_trace d _ s h

/-- Bond germ on a translated ordinary disk. -/
structure Bud (f : ℂ → X.S →+* ℂ) (w : ℂ) : Prop where
  cont : ∀ᶠ t in 𝓝 w, ContinuousAt f t
  const : ∀ᶠ t in 𝓝 w, ∀ a, f t (X.C a) = f w (X.C a)
  offset : ∀ᶠ t in 𝓝 w, f t X.z = f w X.z + (t-w)

namespace Bud
variable {X} {f : ℂ → X.S →+* ℂ} {w : ℂ}

lemma analytic (h : X.Bud f w) (s) : AnalyticAt ℂ (fun t => f t s) w :=
  X.analytic_at _ _ h.cont.self_of_nhds
    (fun a => analyticAt_const.congr (h.const.mono fun _ e => (e a).symm))
    ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).congr (h.offset.mono fun _ e => e.symm)) s

lemma eventually (h : X.Bud f w) : ∀ᶠ t in 𝓝 w, X.Bud f t := by
  filter_upwards [h.cont.eventually_nhds,h.const.eventually_nhds,h.offset.eventually_nhds]
    with t hc he hz
  refine ⟨hc,he.mono fun u hu a => (hu a).trans (he.self_of_nhds a).symm,?_⟩
  filter_upwards [hz] with u hu
  rw [hu,hz.self_of_nhds]; ring

lemma deriv_eq (h : X.Bud f w) (s) :
    deriv (fun t => f t s) w = f w (X.D s) := by
  have hc a : (fun t => f t (X.C a)) =ᶠ[𝓝 w] fun _ => f w (X.C a) :=
    h.const.mono fun _ e => e a
  have hz : (fun t => f t X.z) =ᶠ[𝓝 w] fun t => f w X.z + (t-w) := h.offset
  rw [X.deriv_lift f w (fun a => (h.analytic a).differentiableAt),hz.deriv_eq]
  · simp
  · intro a; rw [(hc a).deriv_eq]; simp

lemma iter (h : X.Bud f w) (s) (n : ℕ) :
    iteratedDeriv n (fun t => f t s) w = f w (X.D^[n] s) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have e : iteratedDeriv n (fun t => f t s) =ᶠ[𝓝 w] fun t => f t (X.D^[n] s) :=
      h.eventually.mono fun _ => ih
    rw [iteratedDeriv_succ,e.deriv_eq,h.deriv_eq,Function.iterate_succ_apply']

end Bud
end Bark
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
