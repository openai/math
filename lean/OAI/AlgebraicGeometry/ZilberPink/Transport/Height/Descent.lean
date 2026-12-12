module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Height.EndpointBounds
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Counter
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold

/-!
A cap frame's arithmetic TaylorLift expansion descends to a number field
and agrees with continuation along a through-origin arc.
Builds on CompositeHeights, including adaptations.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Port

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} {P : Plane E}
  {p : Port P} {d : ℕ+} {G : Type} [Group G] {F : Torsor P.A G}

open HodgeBounds.PuiseuxBounds HahnSeries HodgeBounds.CompositeHeights VolumeComparison
open Plane Arith Puiseux
open scoped unitInterval

variable {ι : E →+* qbar} {w : Ink} {e : ℕ+}

lemma TaylorLift.nf [FiniteDimensional ℚ E] [Finite G] {f : F →+* _}
    (hf : p.TaylorLift ι e f) : NF f := by
  have := plainCountable P
  have := coreDomain Bool qbar
  apply nf_of_finite
  let key (i : Gal(qbar/ℚ)) : E →ₐ[ℚ] qbar := i.toAlgHom.comp ι.toRatAlgHom
  let y (i : Gal(qbar/ℚ)) := (up i.toRingEquiv.toRingHom).comp f
  have move (i : Gal(qbar/ℚ)) : p.TaylorLift (key i).toRingHom e (y i) := by
    let j := i.toRingEquiv.toRingHom
    have h := Plane.Lit.map hf (up j)

    have eq : (up (J := Bool) j).comp (C.comp ι) = C.comp (key i).toRingHom :=
      RingHom.ext fun z => up_C _ _
    rw [eq, show up j sX = sX by simp [sX,up_single],map_add,map_c,
      show up j (curve e p.arc) = curve e p.arc from by
        unfold arc; split <;> simp [HodgeBounds.CompositeHeights.w,up_single]] at h
    exact h
  choose lift hlift using (Set.rangeFactorization_surjective (f := key))
  refine (Set.finite_range (fun p : Set.range key × G =>
    F.push p.2 (y (lift p.1)))).subset ?_
  rintro _ ⟨j, rfl⟩
  let k := Set.rangeFactorization key j
  have h := move (lift k)
  rw [show key (lift k) = key j from congrArg Subtype.val (hlift k)] at h
  obtain ⟨g,hg⟩ := (F.unique_push _ _ (Plane.Lit.base h (move j))).exists
  exact ⟨⟨k,g⟩,hg⟩

abbrev arch (τ : qbar →+* ℂ) := Emb.ofCompleted none τ

open Real

structure DomainPoint (w : Ink) (e : ℕ+) (τ : qbar →+* ℂ) (s z : ℂ) : Prop where
  sx : ‖s‖ < exp (-(w.s (arch τ)))
  nz : z ≠ 0
  uz : ‖z‖ ^ (e:ℕ) < exp (-(w.z (arch τ)))

def Voiced {R : Type} [CommRing R] (f : R →+* Puiseux Bool qbar)
    (τ : qbar →+* ℂ) (s z : ℂ) :=
  ∀ y, Absolute τ (fuse s z) (f y)

variable {τ : qbar →+* ℂ} {s z : ℂ}

def Voiced.hear {R : Type} [CommRing R] {f : R →+* Puiseux Bool qbar}
    (h : Voiced f τ s z) : R →+* ℂ :=
  (evalRingHom τ (fuse s z)).comp (f.codRestrict _ h)

lemma LocalHeightBound.voiced {f : F →+* _} (m : LocalHeightBound w e f) (r : DomainPoint w e τ s z) :
    Voiced f τ s z := by
  intro y
  obtain ⟨q,o,t⟩ := m.raw y
  specialize t (arch τ)
  unfold arch at t
  rw [Emb.cHom_ofCompleted] at t
  exact (glow t r.sx r.nz r.uz).1 () ()

variable {c : p.Cap d F} {φ : p.T d F →+* Puiseux Bool qbar}

lemma Cap.Pipe.voiced (h : c.Pipe ι φ) (nz : z ≠ 0)
    (v : Voiced (φ.comp (p.take d F)) τ s z) :
    Voiced φ τ s z := by
  let S := absoluteRing τ (fuse s z)
  have a (n : ℤ) : single (pair 0 n) 1 ∈ S :=
    absolute_single _ fun | false,h => (nz h).elim | true,_ => le_rfl
  let u : S := ⟨uX,a 1⟩
  have : IsUnit u := isUnit_iff_exists_inv.mpr ⟨⟨_,a (-1)⟩,
    Subtype.ext (show uX * _ = _ by rw [uX,single_mul_single,
      show pair (0:ℤ) 1 + pair (0:ℤ) (-1) = 0 from funext (by rintro (_|_) <;> simp [pair]),mul_one]; rfl)⟩
  refine p.contain d F φ S v (if p.cusp then u else 0) ?_ ?_
  · rw [h.1.u]; split <;> rfl
  · split; exact this; exact isUnit_one
private lemma eval_origin (g : Puiseux Bool qbar) :
    eval τ (fuse (0 : ℂ) 0) g = τ (g.coeff 0) := by
  rw [eval,tsum_eq_single 0]
  · simp [term]
  intro i hi
  by_cases h : i true = 0
  · have hz : i false ≠ 0 := fun k => hi (funext fun | true => h | false => k)
    simp [term,mon,h,zero_zpow _ hz]
  · simp [term,mon,zero_zpow _ h]

lemma Cap.Pipe.on_hear (h : c.Pipe ι φ) (v : Voiced φ τ s z) :
    On (τ.comp ι) s (if p.cusp then z else 0) v.hear := by
  refine ⟨fun k => ?_,?_,?_⟩
  · change eval _ _ (φ _) = _
    rw [h.1.k,RingHom.comp_apply,eval_C]
    rfl
  · change eval _ _ (φ _) = _
    rw [h.1.s,sX,eval_single]
    simp [mon,pair]
  · change eval _ _ (φ _) = _
    rw [h.1.u]; split <;> simp [uX,eval_single,mon,pair]

def Wake (c : p.Cap d F) (σ₀ : E →+* ℂ)
    (x : c.J →+* ℂ) (s z : I → ℂ) (y : F →+* ℂ) : Prop :=
  ∃ (g : p.T d F →+* ℂ) (r : I → c.J →+* ℂ),
    g.comp (p.take d F) = y ∧
    r 0 = x ∧
    r 1 = g.comp c.j ∧
    (∀ a, Continuous (fun t => r t a)) ∧
    (∀ t a, r t (c.a (p.k d a)) = σ₀ a) ∧
    (∀ t, r t (c.a (p.s d)) = s t) ∧
    (∀ t, r t (c.a (p.u d)) = if p.cusp then z t else 0)

lemma Cap.Pipe.wake (h : c.Pipe ι φ) (m : LocalHeightBound w e (φ.comp (p.take d F)))
    (x : Sol (p.hub d (τ.comp ι)) c.J)
    (hub : ∀ y, τ ((φ (c.j y)).coeff 0) = x y)
    (s z : I → ℂ) (sx : Continuous s) (zx : Continuous z)
    (s0 : s 0 = 0) (z0 : z 0 = 0)
    (inlet : ∀ t, t ≠ 0 → DomainPoint w e τ (s t) (z t)) :
    Wake c (τ.comp ι) x.toRingHom s z (m.voiced (inlet 1 one_ne_zero)).hear := by
  classical
  have V t (ht : t ≠ 0) : Voiced φ τ (s t) (z t) :=
    h.voiced (inlet t ht).nz (m.voiced (inlet t ht))

  let r (t : I) := if ht : t = 0 then x.toRingHom else (V t ht).hear.comp c.j
  have r0 : r 0 = x.toRingHom := dite_eq_left rfl
  have ra (t) (ht : t ≠ 0) (a) :
      r t (c.a a) = (V t ht).hear (algebraMap _ _ a) := by
    simp only [r,dite_eq_right ht,RingHom.comp_apply,Cap.j,Cap.a,← IsScalarTower.algebraMap_apply]
  refine ⟨(V 1 one_ne_zero).hear,r,rfl,r0,dite_eq_right one_ne_zero,?_,?_,?_,?_⟩
  · intro a
    rw [show (fun t => r t a) = fun t => eval τ (fuse (s t) (z t)) (φ (c.j a)) by
      funext t
      dsimp only [r]
      split
      · subst t; rw [s0,z0,eval_origin,hub]; rfl
      rfl]
    rw [continuous_iff_continuousAt]
    intro t
    have sxz : Continuous (fun t => fuse (s t) (z t)) := continuous_pi fun
      | true => sx
      | false => zx
    let b := w.z (arch τ)
    have ltz : ‖z t‖ < exp (-(b / e.val)) := by
      by_cases ht : t = 0
      · rw [ht,z0,norm_zero]; exact exp_pos _
      · apply (root_lt ..).mpr; rw [norm_pow]; exact (inlet t ht).uz
    have lts : ‖s t‖ < exp (-w.s (arch τ)) := by
      by_cases ht : t = 0
      · rw [ht,s0,norm_zero]; exact exp_pos _
      · exact (inlet t ht).sx

    obtain ⟨s',ss,ss'⟩ := exists_between lts
    obtain ⟨z',zz,zz'⟩ := exists_between ltz
    have sz : ‖(s':ℂ)‖ = s' := Complex.norm_of_nonneg ((norm_nonneg _).trans ss.le)
    have zz0 := lt_of_le_of_lt (norm_nonneg _) zz
    have zn : ‖(z':ℂ)‖ = z' := Complex.norm_of_nonneg zz0.le
    have g : DomainPoint w e τ s' z' :=
      ⟨sz.trans_lt ss',by exact_mod_cast zz0.ne',
        by rw [← norm_pow]; exact (root_lt ..).mp (zn.trans_lt zz')⟩
    exact ((h.voiced g.nz (m.voiced g) (c.j a)).holomorphic
      (z := fuse (s t) (z t))
      (fun | true => ss.trans_eq sz.symm | false => zz.trans_eq zn.symm)
      (fun i hi j _ => h.2 a i hi j)).continuousAt.comp (f := fun t => fuse (s t) (z t))
        sxz.continuousAt
  · intro t a
    by_cases ht : t = 0
    · rw [ht,r0]
      exact (x.commutes _).trans (pt_k ..)
    exact (ra _ ht _).trans ((h.on_hear _).k a)
  · intro t
    by_cases ht : t = 0
    · rw [ht,r0,s0]; exact (x.commutes _).trans (pt_s ..)
    exact (ra _ ht _).trans (h.on_hear _).s
  · intro t
    by_cases ht : t = 0
    · rw [ht,r0,z0,ite_self]; exact (x.commutes _).trans (pt_u ..)
    exact (ra _ ht _).trans (h.on_hear _).u

end OAI.AlgebraicGeometry.ZilberPink.Transport.Port
