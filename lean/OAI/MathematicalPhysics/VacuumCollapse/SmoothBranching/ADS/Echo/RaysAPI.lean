module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays.Size
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPalette
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxPatch

/-!
# Echo geometry interface

The conclusions about the frequency rule needed for echo analysis,
notably:

* Localization: unchanged within a box; ≤2 sites involved.
* Symmetries.
* Rate bound.
* Null test. If the allowed view fits a null covector, then this is
  either a single through-ray atom or a low view at zero label.
  In particular the rule on nulls is invariant under transport.
* Radial test along chords through the primary marker.
* Behavior under refinements and small changes of the data.

These are the geometric (not analytic) arguments underlying through
support and bandwidth in ADS qecho; here the negligible errors are
literal zeros in K, making the frequency rule intrinsic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Wave

variable [Request] [Design] [Block] [Loom]
variable {P Q : Plan} {k k' : ℝ}

lemma Plan.Valid.width (h : P.Valid k) : Rays.Width P.s.L := h.strip.width

namespace Rays
variable {x y : KESU} {r : Ray} {ξ η : Cov}

/-! ## Conservation -/

lemma Atom.travel (a : Atom P x r ξ) (t : Travel x ξ y η) :
    Atom P y r η := by
  obtain ⟨φ, h⟩ := a.aim
  refine ⟨a.active, t.right, ?_, φ, ?_, ?_, ?_⟩
  · rw [t.D_eq]; exact a.sync
  · rw [t.energy]; exact h.energy
  · rw [t.J_eq]; exact h.spin
  · rw [t.H_eq]; exact h.vector

/-! ## Symmetries -/

lemma Active.valid (h : Active P r) (hP : P.Valid k) :
    (P.c r.i).Valid (decide (r.i=0)) P.p := hP.grid _ h.present

lemma Active.period_F (h : Active P r) (hP : P.Valid k) (φ : K) {m : K} (hm : IntK m) :
    (row P r).F (φ+m*K.pi) = (row P r).F φ := by
  rw [mul_comm]
  exact (h.valid hP).basic.period_row_F h.shot _ _ hm

lemma Active.period_G (h : Active P r) (hP : P.Valid k) (φ : K) {m : K} (hm : IntK m) :
    (row P r).G (φ+m*K.pi) = (row P r).G φ := by
  rw [mul_comm]
  exact (h.valid hP).basic.period_G h.shot _ hm

lemma Active.add_pi_F (h : Active P r) (hP : P.Valid k) (φ : K) :
    (row P r).F (φ+K.pi) = (row P r).F φ := by
  simpa only [one_mul] using h.period_F hP φ IntK.one

lemma Active.add_pi_G (h : Active P r) (hP : P.Valid k) (φ : K) :
    (row P r).G (φ+K.pi) = (row P r).G φ := by
  simpa only [one_mul] using h.period_G hP φ IntK.one

open scoped Matrix in
omit [Loom] in
lemma head_add_pi (q : KS3) (φ : K) :
    head q (φ + K.pi) = -head q φ := by
  have h := KS2.longitude_neg φ 0
  rw [neg_zero] at h
  change KS3.rotate q *ᵥ (KS2.longitude _ _).1 = _
  rw [h]
  exact Matrix.mulVec_neg ..

lemma Aim.of_same {φ : K} (a : Aim P x r ξ φ)
    (he : η.1 = ξ.1) (hj : J y η = J x ξ)
    (hh : H y (theta P r) η = H x (theta P r) ξ) :
    Aim P y r η φ :=
  ⟨by rw [he]; exact a.energy, by rw [hj]; exact a.spin, by rw [hh]; exact a.vector⟩

lemma Aim.of_flip {φ : K} (a : Aim P x r ξ φ)
    (ha : Active P r) (hP : P.Valid k)
    (he : η.1 = ξ.1) (hj : J y η = J x ξ)
    (hh : H y (theta P r) η = -H x (theta P r) ξ) :
    Aim P y r η (φ + K.pi) := by
  constructor
  · rw [he, ha.add_pi_F hP]; exact a.energy
  · rw [hj, ha.add_pi_G hP]; exact a.spin
  · rw [hh, ha.add_pi_F hP, head_add_pi, smul_neg, smul_neg, neg_sub_neg]
    exact a.vector.sub_symm

lemma Atom.mirror (a : Atom P x r ξ) : Atom P (KESU.mirror x) r (mirrorCov ξ) :=
  let ⟨φ, h⟩ := a.aim
  ⟨a.active, a.null.mirror, by rw [D_mirror]; exact a.sync.neg,
    φ, h.of_same rfl (J_mirror ..) (H_mirror ..)⟩

lemma Atom.inversion (a : Atom P x r ξ) (hP : P.Valid k) :
    Atom P (KESU.inversion x) r (inversionCov ξ) :=
  let ⟨_, h⟩ := a.aim
  ⟨a.active, a.null.inversion, by rw [D_inversion]; exact a.sync,
    _, h.of_flip a.active hP rfl (J_inversion ..) (H_inversion ..)⟩

variable {t : K}

lemma Atom.shift (a : Atom P x r ξ) (hP : P.Valid k) (ht : K.sin t = 0) :
    Atom P (KESU.shift t x) r ξ := by
  refine ⟨a.active, a.null.shift _, ?_, ?_⟩
  · rw [D_shift ht]
    exact zero_add (-P.p) ▸ (Price.cos _).mul a.sync
  · obtain ⟨_, h⟩ := a.aim
    rcases sq_eq_one_iff.mp (K.cos_sq_of_sin_zero ht) with e|e
    · exact ⟨_, h.of_same rfl rfl (by rw [H_shift ht, e, one_smul])⟩
    · exact ⟨_, h.of_flip a.active hP rfl rfl (by rw [H_shift ht, e, neg_one_smul])⟩

variable {ν : Phase} {v : View} {i : Site}

lemma Hit.mirror (h : Hit P x i) : Hit P (KESU.mirror x) i :=
  let ⟨_, _, a, e⟩ := h
  ⟨_, _, a.mirror, e⟩

lemma Hit.inversion (h : Hit P x i) (hP : P.Valid k) : Hit P (KESU.inversion x) i :=
  let ⟨_, _, a, e⟩ := h
  ⟨_, _, a.inversion hP, e⟩

lemma Hit.shift (h : Hit P x i) (hP : P.Valid k) (ht : K.sin t = 0) :
    Hit P (KESU.shift t x) i :=
  let ⟨_, _, a, e⟩ := h
  ⟨_, _, a.shift hP ht, e⟩

lemma Allow.mirror (h : Allow P x ν v) (hP : P.Valid k) :
    Allow P (KESU.mirror x) ν (mirrorView v) := by
  obtain ⟨ι, S, r, ξ, ha, hν, hv⟩ := h
  refine ⟨ι, S, r, fun j => mirrorCov (ξ j), fun j hj => (ha j hj).mirror, hν, ?_⟩
  rw [← map_sum, view_mirror hP.width, ← map_sub]
  exact price_mirrorView hv

lemma Allow.inversion (h : Allow P x ν v) (hP : P.Valid k) :
    Allow P (KESU.inversion x) ν (inversionView v) := by
  obtain ⟨ι, S, r, ξ, ha, hν, hv⟩ := h
  refine ⟨ι, S, r, fun j => inversionCov (ξ j), fun j hj => (ha j hj).inversion hP, hν, ?_⟩
  rw [← map_sum, view_inversion, ← map_sub]
  exact price_inversionView hv

lemma Allow.shift (h : Allow P x ν v) (hP : P.Valid k) (ht : K.sin t = 0) :
    Allow P (KESU.shift t x) ν v := by
  obtain ⟨ι, S, r, ξ, ha, hν, hv⟩ := h
  exact ⟨ι, S, r, ξ, fun j hj => (ha j hj).shift hP ht, hν, by rwa [view_shift hP.width ht]⟩

end Rays

open Rays

theorem Plan.Refines.finer (h : Q.Refines P) (hP : P.Valid k) (hQ : Q.Valid k') :
    Finer Q.s.L Q.p P.s.L P.p :=
  ⟨hP.width, hQ.width, h.tier.ge, h.strip⟩

namespace Rays

/-! ## Contract -/

/-- Echo ray geometry. -/
class Theory : Prop where
  /-- Different charges at a site give separated energies (even across
  ordinary/extended). -/
  row_freq : ∀ {C : Canopy} {primary p} {e₁ e₂ : Bool} {w₁ w₂},
    C.Valid primary p →
    C.Shot w₁ → C.Shot w₂ → w₁ ≠ w₂ →
    (e₁ = true → primary = true) → (e₂ = true → primary = true) →
    ∀ φ, Low (-1.5) ((C.row e₁ w₁).F φ - (C.row e₂ w₂).F φ)

  /-- Atom boxes are never core. -/
  not_core : ∀ {P : Plan} {k} {x r ξ},
    Atom P x r ξ → P.Valid k → ¬ Core P.s.L x
  /-- Atom views are not low. -/
  not_low : ∀ {P : Plan} {k} {x r ξ},
    Atom P x r ξ → P.Valid k → ¬ Price (-P.p) (view P.s.L P.p x ξ)
  /-- Atom view price envelope. -/
  atom_rate : ∀ {P : Plan} {k} {x r ξ},
    Atom P x r ξ → P.Valid k → Price (-2 * P.p) (view P.s.L P.p x ξ)
  /-- The set of hit sites has cardinality at most two. -/
  hit_pair : ∀ {P : Plan} {k}, P.Valid k → ∀ x,
    ∃ i j, ∀ l, Hit P x l → l = i ∨ l = j
  /-- An atom persists across the box (with suitably adjusted exact covector). -/
  slide : ∀ {P : Plan} {k} {x y r ξ},
    Atom P x r ξ → P.Valid k → Adj P.s.L P.p x y →
    ∃ η, Atom P y r η ∧
      Price (-P.p) (view P.s.L P.p y η - view P.s.L P.p x ξ)
  /-- At an atom shared by two valid plans, both valid widths at a
  rim point are pinned to the same scale. -/
  width_rim : ∀ {P Q : Plan} {k k'} {x r r' ξ},
    P.Valid k → Q.Valid k' → Atom P x r ξ → Atom Q x r' ξ →
    Rim P.s.L P.p x → ExactPrice 0 (Q.s.L (mid x) / P.s.L (mid x))

  /-- Small changes of ray data preserve membership. -/
  tiny : ∀ {P Q : Plan} {k} {x r ξ}, Atom P x r ξ → P.Valid k →
    P.p ≤ Q.p → Active Q r →
    Price P.p ((Q.g.u r.i - P.g.u r.i) / P.g.u r.i) →
    Price P.p ((Q.g.q r.i - P.g.q r.i) / P.g.u r.i) →
    Price P.p ((row Q r).r.1 - (row P r).r.1) →
    Price P.p ((row Q r).τ - (row P r).τ) →
    (∀ φ, Price (-P.p) ((row Q r).F φ - (row P r).F φ)) →
    (∀ φ, Price (-P.p) ((row Q r).G φ - (row P r).G φ)) →
    Atom Q x r ξ

  /-- Refinement and small movement at occupied sites with active colors. -/
  refines_of_tiny : ∀ {P Q : Plan} {k k'}, P.Valid k → Q.Valid k' →
    Q.p = P.p → (∀ t, Price 0 (Q.s.L t / P.s.L t)) →
    Plan.Warmer Q.heat P.heat →
    (∀ i, P.g.u i ≠ 0 → (∃ j, (P.c i).flag j ≠ 0) →
      Price P.p ((Q.g.u i - P.g.u i) / P.g.u i) ∧
      Price P.p ((Q.g.q i - P.g.q i) / P.g.u i) ∧
      Price P.p ((Q.c i).frm.1 - (P.c i).frm.1) ∧
      (Q.c i).flag = (P.c i).flag ∧
      (Q.c i).τ = (P.c i).τ ∧ (Q.c i).b = (P.c i).b ∧ (Q.c i).f = (P.c i).f) →
    Q.Refines P

  /-- Null test, including the normal-forgetting measurement at the rim. -/
  collapse : ∀ {P : Plan} {k} {x ν ξ}, Allow P x ν (view P.s.L P.p x ξ) →
    P.Valid k → Null x ξ →
    (ν = 0 ∧ Price (-P.p) (view P.s.L P.p x ξ)) ∨
    (∃ r, Atom P x r ξ ∧ charge r = ν)
  /-- At the rim for zero label, only low tangential frequency is possible. -/
  rim_zero : ∀ {P : Plan} {k} {x v}, Allow P x 0 v →
    P.Valid k → Rim P.s.L P.p x → Price (-P.p) v

  /-- A radial chord has no hit at the rim. -/
  radial_not_rim : ∀ {P : Plan} {k} {x i σ},
    Hit P x i → P.Valid k → P.g.u 0 ≠ 0 →
    K.sin (co x σ - P.g.q 0) = 0 → ¬ Rim P.s.L P.p x
  /-- On a radial chord, zero label means low. -/
  radial_zero : ∀ {P : Plan} {k} {x v σ},
    Allow P x 0 v → P.Valid k → P.g.u 0 ≠ 0 →
    K.sin (co x σ - P.g.q 0) = 0 → Price (-P.p) v
  /-- On a radial chord, nonzero label means high chordwise frequency. -/
  radial_ne : ∀ {P : Plan} {k} {x ν v σ},
    Allow P x ν v → P.Valid k → P.g.u 0 ≠ 0 →
    K.sin (co x σ - P.g.q 0) = 0 → ν ≠ 0 → ¬ Price (-P.p) (v.2.1 (-σ))

namespace Atom
export Rays.Theory (not_core not_low atom_rate slide tiny)
end Atom

namespace Hit
export Rays.Theory (radial_not_rim)
end Hit

namespace Allow
export Rays.Theory (collapse rim_zero radial_zero radial_ne)
end Allow

export Rays.Theory (hit_pair)

end Rays

namespace Plan
export Rays.Theory (refines_of_tiny)
end Plan

namespace Rays
variable [Theory]
variable {x y : KESU} {r : Ray} {ξ η : Cov} {i : Site} {ν : Phase} {v : View}

lemma Hit.not_core (h : Hit P x i) (hP : P.Valid k) : ¬ Core P.s.L x :=
  let ⟨_, _, a, _⟩ := h
  a.not_core hP

lemma Allow.iff_core (hP : P.Valid k) (hx : Core P.s.L x) :
    Allow P x ν v ↔ ν = 0 ∧ Price (-P.p) v :=
  iff_of_no_hit (fun _ h => h.not_core hP hx)

lemma Allow.rate (h : Allow P x ν v) (hP : P.Valid k) : Price (-2 * P.p) v :=
  inductionOn (motive := fun _ v => Price (-2 * P.p) v) h
    (fun _ hv => hv.mono (by linarith only [hP.pos]))
    (fun _ _ a => a.atom_rate hP)
    (fun g g' => g.add g')

lemma Hit.adj (h : Hit P x i) (hP : P.Valid k) (g : Adj P.s.L P.p x y) :
    Hit P y i :=
  let ⟨_, _, a, e⟩ := h
  let ⟨_, b, _⟩ := a.slide hP g
  ⟨_, _, b, e⟩

lemma Allow.adj (h : Allow P x ν v) (hP : P.Valid k) (g : Adj P.s.L P.p x y) :
    Allow P y ν v :=
  inductionOn (motive := Allow P y) h
    (fun _ hv => of_price hv)
    (fun _ _ a =>
      let ⟨_, b, hb⟩ := a.slide hP g
      b.allow.offset hb.sub_symm)
    (fun g g' => g.add g')

omit [Theory] in
lemma Allow.exists_hit (h : Allow P x ν v) (hn : ν ≠ 0) :
    ∃ i, Hit P x i := by
  by_contra! g
  exact hn (((iff_of_no_hit g).mp h).1)

lemma Allow.zero_of_low (h : Allow P x ν v) (hP : P.Valid k) (hl : Price (-P.p) v) :
    ν = 0 := by
  have g : Allow P x ν (view P.s.L P.p x 0) :=
    h.offset (by rw [view_zero, zero_sub]; exact hl.neg)
  rcases g.collapse hP .zero with h'|⟨_, a, _⟩
  · exact h'.1
  · exact (a.not_low hP (by rw [view_zero]; exact .zero)).elim

lemma Allow.eq_of_low {μ : Phase} {w : View} (h : Allow P x ν v) (g : Allow P x μ w)
    (hP : P.Valid k) (hl : Price (-P.p) (v-w)) : ν = μ :=
  sub_eq_zero.mp ((h.sub g).zero_of_low hP hl)

lemma Allow.null_zero (h : Allow P x 0 (view P.s.L P.p x ξ))
    (hP : P.Valid k) (hn : Null x ξ) :
    Price (-P.p) (view P.s.L P.p x ξ) := by
  rcases h.collapse hP hn with g|⟨_, a, e⟩
  · exact g.2
  · exact (a.active.charge_ne_zero e).elim

lemma Hit.refine_rim (h : Hit P x i) (hP : P.Valid k) (hQ : Q.Valid k')
    (f : Q.Refines P) (hx : Rim P.s.L P.p x) : Rim Q.s.L Q.p x := by
  obtain ⟨_, _, a, _⟩ := h
  have hw := Theory.width_rim hP hQ a (f.atom a) hx
  obtain ⟨_, hm⟩ := hP.width.exactAt (mid x)
  rw [rim_iff hm] at hx
  rwa [f.tier, rim_iff (hm.div_exact_zero_iff.mp hw)]

lemma Allow.travel (h : Allow P x ν (view P.s.L P.p x ξ))
    (hP : P.Valid k) (t : Travel x ξ y η) :
    Allow P y ν (view P.s.L P.p y η) := by
  rcases h.collapse hP t.left with ⟨rfl, hl⟩|⟨_, a, rfl⟩
  · exact of_price (t.price_view hP.width hP.pos hl)
  · exact (a.travel t).allow

omit [Theory] in
lemma Allow.refine (h : Allow P x ν (view P.s.L P.p x ξ)) (ht : Tan x ξ)
    (hP : P.Valid k) (hQ : Q.Valid k') (f : Q.Refines P)
    (hr : Rim P.s.L P.p x → Rim Q.s.L Q.p x) :
    Allow Q x ν (view Q.s.L Q.p x ξ) := by
  obtain ⟨ι, S, r, η, ha, hν, hv⟩ := h
  refine ⟨ι, S, r, η, fun j hj => f.atom (ha j hj), hν, ?_⟩
  rw [← view_sub] at hv ⊢
  have hh := ht.sub (Tan.sum (fun j hj => (ha j hj).null.tan))
  exact ((f.finer hP hQ).price_view hP.pos hh hr hv).mono (by rw [f.tier])

end Rays

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
