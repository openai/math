module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Twist
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.GoodBasic
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Tight
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice

/-!
# Liftability under twists and subquotients

The two variable hypotheses of `Liftable` concerning actor
behavior — edge purity and rationality — both persist under
twists and regular invariant subquotients. Consequently
`LiftService` gives full robustness, by induction.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op

open AG Sheet CategoryTheory

variable {C : Sheet} {W V : C.Ob} {S : Shell C}
variable {F G : S.F}

section
variable {k : Type} [Field k] [C.Linear k] {X Y : Space k} {P : Op W X}
variable {c : Chart S ℝ} {f : C.Arr}
variable {π : X ⟶ Y} {e : P.Edge π} {b : P.A →ₐ[k] V.End}

theorem Pure.of_mono (h : P.Pure c F e) (hc : c.Law)
    (i : Intertwines b P.act f) (hf : c.Tight G F f) (m : f.Mono) :
    (P.withAct b).Pure c G e := by
  intro a
  apply (hf.integral_post hc m _).mp
  · rw [i.comm]
    exact (h a).comp hc hf.toIntegral
  · simpa using i.on.src.symm.trans hf.on.src

theorem Pure.of_epi (h : P.Pure c F e) (hc : c.Law)
    (i : Intertwines P.act b f) (hf : c.Tight F G f) (ef : f.Epi) :
    (P.withAct b).Pure c G e := by
  intro a
  apply (hf.integral_pre hc ef _).mp
  · rw [← i.comm]
    exact hf.toIntegral.comp hc (h a)
  · simpa using i.on.tgt.symm.trans hf.on.tgt

theorem Rational.of_mono (h : P.Rational c F) (hc : c.Law)
    (i : Intertwines b P.act f) (hf : c.Rational G F f) (m : f.Mono) :
    (P.withAct b).Rational c G := by
  intro a
  apply (hf.rational_post hc m _).mp
  · rw [i.comm]
    exact (h a).comp hc hf
  · simpa using i.on.src.symm.trans hf.on.src

theorem Rational.of_epi (h : P.Rational c F) (hc : c.Law)
    (i : Intertwines P.act b f) (hf : c.Rational F G f) (ef : f.Epi) :
    (P.withAct b).Rational c G := by
  intro a
  apply (hf.rational_pre hc ef _).mp
  · rw [← i.comm]
    exact hf.comp hc (h a)
  · simpa using i.on.tgt.symm.trans hf.on.tgt

variable [C.Ab] {q : S.Shapes}

/-- Purity persists along the whole reach class. -/
theorem Pure.reach (h : P.Pure c F e) (hr : P.Robust c q F)
    (r : P.Reach c q F b G) : (P.withAct b).Pure c G e := by
  induction r with
  | refl => exact h
  | twist r hu ih => exact ih.twist (hr r).1 hu
  | sub r hu i ih =>
    have t := hr.good.full.incl hu
    rw [(hr r).1.eta] at t
    exact ih.of_mono hr.good.law i t (Ob.mono_incl ..)
  | quot r hu i ih =>
    have t := hr.good.full.proj hu
    rw [(hr r).1.eta] at t
    exact ih.of_epi hr.good.law i t (Ob.epi_proj ..)
  | domain r m hu i ih =>
    exact ih.of_mono hr.good.law i
      (hr.good.full.domain hr.good.law m (i.on.tgt.trans (hr r).1.eta.symm) hu) m
  | range r ef hu i ih =>
    exact ih.of_epi hr.good.law i
      (hr.good.full.range hr.good.law ef (i.on.src.trans (hr r).1.eta.symm) hu) ef

theorem Pure.sub (h : P.Pure c F e) (hr : P.Robust c q F)
    {U} (r : c.Reg F U) (s : P.Stable U) :
    (P.sub s).Pure c (q.sub F U) e :=
  h.reach hr (.sub .refl r (P.intertwines_sub s))

theorem Pure.quot (h : P.Pure c F e) (hr : P.Robust c q F)
    {U} (r : c.Reg F U) (s : P.Stable U) :
    (P.quot s).Pure c (q.quot F U) e :=
  h.reach hr (.quot .refl r (P.intertwines_quot s))

end

namespace Liftable

open C11EC

variable [C.Linear KB] {I : Type} [Fintype I] [DecidableEq I]
variable {P : Op W (mp I)} [C.Ab] {q : S.Shapes}
variable {c : (I → ℝ) → Chart S ℝ}
variable {b : P.A →ₐ[KB] V.End} {f : C.Arr}

private theorem transfer (h : P.Liftable c q F) (ok : S.Ok G) (eta : S.η G = V)
    (hr : ∀ z, (P.withAct b).Rational (c z) G)
    (hp : ∀ (z) {d} (e : P.Edge (row 0 d)),
      P.Pure (c z) F e → (P.withAct b).Pure (c z) G e) :
    (P.withAct b).Liftable c q G := by
  have dir {d} : P.Directed c F d → (P.withAct b).Directed c G d :=
    fun ⟨e,f,g⟩ => ⟨e,f, fun z hz => hp _ e (g z hz)⟩
  exact { h with
    ok, eta, rational := hr, axes := fun i => dir (h.axes i)
    shears := fun i => (h.shears i).imp fun _ a => ⟨a.1, dir a.2.1, dir a.2.2⟩ }

theorem of_mono (h : P.Liftable c q F)
    (i : Intertwines b P.act f) (m : f.Mono) (t : ∀ z, (c z).Tight G F f) :
    (P.withAct b).Liftable c q G :=
  h.transfer (t 0).ok_src ((t 0).on.src.symm.trans i.on.src)
    (fun z => (h.rational z).of_mono (h.law z) i (t z).toRational m)
    (fun z _ _ hp => hp.of_mono (h.law z) i (t z) m)

theorem of_epi (h : P.Liftable c q F)
    (i : Intertwines P.act b f) (ef : f.Epi) (t : ∀ z, (c z).Tight F G f) :
    (P.withAct b).Liftable c q G :=
  h.transfer (t 0).ok_tgt ((t 0).on.tgt.symm.trans i.on.tgt)
    (fun z => (h.rational z).of_epi (h.law z) i (t z).toRational ef)
    (fun z _ _ hp => hp.of_epi (h.law z) i (t z) ef)

variable [LiftService] [C.Length] [C.Ranked] [Nonempty I]

theorem twist (h : P.Liftable c q F) {L u} (hu : P.LFrame L u) :
    P.Liftable c q (P.objL q F L u) := by
  have g := LiftService.good h
  exact h.transfer (b := P.act) ((g 0).ok_objL hu) (g 0).eta_objL
    (fun z => (h.rational z).twist (g z) hu)
    (fun z _ _ hp => hp.twist (g z) hu)

theorem reach (h : P.Liftable c q F) {z} (r : P.Reach (c z) q F b G) :
    (P.withAct b).Liftable c q G := by
  induction r with
  | refl => exact h
  | twist _ hu ih => exact ih.twist hu
  | sub _ hu i ih =>
    refine ih.of_mono i (Ob.mono_incl ..) (fun z => ?_)
    have t := (h.full z).incl (h.reg hu)
    rw [ih.eta] at t
    exact t
  | quot _ hu i ih =>
    refine ih.of_epi i (Ob.epi_proj ..) (fun z => ?_)
    have t := (h.full z).proj (h.reg hu)
    rw [ih.eta] at t
    exact t
  | domain _ m hu i ih =>
    exact ih.of_mono i m fun z =>
      (h.full z).domain (h.law z) m (i.on.tgt.trans ih.eta.symm) (h.reg hu)
  | range _ ef hu i ih =>
    exact ih.of_epi i ef fun z =>
      (h.full z).range (h.law z) ef (i.on.src.trans ih.eta.symm) (h.reg hu)

theorem robust (h : P.Liftable c q F) (z) : P.Robust (c z) q F := by
  intro V b G r
  exact ⟨LiftService.good (h.reach r) z, (h.reach r).rational z⟩

end Liftable
end OAI.NumberTheory.BSD.RADCOM.C11.Op
