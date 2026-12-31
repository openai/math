module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bench.Station
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Acute
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Cadenza

/-! Passing the hearing test by entry line reflection. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Function Studio Local CMP
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ}

namespace Beam
variable {N M : Node K R} {T U} (h : N.Handle p T) (k : M.Handle p U)
 {i j s t c : Holes} (a : i ≤ j) (b : s ≤ t) (α : i ≤ c) (β : s ≤ c)
 (f : Beam N c M c) (g : Beam N i M s) (u : Tuner) {D : ℝ}

include h
lemma regain (ai : c u.v = i u.v) (aj : j u.v - i u.v = D)
    {x} (eq : N.x = x) (y) :
    ((N.up α).tail u x).L p y ∈ LinearMap.range (((N.up a).tail u x).L p) ↔
    y ∈ N.fog p c u x D := by
  subst x
  rw [← h.fog_eq_up u a aj]
  have z := h.fog_up (u:=u) α (s:=D)
    (aj ▸ sub_nonneg.mpr (a u.v)) y
  rw [ai, sub_self, add_zero] at z
  exact z

include k
lemma hear (eq : M.x = N.x) (ai : c u.v = i u.v) (aj : j u.v - i u.v = D)
    (bs : c u.v = s u.v) (bt : t u.v - s u.v = D)
    (fit : (M.up β).comp f = g.comp (N.up α))
    (reflect : ∀ y, (f.tail u N.x).L p y ∈ M.fog p c u N.x D →
      y ∈ N.fog p c u N.x D) : Hear p a b g u := by

  intro y
  obtain ⟨z,rfl⟩ := (Tower.Hom.L_bijective _ _ (h.tail_off α u ai)).2 y
  change (g.tail u N.x).L p _ ∈ LinearMap.range (((M.up b).tail u N.x).L p) →
    _ ∈ LinearMap.range (((N.up a).tail u N.x).L p)
  rw [← squareL p u _ fit, regain h a α u ai aj rfl, regain k b β u bs bt eq]
  exact reflect z

end Beam
variable {A : Stage K} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {Q : Bench A p I} {ok : Holes → Holes → Prop}

open scoped NNReal

namespace Bench



def instant (Q : Bench A p I) (e : Edge Q.J) (i) :=
  (Q.enter e i).comp (Q.leftX e i)

def strike (Q : Bench A p I) (e : Edge Q.J) {i s : Holes} (l : s ≤ i) :=
  ((Q.y e).up l).comp (Q.instant e i)

def pitch (Q : Bench A p I) (e : Edge Q.J) (h : ℝ≥0) :=
  Q.strike e (Q.hot_le_day (h:=h))

def dart (Q : Bench A p I) (e : Edge Q.J) (i s) :=
  (Q.travel e i s).comp (Q.rightX e i)


lemma fits_instant (Q : Bench A p I) (e : Edge Q.J) (j i) :
    (Q.instant e j).Fits (Q.instant e i) :=
  fun a b => ((Q.fits_enter e _ _).comp (Q.fits_leftX e _ _) a) a b

lemma fits_strike (Q : Bench A p I) (e : Edge Q.J) {j i s t : Holes}
    (l : t ≤ j) (k : s ≤ i) : (Q.strike e l).Fits (Q.strike e k) :=
  fun a b => ((Beam.fits_up _ l k).comp (Q.fits_instant e _ _) a) a b

lemma strike_self (Q : Bench A p I) (e : Edge Q.J) (j) :
    Q.strike e (le_refl j) = Q.instant e j := by
  rw [strike,Node.up_refl,Beam.id_comp]

lemma instant_strike (Q : Bench A p I) (e : Edge Q.J) (j)
    {i s : Holes} (k : s ≤ i) : (Q.instant e j).Fits (Q.strike e k) := by
  rw [← Q.strike_self]; exact Q.fits_strike e _ k

lemma Rig.fits_dart (g : Q.Rig ok) (e : Edge Q.J)
    {i s j t} (hi : ok i s) (hj : ok j t) :
    (Q.dart e i s).Fits (Q.dart e j t) :=
  fun a b => ((g.fits e hi hj).comp (Q.fits_rightX e _ _) a) a b

def Ringing (Q : Bench A p I) (v : Q.Places) : Prop :=
  ∀ (e : Edge Q.J) (z), Q.entry v e z ∈ Q.line v _ 1 → z ∈ Q.line v _ 1


variable {v : Q.Places}

lemma ClearAir.ringing (w : Q.ClearAir v) (g : Q.Cool ok) : Q.Ringing v := by
  intro e z hz
  have bij (d) := Tower.Hom.L_bijective p _ (w.entry e d)
  obtain ⟨y,hy,r⟩ := g.lift_fog (g.toRig.held.xx e) (g.toRig.held.y e)
    (fun d => (bij d).2) 1 hz
  rwa [← (bij Q.cold).1 r]

lemma Ringing.echo (w : Q.Ringing v) (g : Q.Cool ok) (e : Edge Q.J) (z)
    (hz : ((Q.instant e Q.cold).tail v.u e.x).L p z ∈ Q.line v (Q.y e) 1) :
    z ∈ Q.line v (Q.vx e.x) 1 := by
  rw [instant, Beam.tail_comp, Tower.Hom.comp_L, LinearMap.comp_apply] at hz
  have xx := w e _ hz
  apply (g.beta_line v e 1 z).mp
  have leg :
      (((g.atC e).beam Q.cold).tail v.u e.x).L p
        (((Q.leftX e Q.cold).tail v.u e.x).L p z) = Q.beta v e z :=
    Beam.twoL p v.u e.x (Q.crop_cast (g.atC e) Q.cold) z
  rw [← leg]
  exact ((g.atC e).beam Q.cold).fog xx



variable (Q)

lemma doubleCold {v : VPlace} (hv : v ∈ Q.S) :
    Q.twice.cold v - Q.cold v = (1 : ℕ) * (Q.D : ℝ) := by
  rw [Q.twice.cold_eq hv, Q.cold_eq hv]
  change (↑(2*Q.D : ℝ≥0) : ℝ) - _ = _
  push_cast; ring

lemma doubleDay (ha : arch ∈ Q.S) (v : VPlace) [DecidableEq VPlace] :
    Q.twice.day v - Q.day v = if v ∈ Q.S.erase arch then (Q.D : ℝ) else 0 := by
  by_cases h : v = arch
  · subst v; simp [Route.day,Q.cold_eq ha,Q.twice.cold_eq ha]
  rw [Q.twice.day_ne h, Q.day_ne h]
  simp only [Finset.mem_erase,ne_eq,h,not_false_eq_true,true_and]
  split
  · rename_i hv; simpa using Q.doubleCold hv
  · rename_i hv
    simp [Route.cold,blanket_apply, hv, show v ∉ Q.twice.S from hv]

variable {Q}
namespace Rig
variable (g : Q.Rig ok)

include g
lemma dDay : Q.day ≤ Q.twice.day := by
  classical
  intro v
  rw [← sub_nonneg,Q.doubleDay g.infinity]
  split <;> simp

lemma dHot (h) : Q.hot h ≤ Q.twice.hot h :=
  sub_le_sub_right g.dDay _

end Rig


structure IntervalPitch (Q : Bench A p I) (ok : Holes → Holes → Prop) (h : ℝ≥0) : Prop where
  g : Q.Cool ok
  two : Q.twice.Cool ok
  ringing (v : Q.Places) : Q.Ringing v
  fee : ok Q.day (Q.twice.hot h)
  low : Q.Color (Q.hot h) 1
  high : Q.twice.Color (Q.twice.hot h) 1

namespace IntervalPitch
variable {h : ℝ≥0} (c : Q.IntervalPitch ok h)
include c

lemma hears (e : Edge Q.J) (hv : v.u.v ≠ arch) :
    Beam.Hear p c.g.toRig.dDay (c.g.toRig.dHot h) (Q.pitch e h) v.u := by
  have held := c.g.toRig.held
  exact Beam.hear (held.vx e.x) (held.y e) _ _
    Q.day_le_cold Q.hot_le_cold (Q.instant e Q.cold) _ _
    rfl (Q.day_ne hv).symm (by rw [Q.twice.day_ne hv,Q.day_ne hv,Q.doubleCold v.mem])
    (Q.hot_ne hv).symm (by rw [Q.twice.hot_ne hv,Q.hot_ne hv,Q.doubleCold v.mem])
    (Q.instant_strike e _ Q.hot_le_day _ _) ((c.ringing v).echo c.g e)


open Octave

lemma joint (e : Edge Q.J) (x : H p ((Q.vx e.x).slot Q.twice.day))
    (hx : hh p ((Q.vx e.x).up c.g.toRig.dDay).slot x = 0)
    (fx : hh p (Q.twice.pitch e h).slot x = 0) : x = 0 := by
  classical
  have held := c.g.toRig.held
  refine Beam.joint (held.vx e.x) (held.y e) _ (c.g.toRig.dHot h)
    (Q.strike e Q.twice.hot_le_day) (Q.pitch e h)
    (Q.fits_strike e _ Q.hot_le_day) rfl
    (c.g.day.vx e.x) (c.two.day.vx e.x)
    (c.low.y e) (c.high.y e) (Q.S.erase arch) ?_ ?_ x hx fx
  · intro v ne
    by_contra n
    have w := Q.doubleDay c.g.infinity v
    rw [ite_eq_right n] at w
    exact ne (sub_eq_zero.mp w)
  · intro v hv
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
    let u := (Mode.places p Q.S).symm ⟨v,mem⟩
    have r : u.u.v = v := standard_place p v
    exact ⟨u.u,r,c.hears e (r ▸ ne)⟩

end IntervalPitch
end Bench

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
