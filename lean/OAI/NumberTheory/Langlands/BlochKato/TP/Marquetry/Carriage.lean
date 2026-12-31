module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Gap
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Bandstand
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Node.Handle.Arpeggio
import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Play

/-! Edge arithmetic band certification. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry

section Reflection
/-! Between slots related by a cap-tail bijection, shaving at the cap place
detects the same kernel on sections. -/

open FIN CMP Studio
open scoped NNReal

open Filter

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

open Bench Local Function

variable {R : Type} [Ring R] {N M : Node K R}
  {d e : Holes}

private def comes (N : Node K R) (n : ℕ) (k : d ≤ e) (z : (N.Γ d).X n) : Prop :=
  ∃ v, (N.up k).Γ.f n v = z

private theorem comes_fits (k : d ≤ e) {a : Beam N d M d} {b : Beam N e M e}
    (h : b.Fits a) (n : ℕ) (z) : comes N n k z → comes M n k (a.Γ.f n z) := by
  rintro ⟨v,rfl⟩
  have w := congrArg (fun f => f.Γ.f n v) (h k k)
  exact ⟨b.Γ.f n v,w⟩

private abbrev spot (N : Node K R) (n : ℕ) (u : Tuner) (x : ℕ) (d : Holes) :=
  ((N.eval d u x).f n).cycles 0

private theorem spotted (n : ℕ) (u : Tuner) (x : ℕ)
    (a : Beam N d M e) (z) :
    (a.tail u x).f n (spot N n u x d z) =
      spot M n u x e (a.Γ.f n z) := by
  have w := congrArg (fun f => (f.f n).cycles 0 z) (a.eval u x)
  exact w


omit [Fact p.Prime] in
private theorem reflect {S} (m : N.Handle p S) (n : ℕ) (u : Tuner)
    (k : d ≤ e) {t} (ht : 0 ≤ t)
    (single : e - d = Finsupp.single u.v (t * u.gain))
    (a : ∀ j, Beam N j M j) (fits : (a e).Fits (a d))
    (bij : ∀ j, Bijective (((a j).tail u N.x).f n))
    (z) (hz : comes M n k ((a d).Γ.f n z)) :
    comes N n k z := by
  obtain ⟨v,hv⟩ := hz
  obtain ⟨y,hy⟩ := (bij e).2 (spot M n u N.x e v)
  have up : ((N.up k).tail u N.x).f n y = spot N n u N.x d z := by
    apply (bij d).1
    rw [spotted, ← hv, ← spotted, ← hy]
    have w := congrArg (fun b => b.f n y) (fits.tail u N.x k k)
    exact w.symm
  have val : e u.v - d u.v = t * u.gain := by
    rw [← Finsupp.sub_apply, single, Finsupp.single_eq_same]
  have small := (((m.cap_short k u n ht val).exact_cycles 0)
    (spot N n u N.x d z)).mpr ⟨y, up⟩
  exact (((m.slot_short k u ht single n).exact_cycles 0) z).mp small


variable {Q : Bench A p I} {ok} (g : Q.Cool ok)
  (n : ℕ) (w : VPlace) (t : ℝ≥0)

/-- Clear entry on arch tails (away from the coefficient modification). -/
def ClearTail (Q : Bench A p I) (n : ℕ) : Prop :=
  ∀ e j, Bijective (((Q.enter e j).tail (.pure arch) e.x).f n)

include g in
private theorem root_shave (bij : ClearTail Q n)
    (e : Edge Q.J) (z)
    (hz : comes (Q.y e) n Q.wide_le_stake
      ((Q.enter e _).Γ.f n ((Q.leftX e (Q.wide w t)).Γ.f n z))) :
    comes (Q.vx e.x) n Q.wide_le_stake z := by
  let u : Tuner := .pure arch
  have pos : 0 ≤ (Q.D : ℝ) + t := add_nonneg Q.D.2 t.2
  have k : Q.wide w t ≤ Q.stake w t := Q.wide_le_stake
  have eq : Q.stake w t - Q.wide w t = Finsupp.single u.v ((Q.D+t : ℝ)*u.gain) := by
    change Q.cold - _ - (Q.cold - _ - _ - _) =
      Finsupp.single arch ((_+_) * 1)
    rw [mul_one,Finsupp.single_add]
    abel
  have hc := reflect (g.held.xx e) n u k pos eq (Q.enter e)
    (Q.fits_enter e _ _) (bij e) _ hz
  have hp := comes_fits k ((g.atC e).fits _ _) n _ hc
  apply reflect (g.held.vx e.x) n u k pos eq (Q.betaCrop e).beam
    ((Q.betaCrop e).fits _ _) (fun _ => g.clear_beta e _ _ _)

  have eqa : ((g.atC e).beam (Q.wide w t)).comp (Q.leftX e _) =
      (Q.betaCrop e).beam (Q.wide w t) := Q.crop_cast (g.atC e) _
  rw [← eqa]
  exact hp

include g in
private theorem leg_shave (hne : w ≠ arch)
    (e : Edge Q.J) (z)
    (hz : comes (Q.y e) n (Q.wide_le_stake (w := w))
      (((Q.y e).up (Q.wide_le_hot (h := t))).Γ.f n z)) :
    z = 0 := by
  obtain ⟨v,hv⟩ := hz
  have m := g.held.y e
  have cart := Quad.cart m (Quad.cross_frozen Q.toRoute hne t)
  obtain ⟨x,hx,_⟩ := (cart n).glue (b := z.val) (c := v.val)
    (congrArg Subtype.val hv.symm)
  have k : Q.hot t ≤ Q.cold := Q.hot_le_cold
  have zero := m.Γzero (g.frost.y e) n ⟨x,cycleLift _ (m.up_inj k n) 0 z hx⟩
  have hy := (congrArg (((Q.y e).up k).Γ.f n) zero).trans (map_zero _)
  exact Eq.trans (Subtype.ext hx.symm) hy

end Reflection

open FIN CMP Studio
open scoped NNReal

open Layer Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]


namespace Gallery

variable {Y : Yard A p I} {T : Tablet K A.E.R} (g : Gallery Y T)

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  (D : ℝ≥0) {e : Edge Y.J} (r : Y.Neat e)
  (w : VPlace) (hne : w ≠ arch) (n : ℕ)
  (stock : g.Stock) (elite : (g.F.F n).Elite)

include stock elite

include hne in
private theorem carries {d d'} (h : g.Onward r n d d') :
    ∀ᶠ s in atTop, Carries (g.veneer n) (T.j n) (Y.r D) w s e d d' := by
  filter_upwards [
    g.legs r n D stock hne e.y (.inr rfl) wood d,
    g.legs r n D stock hne e.x (.inl rfl) crown d'
  ] with s A B u hu
  obtain ⟨z,hz⟩ := A.back u hu
  obtain ⟨v,hv,hy⟩ := B.forward (((Y.q D).travel e d d').Γ.f n z)
  have p := g.zero r n stock elite e.x crown d' _ _
    (fun σ => ((hz.slice _).travel D h).sub (hy.slice _))
  exact ⟨_,hv,p.mp (sub_self _)⟩

private theorem pale (d : Holes) {z u}
    (h : g.Saw r n e.x crown d (Y.splint e r).full z u) :
    Pale (g.veneer n) (T.j n) (Y.r D) e u ↔ z = 0 := by
  have p := g.zero r n stock elite e.x crown d (fun _ => u) z (fun _ => h.slice _)
  exact p.symm

include hne in
theorem carriage {ok} (cool : (Y.q D).Cool ok) (bij : ClearTail (Y.q D) n)
    (t t' : ℝ≥0)
    (wide : g.Onward r n ((Y.r D).wide w t) ((Y.r D).wide w t'))
    (hot : g.Onward r n ((Y.r D).hot t) ((Y.r D).hot t'))
    (stake : g.Onward r n ((Y.r D).stake w t) ((Y.r D).stake w t')) :
    ∀ᶠ s in atTop, Carriage (g.veneer n) (T.j n) (Y.r D) w t t' s e := by
  filter_upwards [
    g.carries D r w hne n stock elite wide,
    g.carries D r w hne n stock elite hot,
    g.carries D r w hne n stock elite stake,
    g.legs r n D stock hne e.x (.inl rfl) crown ((Y.r D).hot t'),
    g.legs r n D stock hne e.x (.inl rfl) crown ((Y.r D).stake w t')
  ] with s a b c l k
  have wi : (Y.r D).wide w t' ≤ (Y.r D).stake w t' := (Y.r D).wide_le_stake
  have ho : (Y.r D).wide w t' ≤ (Y.r D).hot t' := (Y.r D).wide_le_hot
  refine ⟨a,b,c,?_,?_⟩

  · intro u v
    rw [← g.pen_range n e.x, ← g.pen_range n e.x]
    rintro ⟨z,rfl⟩ hv hp
    obtain ⟨y,hy⟩ := k.back v hv
    have hx := (g.left r n D ((Y.r D).wide w t') z).enter D stock
    have h := (g.pale D r n stock elite _ (hx.sub (hy.up wi))).mp hp
    obtain ⟨x,hx⟩ := root_shave cool n w t' bij e z ⟨y,(sub_eq_zero.mp h).symm⟩
    subst z
    exact ⟨x,(g.pen_up n e.x wood wi x).symm⟩
  · intro u v hu hv hp
    obtain ⟨x,hx⟩ := l.back u hu
    obtain ⟨y,hy⟩ := k.back v hv
    have h := (g.pale D r n stock elite _ ((hx.up ho).sub (hy.up wi))).mp hp
    exact (g.pale D r n stock elite _ hx).mpr
      (leg_shave cool n w t' hne e x ⟨y,(sub_eq_zero.mp h).symm⟩)

end Gallery

end OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry
