module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Turn.Toll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Match
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.Meet
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.Match.Fee

/-!
# Abstract twisted boxes by collection of toll tests

Given Scene statistics and the literal hypotheses `Sources`, read boxes in
the target lattice as matches; prove compatibility including anchors and
most twist laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Turn

open Filter MPoly Twist
open scoped Topology

/-- One input board. -/
structure Fielding (μ L : Type) [CompleteLattice L] where
  u : Ultrafilter ℕ
  m : Pin
  a : μ → ℝ
  c : ℝ
  C : Cartridge μ L

namespace Fielding

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable (B : Fielding μ L)

structure Works : Prop where
  hu : (B.u : Filter ℕ) ≤ atTop
  hc : 0 ≤ B.c
  tells : B.C.Tells B.u (Pin.width B.m) B.a B.c
  sources : Sources μ B.u

abbrev fits := Fit B.m B.a
abbrev Gates := Booth B.u B.m B.a

def gate (p : Base μ) (t : Tw μ) (S : B.Gates) : L :=
  (B.C.eval S.1.dial).ge (S.1.level p t)

/-- Box cut out by all pricing tests. -/
def cut (p : Base μ) (t : Tw μ) : L :=
  ⨅ S : B.Gates, B.gate p t S

lemma cut_le (p : Base μ) (t : Tw μ) (S : B.Gates) :
    B.cut p t ≤ B.gate p t S :=
  iInf_le _ S

namespace Works

variable [Finite μ] [SceneAPI]
variable {B} (h : B.Works)
variable {p q : Base μ} {t v : Tw μ}

include h

lemma read (hf : B.fits p t) :
    B.C.Match B.u B.m B.a B.c (B.cut p t) (parcel B.u p t) := by
  apply B.C.match_tests _ _ h.hu h.hc
  · exact Eventually.of_forall fun _ => Legal.times h.hu (legal_book h.hu ..) _
  · filter_upwards [h.sources.paid p t] with F hF
    exact hF.trans ((bare_mono hf.cost).trans_eq (bare_root ..))
  · exact fun S => S.property hf
  · exact h.sources.reversal B.m B.a hf

lemma transfer (hp : B.fits p t) (hq : B.fits q v)
    (H : ∀ᶠ F in atTop, parcel B.u p t F ≤ parcel B.u q v F) :
    B.cut p t ≤ B.cut q v :=
  (h.read hp).le_of (h.read hq) h.hu h.hc h.tells H

lemma mono (hp : B.fits p t) (hq : B.fits q t) (hpq : p ≤ q) :
    B.cut p t ≤ B.cut q t :=
  h.transfer hp hq (Eventually.of_forall fun _ => parcel_mono hpq)

lemma inf (hp : B.fits p t) (hq : B.fits q t) :
    B.cut (p ⊓ q) t = B.cut p t ⊓ B.cut q t := by
  have hf : B.fits (p ⊓ q) t :=
    (add_le_add inf_le_left le_rfl).trans hp
  apply le_antisymm (le_inf (h.mono hf hp inf_le_left) (h.mono hf hq inf_le_right))
  exact ((h.read hp).inf (h.read hq) h.hu h.hc).le_of (h.read hf)
    h.hu h.hc h.tells (Eventually.of_forall fun _ => parcel_inf.ge)

lemma paid (hp : B.fits p t) :
    B.cut p t ≤ B.cut (p + cost t) 0 := by
  apply h.transfer hp (fit_zero.mpr hp.cost)
  simp_rw [parcel_zero]
  exact h.sources.paid p t

lemma rank (hp : B.fits p t) :
    rk (B.cut p t) = B.c * (bandVol p.2 * max (Pin.width p.1) 0) := by
  refine tendsto_nhds_unique ((h.read hp).rank_limit h.hu h.hc h.tells)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [p.1.eventually_galois] with F hF
  rw [parcel, bare,rate_times h.hu F (twist_ne _ _) (legal_book h.hu),rate_book h.hu hF,breadth_hi hp.lo]

lemma anchor (hp : B.fits p t) {k : L} {A : Anch} (z : A)
    (hk : B.C.TellsAt B.u (Pin.width B.m) B.a B.c k (-A.width z)) :
    rk (B.cut p t ⊓ k) = B.c * vol (p.attach z) := by
  rw [show rk (B.cut p t ⊓ k) = rk (B.cut p t) - gap (B.cut p t) k from
    (sub_sub_cancel ..).symm, h.rank hp]
  have eq :
      gap (B.cut p t) k = B.c * debit (-A.width z) p.1 (lo p) (hi p) :=
    (h.read hp).gap_anchor h.hu h.hc hk (twist_regular h.hu t)
  have alg : max (Pin.width p.1) 0 - min (-A.width z) (max (Pin.width p.1) 0) =
      max (Pin.width p.1 + A.width z) 0 := by
    have := A.width_nonpos z
    simp only [max_def,min_def]
    split_ifs <;> linarith
  rw [eq,debit,breadth_hi hp.lo,← mul_sub,← mul_sub,alg,mul_comm (bandVol _)]
  rfl

lemma pin {x : Pin} (hx : x < B.m) :
    B.cut (root x B.a) 0 = (B.C.pin (B.m - x)).ge 1 := by
  have hp : B.fits (root x B.a) 0 := fit_zero.mpr ⟨hx.le,le_rfl⟩
  have hy := sub_pos.mpr hx
  have hm : B.C.Match B.u B.m B.a B.c ((B.C.pin (B.m - x)).ge 1)
      (parcel B.u (root x B.a) 0) := by
    rw [show B.C.pin (B.m - x) = B.C.eval (.pin (B.m - x)) by simp [Cartridge.eval]]
    apply (Cartridge.match_level h.hu).congr
    refine Eventually.of_forall fun F => ?_
    dsimp only
    rw [Dial.lit_pin hy,parcel_zero,bare_root]
    simp [tuck]
  exact le_antisymm ((h.read hp).le_of hm h.hu h.hc h.tells (Eventually.of_forall fun _ => le_rfl))
    (hm.le_of (h.read hp) h.hu h.hc h.tells (Eventually.of_forall fun _ => le_rfl))

/-- Strip a twist for literal comparison. -/
lemma unweave (hp : B.fits p (t + v)) (hq : B.fits q t)
    (H : ∀ᶠ F in atTop, parcel B.u p v F ≤ bare B.u q F) :
    B.cut p (t + v) ≤ B.cut q t := by
  apply h.transfer hp hq
  filter_upwards [H] with F hF
  rw [parcel,twist_add,times_mul]
  exact times_mono _ hF

lemma drop {f : Poly μ} {r : ℚ} (hf : Good f) (hr : 0 ≤ r)
    (hp : B.fits p (t + atom f r)) (hq : B.fits (p + charge f r) t) :
    B.cut p (t + atom f r) ≤ B.cut (p + charge f r) t := by
  apply h.unweave hp hq
  simpa only [cost,atom_eq hf hr,Multiset.map_singleton,Multiset.sum_singleton] using
    h.sources.paid p (atom f r)

lemma rewriteTwist {v' : Tw μ}
    (hp : B.fits p (t+v)) (hq : B.fits p (t+v'))
    (hv : twist B.u v = twist B.u v') :
    B.cut p (t+v) ≤ B.cut p (t+v') :=
  h.transfer hp hq (Eventually.of_forall fun F => by rw [parcel,parcel,twist_add,twist_add,hv])

lemma edge (i : μ) {c : K} (hc : c = 0 ∨ c = 1)
    {f : Poly μ} (hf : Good f) (hn : plug i c f ≠ 0)
    {r d : ℚ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (len : (p.2 i).1 + (p.2 i).2 = d) (same : (q.2 i).2 = (p.2 i).2)
    (hp : B.fits p (atom f r)) (hq : B.fits q (atom (MvPolynomial.X i - MvPolynomial.C c) d)) :
    B.cut p (atom f r) ⊓ B.cut q (atom (MvPolynomial.X i - MvPolynomial.C c) d) ≤ ⊥ := by
  apply ((h.read hp).inf (h.read hq) h.hu h.hc).le_of (Cartridge.match_bot h.hu) h.hu h.hc h.tells
  exact (h.sources.edge i hc hf hn hr hd hp.lo len same).mono fun _ h => h.le

end Works
end Fielding

end Turn
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
