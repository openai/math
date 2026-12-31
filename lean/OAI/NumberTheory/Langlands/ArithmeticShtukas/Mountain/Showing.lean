module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Rights
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Door
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Showings

Turn release + source/sync + Door into the sweep cable, at maximum
choice-flexibility. For checking Door one may pass between task labels
by expanded-workspace agreement, a station input here.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
open LatticeModifications Cache Sweep _root_.CategoryTheory DG UpperHalfPlane

namespace Gift

variable {M : Type} {X Y Z : Dial} {e : X.C ⟶ Z.C}

lemma miss_cut (d : X.Shows Z e 1)
    (r : Nick M X.C X.C) (v : X.C.Obj) (mask : M) (z : ℍ) (p : ℝ) :
    miss (X.price z) p ((press r mask).app v) =
      miss (Z.price z) p ((press (cut r e) mask).app v) := by
  change miss (X.price z) p ((r.eval v).cash mask) =
    miss (Z.price z) p (((r.post e.rep).eval v).cash mask)
  rw [r.eval_post]
  exact (miss_display (DMap.shows_one.mp (d z)) p _).symm

lemma miss_eq (d : X.Shows Z e 1)
    {r s : Nick M X.C X.C} (i : cut r e ≅ cut s e)
    (v : X.C.Obj) (mask : M) (z : ℍ) (p : ℝ) :
    miss (X.price z) p ((press r mask).app v) =
      miss (X.price z) p ((press s mask).app v) := by
  rw [miss_cut d r, miss_cut d s]
  exact miss_cash _ (Nick.evalIso i v) mask p

variable {B : Bulletin} {home : ℚ → Set X.C.Obj} {ξ : ℝ}

lemma quote (d : X.Shows Z e 1)
    {r s : Nick M X.C X.C} (i : cut r e ≅ cut s e) {mask : M} {a c t : ℝ}
    (h : B.Quote home (press s mask) a c ξ t) :
    B.Quote home (press r mask) a c ξ t := by
  intro j z b k η ε w v l y
  have stock : GateStock.task (X := X) (home j) (press r mask) t =
      GateStock.task (X := X) (home j) (press s mask) t := by
    unfold GateStock.task
    congr 1
    funext u x p
    rw [miss_eq d i]
  rw [stock]
  exact h j z b k η ε w v l y

variable {a b : Gift M X Y}

/-- Agreement on the expanded stage between different swings, at
matching offsets. -/
def Unison (a b : Gift M X Y) (t t' : Task M) {Z : DGCat.{0}} (e : X.C ⟶ Z) : Prop :=
  ∀ ⦃y y' c c'⦄, y - t.label = y' - t'.label → c ∈ a.T y → c' ∈ b.T y' →
    Nonempty (cut c e ≅ cut c' e)

variable {t t' : Task M}

lemma Crane.unison (k : a.Crane e) (t : Task M) : a.Unison a t t e := by
  intro y y' c c' s
  obtain rfl : y = y' := by linarith
  exact k.iso

lemma Unison.symm {Z : DGCat.{0}} {e : X.C ⟶ Z}
    (u : a.Unison b t t' e) : b.Unison a t' t e :=
  by intro _ _ _ _ i hc hc'; exact ⟨(u i.symm hc' hc).some.symm⟩

/-- Door from one aperture quote at a matching task. -/
lemma Unison.one (u : a.Unison b t t' e) (d : X.Shows Z e 1)
    (ha : t.a = t'.a) (hm : t.mask = t'.mask) (hr : a.rate = b.rate)
    {y y'} (hs : y - t.label = y' - t'.label) {c} (hc : c ∈ b.T y')
    (q : B.Quote home (press c t'.mask) t'.a ((y' : ℝ) - t'.label) ξ b.rate) :
    a.Door B home t y ξ := by
  intro r h
  have hv : (y : ℝ) - t.label = (y' : ℝ) - t'.label := by exact_mod_cast hs
  rw [ha, hm, hv, hr]
  exact quote d (u hs h hc).some q

lemma Crane.one (k : a.Crane e)
    {y c} (hc : c ∈ a.T y)
    (q : B.Quote home (press c t.mask) t.a ((y : ℝ) - t.label) ξ a.rate) :
    a.Door B home t y ξ :=
  (k.unison t).one k.shows rfl rfl rfl rfl hc q

lemma Unison.apex (u : a.Unison b t t' e) (k : b.Crane e)
    {y y' c v} (s : y - t.label = y' - t'.label)
    (h : c ∈ a.T y) (h' : v ∈ b.T y') :
    ∃ z, c.Square z e e ∧ v.Square z e e := by
  obtain ⟨z, q⟩ := k.lift h'
  exact ⟨z, ⟨(u s h h').some ≪≫ q.some⟩, q⟩

end Gift

open Supply PIT Emission Stereo Probe

namespace Thermo

variable {J : Type} {K : Ac.{0}} [Tensor K] {S : Theme J}
    {x : Years K S} {U : UFrame J} {t : Twin} {m : S.Records}
variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
variable {o : Thermo t} {h : Perch x U t.fx t.fy m}
    {g : Grant Z x U m} {τ : Task Z}

section
variable [MintLaw]

/-- Station receipts, used, in addition to a release
and a quote bound, to put the operation on cable. -/
structure Showing (o : Thermo t) (h : Perch x U t.fx t.fy m)
    (g : Grant Z x U m) (τ : Task Z) : Prop where
  sync {l y} {q : h.tY.Packet} : o.Satellite h τ l → o.High τ y →
    (o.kite h g τ l).y.Tuned q y → (o.kite h g τ l).Sync y q
  src {y r} : r ∈ (o.gift h g τ).T y →
    ∀ v d, ((o.dialX h).price I).Ge d v → ((o.dialX h).price I).Ge d (r.src.h.obj v)
  drum {l} : o.Satellite h τ l →
    Nonempty ((o.trolley h g τ l).Voucher (o.trolley h g τ l).hull) ∧
    (o.trolley h g τ l).Realizes (o.trolley h g τ l).rack

lemma covers {B : Bulletin} {home : ℚ → Set h.X.Obj} {ξ : ℝ}
    {l y} (e : o.Satellite h τ l) (hy : o.High τ y)
    (d : (o.gift h g τ).Door B home τ y ξ) :
    (o.kite h g τ l).Covers B home τ.mask τ.label y τ.a ξ g.rate :=
  fun _ s => d _ (mem_T hy e s.1)

end

variable [RoofLaw] [PricingAPI] {r : Meter}

section
variable [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw] [KiteAPI]
variable {p : x.Buttons} {s : ℕ → ℕ}

lemma Showing.taut {R : Rigging} {home : ℚ → Set h.X.Obj} {ξ : ℝ}
    (w : o.Showing h g τ) (b : o.Permit p s h g τ)
    (a : o.Released h g τ R.meter)
    {l y} (e : o.Satellite h τ l) (hy : o.High τ y)
    (d : (o.gift h g τ).Door R.bulletin home τ y ξ)
    {q : h.tY.Packet} (yt : (o.kite h g τ l).y.Tuned q y)
    (j : (o.kite h g τ l).x.Rod o.d)
    (k : (o.kite h g τ l).y.Rod o.d) :
    ((o.kite h g τ l).cable j q τ.mask τ.label y τ.a g.rate).Taut
      ((o.kite h g τ l).y.sonar (o.kite h g τ l).drum k) R home ξ := by
  have low : τ.label ≤ y :=
    (le_add_of_nonneg_right (mul_pos b.ready.bar b.pos).le).trans hy
  refine KiteAPI.taut (b.kite l) (a.flies e) b.rate low
    (w.sync e hy yt) (covers e hy d) ?_ j k
  intro u le
  have hi : o.High τ u := le_trans hy le
  have t := (o.kite h g τ l).y.tuned k u
  exact ⟨_, w.sync e hi t, w.src (mem_T hi e t)⟩

lemma Showing.steady (w : o.Showing h g τ)
    (b : o.Permit p s h g τ) (a : o.Released h g τ r)
    {y c} (hc : c ∈ (o.gift h g τ).T y) :
    r.Clutches (o.dialX h) (o.dialX h) c.tgt.h.obj τ.a ((y : ℝ) - τ.label) g.rate := by
  obtain ⟨hy, l, e, q, t, rfl⟩ := (mem_T_iff ..).mp hc
  exact KiteAPI.steady (b.kite l) (a.flies e) (w.sync e hy t)

end

variable [MintLaw]
lemma Released.motion (a : o.Released h g τ r) {z c}
    (hc : c ∈ (o.gift h g τ).S z) :
    r.Clutches (o.dialX h) (o.dialY h) c.tgt.h.obj τ.a ((z : ℝ) - τ.label) g.rate := by
  obtain ⟨l, e, q, t, rfl⟩ := (mem_S_iff ..).mp hc
  exact (a.flies e).motion t

end Thermo
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
