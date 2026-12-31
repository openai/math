module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Slate.Run

/-!
# Causality and seam locality
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Slate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]
variable {p : Frame} {s : Studio} {σ τ : Type} [Finite σ] [Finite τ]
variable {q : Slate p s σ τ} {h h' : Panel s σ τ} {d : MI (s.Tag σ)}

namespace Cast

variable [RawTheory] [Logic.Theory]
variable (a : q.Cast) (i : q.Increment h)
include a i

theorem bare [Studio.BonusTheory] (hd : d.size ≤ s.cap) (hz : s.count s.wave d = 0) :
    q.eff h d = fun k => (q.take h k).bare d := by
  funext k
  have ht := a.fine i k
  rw [eff, a.works.eff_eq ht hd, (a.works.no_wave ht hd hz).2, add_zero]

variable (i' : q.Increment h') (hd : d.size ≤ s.cap) {k k' : Key τ} (e : sky k = sky k')
variable (bs : ∀ m ≤ d, q.base m k = q.base m k')
include i' hd e bs

theorem eff_congr (eq : ∀ m ≤ d, h m k = h' m k') : q.eff h d k = q.eff h' d k' := by
  have g : ∀ m ≤ d, (q.take h k).g m = (q.take h' k').g m :=
    fun m le => congrArg₂ (· + ·) (bs m le) (eq m le)
  rw [eff, eff, a.works.eff_eq (a.fine i k) hd, a.works.eff_eq (a.fine i' k') hd,
    Studio.Take.bare_congr g]
  exact congrArg (_ + ·) (Studio.Take.corr_causal e (fun m lt => g m lt.le) rfl)

theorem Q_congr (eq : ∀ m ≤ d, h m k = h' m k') : q.Q h d k = q.Q h' d k' := by
  unfold Q
  split
  · have e₀ := a.eff_congr a.start a.start hd e bs (fun _ _ => rfl)
    have e₁ := a.eff_congr i i' hd e bs eq
    funext X
    simp only [Pi.sub_apply, stub, e₀, e₁]
  · rfl

theorem causal (eq : ∀ m < d, h m k = h' m k') : q.S h d k = q.S h' d k' := by
  apply a.Q_congr (a.truncate i _) (a.truncate i' _) hd e bs
  intro m le
  rcases lt_or_eq_of_le le with lt|rfl
  · simp only [Panel.truncate, ite_eq_left (MI.size_lt_size lt), eq m lt]
  · simp [Panel.truncate]

end Cast

/-! ## From air locality to freshness

A renewed metric is changed only in the work band, and may make use of
older work on a much larger door. Quite generally, on **any** locality
region where the metric was unchanged we get exact equality of the equations
(in the studio's thin range; we'll only need marker-free degrees).
-/

variable {y : Year}

theorem locality [RawTheory] [Logic.Theory] [HullTheory] (m : s.Mint y 0 ∅)
    {t t' : s.Take σ} (ht : t.Fine) (ht' : t'.Fine)
    {U} (hu : s.air.Locality U)
    (e : t.sky = t'.sky)
    (g : ∀ ⦃b⦄, b.size ≤ s.cap → U.EqOn (t.g b) (t'.g b))
    (f : ∀ i, U.EqOn (t.f i) (t'.f i))
    (hd : d ∈ s.thin σ) : U.EqOn (t.eff d) (t'.eff d) := by
  intro x hx
  ext i j : 1
  exact (m.eff (Dish.deck m hu _) (Dish.script ht ht' e rfl g f) hd i j).2 x hx

theorem Cast.fresh [RawTheory] [Logic.Theory] [HullTheory] (a : q.Cast) (m : s.Mint y 0 ∅)
    (hu : s.air.Locality p.workᶜ) (hk : ∀ X ∉ p.work, p.hook X = 0)
    (i : q.Increment h) (hd : d.size ≤ s.cap) :
    Fresh p (q.Q h d) := by
  rw [Q]
  split
  next bill =>
    refine Fresh.of_out fun k X hx => ?_
    rw [Pi.sub_apply, Pi.sub_apply, stub, hk X hx, sub_zero, one_smul]
    apply sub_eq_zero.mpr
    refine locality m (a.fine i k) (a.fine a.start k) hu rfl ?_
      (fun _ _ _ => rfl) (bill.thin hd) hx
    intro b le z hz
    exact congrArg (q.base b k z + ·) ((i.line le).fresh.out k hz)
  exact Fresh.zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Slate
