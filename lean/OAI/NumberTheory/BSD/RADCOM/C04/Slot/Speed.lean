module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cap

/-!
# The speed lemma

Given a band, denominator q not exceeding its minimum characteristic
frequency (frequency times log prime), triangle fitting up to level t:
the whole triangle at t is the *maximum* in its packet satisfying
the speed constraint. That is: after any radix motion x, lie in
prefix max(0,q(t−x)).

In particular the constant-denominator caps lower by radix motion;
even faster for a higher-frequency band when the width cap is smaller
than the motion.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Overlap.Scene

variable {W : Coh} [W.Here] (s : Scene W)

structure Step (u w x : ℝ) : Prop where
  nn : 0 ≤ x
  eq : w-u = x * s.lip

theorem step_self (w) : s.Step w w 0 := ⟨le_rfl, by ring⟩

def Fast (q t : ℝ) {w} (X : s.L w) : Prop :=
  ∀ ⦃u x⦄, s.Step u w x → s.move u X ≤ s.pref (max (q*(t-x)) 0) u

variable {s} {I : Band} {t q x y δ H a r u v w : ℝ}

theorem Step.le (e : s.Step u w x) : u ≤ w := by
  rw [← sub_nonneg, e.eq]
  exact mul_nonneg e.nn s.pos.le

theorem Step.trans (e : s.Step u v x) (f : s.Step v w y) : s.Step u w (x+y) :=
  ⟨add_nonneg e.nn f.nn, by linarith only [e.eq, f.eq]⟩

theorem Fast.sup {X Y : s.L w} (h : s.Fast q t X) (g : s.Fast q t Y) :
    s.Fast q t (X ⊔ Y) :=
  fun _ _ e ↦ by rw [move_sup]; exact sup_le (h e) (g e)

namespace Sees

theorem move_pkt (h : s.Sees (I.box H)) {X : s.L w} (le : X ≤ s.pkt I H w) (u) :
    s.move u X ≤ s.pkt I H u :=
  (s.move_mono u le).trans (h.move_rect s.nn le_rfl ..)

theorem drop_speed (h : s.Sees (I.box H)) (hq : 0 ≤ q) (fit : q*t ≤ s.D)
    {X : s.L w} (le : X ≤ s.pkt I H w) (fast : s.Fast q t X)
    (e : s.Step v w x) (xt : x ≤ t) (f : s.Step u v y) :
    s.wtL (s.move v X) - s.wtL (s.move u X) ≤ s.F.ρ * I.ell * y * (q*(t-x)) := by
  have pd := dur_nonneg hq xt
  have ld := dur_le hq fit e.nn
  have fast' := fast e
  rw [max_eq_left pd] at fast'
  have le' : s.move v X ≤ s.rect (I.box H) (q*(t-x)) v := by
    rw [h.rect_eq pd ld]
    exact le_inf (h.move_pkt le _) fast'
  rw [← s.move_move f.le e.le X]
  apply (s.drop_mono le' u).trans
  rw [h.drop_rect pd ld]
  exact s.ok.shortfall_thin s.good pd f.le s.lower _ f.eq

theorem wtL_fast_le (h : s.Sees (I.box H)) (hq : 0 ≤ q) (fit : q*t ≤ s.D)
    {X : s.L w} (le : X ≤ s.pkt I H w) (fast : s.Fast q t X) (ht : 0 ≤ t) :
    s.wtL X ≤ s.F.ρ * I.ell * q * area t t := by
  let u x := w - x * s.lip
  have start : u 0 = w := by simp [u]
  have step (x) (hx : 0 ≤ x) : s.Step (u x) w x := ⟨hx, by unfold u; ring⟩
  have mid (x y) (xy : x ≤ y) : s.Step (u y) (u x) (y-x) :=
    ⟨sub_nonneg.mpr xy, by unfold u; ring⟩
  have stop : s.move (u t) X = ⊥ := by simpa using fast (step t ht)
  have bound := area_upper (k := s.F.ρ * I.ell * q) (t := t) ht
    (fun x ↦ -s.wtL (s.move (u x) X)) (fun x y hx xy hy ↦ by
      linarith only [h.drop_speed hq fit le fast (step x hx) (xy.trans hy) (mid x y xy)])
  rw [start, stop, move_self] at bound
  simpa using bound

private theorem bonus {z : ℝ} (hq : 0 ≤ q) (hr : 1 ≤ r)
    (lo : r*q ≤ s.lip * I.nuLo)
    (save : δ ≤ (r-1)*max (x-a) 0)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (ya : y ≤ a) :
    q*(x+δ+z-y) ≤ (I.box y).lowDepth s.p ((z+x)*s.lip) := by
  let m := max (z+x-y) 0
  have mm : 0 ≤ m := le_max_right ..
  have dm : z+x-y ≤ m := le_max_left ..
  have am : max (x-a) 0 ≤ m := max_le (by linarith) mm
  have lip := s.pos.le
  rw [Box.lowDepth, Band.h_box_of_nonneg _ hy, Band.band_box, ← sub_mul]
  calc
    _ ≤ q * (m + (r-1)*m) := by
      have b := mul_le_mul_of_nonneg_left am (sub_nonneg.mpr hr)
      apply mul_le_mul_of_nonneg_left _ hq
      linarith
    _ = m * (r*q) := by ring
    _ ≤ m * (s.lip * I.nuLo) := by gcongr
    _ = _ := by rw [← mul_assoc, max_mul_of_nonneg _ _ lip, zero_mul]

theorem fast_after (h : s.Sees (I.box a)) (hq : 0 ≤ q) (fit : q*t ≤ s.D)
    (step : s.Step v w x) {t' : ℝ} (fit' : q*t' ≤ s.D)
    (hr : 1 ≤ r) (lo : r*q ≤ s.lip * I.nuLo)
    (save : t-x-t' ≤ (r-1)*max (x-a) 0) :
    s.Fast q t' (s.move v (s.cap I q t a w)) := by
  intro u z e
  rw [s.move_move e.le step.le, s.gc .., cap_le_iff]
  intro y hy ya yt
  have total := e.trans step
  rw [← s.gc ..]
  apply (h.thinner ya).move_rect_pref (dur_nonneg hq yt) (dur_le hq fit hy)
    total.le (le_max_right ..) (max_le (dur_le hq fit' e.nn) s.nn)
  rw [total.eq]
  apply le_trans _ (bonus hq hr lo save e.nn hy ya)
  linarith only [le_max_left (q*(t'-z)) 0]

theorem fast_cap (h : s.Sees (I.box a)) (hq : 0 ≤ q) (fit : q*t ≤ s.D)
    (lo : q ≤ s.lip * I.nuLo) :
    s.Fast q t (s.cap I q t a w) := by
  rw [← s.move_self (s.cap ..)]
  exact h.fast_after hq fit (s.step_self _) fit le_rfl ((one_mul q).le.trans lo)
    (by simp)

/-- Full triangle is the maximum fast element; capped version. -/
theorem fast_iff (h : s.Sees (I.box H)) (hq : 0 ≤ q) (fit : q*t ≤ s.D)
    (lo : q ≤ s.lip * I.nuLo) (ht : t ≤ H) (ha : 0 ≤ a) (aH : a ≤ H)
    {X : s.L w} (le : X ≤ s.pkt I a w) :
    s.Fast q t X ↔ X ≤ s.cap I q t a w := by
  refine ⟨fun fast ↦ ?_, fun g _ _ e ↦ (s.move_mono _ g).trans
    ((h.thinner aH).fast_cap hq fit lo e)⟩
  rcases le_total t 0 with t0|t0
  · have := fast (s.step_self w)
    rw [move_self, sub_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hq t0),
      pref_zero] at this
    exact this.trans bot_le
  have tt := h.thinner ht
  have bound := h.wtL_fast_le hq fit
    (sup_le ((le.trans (h.pkt_mono aH))) ((tt.cap_le_pkt hq fit).trans (h.pkt_mono ht)))
    (fast.sup (tt.fast_cap hq fit lo)) t0
  rw [← tt.wtL_cap (w := w) hq fit t0 le_rfl] at bound
  rw [← h.cap_inf_pkt hq fit ha aH]
  exact le_inf ((sup_eq_right.mp (eq_of_ge le_sup_right bound).symm).trans
    (cap_mono_width ht)) le

theorem move_cap (h : s.Sees (I.box H)) (hq : 0 ≤ q) (fit : q*t ≤ s.D)
    (step : s.Step u w x) {t' : ℝ} (fit' : q*t' ≤ s.D)
    (hr : 1 ≤ r) (lo : r*q ≤ s.lip * I.nuLo)
    (ht' : t' ≤ H) (ha : 0 ≤ a) (aH : a ≤ H)
    (save : t-x-t' ≤ (r-1)*max (x-a) 0) :
    s.move u (s.cap I q t a w) ≤ s.cap I q t' a u := by
  have b := h.thinner aH
  exact (h.fast_iff hq fit' ((le_mul_of_one_le_left hq hr).trans lo) ht' ha aH
    (b.move_pkt (b.cap_le_pkt hq fit) u)).mp (b.fast_after hq fit step fit' hr lo save)

private theorem cap_cross_le {J : Band} (i : s.Sees (I.box H)) (j : s.Sees (J.box H))
    (g : s.F.WeakRF s.P)
    (hq : 0 ≤ q) (fit : q*t ≤ s.D)
    (lo : q ≤ s.lip * I.nuLo) (lo' : q ≤ s.lip * J.nuLo) (ht : t ≤ H) (hH : 0 ≤ H)
    (n : ℤ) (step : I.translate (n*s.lip) = J) :
    s.cap I q t H w ≤ s.cap J q t H w := by
  refine (j.fast_iff hq fit lo' ht hH le_rfl ?_).mp (i.fast_cap hq fit lo)
  rw [cap_le_iff]
  intro y hy yH yt
  have pd := dur_nonneg hq yt
  have ld := dur_le hq fit hy
  have c : Box.Cross s.p (q*(t-y)) (J.box H) (I.box y) := by
    apply Box.Cross.of_translate n
    · exact box_le step.le yH
    rw [Band.h_box_of_nonneg _ hy, Band.h_box_of_nonneg _ hH,
      Band.band_box, Band.band_box]
    have l : q ≤ s.lip * min I.nuLo J.nuLo := by
      rcases le_total I.nuLo J.nuLo with a|a
      · rwa [min_eq_left a]
      · rwa [min_eq_right a]
    exact mul_le_mul l (sub_le_sub ht le_rfl) (sub_nonneg.mpr yt) (hq.trans l)
  exact (j.rect_cross pd ld g c w).trans (j.rect_longer pd ld le_rfl w)

/-- Whole triangles coincide for aligned bands. -/
theorem cap_cross {J : Band} (i : s.Sees (I.box H)) (j : s.Sees (J.box H))
    (g : s.F.WeakRF s.P)
    (hq : 0 ≤ q) (fit : q*t ≤ s.D)
    (lo : q ≤ s.lip * I.nuLo) (lo' : q ≤ s.lip * J.nuLo) (ht : t ≤ H) (hH : 0 ≤ H)
    (step : I.translate s.lip = J) :
    s.cap I q t H w = s.cap J q t H w :=
  le_antisymm (i.cap_cross_le j g hq fit lo lo' ht hH 1 (by simpa))
    (j.cap_cross_le i g hq fit lo' lo ht hH (-1) (by simp [← step]))

end Sees
end OAI.NumberTheory.BSD.RADCOM.C04.Overlap.Scene
