module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.Vista.VistaStable

/-!
# The regular sequence property
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)

variable {I J : Gap p}

lemma pay_natCast_mul (i : V.Box) (m : ℕ) (b : g.vault I J) (z : i.obj) :
    (g.pay I J i (m * b)).f z = m • (g.pay I J i b).f z := by
  rw [← nsmul_eq_mul, map_nsmul, Hom.nsmul_f, LinearMap.smul_apply]

variable {g} (hw : W.Flat p)
include hw

lemma killed (i : V.Box) (z : i.obj) : p ^ i.n • z = 0 := by
  obtain ⟨z,rfl⟩ := (W.F _).rf_surj _ _ z
  have : p ^ i.n • z = 0 := (hw _).killed _ _
  rw [← map_nsmul, this, map_zero]

lemma pow_zero (i : V.Box) : (p : End i.obj) ^ i.n = 0 := by
  rw [← Nat.cast_pow, ← nsmul_one]
  ext z
  rw [Hom.nsmul_f, LinearMap.smul_apply]
  exact killed hw i z

namespace Vista

variable (v : g.Vista)

lemma flat (d) {t} (ht : 0 ≤ t) :
    (W.slot (v.cuts t) d).Flat p := by
  apply Warp.flat_slot_insert (fun n => (v.reg n).monic ht)
  rw [show ({V.cut} : Set _) = insert V.cut ∅ by simp]
  exact Warp.flat_slot_insert (fun n => (W.F n).monic_empty (seam_nonneg g.nn))
    (hw.slot Set.finite_empty (by intro n c hc; exact hc.elim))

lemma down_eq (n d) {t} (ht : 0 ≤ t)
    (z y : (v.win (n+1) d ht).obj) (h : p • z = p • y) :
    ((W.slot (v.cuts t) d).down (Nat.le_succ n)).f z =
      ((W.slot (v.cuts t) d).down (Nat.le_succ n)).f y := by
  obtain ⟨s⟩ := (v.flat hw d ht).budget
  exact s.inj n (((s.u_down n z).trans h).trans (s.u_down n y).symm)

end Vista

variable (g) in
theorem regular_p : IsRegular (p : g.vault I J) := by
  have hl : IsLeftRegular (p : g.vault I J) := by
    intro a b (hab : (p : g.vault I J) * a = p * b)
    apply g.X.pay_ext
    intro n d t ht
    ext z
    obtain ⟨y,hy⟩ := (g.X.flat hw d ht).epi (Nat.le_succ n) z
    change ((W.slot (g.X.cuts t) d).down _).f y = z at hy
    rw [← hy, ← g.X.pay_down _ _ ht, ← g.X.pay_down _ _ ht]
    apply g.X.down_eq hw n d ht
    rw [← pay_natCast_mul, ← pay_natCast_mul, hab]
  refine ⟨hl, fun {a b} (h : a * p = b * p) => hl ?_⟩
  change _ * a = _ * b
  rw [mul_comm _ a,h,mul_comm]

omit hw in
theorem Vista.stable_dvd (v : g.Vista) {a b : g.vault I J} (h : a.Stable)
    (k : ∀ n d {t} (ht : 0 ≤ t) z, ∃ y,
      (g.pay I J (v.win n d ht) a).f y = (g.pay I J (v.win n d ht) b).f z) :
    a ∣ b :=
  h.dvd fun i z =>
    let ⟨y,hy⟩ := v.pay_image k i z
    ⟨y, (g.pay_act i a y).symm.trans (hy.trans (g.pay_act i b z))⟩

theorem Vista.Tight.regular_mod {v : g.Vista} {a : Duet p} (h : v.Tight a)
    (b : g.vault I J) (hb : (p : g.vault I J) ∣ g.deposit I J a * b) :
    (p : g.vault I J) ∣ b := by
  obtain ⟨c,hc⟩ := hb
  have hb0 d {s} (hs : 0 ≤ s) : g.pay I J (v.win 1 d hs) b = 0 := by
    apply h.cancel
    intro t ht
    rw [← pay_dep_mul, hc]
    ext z
    rw [pay_natCast_mul]
    have := killed hw (v.win 1 d ht) ((g.pay I J _ c).f z)
    rw [show (v.win 1 d ht).n = 1 from rfl,pow_one] at this
    exact this
  suffices hdiv : g.deposit I J a ∣ c by
    obtain ⟨c,rfl⟩ := hdiv
    rw [mul_left_comm (p : g.vault I J)] at hc
    exact ⟨c,(h.stable I J).regular.left hc⟩
  apply v.stable_dvd (h.stable I J)
  intro n d t ht z
  obtain ⟨x,hx⟩ := (v.flat hw d ht).epi (Nat.le_succ n) z
  change ((W.slot (v.cuts t) d).down _).f x = z at hx
  rw [← hx]
  have zero :
      ((W.slot (v.cuts t) d).down (Nat.succ_pos n)).f
        ((g.pay I J (v.win (n+1) d ht) b).f x) = 0 := by
    rw [v.pay_down, hb0]; rfl
  obtain ⟨y,hy⟩ := ((v.flat hw d ht).down_eq_zero_iff (Nat.succ_pos n) _).mp zero
  rw [pow_one] at hy
  refine ⟨((W.slot (v.cuts t) d).down (Nat.le_succ n)).f y, ?_⟩
  rw [← v.pay_down _ _ ht, ← v.pay_down _ _ ht]
  apply v.down_eq hw n d ht
  rw [← map_nsmul, hy, ← pay_natCast_mul, ← hc, map_mul]
  rfl

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
