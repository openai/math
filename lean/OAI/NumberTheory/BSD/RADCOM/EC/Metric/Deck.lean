module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Width
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Deck

/-!
# Isometric pull and deck actions on standard width lines
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space
variable [CubeLaw] (E : Curve) (I : OptI KB) {ι κ : Type}
  {c : ι → Color} {d : κ → Color} {r : RP}
  {W : HMat ι} {B : QMat ι κ} {g : Prop}

theorem size_widthPull (h : W.Doubled I.isSome c) (hb : B.Integral I.isSome c d)
    (v : Abs r) (s : (E.powX KB c).Fn) (x : E.powX KB d (.self KB)) :
    (E.width I d (W.pull B)).size v (E.widthPull I c d W B s) x =
      (E.width I c W).size v s (E.lin I c d B x) :=
  (E.ready_lin I h hb).size_cpull (E.width_canonical ..) (E.lin_additive ..) v s x

theorem size_widthPullN (h : W.Standard g c) (n : ℕ)
    (v : Abs r) (s : (E.powX KB c).Fn) (x : E.powX KB c (.self KB)) :
    (E.width I c ((n ^ 2) • W)).size v (E.widthPullN I c W n s) x =
      (E.width I c W).size v s (n • x) :=
  (E.ready_width_nsmul I h n).size_cpull (E.width_canonical ..)
    (Hom.Additive.id.nsmul n) v s x

theorem size_thetaDeck {n d : ℕ} {t : pt KB ⟶ E.X KB}
    (hn : 0 < n) (ht : n • t = 0) (hd : n^2 ∣ d)
    (v : Abs r) (s : (E.X KB).Fn) (x : E.X KB (.self KB)) :
    (d • E.theta KB).size v (E.thetaDeck d t s) x =
      (d • E.theta KB).size v s (translate t x) := by
  obtain ⟨m,rfl⟩ := hd
  rw [E.thetaDeck_eq hn ht]
  exact (E.ready_theta_deg ..).size_shift_nsmul (E.theta_canonical.nsmul m) ht v s x

theorem size_deck {n : ℕ} {t : pt KB ⟶ E.powX KB c}
    (hn : 0 < n) (h : (W.lower n).Standard g c) (ht : n • t = 0)
    (v : Abs r) (s : (E.powX KB c).Fn) (x : E.powX KB c (.self KB)) :
    (E.width I c W).size v (E.deck I c W t s) x =
      (E.width I c W).size v s (translate t x) := by
  rw [E.deck_eq I hn h ht]
  exact (E.ready_lower I hn h).size_shift_nsmul (E.width_canonical ..) ht v s x

end OAI.NumberTheory.BSD.RADCOM.Curve
