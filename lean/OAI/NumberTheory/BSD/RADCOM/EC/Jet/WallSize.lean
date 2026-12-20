module
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Wall
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Deck

/-!
# Literal wall size

Pullback and translation isometries give the exact wall metric.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.LitMult

open Curve Filter AG AG.Space

variable [CubeLaw] (E : Curve) {a : Color} {v : QRow ℕ}

theorem size_rowPull (hv : v.Integral True (fun _ => a) color)
    {n : ℕ} (hn : Even n) {p : RP} (w : Abs p)
    (s : ((a.curve E).X KB).Fn) (x : E.world (.self KB)) :
    (E.wLine (n • v.sq)).size w (rowPull E a v n s) x =
      (n • (a.curve E).theta KB).size w s (E.row kbI a color v x) :=
  (E.ready_row kbI hv hn).size_cpull ((a.curve E).theta_canonical.nsmul _)
    (E.row_additive ..) w s x

theorem size_wallSection {P : E.Point KB} {n d : ℕ}
    (hn : 0 < n) (hP : n • P = 0) (hd : n^2 ∣ d)
    {p : RP} (w : Abs p) (x : E.X KB (.self KB)) :
    (d • E.theta KB).size w (wallSection E P d) x =
      (E.theta KB).size w (theta E KB) (x - P.toProj) ^ d := by
  have ht : n • (-E.points KB P) = 0 := by
    rw [smul_neg, ← map_nsmul, hP, map_zero, neg_zero]
  rw [wallSection, E.size_thetaDeck hn ht hd, Line.size_pow,
    translate_apply, Hom.neg_apply]
  have e : E.points KB P (R := .self KB) () = P.toProj :=
    (points_apply _ _).trans (Proj.map_id _)
  rw [e, sub_eq_add_neg]

theorem eventually_size_wall (hv : v.Integral True (fun _ => a) color)
    {P : (a.curve E).Point KB} (hP : IsOfFinAddOrder P) {r : ℚ} (hr : 0 ≤ r) :
    ∀ᶠ D in divFilter, ∀ ⦃p⦄ (w : Abs p) (x : E.world (.self KB)),
      (E.dLine D (r • v.sq)).size w (wall E a v P r D) x =
        ((a.curve E).theta KB).size w (theta (a.curve E) KB)
          (E.row kbI a color v x - P.toProj) ^ k r D := by
  obtain ⟨n,hn,hP⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hP
  filter_upwards [eventually_dvd_k hr (pow_pos hn 2),
    eventually_dvd_k hr (by decide : 0 < 2), eventually_k_smul hr v.sq]
    with D hd he hk p w x
  rw [wall,dLine, ← hk,size_rowPull E hv (even_iff_two_dvd.mpr he),
    size_wallSection _ hn hP hd]

end OAI.NumberTheory.BSD.RADCOM.LitMult
