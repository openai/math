module

public import OAI.NumberTheory.Langlands.Fock.Desk
public import OAI.NumberTheory.Langlands.Fock.Hotel
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration

/-! Centering and scaling calculations. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory

variable {C D E : TriCat.{0}} {P : Price C} {Q : Price D} {R : Price E}

theorem pure_center {X : C} (i : P.IsIntegral) (x : P.Center X) : P.Icc 0 0 X := by
  apply i.pure_iHeart ⟨X,_⟩
  rwa [show -1/2 = middle by rw [middle, neg_div]]

theorem center_pure {X : C} (x : P.Icc 0 0 X) : P.Center X := by
  exact ⟨x.1 (by norm_num), P.low_mono x.2 (by norm_num)⟩

theorem cost_center (i : P.IsIntegral) (X : ch P) :
    P.Z X.1 = (rank P X : ℂ) := by
  rw [rank_re, P.pure_Z (pure_center i X.2), ray_zero, mul_one, Complex.ofReal_re]

namespace Lens

variable {F : C ⥤ D} {k : ℝ}

theorem of_sends (h : P.Sends Q F 0) (cp : P.Complete)
    (t : TriCat.Exact F) (n : 0 ≤ k)
    (z : ∀ X, Q.Z (F.obj X) = (k : ℂ) * P.Z X) :
    Lens P Q F k := by
  have bound (X) : Q.mass (F.obj X) ≤ k * P.mass X := by
    simpa using h.mass_upper (K:=k) t le_rfl (by norm_num) (fun Y => by
      rw [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg n]
      exact mul_le_mul_of_nonneg_left (P.norm_Z_le_mass Y) n) X
  have s := h.strict_of_regular t cp.regular bound
  have sh {p X} (x : P.High p X) : Q.High p (F.obj X) := by simpa using s.high x
  have sl {p X} (x : P.Low p X) : Q.Low p (F.obj X) := by simpa using s.low x
  refine ⟨n,t,z,fun X => ?_,sh,sl⟩
  rcases n.eq_or_lt with rfl|kpos
  · exact (bound X).antisymm (by rw [zero_mul]; exact Q.mass_nonneg _)
  have d : (P.scale k 0).Display Q F :=
    ⟨t,fun Y => by rw [z, P.scale_Z kpos, ray_zero, mul_one],
      fun _ _ x => sh (by simpa only [Price.scale_high, sub_zero] using x),
      fun _ _ x => sl (by simpa only [Price.scale_low, sub_zero] using x)⟩
  rw [d.mass, P.scale_mass kpos]

end Lens

theorem lens_product (i : P.IsIntegral) (c : Q.Complete)
    {f : C ⥤ D ⥤ E} (h : P.Product Q R f) (X : ch P) :
    Lens Q R (f.obj X.1) (rank P X) := by
  have p := pure_center i X.2
  exact Lens.of_sends
    ⟨fun _ _ a => by simpa using h.ge p.1 a,
      fun _ _ a => by simpa using h.low p.2 a⟩
    c (h.right _) ((rank P).nonneg _) (fun Y => by rw [h.charge, cost_center i])

theorem lobbyLaw : LobbyLaw where
  roll i c h := ⟨⟨fun _ => h.right _, fun _ => h.left _⟩, lens_product i c h⟩

open DG

theorem Venue.desk {S : Ac.{0}} [Abel S] {A : DGCat.{0}} [Stable A]
    {r : Length S ℝ} {P : Price A.triCat} {i : AF S A.triCat.ac}
    (h : Venue r P i) :
    Desk r P i where
  center x := center_pure (h.image x)
  charge := h.charge
  full := h.full
  faithful := h.faithful
  onto X := h.onto (pure_center h.integral X.2)
  ext f g w := by
    apply congrFun
    exact P.charge_ext_heart middle f g (fun X => by
      obtain ⟨x,⟨e⟩⟩ := h.onto (pure_center h.integral X.2)
      rw [← f.iso e, ← g.iso e, w])

end OAI.NumberTheory.Langlands.Fock
