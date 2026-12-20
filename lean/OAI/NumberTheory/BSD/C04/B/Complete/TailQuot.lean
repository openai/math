module

public import OAI.NumberTheory.BSD.C04.B.Complete.Tail
import OAI.NumberTheory.BSD.C04.Slot.Nodes
import OAI.NumberTheory.BSD.C03.Interval
import OAI.NumberTheory.BSD.C03.Place.Spec

public section
noncomputable section

open Function hiding id_comp comp_id comp_assoc
open Filter Topology OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C04
open AC
open Bundle.Hom (comp_assoc id_comp comp_id red_sq red_comp)

structure TailData (A : AC) [A.Tensor] (pr : Set Nat.Primes) where
  V : PlaceEnv A pr
  C : ℝ
  T : RadDiag A pr
  K : Box → ∀ w, (T.obj w).Cut
  tail : IsTail V C T K
  p : pr
  q : pr
  ne : p ≠ q

namespace TailData

theorem crit (B : Box) (p : Nat.Primes) : B.m ≤ B.h * logp p :=
  mul_le_mul_of_nonneg_left (B.band.ell_le_logp p) B.pos.le

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (H : TailData A pr)
variable {B D : Box} {a b c w t : ℝ}

abbrev v (p : pr) := H.V.place p
abbrev rho := (H.T.obj 1).rank

theorem rho_nonneg : 0 ≤ H.rho := Bundle.rank_nonneg _

private def ker (B : Box) (w : ℝ) : (H.T.obj w).Cut :=
  if B.m ≤ w then H.K B w else ⊥

private theorem good (B : Box) (w : ℝ) : (H.T.obj w).Good (H.ker B w) := by
  unfold ker
  split
  · exact H.tail.good B ‹_›
  · exact Bundle.good_bot _

private theorem mono (h : D ≤ B) (w) : H.ker B w ≤ H.ker D w := by
  by_cases hw : B.m ≤ w
  · simpa only [ker, ite_eq_left hw, ite_eq_left ((Box.m_mono h).trans hw)] using H.tail.mono h hw
  rw [ker, ite_eq_right hw]; exact bot_le

private theorem stable (B : Box) (p : pr) (h : a ≤ b) :
    (H.T.rad p h).fiber.map (H.ker B a) ≤ H.ker B b := by
  by_cases ha : B.m ≤ a
  · simpa only [ker, ite_eq_left ha, ite_eq_left (ha.trans h)] using H.tail.rad B p ha h
  rw [ker, ite_eq_right ha, Hom.map_bot]
  exact bot_le

def U (B : Box) (w : ℝ) : A.Bundle :=
  (H.T.obj w).quot _ (H.good B w)

def eval (B : Box) (w : ℝ) : H.T.obj w ⟶ᵦ H.U B w :=
  (H.T.obj w).proj _ (H.good B w)

theorem eval_surj (B : Box) (w) : Surjective (H.eval B w).obj :=
  Cut.proj_surjective _

theorem eval_surj_red (B : Box) (w) (p : pr) (t) : Surjective ((H.eval B w).red (H.v p) t) :=
  ((H.v p).red t).map_surjective (H.eval_surj B w)

theorem eval_ker (hw : B.m ≤ w) : (H.eval B w).fiber.ker = H.K B w :=
  (H.ker B w).ker_proj.trans (ite_eq_left hw)

theorem eval_ker_red (hw : B.m ≤ w) (p : pr) (t) :
    ((H.eval B w).red (H.v p) t).ker = (H.v p).spec t (H.T.obj w) (H.K B w) := by
  rw [← H.eval_ker hw]
  exact ((H.v p).spec_ker _ _ ((H.eval B w).isStrict_of_surjective (H.eval_surj B w))).symm

theorem rank_U (hw : B.m ≤ w) : (H.U B w).rank = H.rho * B.m := by
  rw [U, Bundle.rank_quot, ker, ite_eq_left hw]
  exact H.tail.rank B hw

theorem mass_U (hw : B.m ≤ w) :
    (H.U B w).mass = -(H.T.obj w).price (H.K B w) := by
  rw [U, Bundle.mass_quot, ker, ite_eq_left hw, (H.tail.tape.neutral w).1, zero_mul, zero_sub]

def rad (B : Box) (p : pr) (h : a ≤ b) : H.U B a ⟶ᵦ H.U B b :=
  (H.T.rad p h).quotMap (H.good ..) (H.good ..) (H.stable B p h)

def res (h : D ≤ B) (w : ℝ) : H.U B w ⟶ᵦ H.U D w :=
  (H.T.obj w).projection (H.good ..) (H.good ..) (H.mono h w)

theorem rad_eval (B : Box) (p : pr) (h : a ≤ b) :
    H.rad B p h ∘ᵦ H.eval B a = H.eval B b ∘ᵦ H.T.rad p h :=
  (H.T.rad p h).quotMap_proj _ _ _

theorem res_eval (h : D ≤ B) (w) :
    H.res h w ∘ᵦ H.eval B w = H.eval D w :=
  Bundle.projection_proj ..

private theorem cancel {X : A.Bundle} {f g : H.U B w ⟶ᵦ X}
    (h : f ∘ᵦ H.eval B w = g ∘ᵦ H.eval B w) : f = g :=
  ((H.eval B w).cancel_right (H.eval_surj B w)).mp h

theorem rad_id (B : Box) (p : pr) (a) :
    H.rad B p (le_refl a) = (H.U B a).id := by
  apply H.cancel
  rw [rad_eval, H.tail.tape.rad_id, comp_id, id_comp]

theorem rad_comp (B : Box) (p : pr) (h : a ≤ b) (k : b ≤ c) :
    H.rad B p k ∘ᵦ H.rad B p h = H.rad B p (h.trans k) := by
  apply H.cancel
  rw [comp_assoc, rad_eval, ← comp_assoc, rad_eval, comp_assoc, H.tail.tape.rad_comp, rad_eval]

theorem rad_comm (B : Box) (p q : pr) {d : ℝ}
    (hab : a ≤ b) (hbd : b ≤ d) (hac : a ≤ c) (hcd : c ≤ d) (he : b - a = d - c) :
    H.rad B q hbd ∘ᵦ H.rad B p hab = H.rad B p hcd ∘ᵦ H.rad B q hac := by
  apply H.cancel
  rw [comp_assoc, rad_eval, ← comp_assoc, rad_eval, comp_assoc,
      H.tail.tape.rad_comm _ _ _ _ _ _ he, ← comp_assoc, ← rad_eval,
      comp_assoc, ← rad_eval, comp_assoc]

theorem res_id (B : Box) (w) : H.res (le_refl B) w = (H.U B w).id := by
  apply H.cancel
  rw [res_eval, id_comp]

theorem res_comp {B' : Box} (h : D ≤ B) (h' : B ≤ B') (w) :
    H.res h w ∘ᵦ H.res h' w = H.res (h.trans h') w := by
  apply H.cancel
  rw [comp_assoc, res_eval, res_eval, res_eval]

theorem res_rad (h : D ≤ B) (p : pr) (hab : a ≤ b) :
    H.res h b ∘ᵦ H.rad B p hab = H.rad D p hab ∘ᵦ H.res h a := by
  apply H.cancel
  rw [comp_assoc, rad_eval, ← comp_assoc, res_eval, comp_assoc, res_eval, rad_eval]

theorem res_surj_red (h : D ≤ B) (w) (p : pr) (t) : Surjective ((H.res h w).red (H.v p) t) := by
  have e := H.eval_surj_red D w p t
  rw [← H.res_eval h, red_comp] at e
  exact Function.Surjective.of_comp (g := ((H.eval B w).red (H.v p) t)) e

theorem lower (B : Box) (p : pr) (ha : 0 < a) (hab : a ≤ b) :
    (H.rad B p hab).red (H.v p) (B.depthLo p (b-a)) = 0 := by
  let t := B.depthLo p (b-a)
  rcases le_or_gt (b-a) (B.h * logp p) with hd|hd
  · have ht : t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) B.band.lower_pos.le
    exact Hom.ext fun _ => ((H.v p).subsingleton_red ht _).elim _ _
  have hb : B.m ≤ b := (crit B p).trans ((hd.trans (sub_lt_self _ ha)).le)
  have hr : ((H.T.rad p hab).red (H.v p) t).range ≤ ((H.eval B b).red (H.v p) t).ker := by
    rw [H.eval_ker_red hb]
    apply le_trans _ (H.tail.lower p B ha hab hd)
    have h := (H.v p).map_spec t (H.T.rad p hab) ⊤
    rw [Place.spec_top, Hom.map_top, Hom.map_top] at h
    exact h
  apply (Hom.cancel_right (H.eval_surj_red B a p t)).mp
  rw [red_sq _ _ (H.rad_eval B p hab)]
  exact Hom.ext fun x => Hom.mem_ker.mp (hr (Hom.mem_range.mpr ⟨x, rfl⟩))

end TailData
end OAI.NumberTheory.BSD.C04
