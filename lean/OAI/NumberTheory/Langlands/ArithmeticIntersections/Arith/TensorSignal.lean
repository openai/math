module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Beam
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Joint signals and prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve Forms _root_.CategoryTheory
open scoped Ac

variable {k : Type} [Field k] {R : Arith} {s : k →+* R.k}

namespace Bundle

lemma tens_rank (X Y : R.Bundle) : (X.tensor Y).rank = X.rank * Y.rank :=
  R.rank_tensor ..

lemma tens_deg (X Y : R.Bundle) : (X.tensor Y).deg = X.rank * Y.deg + X.deg * Y.rank := by
  rw [X.rank_eq_rk, Y.rank_eq_rk]
  exact R.deg_tensor ..

variable {X Y Z : R.Bundle} {f : Mor X.gen Y.gen}

private lemma Rat.pole_wr (hf : X.Rat Y f) (Z : R.Bundle) :
    ((X.tensor Z).form.pole (Y.tensor Z).form (f ▷ₐ Z.gen)).toReal =
      (X.form.pole Y.form f).toReal * Z.rank := by
  rw [(hf.wr Z).form_pole_eq, hf.form_pole_eq, hf.domain_wr, tens_deg,
    ← R.deg_iso ((R.exact_right _).leftExact.objComp_isIso _).iso]
  change _ - R.deg (_ ⊗ₒ Z.obj) = _
  rw [R.deg_tensor_right, (X.fiber_top_iff_rk _).mp hf.fiber_domain,
    ← X.rank_eq_rk, ← Z.rank_eq_rk]
  unfold deg
  ring

lemma through_left (X : R.Bundle) (h : 0 < Z.rank) :
    (X.meter s).Through ((X.tensor Z).meter s) 1 (KEnd.left _ X.gen Z.gen) where
  nonneg := zero_le_one
  one := map_one _
  mul _ _ := map_mul _ _ _
  rat {x} hx := (meter_rat _).mpr (((meter_rat _).mp hx).wr Z)
  bound := by
    refine ⟨0, fun a ha => ?_⟩
    rw [meter_height, meter_height, tens_rank]
    change |((X.tensor Z).form.pole _ (KEnd.hom a ▷ₐ Z.gen)).toReal / _ - _| ≤ _
    rw [((meter_rat _).mp ha).pole_wr Z, mul_div_mul_right _ _ h.ne', one_mul, sub_self, abs_zero]

private lemma Rat.pole_wl (hf : X.Rat Y f) (Z : R.Bundle) :
    ((Z.tensor X).form.pole (Z.tensor Y).form (Z.gen ◁ₐ f)).toReal =
      (X.form.pole Y.form f).toReal * Z.rank := by
  rw [(hf.wl Z).form_pole_eq, hf.form_pole_eq, hf.domain_wl, tens_deg,
    ← R.deg_iso ((R.exact_left _).leftExact.objComp_isIso _).iso]
  change _ - R.deg (Z.obj ⊗ₒ _) = _
  rw [R.deg_tensor, (X.fiber_top_iff_rk _).mp hf.fiber_domain,
    ← X.rank_eq_rk, ← Z.rank_eq_rk]
  unfold deg
  ring

lemma through_right (X : R.Bundle) (h : 0 < Z.rank) :
    (X.meter s).Through ((Z.tensor X).meter s) 1 (KEnd.right _ Z.gen X.gen) where
  nonneg := zero_le_one
  one := map_one _
  mul _ _ := map_mul _ _ _
  rat {x} hx := (meter_rat _).mpr (((meter_rat _).mp hx).wl Z)
  bound := by
    refine ⟨0, fun a ha => ?_⟩
    rw [meter_height, meter_height, tens_rank, mul_comm Z.rank]
    change |((Z.tensor X).form.pole _ (Z.gen ◁ₐ KEnd.hom a)).toReal / _ - _| ≤ _
    rw [((meter_rat _).mp ha).pole_wl Z, mul_div_mul_right _ _ h.ne', one_mul, sub_self, abs_zero]

end Bundle

namespace Signal

variable {A B C : CommAlgCat.{0} k} {x : Signal s A} {y : Signal s B} {z : Signal s C}
  {Z : R.Bundle}

namespace Good

open CategoryTheory.Langlands

lemma left (hx : x.Good) (h : 0 < Z.rank) : (x.left Z).Good where
  pos := (mul_pos hx.pos h).trans_eq (Bundle.tens_rank _ _).symm
  rat a := (Bundle.through_left _ h).rat (hx.rat a)

lemma right (hx : x.Good) (h : 0 < Z.rank) : (x.right Z).Good where
  pos := (mul_pos h hx.pos).trans_eq (Bundle.tens_rank _ _).symm
  rat a := (Bundle.through_right _ h).rat (hx.rat a)

variable [Prices s]

lemma tensor (hx : x.Good) (hy : y.Good) : (x.tensor y).Good where
  pos := (hx.left hy.pos).pos
  rat := by
    refine Meter.Rational.joint ?_ (hx.left hy.pos).rat (hy.right hx.pos).rat
      (fun _ _ => KEnd.commute _ _)
    intro a b ha hb
    rw [Bundle.meter_rat] at *
    rw [map_add]
    exact ha.add hb

variable [Points k] [Points.HeightAPI k]

lemma q_left (hx : x.Good) (h : 0 < Z.rank) (p) : (x.left Z).q p = x.q p :=
  ((Bundle.through_left _ h).q hx.rat (fun _ => rfl) p).trans (one_mul _)

lemma q_right (hx : x.Good) (h : 0 < Z.rank) (p) : (x.right Z).q p = x.q p :=
  ((Bundle.through_right _ h).q hx.rat (fun _ => rfl) p).trans (one_mul _)

lemma q_tensor_left (hx : x.Good) (hy : y.Good) (p) :
    (x.tensor y).q (Phi.map (Meter.left A B) p) = x.q p :=
  ((Bundle.through_left _ hy.pos).q_map hx.rat (hx.tensor hy).rat _ (tensor_left x y) p).trans
    (one_mul _)

lemma q_tensor_right (hx : x.Good) (hy : y.Good) (p) :
    (x.tensor y).q (Phi.map (Meter.right A B) p) = y.q p :=
  ((Bundle.through_right _ hx.pos).q_map hy.rat (hx.tensor hy).rat _ (tensor_right x y) p).trans
    (one_mul _)

/-- Cross cost computed in any joint extending the two actions. -/
lemma joint (hx : x.Good) (hy : y.Good) (hz : z.Good)
    (f : A ⟶ C) (g : B ⟶ C)
    (e : IsoA (x.carrier.tensor y.carrier).gen z.carrier.gen)
    (he : (x.carrier.tensor y.carrier).Rat z.carrier e.hom)
    (hf : ∀ a, x.hom a ▷ₐ y.carrier.gen ≫ₐ e.hom = e.hom ≫ₐ z.hom (f a))
    (hg : ∀ b, x.carrier.gen ◁ₐ y.hom b ≫ₐ e.hom = e.hom ≫ₐ z.hom (g b))
    (p q) :
    z.q.bil (Phi.map f p) (Phi.map g q) = x.cross y p q := by
  let j : Meter.pairRing A B ⟶ C := CommAlgCat.ofHom
    (Meter.joint f.hom g.hom fun _ _ => Commute.all ..)
  have jf : Meter.left A B ≫ j = f := by
    ext a
    exact Meter.joint_left _ _ (fun _ _ => Commute.all ..) _
  have jg : Meter.right A B ≫ j = g := by
    ext b
    exact Meter.joint_right _ _ (fun _ _ => Commute.all ..) _
  rw [← jf, ← jg, Phi.map_comp, Phi.map_comp, ← hz.rat.bil_comp]
  rw [(Bundle.through_conj s e he).bil (hx.tensor hy).rat ?_, one_mul]
  · rfl
  change ∀ t, (z.act.comp j.hom) t =
    ((KEnd.conj _ e).toAlgHom.comp (x.tensor y).act) t
  refine DFunLike.ext_iff.mp (Meter.joint_ext (fun a => KEnd.ext ?_) (fun b => KEnd.ext ?_))
  · change z.hom ((Meter.left A B ≫ j) a) =
      e.inv ≫ₐ (x.tensor y).hom (Meter.left A B a) ≫ₐ e.hom
    rw [jf, hom_tensor_left, hf]
    simp
  · change z.hom ((Meter.right A B ≫ j) b) =
      e.inv ≫ₐ (x.tensor y).hom (Meter.right A B b) ≫ₐ e.hom
    rw [jg, hom_tensor_right, hg]
    simp

lemma cross_comm (hx : x.Good) (hy : y.Good) (p q) : x.cross y p q = y.cross x q p := by
  rw [cross, RatPSD.comm]
  refine hy.joint hx (hx.tensor hy) (Meter.right A B) (Meter.left A B) (tBraid _ _) ?_ ?_ ?_ q p
  · rw [← Bundle.map_tBraid_hom]
    exact Bundle.rat_map ..
  · intro a
    rw [hom_tensor_right]
    exact tBraid_nat ..
  · intro b
    rw [hom_tensor_left]
    exact tBraid_nat ..

lemma cross_matches (hx : x.Good) (hy : y.Good) (hz : z.Good) {f} (h : x.Matches z f) (p q) :
    z.cross y (Phi.map f p) q = x.cross y p q := by
  obtain ⟨e, he, h⟩ := h
  rw [cross, ← Phi.map_comp]
  refine hx.joint hy (hz.tensor hy) _ _ (e.tensor (.refl _)) (he.wr _) ?_ ?_ _ _
  · intro a
    change x.hom a ▷ₐ _ ≫ₐ e.hom ▷ₐ _ =
      e.hom ▷ₐ _ ≫ₐ (z.tensor y).hom (Meter.left C B (f a))
    rw [hom_tensor_left, tMap_seq_tMap, tMap_seq_tMap, h]
  · intro b
    change _ ≫ₐ e.hom ▷ₐ _ = e.hom ▷ₐ _ ≫ₐ _
    rw [hom_tensor_right]
    simp [tMap_seq_tMap]

lemma cross_spect₂ (hx : x.Good) (hy : y.Good) (h : 0 < Z.rank) (p q) :
    x.cross (y.left Z) p q = x.cross y p q := by
  let e := (tAssoc x.carrier.gen y.carrier.gen Z.gen).symm
  have eq : ((x.tensor y).left Z).q = (x.tensor y).q := RatPSD.ext ((hx.tensor hy).q_left h)
  rw [← hx.joint (hy.left h) ((hx.tensor hy).left h) (Meter.left A B) (Meter.right A B) e
    ?_ ?_ ?_, eq]
  · rfl
  · rw [show e.hom = (tAssoc ..).inv from rfl, ← Bundle.map_tAssoc_inv]
    exact Bundle.rat_map ..
  · intro a
    apply e.inv_isIso.cancel_left.mp
    rw [IsoA.inv_hom_seq, ← Mor.seq_assoc]
    change _ = (x.tensor y).hom (Meter.left _ _ _) ▷ₐ _
    rw [hom_tensor_left, show e.inv ≫ₐ x.hom a ▷ₐ (y.left Z).carrier.gen = _ from
      (tAssoc_nat₁ (x.hom a) y.carrier.gen Z.gen).symm]
    simp [e]
  · intro b
    apply e.inv_isIso.cancel_left.mp
    rw [IsoA.inv_hom_seq, ← Mor.seq_assoc]
    change _ = (x.tensor y).hom (Meter.right _ _ _) ▷ₐ _
    rw [hom_tensor_right, show e.inv ≫ₐ x.carrier.gen ◁ₐ (y.left Z).hom b = _ from
      (tAssoc_nat₂ x.carrier.gen (y.hom b) Z.gen).symm]
    simp [e]

lemma cross_spect₁ (hx : x.Good) (hy : y.Good) (h : 0 < Z.rank) (p q) :
    (x.left Z).cross y p q = x.cross y p q := by
  rw [(hx.left h).cross_comm hy, hy.cross_spect₂ hx h, hy.cross_comm hx]
