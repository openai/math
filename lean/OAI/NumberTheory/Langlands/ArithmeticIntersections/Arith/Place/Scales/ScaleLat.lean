module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue

/-!
# Scaling lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales

variable {R : Arith} {c d : {x : ℝ // 0 < x}}
  {v : R.Place} {w : (R.scale c).Place} (h : v.Scales w d)

variable {P Q : R.G}
include h

lemma scale_shift (L : Form P) (a : ℝ) :
    (L.shift v a).scale c = (L.scale c).shift w (d * a) := by
  erw [Form.shift, Form.shift, h.path, Form.vadd_def, Form.scale_reframe, Form.scale_tensor]
  rfl

lemma near (L M : Form P) :
    w.Near (L.scale c) (M.scale c) ↔ v.Near L M := by
  constructor
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨a / d, b / d, ?_, ?_⟩
    · rwa [← Form.scale_le_scale c, h.scale_shift, mul_div_cancel₀ _ d.prop.ne']
    · rwa [← Form.scale_le_scale c, h.scale_shift, mul_div_cancel₀ _ d.prop.ne']
  · rintro ⟨a, b, ha, hb⟩
    refine ⟨d*a, d*b, ?_, ?_⟩
    · rwa [← h.scale_shift _ a, Form.scale_le_scale]
    · rwa [← h.scale_shift _ b, Form.scale_le_scale]

variable {A B : R.Bundle}

def lat (h : v.Scales w d) : v.Lat A ≃o w.Lat (A.scale c) where
  toFun x := ⟨x.form.scale c, (h.near A.form _).mpr x.near⟩
  invFun y := ⟨y.form.unscale, (h.near _ _).mp ((congrArg (w.Near (A.form.scale c)) y.form.scale_unscale).mpr y.near)⟩
  left_inv _ := rfl
  right_inv _ := Lat.ext (Form.scale_unscale _)
  map_rel_iff' := Form.scale_le_scale _ _ _

variable (x : v.Lat A) (y : v.Lat B)

lemma lat_zero : h.lat (0 : v.Lat A) = 0 := rfl
lemma lat_shift (a : ℝ) :
    h.lat (BT.shift x a) = BT.shift (h.lat x) (d * a) :=
  Lat.ext (h.scale_shift x.form a)
lemma lat_tensor : h.lat (x.tensor y) = (h.lat x).tensor (h.lat y) :=
  Lat.ext (Form.scale_tensor c x.form y.form)

omit h in
private lemma scale_bip (L : Form P) (M : Form Q) :
    (L.bip M).scale c = (L.scale c).bip (M.scale c) := by
  induction L using Form.induction with
  | _ L =>
    induction M using Form.induction with
    | _ M =>
      rw [Bundle.bip_form]
      exact ((L.scale c).bip_form (M.scale c)).symm

lemma lat_bip : h.lat (x.bip y) = (h.lat x).bip (h.lat y) :=
  Lat.ext (scale_bip (c := c) x.form y.form)

omit h in
lemma scale_edge {L M : Form P} {X} (e : L.Edge M X) :
    (L.scale c).Edge (M.scale c) X := by
  obtain ⟨p, hp⟩ := e
  have z := Form.Edge.of_short (L.rep.scale c) (M.rep.scale c) (.refl _)
    hp.short (Form.map_toUpper hp.le)
  erw [Form.reframe_refl (L.rep.scale c).form] at z
  simp only [ Bundle.form_scale, Form.form_rep] at z
  exact z

lemma state {f g} (hf : v.IsState f) (hg : w.IsState g) (eq : ∀ X, g X = d * f X) :
    stateValue g (h.lat x) = d * stateValue f x := by
  have z {a b : v.Lat A} (le : a ≤ b) :
      stateValue g (h.lat b) - stateValue g (h.lat a) =
        d * (stateValue f b - stateValue f a) := by
    have e := Lat.edge_difference le
    have e' : (h.lat a).Edge (h.lat b) (a.difference b) := scale_edge e
    erw [hf.value_sub e, hg.value_sub e', eq]
  have one := z (le_sup_left (a := 0) (b := x))
  rw [h.lat_zero, stateValue_zero, stateValue_zero, sub_zero, sub_zero] at one
  have two := z (le_sup_right (a := 0) (b := x))
  rw [mul_sub, one] at two
  exact sub_right_inj.mp two

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales
