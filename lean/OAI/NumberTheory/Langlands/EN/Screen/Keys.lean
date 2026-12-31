module

public import OAI.NumberTheory.Langlands.EN.Screen
public import OAI.NumberTheory.Langlands.BTWin.Window
public import OAI.NumberTheory.Langlands.RankHom
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Gate action on passive windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Screen.Keys

open Lab

variable {K : LabelKit} {G : Geo K} {A : Lab K} {X : BTProb} {s : Screen G A X}
variable (k : s.Keys) (e : Gate A A)

@[simp] lemma act_symm_act (x) : k.act e.symm (k.act e x) = x := by
  have q : e.trans e.symm = .refl _ := by ext; simp
  rw [← k.trans, q, k.refl]

@[simp] lemma act_act_symm (x) : k.act e (k.act e.symm x) = x :=
  k.act_symm_act e.symm x

lemma act_le_act {x y} : k.act e x ≤ k.act e y ↔ x ≤ y :=
  ⟨fun h => by simpa using k.mono e.symm h, fun h => k.mono e h⟩

def iso : X ≃o X where
  toFun := k.act e
  invFun := k.act e.symm
  left_inv := k.act_symm_act e
  right_inv := k.act_act_symm e
  map_rel_iff' := k.act_le_act e

lemma act_sup (x y) : k.act e (x ⊔ y) = k.act e x ⊔ k.act e y := (k.iso e).map_sup ..

lemma act_inf (x y) : k.act e (x ⊓ y) = k.act e x ⊓ k.act e y := (k.iso e).map_inf ..

lemma act_gap (x y) : gap (k.act e x) (k.act e y) = gap x y := by
  rw [gap, ← k.act_inf, k.map_rk, k.map_rk, gap]

lemma act_sqGap (x y) : sqGap (k.act e x) (k.act e y) = sqGap x y := by
  apply sqGap_eq_of_gap_eq
  intros
  rw [← k.map_shift, k.act_gap]

lemma act_dist (x y) : dist (k.act e x) (k.act e y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, BTMetric.dist_sq, BTMetric.dist_sq,
    k.act_sqGap, k.act_sqGap]

/-- Keys act on every window. Use inverse gates if needing a right action. -/
def win (w : PosReal) : RankHom (BTWin (0 : X) w) (BTWin (0 : X) w) where
  toFun x :=
    let y := k.act e x.val.val
    ⟨⟨y, (k.zero e).symm.le.trans (k.mono e x.val.lower),
       (k.mono e x.val.upper).trans (by rw [k.map_shift, k.zero])⟩⟩
  map_sup' x y := BTWin.ext (k.act_sup e x.val.val y.val.val)
  map_inf' x y := BTWin.ext (k.act_inf e x.val.val y.val.val)
  map_bot' := BTWin.ext (k.zero e)
  map_top' := BTWin.ext ((k.map_shift e 0 w).trans (by rw [k.zero]; rfl))
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    rw [one_mul]
    apply mul_left_cancel₀ w.property.ne'
    rw [BTWin.len_eq, BTWin.len_eq]
    exact congrArg (· - _) (k.map_rk e _)

lemma win_scale (w) : (k.win e w).scale = 1 := rfl

lemma win_val (w) (x) : (k.win e w x).val.val = k.act e x.val.val := rfl

lemma win_clip (w) (x) : k.win e w (BTWin.clip 0 w x) = BTWin.clip 0 w (k.act e x) := by
  apply BTWin.ext
  rw [win_val, BTWin.val_val_clip, BTWin.val_val_clip,
    k.act_sup, k.act_inf, k.map_shift, k.zero]

lemma win_layer (w a v x) :
    k.win e v (BTWin.layer a v x) = BTWin.layer a v (k.win e w x) := by
  rw [BTWin.layer, BTWin.layer, win_clip, win_val, k.map_shift]

end OAI.NumberTheory.Langlands.EN.Screen.Keys
