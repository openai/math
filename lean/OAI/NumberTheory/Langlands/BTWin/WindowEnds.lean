module

public import OAI.NumberTheory.Langlands.BTWin.Window

/-!
# Prefix and suffix layers of BT windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BTWin

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
  {w v : PosReal}

lemma layer_mono' (a : ℝ) (v : PosReal) :
    Monotone (layer a v : BTWin o w → BTWin o v) :=
  fun _ _ h => monotone_clip _ _ (shift_mono (le_def.mp h) le_rfl)

lemma layer_zero_val (x : BTWin o w) (v : PosReal) :
    (layer 0 v x).val.val = x.val.val ⊓ shift o v := by
  rw [layer, val_val_clip, neg_zero, shift_zero, sup_eq_left]
  exact le_inf x.val.lower ((shift_zero o).symm.trans_le (shift_mono le_rfl v.property.le))

lemma layer_zero_inf (x y : BTWin o w) (v : PosReal) :
    layer 0 v (x ⊓ y) = layer 0 v x ⊓ layer 0 v y := by
  apply ext
  simp only [layer_zero_val, Weight.val_inf, RankIcc.val_inf]
  rw [inf_inf_inf_comm (x.val.val) (shift o v), inf_idem]

lemma layer_suffix_val {a : ℝ} (ha : a + v.val = w) (x : BTWin o w) :
    (layer a v x).val.val = shift x.val.val (-a) ⊔ o := by
  rw [layer, val_val_clip, inf_eq_left.mpr]
  simpa [← ha, add_comm a] using shift_mono x.val.upper (le_refl (-a))

lemma suffix_gc {a : ℝ} (ha : 0 ≤ a) (h : a + v.val = w) :
    GaloisConnection (layer a v : BTWin o w → BTWin o v)
      (fun y => clip o w (shift y.val.val a)) := by
  intro x y
  have hlo : o ≤ shift y.val.val a :=
    (shift_zero o).symm.trans_le (shift_mono y.val.lower ha)
  have hhi : shift y.val.val a ≤ shift o w := by
    simpa [← h, add_comm a] using shift_mono y.val.upper (le_refl a)
  rw [le_def, layer_suffix_val h, sup_le_iff, and_iff_left y.val.lower,
    le_def, val_val_clip_of_mem hlo hhi]
  constructor
  · intro hle
    simpa using shift_mono hle (le_refl a)
  · intro hle
    simpa using shift_mono hle (le_refl (-a))

variable [RankCC X]

lemma layer_ending_iSup {a : ℝ} (ha : 0 ≤ a) (h : a + v.val = w)
    {ι : Sort*} (f : ι → BTWin o w) :
    layer a v (⨆ i, f i) = ⨆ i, layer a v (f i) :=
  (suffix_gc ha h).l_iSup

lemma layer_gap_bound {a : ℝ} (h : Fits w a v) (x y : BTWin o w) :
    v.val * gap (layer a v x) (layer a v y) ≤ w.val * gap x y :=
  (system o).gap_layer_le h x y

lemma layer_len_bound {a : ℝ} (h : Fits w a v) {x y : BTWin o w} (hxy : x ≤ y) :
    v.val * (rk (layer a v y) - rk (layer a v x)) ≤ w.val * (rk y - rk x) :=
  (system o).len_layer_sub_le h hxy

lemma len_split {u : PosReal} (h : u.val + v.val = w) (x : BTWin o w) :
    w.val * rk x = u.val * rk (layer 0 u x) + v.val * rk (layer u v x) := by
  change _ = u.val * rk ((system o).layer 0 u x) + v.val * rk ((system o).layer u v x)
  have hu : u.val ≤ w := h ▸ le_add_of_nonneg_right v.property.le
  rw [(system o).len_layer_start hu x,
    (system o).len_layer_eq ⟨u.property.le, h.le⟩ x, h, GradeSys.cum_full]
  exact (add_sub_cancel _ _).symm

end OAI.NumberTheory.Langlands.BTWin
