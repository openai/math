module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Lens

/-! Global saturation on macroscopic intervals. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro.Obj

variable {I : Type} {e : Macro I}
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

/-- Saturation means full metric movement for the length gained.
We include a relative temperature-width bound instead of requiring common caps.
No locality hypotheses. -/
structure Sat (x : e.Obj X) (T : ℝ) (y : e.Obj X) : Prop where
  nonneg : 0 ≤ T
  le : x ≤ y
  upper : y ≤ x.shift T
  square : x.d2 y = T • (y.len - x.len)

variable {x y z : e.Obj X} {T s t : ℝ}

namespace Sat

lemma of_ge (hT : 0 ≤ T) (h : x ≤ y) (hu : y ≤ x.shift T)
    (k : T • (y.len - x.len) ≤ x.d2 y) : x.Sat T y :=
  ⟨hT, h, hu, le_antisymm (d2_bound_ord h hu) k⟩

lemma refl (x : e.Obj X) (hT : 0 ≤ T) : x.Sat T x :=
  ⟨hT, le_rfl, x.le_shift hT, by simp⟩

lemma trans (h : x.Sat T y) (k : y.Sat T z) (hu : z ≤ x.shift T) : x.Sat T z :=
  .of_ge h.nonneg (h.le.trans k.le) hu
    (by dlinarith [h.square, k.square, d2_chain h.le k.le])

lemma shift (h : x.Sat T y) (t : ℝ) : (x.shift t).Sat T (y.shift t) where
  nonneg := h.nonneg
  le := shift_le_shift.mpr h.le
  upper := by
    rw [shift_shift, add_comm, ← shift_shift]
    exact shift_le_shift.mpr h.upper
  square := by rw [d2_shift, h.square, len_shift, len_shift]; simp

lemma rotate (h : x.Sat T y) : y.Sat T (x.shift T) where
  nonneg := h.nonneg
  le := h.upper
  upper := shift_le_shift.mpr h.le
  square := by
    rw [d2_shift_right, d2_comm y x, h.square, len_shift]
    dlinarith

lemma rotate_iff : y.Sat T (x.shift T) ↔ x.Sat T y :=
  ⟨fun h => by simpa [shift_shift] using h.rotate.shift (-T), rotate⟩

lemma right (h : x.Sat T z) (k : x.Sat T y) (hy : y ≤ z) : y.Sat T z :=
  rotate_iff.mp (h.rotate.trans (k.shift T) (shift_le_shift.mpr hy))

lemma left (h : x.Sat T z) (k : y.Sat T z) (hy : x ≤ y) : x.Sat T y :=
  rotate_iff.mp (k.trans h.rotate (shift_le_shift.mpr hy))

/-- Transfer across a diamond; the width condition is automatic. -/
lemma opposite : (x ⊓ y).Sat T x ↔ y.Sat T (x ⊔ y) := by
  constructor
  · intro h
    refine ⟨h.nonneg, le_sup_right,
      sup_le (h.upper.trans (shift_le_shift.mpr inf_le_right)) (y.le_shift h.nonneg), ?_⟩
    rw [← d2_opposite, h.square]
    congr 1
    dlinarith [valuation x y]
  · intro h
    refine ⟨h.nonneg, inf_le_left, ?_, ?_⟩
    · rw [inf_shift]
      exact le_inf (x.le_shift h.nonneg) (le_sup_left.trans h.upper)
    · rw [d2_opposite, h.square]
      congr 1
      dlinarith [valuation x y]

lemma tensor {u v : e.Obj Y} (h : x.Sat T y) (k : u.Sat T v) :
    (x.tensor u).Sat T (y.tensor v) where
  nonneg := h.nonneg
  le := tensor_mono h.le k.le
  upper := by rw [tensor_shift]; exact tensor_mono h.upper k.upper
  square := by rw [d2_tensor, len_tensor, len_tensor, h.square, k.square]; dlinarith

lemma tensor_iff {u v : e.Obj Y} :
    (x.tensor u).Sat T (y.tensor v) ↔ x.Sat T y ∧ u.Sat T v := by
  refine ⟨fun h => ?_, fun h => h.1.tensor h.2⟩
  obtain ⟨a,b⟩ := tensor_le_tensor.mp h.le
  have up := h.upper
  rw [tensor_shift, tensor_le_tensor] at up
  have sq := h.square
  rw [d2_tensor, len_tensor, len_tensor] at sq
  exact ⟨.of_ge h.nonneg a up.1 (by dlinarith [sq, d2_bound_ord b up.2]),
    .of_ge h.nonneg b up.2 (by dlinarith [sq, d2_bound_ord a up.1])⟩

lemma ses {j : Wire Y X} {q : Wire X Z} (h : e.SES j q)
    (hxy : x ≤ y) (up : y ≤ x.shift T)
    (hk : (x.ins j).Sat T (y.ins j)) (hq : (x.out q).Sat T (y.out q)) :
    x.Sat T y := by
  apply of_ge hk.nonneg hxy up
  have d := d2_ses x y h
  rw [hk.square, hq.square, ← smul_add,
    show (y.ins j).len - (x.ins j).len + ((y.out q).len - (x.out q).len) =
      y.len - x.len by dlinarith [x.len_ses h, y.len_ses h]] at d
  exact d

end Sat

lemma Lens.sat_iff {F : e.Obj X → e.Obj Y} (hF : Lens F) (h : Sharp F x y) :
    (F x).Sat T (F y) ↔ x.Sat T y := by
  constructor
  · intro k
    refine ⟨k.nonneg, h.le, ?_, ?_⟩
    · rw [← D_eq_zero, ← hF.Dsharp h ⟨h.le,le_rfl⟩ ⟨le_rfl,h.le⟩ k.nonneg]
      exact D_eq_zero.mpr k.upper
    · rw [← hF.square h, k.square, h.len]
  · intro k
    exact ⟨k.nonneg, hF.mono k.le,
      (hF.mono k.upper).trans_eq (hF.shift ..),
      by rw [hF.square h, h.len, k.square]⟩

namespace Sat

lemma parts {j : Wire Y X} {q : Wire X Z} (k : x.Sat T y) (h : e.SES j q) :
    (x.ins j).Sat T (y.ins j) ↔ (x.out q).Sat T (y.out q) := by
  obtain ⟨z,xz,zy,hi,ho⟩ := exists_split h k.le
  rw [← hi, ← ho,
      (ins_lens h.inj).sat_iff ((sharp_ins_iff h zy).mpr ho),
      (out_lens h.surj).sat_iff ((sharp_out_iff h xz).mpr hi.symm)]
  exact ⟨fun k' => k.left k' xz, fun k' => k.right k' zy⟩

/-! ## Chord criterion -/

lemma chord_bound (le : x ≤ y) (up : y ≤ x.shift T) (ht : t ∈ Set.Icc 0 T) :
    T • y.D (x.shift t) ≤ (T - t) • (y.len - x.len) := by
  simpa [D_of_ge le, D_eq_zero.mpr up] using D_chord y x ht.1 ht.2

/-- Midpoint test for saturation. -/
lemma midpoint_iff (hT : 0 ≤ T) (le : x ≤ y) (up : y ≤ x.shift T) :
    x.Sat T y ↔ 2 • y.D (x.shift (T/2)) = y.len - x.len := by
  rcases hT.eq_or_lt with rfl | pos
  · obtain rfl := le.antisymm (by simpa using up)
    simp [refl x hT]
  have hp : 0 < T/2 := half_pos pos
  let m := y ⊓ x.shift (T/2)
  let j := y ⊔ x.shift (T/2)
  have mj : m ≤ j := inf_le_left.trans le_sup_left
  have upper : j ≤ m.shift (T/2) := by
    rw [show m = y ⊓ x.shift (T/2) from rfl, inf_shift, shift_shift, add_halves]
    exact le_inf (sup_le (y.le_shift hp.le) (shift_le_shift.mpr le))
      (sup_le up (shift_mono le_rfl (by linarith)))
  have v : j.len + m.len = y.len + (x.len + (T/2) • e.span X) := by
    rw [← len_shift]; exact valuation ..
  have d : m.d2 j = x.d2 y + T • (x.len - y.len) + (T/2)^2 • e.span X := by
    dsimp [m,j]
    rw [d2_diamond, d2_shift_right, d2_comm y x, show 2*(T/2) = T by ring]
  rw [D_len_inf]
  change _ ↔ 2 • (y.len - m.len) = _
  constructor
  · intro h
    have ll := len_mono upper
    rw [len_shift] at ll
    have lo : (T/2) • e.span X ≤ j.len - m.len :=
      (smul_le_smul_iff_of_pos_left hp).mp
        (by dlinarith [h.square, d, d2_bound_ord mj upper])
    dlinarith [v,ll,lo]
  · intro h
    have je : j = m.shift (T/2) := eq_of_len upper (by rw [len_shift]; dlinarith [h,v])
    rw [je, d2_shift_self] at d
    exact ⟨hT, le, up, by dlinarith [d]⟩

lemma chord (h : x.Sat T y) (ht : t ∈ Set.Icc 0 T) :
    T • y.D (x.shift t) = (T-t) • (y.len - x.len) := by
  have hu : T - t ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  have cv := D_convex y x t (T-t) (show (1:ℝ)/2 ∈ Set.Icc 0 1 by constructor <;> norm_num)
  rw [show (1-1/2)*t+1/2*(T-t) = T/2 by ring] at cv
  have c : y.len - x.len ≤ y.D (x.shift t) + y.D (x.shift (T-t)) := by
    dlinarith [cv, (midpoint_iff h.nonneg h.le h.upper).mp h]
  dlinarith [smul_le_smul_of_nonneg_left c h.nonneg,
    chord_bound h.le h.upper ht, chord_bound h.le h.upper hu]

lemma of_chord (hT : 0 ≤ T) (le : x ≤ y) (up : y ≤ x.shift T)
    (h : ∀ t ∈ Set.Icc 0 T, T • y.D (x.shift t) = (T-t) • (y.len - x.len)) :
    x.Sat T y := by
  rcases hT.eq_or_lt with rfl | pos
  · obtain rfl := le.antisymm (by simpa using up)
    exact .refl _ hT
  apply (midpoint_iff hT le up).mpr
  apply smul_right_injective _ pos.ne'
  dlinarith [h (T/2) ⟨by linarith,by linarith⟩]

lemma chord_len (h : x.Sat T y) (ht : t ∈ Set.Icc 0 T) :
    T • ((y ⊓ x.shift t).len - x.len) = t • (y.len - x.len) := by
  have c := h.chord ht
  rw [D_len_inf] at c
  dlinarith [c]

lemma chord_obj (h : x.Sat T y) (ht : t ∈ Set.Icc 0 T) :
    y ⊓ x.shift t = y.shift (t-T) ⊔ x := by
  rcases h.nonneg.eq_or_lt with rfl | pos
  · obtain rfl := ht.1.antisymm ht.2
    obtain rfl := h.le.antisymm (by simpa using h.upper)
    simp
  have hu : T - t ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  rw [show t-T = -(T-t) by ring]
  symm
  apply eq_of_len
  · refine le_inf (sup_le (y.neg_shift_le hu.1) h.le) (sup_le ?_ (x.le_shift ht.1))
    have hl := (shift_le_shift (t := -(T-t))).mpr h.upper
    rwa [shift_shift, show T + -(T-t) = t by ring] at hl
  · have c := h.chord hu
    rw [← D_neg_shift, D_len_sup] at c
    apply (smul_le_smul_iff_of_pos_left pos).mp
    dlinarith [h.chord_len ht,c]

lemma of_mid_obj (hT : 0 ≤ T) (le : x ≤ y) (up : y ≤ x.shift T)
    (eq : y ⊓ x.shift (T/2) = y.shift (-(T/2)) ⊔ x) : x.Sat T y := by
  apply (midpoint_iff hT le up).mpr
  have l := D_len_inf y (x.shift (T/2))
  rw [eq] at l
  have k := D_len_sup (y.shift (-(T/2))) x
  rw [D_neg_shift] at k
  dlinarith [l,k]

lemma path (h : x.Sat T y) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    (y ⊓ x.shift s).Sat (t-s) (y ⊓ x.shift t) := by
  apply of_mid_obj (sub_nonneg.mpr hst) (inf_le_inf le_rfl (shift_mono le_rfl hst))
  · rw [inf_shift, shift_shift, add_sub_cancel]
    exact inf_le_inf (y.le_shift (by linarith)) le_rfl
  let u := (t-s)/2
  have hu : 0 ≤ u := by unfold u; linarith
  have r : s + u = t - u := by unfold u; ring
  have hsu : s + u ≤ t := by linarith
  calc
    _ = y ⊓ x.shift (s+u) := by
      rw [inf_shift, shift_shift, inf_inf_inf_comm,
        inf_eq_left.mpr (y.le_shift hu),
        inf_eq_right.mpr (shift_mono le_rfl hsu)]
    _ = y.shift (s+u-T) ⊔ x := h.chord_obj ⟨add_nonneg hs hu, hsu.trans ht⟩
    _ = (y ⊓ x.shift t).shift (-u) ⊔ (y ⊓ x.shift s) := by
      rw [h.chord_obj ⟨hs.trans hst,ht⟩, h.chord_obj ⟨hs,hst.trans ht⟩, sup_shift,
        shift_shift, show t-T + -u = s+u-T by linarith,
        sup_sup_sup_comm, sup_eq_right.mpr (x.neg_shift_le hu),
        sup_eq_left.mpr (shift_mono le_rfl (by linarith))]

lemma recover (h : x.Sat T y) (small : (y.len - x.len).Small)
    (low : x ≤ z) (close : ∀ t : ℝ, 0 < t → y ≤ z.shift t) : y ≤ z := by
  rcases h.nonneg.eq_or_lt with rfl | pos
  · exact (show y ≤ x by simpa using h.upper).trans low
  rw [← D_eq_zero]
  apply le_antisymm _ (D_nonneg ..)
  apply (smul_le_smul_iff_of_pos_left pos).mp
  rw [smul_zero]
  apply Dim.le_of_eps_smul small
  intro t ht
  rw [zero_add]
  let s := min t T
  have hs : 0 < s := lt_min ht pos
  have hs' : T-s ∈ Set.Icc 0 T :=
    ⟨sub_nonneg.mpr (min_le_right ..), sub_le_self _ hs.le⟩
  have p : y ⊓ x.shift (T-s) ≤ z := by
    rw [h.chord_obj hs', show T-s-T = -s by ring]
    refine sup_le ?_ low
    simpa [shift_shift] using (shift_le_shift (t := -s)).mpr (close s hs)
  have d : y.D z ≤ y.D (x.shift (T-s)) := by
    refine (D_mono le_rfl p).trans_eq ?_
    rw [D_of_ge inf_le_left, D_len_inf]
  refine (smul_le_smul_of_nonneg_left d pos.le).trans ?_
  rw [h.chord hs', sub_sub_cancel]
  exact smul_le_smul_of_nonneg_right (min_le_left ..) (sub_nonneg.mpr (len_mono h.le))

end Sat
end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
