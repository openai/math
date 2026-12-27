module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Presentations


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row Mat Program

variable {A B C D : Slot} {a b : Gauge} {e : Env}

namespace Env
variable (e)

theorem value_change (u : BasisChange B A) (G : e.Gen A) :
    e.value a (G.push u.surj) = e.value a G + e.tally a (e.jac u.mat) := by
  simp [RowData.value, e.law.change]

private theorem surj_tri {f : Op A C} {g : Op B D}
    (hf : f.Surj) (hg : g.Surj) (k : Op A D) :
    (block f k 0 g).Surj := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  refine ⟨block u (-(u ◆ k ◆ v)) 0 v, ?_⟩
  simp only [block_mm, hv, hu, mm_neg, ← mm_assoc, one_mm]
  simp; exact bidi_one

private def rotMat (A B C : Slot) : Op (A + C + B) (A + B + C) :=
  block (inl A C ℂ ◆ fst A B ℂ) (inr A C ℂ) (snd A B ℂ) 0

private theorem rot_inv : rotMat A B C ◆ rotMat A C B = 1 := by
  simp [rotMat, block_mm, sum_proj]
  exact bidi_one

private def rot (A B C : Slot) : BasisChange (A + C + B) (A + B + C) :=
  ⟨_, _, rot_inv, rot_inv⟩

private theorem rot_unitary : (rot A B C).Unitary := by
  change (rotMat A B C).adj = rotMat A C B
  unfold rotMat
  rw [block_cols]
  simp [block]

private theorem shuffle {g : Op (A + C) (A + B)}
    (hg : g ◆ inl A B ℂ = inl A C ℂ) :
    ∃ u : BasisChange (A + C + B) (A + B + C),
      e.jac u.mat = 0 ∧ u.mat = block g (inr A C ℂ) (snd A B ℂ) 0 := by
  refine ⟨(BasisChange.shear (g ◆ inr A B ℂ)).mul (rot A B C), ?_, ?_⟩
  · rw [BasisChange.mul_mat, e.jac_mm _ (rot A B C).surj, e.jac_shear,
      e.jac_unitary rot_unitary, add_zero]
  · have t : inl A C ℂ ◆ fst A B ℂ + g ◆ inr A B ℂ ◆ snd A B ℂ = g := by
      rw [← hg, mm_assoc, ← mm_add, sum_proj, mm_one]
    simp [rot, rotMat, block_mm, t]

/-- Fundamental comparison. The semantic inclusion has a column witness.
Combining G with the secondary rows of H we complete to an upper triangular
generator, which after row coordinate change maps into H plus G's secondary rows. -/
theorem present_le (G : e.Gen (A + B)) (H : e.Gen (A + C))
    (hG : e.Fits a (A + B)) (hH : e.Fits a (A + C))
    (h : pull (inl A B ℂ) (e.gen G) ≤ pull (inl A C ℂ) (e.gen H)) :
    e.value a G - e.value a (G.push surj_snd) ≤
      e.value a H - e.value a (H.push surj_snd) := by
  obtain ⟨g, hg, hg'⟩ := (e.witness _ _ inj_inl _).mp ((push_le ..).mpr h)
  obtain ⟨l, hl, he⟩ := (e.sends ..).mp hg'
  obtain ⟨u, hu, hu'⟩ := shuffle e hg

  let y := inl A B ℂ ◆ fst A C ℂ ◆ H.row
  let S := H.push surj_snd
  let D : e.Gen (A + B + C) :=
    ⟨_, e.sum G.lay H.lay, _, surj_tri G.full S.full y⟩
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  calc
    _ = e.value a (G.plus S) := (e.law.plus (hG.add hH.right) ..).symm
    _ ≤ e.value a D := e.law.triangular (hG.add hH.right) G S y _
    _ = e.value a (D.push u.surj) := by rw [e.value_change, hu, map_zero, add_zero]
    _ ≤ _ := by
      rw [← e.law.plus (hH.add hG.right)]
      apply e.law.mono (hH.add hG.right)
      rw [Layers.Gen.below_iff]
      dsimp only [D, S, Layers.Gen.push, Layers.Gen.plus]
      refine ⟨block l 1 1 0, ?_, ?_⟩
      · have r := e.law.layers
        exact r.rows (r.cols hl (r.one _)) (r.cols (r.one G.lay) .zero)
      · have k : g ◆ y + inr A C ℂ ◆ snd A C ℂ ◆ H.row = H.row := by
          dsimp [y]
          rw [← mm_assoc g, hg, ← mm_assoc, ← mm_assoc, ← add_mm, sum_proj, one_mm]
        have ky : snd A B ℂ ◆ y = 0 := by simp [y]
        simp [hu', bidi, block_mm, he, k, ky]

end Env

namespace Layers.Gen

theorem push_congr {l : Layers} (G : l.Gen A) {f g : Op B A}
    (hf : f.Surj) (hg : g.Surj) (h : f = g) : G.push hf = G.push hg := by subst h; rfl

end Layers.Gen

namespace Program

theorem v_present (G : e.Gen (A + B)) (h : e.Fits a (A + B)) :
    (pull (inl A B ℂ) (e.gen G)).v a = e.value a G - e.value a (G.push surj_snd) := by
  have p : (pull (inl A B ℂ) (e.gen G)).PP a := ⟨_, _, h, rfl⟩
  rw [v, _root_.dite_eq_left p]
  obtain ⟨k, he⟩ := p.choose_spec.choose_spec
  exact (e.present_le _ _ k h he.ge).antisymm (e.present_le _ _ h k he.le)

variable {x y : Program e A}

theorem v_mono (hx : x.PP a) (hy : y.PP a) (h : x ≤ y) : x.v a ≤ y.v a := by
  obtain ⟨_, _, k, rfl⟩ := hx
  obtain ⟨_, _, l, rfl⟩ := hy
  rw [v_present _ k, v_present _ l]
  exact e.present_le _ _ k l h

theorem v_resize (hx : x.PP a) (hab : e.GLe a b) :
    x.v b = e.resize a b (x.v a) := by
  obtain ⟨_, _, k, rfl⟩ := hx
  rw [v_present _ k, v_present _ (k.mono hab), map_sub]
  simp only [RowData.value, hab.resize_tally]

theorem v_present_push (G : e.Gen (A + B)) (h : e.Fits a (A + B))
    {f : Op C A} (hf : f.Surj) :
    ((pull (inl A B ℂ) (e.gen G)).push f).v a =
      e.value a (G.push (hf.bidi .one)) - e.value a (G.push surj_snd) := by
  rw [cross_inl, e.push_gen G (hf.bidi .one), v_present _ (h.surj (hf.bidi .one)),
    G.push_push, G.push_congr (surj_snd.mm (hf.bidi .one)) surj_snd (by simp)]

theorem v_change (hx : x.PP a) (u : BasisChange B A) :
    (x.push u.mat).v a = x.v a + e.tally a (e.jac u.mat) := by
  obtain ⟨C, G, h, rfl⟩ := hx
  have k := e.value_change (a:=a) (u.bidi (.refl C)) G
  simp only [BasisChange.bidi_mat, BasisChange.refl_mat, e.jac_bidi u.surj .one,
    e.jac_one, add_zero] at k
  rw [v_present_push G h u.surj, v_present G h, k, add_sub_right_comm]

theorem v_pull_change (hx : x.PP a) (u : BasisChange A B) :
    (x.pull u.mat).v a = x.v a - e.tally a (e.jac u.mat) := by
  rw [pull_change]
  simpa [e.jac_inv, sub_eq_add_neg] using v_change hx u.symm

theorem v_unitary (hx : x.PP a) {u : BasisChange B A} (hu : u.Unitary) :
    (x.push u.mat).v a = x.v a := by
  rw [v_change hx, e.jac_unitary hu, map_zero, add_zero]

theorem v_perm (hx : x.PP a) (s : Reindex A B) :
    (x.push (s.mat ℂ)).v a = x.v a := v_unitary hx (.perm s)

theorem v_present_orth (G : e.Gen A) (h : e.Fits a A)
    {i : Op A B} {p : Op C A} (s : OPair i p) :
    (pull i (e.gen G)).v a = e.value a G - e.value a (G.push s.surj) := by
  have k : s.frame.mat ◆ inl B C ℂ = i := by simp
  have l : (e.gen G).pull s.frame.mat = e.gen (G.push s.frame.symm.surj) :=
    (pull_change ..).trans (e.push_gen ..)
  calc
    _ = (pull (inl B C ℂ) ((e.gen G).pull s.frame.mat)).v a := by rw [pull_pull, k]
    _ = _ := by
      rw [l, v_present _ (h.change s.frame.symm), e.value_change,
        e.jac_unitary s.unitary.symm, map_zero, add_zero,
        G.push_push, G.push_congr (surj_snd.mm s.frame.symm.surj) s.surj (by simp)]

theorem v_gen (G : e.Gen A) (h : e.Fits a A) :
    (e.gen G).v a = e.value a G := by
  simpa [RowData.value, e.law.empty] using v_present_orth G h .left_only

theorem v_zero (h : e.Fits a A) : (0 : Program e A).v a = 0 :=
  (v_gen (e.base A) h).trans (e.law.portal_zero h (e.law.portal_base A))

end Program

variable {x y : Program e A} {z : Program e B}

theorem OPair.grade {i : Op A B} {p : Op C A} (s : OPair i p) (hx : x.PP a) :
    (x.pull i).v a + (x.push p).v a = x.v a := by
  obtain ⟨D, G, h, rfl⟩ := hx
  rw [pull_pull, v_present_orth G h (s.add_right D), v_present_push G h s.surj,
    v_present G h, sub_add_sub_cancel]

theorem Splits.grade {i : Op A B} {p : Op C A} (s : Splits i p)
    (hx : x.PP a) (hy : y.PP a) :
    ((x.pull i).v a - (y.pull i).v a) + ((x.push p).v a - (y.push p).v a) =
      x.v a - y.v a := by
  obtain ⟨u, rfl, rfl⟩ := s
  rw [← pull_pull, ← pull_pull, ← push_push, ← push_push,
    ← pull_change, ← pull_change, sub_add_sub_comm,
    OPair.inl.grade (hx.pull u.inj), OPair.inl.grade (hy.pull u.inj),
    v_pull_change hx, v_pull_change hy, sub_sub_sub_cancel_right]

namespace Program

theorem v_sum (hx : x.PP a) (hz : z.PP a) :
    (x.sum z).v a = x.v a + z.v a := by
  simpa using (OPair.inl.grade (hx.sum hz)).symm

theorem v_cut_extend (hx : x.PP a) (hz : z.PP a) (f : Op B A) :
    (x.cut f z).v a + (x.extend f z).v a = x.v a + z.v a := by
  let u := BasisChange.shear f
  have h := OPair.inr.grade ((hz.sum hx).push u.surj)
  rw [v_change (hz.sum hx), v_sum hz hx, push_push, push_change, pull_pull] at h
  dsimp [u] at h
  rw [e.jac_shear] at h
  simpa [cut, extend, inf_comm, sup_comm, add_comm] using h

theorem v_inf_sup (hx : x.PP a) (hy : y.PP a) :
    (x ⊓ y).v a + (x ⊔ y).v a = x.v a + y.v a := by
  simpa using v_cut_extend hx hy 1

theorem v_shift (hx : x.PP a) (s) :
    (x.shift s).v a = x.v a + e.cash (e.mass a A * s) := by
  rw [shift, v_change hx, e.jac_lift, ← e.weight_cash]
  exact congrArg (x.v a + ·) (hx.fits.weight_ζ (fun _ => s)).symm

/-! ## Directed fee -/

variable {w t : Program e A}

@[simp] theorem fee_self : fee a x x = 0 := by simp [fee]

theorem fee_eq_zero (h : x ≤ y) : fee a x y = 0 := by simp [fee, h]

theorem fee_eq (h : y ≤ x) : fee a x y = x.v a - y.v a := by simp [fee, h]

theorem fee_sub (a) (x y : Program e A) :
    fee a x y - fee a y x = x.v a - y.v a := by
  rw [fee, fee, sup_comm, sub_sub_sub_cancel_left]

theorem fee_nonneg (hx : x.PP a) (hy : y.PP a) : 0 ≤ fee a x y :=
  sub_nonneg.mpr (v_mono hy (hx.sup hy) le_sup_right)

theorem sub_le_fee (hx : x.PP a) (hy : y.PP a) :
    x.v a - y.v a ≤ fee a x y := by
  rw [← fee_sub]
  exact sub_le_self _ (fee_nonneg hy hx)

theorem fee_inf (hx : x.PP a) (hy : y.PP a) :
    fee a x y = x.v a - (x ⊓ y).v a := by
  rw [fee, sub_eq_sub_iff_add_eq_add, add_comm, v_inf_sup hx hy]

theorem fee_mono (hx : x.PP a) (hy : y.PP a) (hw : w.PP a)
    (h : x ≤ y) : fee a x w ≤ fee a y w :=
  sub_le_sub_right (v_mono (hx.sup hw) (hy.sup hw) (sup_le_sup_right h w)) _

theorem fee_anti (hw : w.PP a) (hx : x.PP a) (hy : y.PP a)
    (h : x ≤ y) : fee a w y ≤ fee a w x := by
  rw [fee_inf hw hy, fee_inf hw hx]
  exact sub_le_sub_left (v_mono (hw.inf hx) (hw.inf hy) (inf_le_inf_left w h)) _

theorem fee_triangle (hx : x.PP a) (hy : y.PP a) (hw : w.PP a) :
    fee a x w ≤ fee a x y + fee a y w := calc
  _ ≤ fee a (x ⊔ y) w := fee_mono hx (hx.sup hy) hw le_sup_left
  _ = fee a x (y ⊔ w) + fee a y w := by rw [fee, fee, fee, sup_assoc, sub_add_sub_cancel]
  _ ≤ _ := add_le_add (fee_anti hx hy (hy.sup hw) le_sup_left) le_rfl

theorem fee_split {s : Op A B} {p : Op C A} (h : Splits s p)
    (hx : x.PP a) (hy : y.PP a) :
    fee a (x.pull s) (y.pull s) + fee a (x.push p) (y.push p) ≤ fee a x y := by
  conv_rhs => rw [fee, ← h.grade (hx.sup hy) hy]
  rw [fee, fee, push_sup]
  gcongr
  exact v_mono ((hx.pull h.inj).sup (hy.pull h.inj)) ((hx.sup hy).pull h.inj)
    (sup_le (pull_mono _ le_sup_left) (pull_mono _ le_sup_right))

theorem fee_pull_le (hx : x.PP a) (hy : y.PP a) {f : Op A B} (hf : f.Inj) :
    fee a (x.pull f) (y.pull f) ≤ fee a x y := by
  obtain ⟨_, _, s⟩ := hf.splits
  exact le_trans (le_add_of_nonneg_right (fee_nonneg (hx.push s.surj) (hy.push s.surj)))
    (fee_split s hx hy)

theorem fee_push_le (hx : x.PP a) (hy : y.PP a) {f : Op B A} (hf : f.Surj) :
    fee a (x.push f) (y.push f) ≤ fee a x y := by
  obtain ⟨_, _, s⟩ := hf.splits
  exact le_trans (le_add_of_nonneg_left (fee_nonneg (hx.pull s.inj) (hy.pull s.inj)))
    (fee_split s hx hy)

theorem fee_change (hx : x.PP a) (hy : y.PP a) (u : BasisChange B A) :
    fee a (x.push u.mat) (y.push u.mat) = fee a x y := by
  rw [fee, fee, ← push_sup, v_change (hx.sup hy), v_change hy, add_sub_add_right_eq_sub]

theorem fee_shift (hx : x.PP a) (hy : y.PP a) (s) :
    fee a (x.shift s) (y.shift s) = fee a x y := fee_change hx hy _

theorem fee_resize (hx : x.PP a) (hy : y.PP a) (hab : e.GLe a b) :
    fee b x y = e.resize a b (fee a x y) := by
  rw [fee, fee, v_resize (hx.sup hy) hab, v_resize hy hab, map_sub]

variable {z' : Program e B}

theorem fee_sum (hx : x.PP a) (hy : y.PP a) (hz : z.PP a) (hz' : z'.PP a) :
    fee a (x.sum z) (y.sum z') = fee a x y + fee a z z' := by
  rw [fee, fee, fee, ← sum_sup, v_sum (hx.sup hy) (hz.sup hz'), v_sum hy hz',
    sub_add_sub_comm]

theorem fee_extend (hx : x.PP a) (hy : y.PP a) (hz : z.PP a) (hz' : z'.PP a) (f : Op B A) :
    fee a (x.extend f z) (y.extend f z') ≤ fee a x y + fee a z z' := by
  rw [← fee_sum hx hy hz hz', extend_eq, extend_eq]
  exact fee_push_le (hx.sum hz) (hy.sum hz') ⟨_, cols_inr ..⟩

theorem fee_cut (hx : x.PP a) (hy : y.PP a) (hz : z.PP a) (hz' : z'.PP a) (f : Op B A) :
    fee a (x.cut f z) (y.cut f z') ≤ fee a x y + fee a z z' := by
  rw [← fee_sum hx hy hz hz', cut_eq, cut_eq]
  exact fee_pull_le (hx.sum hz) (hy.sum hz') ⟨_, fst_rows ..⟩

theorem fee_sup_sup (hx : x.PP a) (hy : y.PP a) (hw : w.PP a) (ht : t.PP a) :
    fee a (x ⊔ w) (y ⊔ t) ≤ fee a x y + fee a w t := by
  simpa using fee_extend hx hy hw ht 1

theorem fee_inf_inf (hx : x.PP a) (hy : y.PP a) (hw : w.PP a) (ht : t.PP a) :
    fee a (x ⊓ w) (y ⊓ t) ≤ fee a x y + fee a w t := by
  simpa using fee_cut hx hy hw ht 1

/-- Both presentations and equivalent up to zero fee (at this gauge). -/
structure Same (a : Gauge) (x y : Program e A) : Prop where
  left : x.PP a
  right : y.PP a
  lr : fee a x y = 0
  rl : fee a y x = 0

namespace Same

theorem mk_le (hx : x.PP a) (hy : y.PP a) (h : fee a x y ≤ 0) (k : fee a y x ≤ 0) :
    Same a x y := ⟨hx, hy, h.antisymm (fee_nonneg hx hy), k.antisymm (fee_nonneg hy hx)⟩

theorem of_le (hx : x.PP a) (hy : y.PP a) (hxy : x ≤ y) (h : x.v a = y.v a) :
    Same a x y :=
  ⟨hx, hy, fee_eq_zero hxy, by rw [fee_eq hxy, h, sub_self]⟩

theorem refl (hx : x.PP a) : Same a x x := ⟨hx, hx, fee_self, fee_self⟩
@[symm] theorem symm (h : Same a x y) : Same a y x := ⟨h.right, h.left, h.rl, h.lr⟩

theorem v (h : Same a x y) : x.v a = y.v a := by
  rw [← sub_eq_zero, ← fee_sub, h.lr, h.rl, sub_self]

theorem trans (h : Same a x y) (k : Same a y w) : Same a x w := by
  apply mk_le h.left k.right
  · simpa [h.lr, k.lr] using fee_triangle h.left h.right k.right
  · simpa [h.rl, k.rl] using fee_triangle k.right h.right h.left

theorem mono (h : Same a x y) (hab : e.GLe a b) : Same b x y :=
  ⟨h.left.mono hab, h.right.mono hab, by rw [fee_resize h.left h.right hab, h.lr, map_zero],
    by rw [fee_resize h.right h.left hab, h.rl, map_zero]⟩

theorem pull (h : Same a x y) {f : Op A B} (hf : f.Inj) :
    Same a (x.pull f) (y.pull f) :=
  mk_le (h.left.pull hf) (h.right.pull hf)
    ((fee_pull_le h.left h.right hf).trans h.lr.le)
    ((fee_pull_le h.right h.left hf).trans h.rl.le)

theorem push (h : Same a x y) {f : Op B A} (hf : f.Surj) :
    Same a (x.push f) (y.push f) :=
  mk_le (h.left.push hf) (h.right.push hf)
    ((fee_push_le h.left h.right hf).trans h.lr.le)
    ((fee_push_le h.right h.left hf).trans h.rl.le)

theorem shift (h : Same a x y) (s) : Same a (x.shift s) (y.shift s) :=
  h.push (e.lift A s).surj

theorem sum (h : Same a x y) (k : Same a z z') :
    Same a (x.sum z) (y.sum z') :=
  ⟨h.left.sum k.left, h.right.sum k.right,
    by rw [fee_sum h.left h.right k.left k.right, h.lr, k.lr, add_zero],
    by rw [fee_sum h.right h.left k.right k.left, h.rl, k.rl, add_zero]⟩

theorem extend (h : Same a x y) (k : Same a z z') (f : Op B A) :
    Same a (x.extend f z) (y.extend f z') := by
  rw [extend_eq, extend_eq]; exact (h.sum k).push ⟨_, cols_inr ..⟩

theorem cut (h : Same a x y) (k : Same a z z') (f : Op B A) :
    Same a (x.cut f z) (y.cut f z') := by
  rw [cut_eq, cut_eq]; exact (h.sum k).pull ⟨_, fst_rows ..⟩

theorem sup (h : Same a x y) (k : Same a w t) : Same a (x ⊔ w) (y ⊔ t) := by
  simpa using h.extend k 1

theorem inf (h : Same a x y) (k : Same a w t) : Same a (x ⊓ w) (y ⊓ t) := by
  simpa using h.cut k 1

theorem fee (h : Same a x y) (k : Same a w t) : fee a x w = fee a y t := by
  rw [Program.fee, Program.fee, (h.sup k).v, k.v]

end Same
end Program
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
