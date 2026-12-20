module
public import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Move
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Rectangle
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Rect
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Matches

/-!
# Matched rectangles and power tests

The relay advances a packet rectangle into a packet cross if
the source cost (sum of depths) plus e covers target cost.
Commute packet-wall tests through; use the diagonal wall's
vanishing along rectangular jets.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet Arr Ob LitMult

variable {T : Tower} {W : Coh} {a : ℕ}

private lemma mpd {b : Frame a} {A : HMat ℕ} (h : b.OK A) :
    (A.onSet b.mark).PD b.mark := ⟨h.width_mark, h.pd_mark⟩

private lemma mpd_sub {b : Frame a} {A D : HMat ℕ} (h : b.Fits A D) :
    (A.onSet b.mark - D).PD b.mark := h.mark_sub ▸ mpd h.sub

variable (M : Mix T W a)

section
variable [W.Here] [M.Action] {b c : Frame a} {A B D : HMat ℕ} {u : LitMult T.E}

private lemma mult_left_im (ha : b.Apart c) (hf : b.Fits A D) (hb : c.OK B) (hu : Adm D u) :
    (M.mult (b⊔c) (A+B) D u).im =
      (M.mult b A D u).im * (W.η.ob (M.obj c B)).full := by
  have h := M.mult_tensor ha hf hb.fits_zero hu .one
  rw [add_zero, mul_one, M.mult_one hb] at h
  rw [h, im_mul, im_id]

private lemma mult_right_im (ha : b.Apart c) (hb : b.OK A) (hf : c.Fits B D) (hu : Adm D u) :
    (M.mult (b⊔c) (A+B) D u).im =
      (W.η.ob (M.obj b A)).full * (M.mult c B D u).im := by
  have h := M.mult_tensor ha hb.fits_zero hf .one hu
  rw [zero_add, one_mul, M.mult_one hb] at h
  rw [h, im_mul, im_id]

end

variable [W.Zonal] [M.Transfer] [WallGeometry] [Arithmetic]

private lemma match_grid {b : Frame a} {A : HMat ℕ} {v : QRow ℕ} {e : ℚ}
    (hv : b.Row v) (he : 0 ≤ e) (fit : b.Fits A (e • v.sq)) (d : ℕ → ℚ)
    (hd : ∀ i ∈ b.mark, 0 ≤ d i)
    (hf : ∀ i ∈ b.mark, b.Fits A (d i • (QMat.unitRow i).sq))
    (sum : ∑ i ∈ b.mark, d i ≤ e)
    (hsum : b.Fits A (∑ i ∈ b.mark, d i • (QMat.unitRow i).sq))
    {U} (hu : ∀ i ∈ b.mark, (M.wallMult b A (QMat.unitRow i) 0 (d i)).im ≤ U) :
    (M.wallMult b A v 0 e).im ≤ U := by
  have match_result := WallGeometry.imgLE_matched T.E Finset.Subset.rfl fit.valid.color_mark
    hv.integral hv.cols hv.ne .zero (fun _ _ => .zero) (T.E.matches_origin ..)
    he hd sum (mpd fit.ok) (mpd_sub fit) (mpd_sub hsum)
  exact (M.im_le fit (hv.adm 0 he) (fun i => hf _ i.prop)
      (fun i => (fit.valid.row_unitRow i.prop).adm 0 (hd _ i.prop)) match_result).trans
    (Finset.sup_le fun i _ => hu _ i.prop)

namespace Market.Move

variable {M} {S : Market M} [M.Action] (m : S.Move)

private noncomputable abbrev wm (M : Mix T W a) (p : Post a) (A : HMat ℕ) :=
  M.wallMult p.fr A (QMat.unitRow p.z) 0

private lemma matched {A B : HMat ℕ} {i j : ℚ}
    (fit : m.block.Fits (A+B) m.diag)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (sum : i+j ≤ m.e)
    (fi : m.p.fr.Fits A (i • m.p.sq)) (fj : m.q.fr.Fits B (j • m.q.sq)) :
    (M.mult m.block (A+B) m.diag m.theta).im ≤
      (W.η.ob (M.obj m.p.fr A)).cross (W.η.ob (M.obj m.q.fr B))
        (wm M m.p A i).im (wm M m.q B j).im := by
  unfold Post.sq at fi fj
  have ne := m.twins.apart.z
  let d k := if k = m.p.z then i else j
  have e : m.block.mark = {m.p.z, m.q.z} := by simp [block]
  refine match_grid M m.row m.pos.le fit d ?_ ?_ ?_ ?_ ?_
  · intro _ _; unfold d; split <;> assumption
  · simp only [e, Finset.mem_insert, Finset.mem_singleton]
    rintro k (rfl|rfl)
    · simpa [d] using fi.add_right fj.ok m.apart
    · simpa [d, ne.symm] using fj.add_left fi.ok m.apart
  · simpa [e, ne, ne.symm, d]
  · simpa [e, ne, ne.symm, d] using fi.add fj m.apart
  · simp only [e, Finset.mem_insert, Finset.mem_singleton]
    rintro k (rfl|rfl)
    · rw [show d _ = i from ite_eq_left rfl, wallMult,
        M.mult_left_im m.apart fi fj.ok (m.p.row.adm 0 hi)]
      exact le_sup_left
    · rw [show d _ = j from ite_eq_right ne.symm, wallMult,
        M.mult_right_im m.apart fi.ok fj (m.q.row.adm 0 hj)]
      exact le_sup_right

section
omit [M.Transfer] [WallGeometry]
variable {p : Post a} {w r i : ℚ}

private lemma wm_im (hw : 0 < w) (hr : 0 ≤ r) (h : r < w) :
    (wm M p (S.form p w) r).im = S.cup p w r :=
  (M.packet_rat 0 p.row hr ((S.ok p hw).fits h)).symm

omit [Arithmetic] [M.Action] [W.Zonal] in
private lemma wm_im_le (A : HMat ℕ) :
    (wm M p A r).im ≤ (W.η.ob (M.obj p.fr A)).full :=
  (M.mult_on ..).tgt ▸ im_le_full _

private lemma wm_second (hw : 0 < w) (hr : 0 ≤ r) (hle : r ≤ i) (hi : i < w) :
    (wm M p (S.form p w) r).map (wm M p (S.form p w - r • p.sq) (i-r)).im =
      S.cup p w i := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le hle
  rw [← wm_im hw (hr.trans hle) hi, add_sub_cancel_left, ← im_comp]
  exact congrArg Arr.im (M.wallMult_add 0 p.row hr hj ((S.ok p hw).fits hi)).symm

private lemma carry {q : Post a} {z s j : ℚ}
    (hw : 0 < w) (hz : 0 < z) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ri : r ≤ i) (sj : s ≤ j) (hi : i < w) (hj : j < z) :
    let A := S.form p w - r • p.sq
    let B := S.form q z - s • q.sq
    (wm M p (S.form p w) r * wm M q (S.form q z) s).map
      ((W.η.ob (M.obj p.fr A)).cross (W.η.ob (M.obj q.fr B))
        (wm M p A (i-r)).im (wm M q B (j-s)).im) ≤
      (S.xob p w).cross (S.xob q z) (S.cup p w i) (S.cup q z j) := by
  intro A B
  have hp : wm M p (S.form p w) r :ₒ W.η.ob (M.obj p.fr A) ⟶ S.xob p w :=
    M.mult_on ..
  have hq : wm M q (S.form q z) s :ₒ W.η.ob (M.obj q.fr B) ⟶ S.xob q z :=
    M.mult_on ..
  rw [← wm_second hw hr ri hi, ← wm_second hz hs sj hj,
    ← hp.tgt, ← hp.src, ← hq.tgt, ← hq.src]
  exact map_mul_cross_le (hp.src ▸ wm_im_le A) (hq.src ▸ wm_im_le B)

end

public lemma Relay.rectangle {m : S.Move} {f} (hf : m.Relay f) {i j r s : ℚ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (rw' : r < m.w') (sz' : s < m.z')
    (sum : i+j ≤ r+s+m.e) :
    f.map (S.cup m.p m.w' r * S.cup m.q m.z' s) ≤
      (S.xob m.p m.w).cross (S.xob m.q m.z) (S.cup m.p m.w i) (S.cup m.q m.z j) := by
  have rw := rw'.trans m.decW
  have sz := sz'.trans m.decZ
  have fr := m.okW.fits rw
  have fs := m.okZ.fits sz
  have fr' := m.okW'.fits rw'
  have fs' := m.okZ'.fits sz'
  have fd := fr'.add fs' m.apart
  have ar := m.p.row.adm (0 : T.E.dyadic) hr
  have as' := m.q.row.adm (0 : T.E.dyadic) hs
  have test := hf.test fd (fr.add fs m.apart) (ar.mul as')
  rw [M.mult_tensor m.apart fr' fs' ar as', M.mult_tensor m.apart fr fs ar as'] at test
  rw [← wm_im m.posW' hr rw', ← wm_im m.posZ' hs sz', ← im_mul]
  refine test.trans ?_
  let A := S.form m.p m.w - r • m.p.sq
  let B := S.form m.q m.z - s • m.q.sq
  have fit := m.after fd
  rw [src, add_sub_add_comm] at fit ⊢
  let U := (M.mult m.block (A+B) m.diag m.theta).im
  let g := wm M m.p (S.form m.p m.w) r * wm M m.q (S.form m.q m.z) s
  change g.map U ≤ _
  have crude : g.map U ≤ S.cup m.p m.w r * S.cup m.q m.z s := by
    rw [← wm_im m.posW hr rw, ← wm_im m.posZ hs sz, ← im_mul]
    exact map_le_im ..
  rcases le_or_gt i r with ri|ri
  · exact crude.trans (le_sup_of_le_left (mul_le_mul'
      (M.packet_anti _ _ _ _ (by exact_mod_cast ri)) (M.packet_le ..)))
  rcases le_or_gt j s with sj|sj
  · exact crude.trans (le_sup_of_le_right (mul_le_mul' (M.packet_le ..)
      (M.packet_anti _ _ _ _ (by exact_mod_cast sj))))
  have hi : i < m.w := by linarith [m.eW]
  have hj : j < m.z := by linarith [m.eZ]
  refine le_trans (map_mono g ?_) (carry m.posW m.posZ hr hs ri.le sj.le hi hj)
  refine m.matched fit (by linarith) (by linarith) (by linarith) ?_ ?_
  · rw [sub_smul]
    exact fr.twice (m.okW.fits hi)
  · rw [sub_smul]
    exact fs.twice (m.okZ.fits hj)

omit [WallGeometry] [M.Transfer]
variable [BackAPI]

omit [M.Action] [W.Zonal] [Arithmetic] in
private lemma strip {X X' Y : W.G.Ob} {f} (hf : f :ₒ X' ⟶ X) :
    (X * Y).perp (f.im * Y.full) = f.back.ker * Y.back.full := by
  rw [perp_mul_full (hf.tgt ▸ im_le_full _), hf.perp_im, Cut.rmul_eq_mul]

public lemma Relay.pencil {m : S.Move} {f} (hf : m.Relay f)
    {r : ℚ} {d : Coord} (x : Option KB) (hr : 0 ≤ r) (hw : d.deg * r < m.w') :
    f.back.map ((M.test m.p (S.form m.p m.w) d x r).ker * (S.xob m.q m.z).back.full) ≤
      (M.test m.p (S.form m.p m.w') d x r).ker * (S.xob m.q m.z').back.full := by
  have fr := m.okW.fits_coord (hw.trans m.decW)
  have fr' := m.okW'.fits_coord hw
  have adm := d.adm_ell T.E m.p.color_z x hr
  have pass := (hf.test (fr'.add_right m.okZ'.ok m.apart)
    (fr.add_right m.okZ.ok m.apart) adm).trans (map_le_im ..)
  rw [M.mult_left_im m.apart fr' m.okZ'.ok adm,
    M.mult_left_im m.apart fr m.okZ.ok adm,
    ← hf.typed.back_map_le_iff, srcX, dstX, strip (M.mult_on ..), strip (M.mult_on ..)] at pass
  exact pass

end Market.Move
end OAI.NumberTheory.BSD.RADCOM.Mix
