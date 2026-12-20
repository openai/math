module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Trace
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Loss
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.PiecePrice
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Crossing
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Material
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitAPI

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Rays
open Fan Dusk MeasureTheory Filter Topology Set CT Witt
open Tape (limFilter PosLat)

variable {p : Nat.Primes} {M : Tape.WeightPlan} {G : Digit p M}

structure Specimen (a : G.Pos) (n : ℕ) (l : Piece p (G.reg n))
    (e : ℝ → ℝ) (C : ℝ) : Prop where
  good : Piece.Good (Tape.n n * C) l
  trace {r} : r ∈ dial p → Trace (l.eval r) (a.val n (Mesh.snap p n r)) (e r)

abbrev Roll (G : Digit p M) := ∀ n : ℕ, Piece p (G.reg n)

structure Draws (a : G.Pos) (l : Roll G) (e : ℕ → ℝ → ℝ) (C : ℝ) : Prop where
  nn : 0 ≤ C
  loss : Loss p e
  fits : ∀ᶠ n in limFilter, Specimen a n (l n) (e n) C

structure Sketch (D : TPM.Deck E) (a : G.Pos) (x : Vox p (labels G.reg)) : Prop where
  close : x.Close
  has : ∃ l e C, Draws a l e C ∧
    ∀ᶠ n in limFilter, ∀ ι q, x.bill D n ι q = (l n).ticket D ι q

def sketch (D : TPM.Deck E) (M : Tape.WeightPlan) (p : Nat.Primes) : Draft M p :=
  fun _ => Sketch D

lemma tendsto_weight (G : Digit p M) :
    Tendsto (fun n => weight p (G.reg n) / ((Tape.n n : ℝ) * M.val n))
      limFilter (𝓝 (G.reg.rate / Real.log p.val)) := by
  refine (G.reg.tendsto_rate.div_const (Real.log p.val)).congr fun n => ?_
  rw [weight, div_right_comm _ (Real.log p.val), div_eq_inv_mul _ (_ * _)]
  rfl

variable [RowAPI] [Witt.DigitAPI] {a b : G.Pos}

lemma Specimen.pointwise {n} {l k} {e f} {C C'} (x : Specimen a n l e C)
    (y : Specimen b n k f C') {v} (hv : 0 ≤ v)
    {r} (hr : r ∈ dial p) (he : 0 ≤ e r) (hf : 0 ≤ f r) :
    |(l.side k).g r (Tape.n n * v) -
      (colength (a.val n (Mesh.snap p n r)) -
        colength ((a ⊓ PosLat.shift b v).val n (Mesh.snap p n r)))| ≤
      2 * weight p (G.reg n) * (e r + f r + meshLoss p v n) := by
  rw [DigitAPI.val_inf, DigitAPI.val_shift _ hv]
  dsimp only [Piece.side]
  rw [abs_of_pos (show 0 < r from dial_pos _ hr)]
  exact (x.trace hr).dir (G.primary n) (y.trace hr) he hf
    (DigitAPI.attain_depth ..) (mesh_loss_spec hv _ hr)

lemma Specimen.integrated {n} {l k} {e f} {C C'} (x : Specimen a n l e C)
    (y : Specimen b n k f C') {v} (hv : 0 ≤ v)
    (he : ∀ r ∈ dial p, 0 ≤ e r) (hf : ∀ r ∈ dial p, 0 ≤ f r)
    (hi : IntegrableOn (fun r => e r + f r + meshLoss p v n) (dial p) dR) :
    |(l.side k).total (Tape.n n * v) / ((Tape.n n : ℝ)^2 * M.val n) -
      (a.nlen n - (a ⊓ PosLat.shift b v).nlen n)| ≤
      2 * (weight p (G.reg n) / ((Tape.n n : ℝ) * M.val n)) *
        ((∫ r in dial p, e r + f r + meshLoss p v n ∂dR) / Tape.n n) := by
  let d := (Tape.n n : ℝ)^2 * M.val n
  have hd : 0 < d := mul_pos (sq_pos_of_pos (Tape.n_pos_real _)) (M.pos_real _)
  have t : 0 ≤ Tape.n n * v := by positivity
  have tot : (l.side k).total (Tape.n n * v) =
      ∫ r in dial p, (l.side k).g r (Tape.n n * v) ∂dR :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hr => x.good.g_zero (G.primary n) t hr)).symm
  have id (w E : ℝ) :
      2 * (w / ((Tape.n n : ℝ) * M.val n)) * (E / Tape.n n) =
        2 * w * E / d := by
    unfold d
    simp only [div_eq_mul_inv, sq, mul_inv_rev]
    ring
  rw [Digit.Pos.nlen, Digit.Pos.nlen, ← sub_div, ← sub_div, abs_div, abs_of_pos hd, id]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [tot, ← Mesh.avg_sub, dR_mesh,
    ← integral_sub ((x.good.side (G.primary n) y.good).g_int _ t).integrableOn
      (int_mesh n (fun m => colength (a.val n m) - colength ((a ⊓ PosLat.shift b v).val n m))),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  exact x.pointwise y hv hr (he r hr) (hf r hr)

lemma Draws.runs {l k e f} {C C'} (h : Draws a l e C) (j : Draws b k f C') :
    Side.Runs M (fun n => (l n).side (k n))
      (fun v => PosLat.gap a (PosLat.shift b v)) where
  good := (h.fits.and j.fits).mono fun n hj => hj.1.good.side (G.primary n) hj.2.good
  cutoff := ⟨C,h.nn,h.fits.mono fun n hn _ hv =>
    hn.good.total_zero (G.primary n)
      (mul_nonneg (by positivity) (h.nn.trans hv))
      (mul_le_mul_of_nonneg_left hv (by positivity))⟩
  total v hv := by
    have loss := (h.loss.add j.loss).add (mesh_loss p hv)
    have err := ((tendsto_weight G).const_mul 2).mul loss.small
    rw [mul_zero] at err
    unfold PosLat.gap
    refine ((DigitAPI.tendsto_nlen a).sub (DigitAPI.tendsto_nlen _)).congr_dist
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err)
    filter_upwards [h.fits, j.fits, h.loss.ok, j.loss.ok, loss.ok] with n x y he hf hi
    rw [dist_comm, Real.dist_eq]
    exact x.integrated y hv he.2 hf.2 hi.1

lemma Sketch.cross [Density] [Dusk.DigitAPI] [AskCopyAPI] [AskCostAPI]
    {D : TPM.Deck E} {x y}
    (h : Sketch D a x) (j : Sketch D b y) :
    x.Cross D M N y (PosLat.d2 a b) := by
  obtain ⟨l,e,C,t,h⟩ := h.has
  obtain ⟨k,f,C',u,j⟩ := j.has
  refine cross_of_side (t.runs u) (u.runs t) ?_
  filter_upwards [h, j, t.fits, u.fits] with n h j t u d ι H hp
  rw [Vox.price, h, j]
  exact Piece.Good.cost_ticket D ι (G.primary n) d t.good u.good hp.le

end OAI.NumberTheory.BSD.RADCOM.Rays
