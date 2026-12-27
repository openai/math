module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CheckIn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Gather
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.BitSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Sound
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankAdd

/-!
# Quick costing with arbitrary narrow width

Even when the scale is tiny, one doesn't pay for its inverse.
The source itself has tiny rank unless the duration is so
large one can already pay for the inverse scale. This uses
rank completion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
open P2 P3 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open _root_.CategoryTheory CategoryTheory Limits
open scoped _root_.Matrix


variable {I : Type} {b : Budget I}

private lemma carried {J : Type} {c : Budget J} {x : I → ℝ}
    (h : ScaledModerate b.v b.T x) {s : J → I} (le : (b.comp s).Le c) :
    ScaledModerate c.v c.T (fun j => x (s j)) :=
  (h.comp s).mono le.rel le.scaleRatio

private lemma cutoff {A : Type*} [Ring A] {P : Plot A} {r : Rank A} (hc : Complete P r)
    {S : I → Subring A} {X Y : ∀ i, RawOver (S i)}
    (f : ∀ i, X i ⟶ Y i)
    (hX : b.Fits (fun i => (X i).raw.shape)) (hY : b.Fits (fun i => (Y i).raw.shape))
    (x : I → ℝ) (hx : ∀ i, 0 < x i)
    (h : ScaledModerate b.v b.T (fun i => r.raw (f i).raw * x i))
    (g : ∀ (J : Type) (s : J → I) (c : Budget J) (_ : (b.comp s).Le c)
      (_ : ScaledModerate c.v c.T (fun j => x (s j))),
      P.GoodOver c (fun j => f (s j))) :
    P.GoodOver b f := by
  let y (t : I × ℕ) := r.raw (f t.1).raw * x t.1 *
    Real.exp (scale (b.T t.1) * t.2) * 2
  have hy : ScaledModerate b.bump.v b.bump.T y :=
    ((carried h b.le_bump).mul (.scaled_exp b.bump_bound.poly)).mul (.const ..)
  let q (t : I × ℕ) := x t.1 ≤ y t
  classical
  refine hc.goodOver f (fun t => if q t then f t.1 else 0) ?_ ?_
  · apply Plot.GoodOver.cases q
    · refine (g (Subtype q) (fun j => j.val.1) _ (b.le_bump.comp Subtype.val) ?_).congr
        fun j => (_root_.ite_eq_left j.property).symm
      exact (hy.comp Subtype.val).of_le' fun j => by rw [abs_of_pos (hx _)]; exact j.property
    · have zero : P.GoodOver b (fun i => (0 : X i ⟶ Y i)) := .zero hX hY
      exact ((zero.reindex _ b.le_bump).pull Subtype.val).congr fun j => (_root_.ite_eq_right j.property).symm
  · intro i j
    split
    · rw [sub_self,r.raw_zero]; positivity
    · rename_i hn
      have hy : y (i,j) ≤ x i := le_of_not_ge hn
      rw [Proj.Hom.raw_zero,zero_sub,r.raw_neg,neg_mul,Real.exp_neg,le_div_iff₀ (by norm_num : (0:ℝ)<2),
        ← one_div, le_div_iff₀ (Real.exp_pos _)]
      apply le_of_mul_le_mul_right _ (hx i)
      rw [one_mul]
      unfold y at hy
      dsimp only at hy
      refine Eq.trans_le ?_ hy
      ring

variable {K : Runway}

lemma Launch.exp_span_le (L : Launch K) :
    Real.exp (L.span / L.q) ≤ Real.exp (L.span / L.w)^2 * Real.exp 2 := by
  rw [sq,← Real.exp_add, ← Real.exp_add,Real.exp_le_exp]
  have hw := div_nonneg L.span_nonneg L.valid.pos.le
  have h := L.q_lo
  unfold Launch.cap at h
  rcases le_total L.w (L.span+1) with h'|h'
  · rw [min_eq_left h'] at h
    have le := div_le_div_of_nonneg_left L.span_nonneg (half_pos L.valid.pos) h
    rw [div_div_eq_mul_div,mul_comm, mul_div_assoc] at le
    linarith
  · rw [min_eq_right h'] at h
    have le : L.span / L.q ≤ 2 := (div_le_iff₀ L.q_pos).mpr (by linarith)
    linarith
variable {R : Realization} [R.World]

private lemma rank (L : Launch K) {Y}
    (f : (archBand L.s L.t).obj (R.sWire L.x) ⟶ Y) :
    R.rankA.raw f.raw ≤ L.span / R.b := by
  refine (R.rankA_le_source _).trans_eq ?_
  -- As Proxy.band_size.
  rw [Pane.obj,R.sWire_obj,R.rankA_rectW, Box.volume_single]
  simp [archBand,Box.ratio,L.valid.le,Launch.span]

namespace Fleet

variable {C : SectorRep} (A : Fleet R C K)

lemma quick (L : I → Launch K) (a d : I → C.ι) (z : I → ℝ)
    (ht : ScaledModerate b.v b.T (fun i => (L i).span))
    (hz : ScaledModerate b.v b.T (fun i => z i - (L i).s))
    (hr : ScaledModerate b.v b.T (fun i => Real.exp ((L i).span / (L i).w))) :
    R.plot.GoodOver b (fun i => (A.pulse (L i)).entry (a i) (d i) (z i)) := by
  have src : WidthOK b (fun i => (archBand (L i).s (L i).t).τ) :=
    WidthOK.band_iff.mpr (ht.max (.const ..))
  have tgt : WidthOK b (fun i => (archBand (L i).s (z i)).τ) :=
    WidthOK.band_iff.mpr (hz.max (.const ..))
  have tidy := R.tidy_sWire b (fun i => (L i).x)
  have he : ScaledModerate b.v b.T (fun i => Real.exp ((L i).span / (L i).q)) :=
    ((hr.pow 2).mul (.const _ _ (Real.exp 2))).of_le' fun i => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact (L i).exp_span_le
  have hw i := inv_pos.mpr (L i).q_pos
  refine cutoff R.complete_plot _ (tidy.fits src) (tidy.fits tgt) _ hw ?_ ?_
  · refine (he.mul (.const _ _ R.b⁻¹)).of_le' fun i => ?_
    rw [abs_of_nonneg (mul_nonneg (R.rankA.raw_nonneg _) (hw i).le)]
    refine (mul_le_mul_of_nonneg_right (rank (L i) _) (hw i).le).trans ?_
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))
      (inv_nonneg.mpr R.b_pos.le)
  have hq : ScaledModerate b.v b.T (fun i => ((L i).q:ℝ)) :=
    (ht.add (.const _ _ 1)).of_le' fun i => by
      rw [abs_of_pos (L i).q_pos]
      exact (L i).q_hi.trans (min_le_right ..)
  have hf : ScaledModerate b.v b.T (fun i => (L i).F) := .mul (.const ..) hq
  have hd : ScaledModerate b.v b.T (fun i => Real.exp (((L i).t - (L i).pre) / (L i).q)) :=
    (he.mul (.const _ _ (Real.exp K.c))).congr fun i => by
      rw [Launch.pre, Launch.span, Launch.F, sub_sub_eq_add_sub, add_sub_right_comm,
        add_div,mul_div_cancel_right₀ _ (L i).q_pos.ne',Real.exp_add]
  intro J s c le hx
  exact A.good_trial (L := fun j => L (s j)) (z := fun j => z (s j))
    ⟨carried hq le,hx,carried hd le⟩
    ((carried (ht.add hf) le).congr fun _ => by unfold Launch.span Launch.pre; abel)
    ((carried (hz.add hf) le).congr fun _ => by unfold Launch.pre; abel)
    (fun j => a (s j)) (fun j => d (s j))

def mill : Mill C R.plot R.sWire where
  d := K.d
  one_le := K.one_le
  F := Real.exp
  F_nonneg x := (Real.exp_pos x).le
  F_mono := Real.exp_monotone
  F_eq := rfl
  pulse r h := A.pulse ⟨r,h⟩
  lands r h := A.lands ⟨r,h⟩
  quick _ r h a d z := A.quick (fun i => ⟨r i,h i⟩) a d z
  good _ r h a d z ht _ _ := A.quick (fun i => ⟨r i,h i⟩) a d z ht

end Fleet

theorem mill_of_cargo (C : SectorRep) (h : Passport.Cargo R C) :
    Nonempty (Mill C R.plot R.sWire) :=
  let ⟨_,⟨A⟩⟩ := fleet h
  ⟨A.mill⟩

variable (R) in
theorem mill_primary (C : Coeff) (h : C.IsPrimary) :
    Nonempty (Mill C R.plot R.sWire) :=
  mill_of_cargo C (Passport.cargo_primary R C h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns
