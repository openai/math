module
public import OAI.NumberTheory.BSD.RADCOM.C11.SpectralSplit.Growth
public import OAI.NumberTheory.BSD.RADCOM.C11.SpectralSplit.Support

/-!
# Quartet cleanliness

On the quartet product, test X and charge one opposed leaf at a flat.
Call optimizers exist on flats and may be selected unchanged at the other leaves.
Before charging, the Y contributions cancel by symmetry. After charging,
X+Y on selected optimizers is unchanged, since it vanishes on the charged
leaf. Thus the opposition hypothesis, hence exact support. Pairing layers
now imply cleanliness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped Topology

variable {L : Type*} [RankLat L] {b d : Deg L ℝ} {s t : ℝ} {x y : L}

open Energy OAI.NumberTheory.ShaFiniteness

section Layer

variable {M : Type*} [RankLat M]

private lemma clean_of_pair (h : d.Full) (p : F M) (e : L → M)
    (le : ∀ x, len (e x) = len x)
    (meet : ∀ᵐ t, ∀ x, len (cut p t ⊓ e x) = len (d.hi t ⊓ x))
    (hp : ∀ x, d.Reg x → d.deg x = pair p (indic (e x))) :
    Clean d := by
  intro t
  let f x r := len (d.hi r ⊓ x) - if r ≤ t then len x else 0
  have hs (x) (hx : d.Reg x) :
      Integrable (f x) ∧ d.score t x = ∫ r, f x r := by
    let q : F M := anchor t
    have i := @integrable_layer_pair (F M) inferInstance inferInstance p (indic (e x))
    have j := @integrable_layer_pair (F M) inferInstance inferInstance q (indic (e x))
    let g (y : Obj (F M)) := pair (ind y) (indic (e x))
    have hg (y : M) : g y = len (y ⊓ e x) := pair_indic ..
    have he : (fun r => layer g p r - layer g q r) =ᵐ[volume] f x := by
      filter_upwards [meet] with r hr
      unfold layer f
      rw [sub_sub_sub_cancel_right, hg, hr, show q = anchor t from rfl, cut_anchor, hg]
      split
      · rw [top_inf_eq, le]
      · rw [bot_inf_eq, len_bot]
    refine ⟨(i.sub j).congr he, ?_⟩
    rw [← integral_congr_ae he, integral_sub i j]
    unfold q
    rw [integral_layer_pair, integral_layer_pair, pair_anchor_left, len_indic, le,
      Deg.score, hp x hx]
  constructor
  · intro x y hx hy hxy hle
    rw [(hs x hx).2, (hs y hy).2]
    apply integral_mono (hs x hx).1 (hs y hy).1
    intro r
    unfold f
    split
    next hr =>
      have hy' := hle.trans (h.antitone_hi hr)
      rw [inf_eq_right.mpr hy', inf_eq_right.mpr (hxy.trans hy'), sub_self, sub_self]
    next =>
      exact sub_le_sub (len_mono (inf_le_inf le_rfl hxy)) le_rfl
  · intro x y hx hy hxy hle
    rw [(hs x hx).2, (hs y hy).2]
    apply integral_mono (hs y hy).1 (hs x hx).1
    intro r
    unfold f
    split
    · have hi := len_mono (sup_le_sup (le_refl (d.hi r)) hxy)
      linarith only [hi, len_val (d.hi r) x, len_val (d.hi r) y]
    next hr =>
      have hx' := (h.antitone_hi (le_of_not_ge hr)).trans hle
      rw [inf_eq_left.mpr hx', inf_eq_left.mpr (hx'.trans hxy)]

end Layer

namespace Quartet

variable {B : Blocks} {v : Dims B} {X Y : Form v}
variable {D : Index → Deg L (Form v)}

local notation "M" => RProd (fun _ : Index => L)

private lemma len_prod (z : M) : len z = ∑ i, len (z i) := by
  simp [WProd.len_eq]

omit [RankLat L] in
private lemma deg_prod (D : Index → Deg L (Form v)) (X : Form v) (z : M) :
    ((prod D).test X).deg z = ∑ i, ((D i).test X).deg (z i) := by
  simp [prod, Deg.test, Deg.map, Deg.wprod, map_sum]

private lemma score_prod (D : Index → Deg L (Form v)) (X : Form v) (K z : M) (t c : ℝ) :
    (((prod D).test X).charge (indic K) c).score t z =
      ∑ i, (((D i).test X).charge (indic (K i)) c).score t (z i) := by
  simp [Deg.score, Deg.charge, Deg.plus, deg_prod, pair_indic, len_prod,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

private lemma winner_prod_charge {K z : M} {c : ℝ}
    (hw : ∀ i, Winner (((D i).test X).charge (indic (K i)) c) t (z i)) :
    Winner (((prod D).test X).charge (indic K) c) t z := by
  refine ⟨fun i => (hw i).1, fun y hy => ?_⟩
  rw [score_prod, score_prod]
  exact Finset.sum_le_sum fun i _ => (hw i).2 _ (hy i)

private def single (i : Index) (x : L) : M :=
  WProd.mk fun j => if j = i then x else ⊥

private lemma single_len (i : Index) (x : L) : len (single i x) = len x := by
  rw [len_prod, Fintype.sum_eq_single i]
  · simp [single]
  · intro j hj
    simp [single, hj]

private lemma single_meet (i : Index) (x : L) (z : M) :
    z ⊓ single i x = single i (z i ⊓ x) := by
  ext j
  by_cases h : j = i
  · subst j; simp [single]
  · simp [single, h]

private def row (b : Deg L ℝ) (t : ℝ) : M :=
  WProd.mk fun i => (twist b i.1).hi t

variable (q : Quartet b D X Y) (h : Regular b)
include q

private lemma single_reg (i : Index) (hx : b.Reg x) :
    (prod D).Reg (single i x) := by
  intro j
  by_cases hj : j = i
  · simp only [single, WProd.mk_apply, ite_eq_left hj]
    exact (q.first j).reg hx
  · simp only [single, WProd.mk_apply, ite_eq_right hj]
    exact (q.base j).bot

private lemma single_deg (i : Index) (x : L) (Z : Form v) (hZ : 0 ≤ Z) :
    ((prod D).test Z).deg (single i x) = ((D i).test Z).deg x := by
  rw [deg_prod, Fintype.sum_eq_single i]
  · simp [single]
  · intro j hj
    simpa [single, hj] using ((q.base j).test hZ).deg_bot

private lemma cancel {z : M} (hz : ∀ i, b.Reg (z i))
    (he : ∀ i, z (i, false) = z (i, true)) :
    ((prod D).test Y).deg z = 0 := by
  rw [deg_prod, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  rw [Fintype.sum_bool, (q.second _).agree (hz _), (q.second _).agree (hz _), he]
  simp [sign]

private lemma opp {i : Index} (hi : sign i.2 = -sign i.1) (hx : b.Reg x) :
    ((D i).test X).deg x + ((D i).test Y).deg x = 0 := by
  rw [(q.first i).agree hx, (q.second i).agree hx, hi, neg_mul, add_neg_cancel]

include h

omit q in
private lemma flat (t : ℝ) (i : Index) : b.Reg (row b t i) :=
  (h.full_twist i.1).hi_reg t

private lemma row_winner (t : ℝ) (i : Index) :
    Winner ((D i).test X) t (row b t i) :=
  ⟨(q.first i).reg (flat h t i), fun _ => (q.first i).hi_max h t⟩

private lemma winner (t : ℝ) : Winner ((prod D).test X) t (row b t) := by
  rw [← Deg.charge_zero ((prod D).test X) (indic ⊥)]
  exact winner_prod_charge (fun i => by rw [Deg.charge_zero]; exact q.row_winner h t i)

private lemma opposes (htame : Tame b) {i : Index}
    (hi : sign i.2 = -sign i.1) (hx : b.Reg x) :
    Opposes (prod D) X Y (single i x) where
  eigood := q.eigood h htame
  xpos := q.xpos
  ypos := q.ypos
  reg := q.single_reg i hx
  top := q.cancel (fun _ => h.full.top) (fun _ => rfl)
  neg := by
    rw [q.single_deg _ _ _ q.xpos, q.single_deg _ _ _ q.ypos]
    exact q.opp hi hx
  winners {c} hc t := by
    obtain ⟨y, hy, hm⟩ := (q.first i).max hx hc t
    let z := row b t
    let z' : M := WProd.mk fun j => if j = i then y else z j
    refine ⟨z, z', q.winner h t, winner_prod_charge ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        simp only [single, z', WProd.mk_apply, ↓reduceIte]
        exact ⟨(q.first i).reg hy, hm⟩
      · simp only [single, z', WProd.mk_apply, ite_eq_right hj, indic_bot, Deg.charge_zero_left]
        exact q.row_winner h t j
    · have hz := q.cancel (flat h t) (fun _ => rfl)
      rw [← add_zero (((prod D).test X).deg z), ← hz]
      simp only [deg_prod, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp only [z', WProd.mk_apply, ↓reduceIte]
        exact (q.opp hi hy).trans (q.opp hi (flat h t i)).symm
      · simp [z', hj, z]

lemma clean (htame : Tame b) (a : Bool) : Clean (twist b a) := by
  let i := (a, !a)
  have hi : sign i.2 = -sign i.1 := by cases a <;> simp [i, sign]
  have he := q.eigood h htame
  refine clean_of_pair (h.full_twist a) ((prod D).test X).opt
    (single i) (single_len i) ?_ ?_
  · filter_upwards [ae_cut_eq (he.test q.xpos) (he.isOpt_test q.xpos)] with t ht x
    rw [ht _ (q.winner h t), single_meet, single_len]
    rfl
  · intro x hx
    rw [← (q.opposes h htame hi hx).exact_support, q.single_deg _ _ _ q.xpos,
      (q.first i).agree hx, twist_deg]

end Quartet

lemma Four.sparkling (hf : Four b) (h : Regular b) (htame : Tame b) :
    Sparkling b := by
  obtain ⟨_, _, _, _, _, q⟩ := hf
  exact ⟨h, q.clean h htame true, q.clean h htame false⟩

/-- Splitting input for label extraction. -/
lemma Regular.sparkling (h : Regular b)
    (hf : ∀ {x y} [Fact (x ≤ y)], b.Reg x → b.Reg y → Four (b.interval x y)) :
    Sparkling b :=
  h.of_tame fun hx hy => (hf hx hy).sparkling (h.interval hx hy)

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Split
