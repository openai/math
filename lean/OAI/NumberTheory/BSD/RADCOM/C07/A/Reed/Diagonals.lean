module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Walls

/-!
# Ordinary directness by raising both diagonals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones.Reed
open Sheet

structure Spot (a c b d : ℝ) : Prop where
  thanX : b < a
  thanY : d < c
  thinX : Thin b
  thinY : Thin d

variable {J : Type}

/-- Spot conditions of a common size bound below harmonic width, and with
first-depth sum below the sum of widths. -/
structure Trial (a c : ℝ) (s : Finset J) (b d : J → ℝ) : Prop where
  thinX : ∀ i ∈ s, Thin (b i)
  thinY : ∀ i ∈ s, Thin (d i)
  bound : ∃ t, Thin t ∧ t < harm a c ∧ ∀ i ∈ s, b i + d i ≤ t
  total : ∑ i ∈ s, b i < a+c

lemma Trial.spot {a c} {s : Finset J} {b d} (h : Trial a c s b d)
    (ha : 0 < a) (hc : 0 < c) {i} (hi : i ∈ s) : Spot a c (b i) (d i) := by
  obtain ⟨_,_,lt,bd⟩ := h.bound
  have u := h.thinX i hi
  have v := h.thinY i hi
  refine ⟨?_,?_,u,v⟩
  · exact ((le_add_of_nonneg_right v.nn).trans (bd i hi)).trans_lt
      (lt.trans (harm_lt_left ha hc))
  · exact ((le_add_of_nonneg_left u.nn).trans (bd i hi)).trans_lt
      (lt.trans (harm_lt_right ha hc))

variable {C : Sheet}

private lemma back_codim (q : C.Charge) {X Y : C.Ob} {f : C.Arr} {U}
    (ty : f :ₒ X ⟶ Y) (h : U ≤ Y.full) (fill : Y.full ≤ f.im ⊔ U) :
    q.codim X (f.comap U) = q.codim Y U := by
  have e := le_antisymm (sup_le (show f.im ≤ Y.full by rw [← ty.tgt]; exact f.im_le_full) h) fill
  rw [← ty.src, q.codim_comap, q.gap_eq_sup, e]
  rfl

variable [AddCommGroup J]

/-- Width-wise codimension, strictness and diagonal matches. -/
structure Geometry (R : WallRep C J) (q : C.Charge) (scale : ℝ) : Prop
    extends Canopy R where
  cell_cost {a c b d} (ha : Bulk a) (hc : Bulk c) (i : J)
    (p : Spot a c b d) :
    q.codim (R.X (diag a c)) (cell R (diag a c) i b d) = scale * (b*d)
  strict {a c} (ha : Bulk a) (hc : Bulk c) :
    StrictMonoOn q (Set.Iic (R.X (diag a c)).full)
  diag_hit {a c b d} (ha : Bulk a) (hc : Bulk c) (i : J)
    (p : Spot a c b d)
    {v j} (hj : (v = δ ∧ j = 0) ∨ (v = η ∧ j = i+i))
    {t} (ht : Thin t) (lt : b+d ≤ t)
    (room : PD (diag a c - t • v.sq)) :
    shade R (diag a c) v j t ≤ cell R (diag a c) i b d

namespace Geometry
variable {R : WallRep C J} {q k} (h : Geometry R q k)
include h
variable [Nontrivial J] {a c : ℝ} (ha : Bulk a) (hc : Bulk c)
include ha hc

omit [Nontrivial J] in
private lemma mid_fill {L t : ℝ} (hl : Thin L) (ht : Thin t) (lt : t < harm a c)
    {j f} (ne : j ≠ (0 : J)) (r : Rise R (diag a c) (mid a c L) δ j L f) :
    (R.X (mid a c L)).full ≤ f.im ⊔ shade R (mid a c L) δ 0 t := by
  rw [r.im]
  refine h.cover ?_ rayδ hl ht ne
  rw [mid,add_sub_cancel_right]
  exact ha.backδ hc ht lt

/-- Match rectangles at middle width. -/
private lemma ascend {L t : ℝ} (hl : Thin L) (ht : Thin t) (lt : t < harm a c)
    {j f} (ne : j ≠ (0 : J)) (r : Rise R (diag a c) (mid a c L) δ j L f)
    (i : J) {b d} (p : Spot a c b d) (bd : b+d ≤ t) :
    ∃ U, cell R (mid a c L) i b d ≤ U ∧ shade R (mid a c L) δ 0 t ≤ U ∧
      f.comap U = cell R (diag a c) i b d := by
  have ha' := ha.high hl
  have hc' := hc.high hl
  let M := mid a c L
  let T := diag (a+2*L) (c+2*L)
  have e : T - L • η.sq = M := sub_eq_iff_eq_add.mpr (mid_add ..).symm
  obtain ⟨m,neq⟩ := exists_ne (i+i)
  have midPD := ha.medium hc hl
  obtain ⟨g,s⟩ := h.rise midPD rayη m hl e
  have inc : 0 ≤ 2*L := mul_nonneg (by norm_num) hl.nn
  have p' : Spot (a+2*L) (c+2*L) b d :=
    ⟨p.thanX.trans_le (le_add_of_nonneg_right inc),
      p.thanY.trans_le (le_add_of_nonneg_right inc), p.thinX, p.thinY⟩
  let V := cell R T i b d
  let U := g.comap V
  have mV : V ≤ (R.X T).full :=
    h.roofCell (ha'.both hc').toPD i p.thinX p.thinY
  have mU : U ≤ (R.X M).full := by rw [← s.on.src]; exact g.comap_le_full _
  have midBelow (v : QRow ℕ) (hp : PD (diag a c - t • QMat.sq v)) :
      PD (M - t • v.sq) := by
    unfold M mid
    rw [add_sub_right_comm]
    exact hl.add_pd rayδ hp
  have highBelow (v : QRow ℕ) (hp : PD (M - t • QMat.sq v)) :
      PD (T - t • v.sq) := by
    rw [sub_eq_iff_eq_add.mp e, add_sub_right_comm]
    exact hl.add_pd rayη hp
  have gfill : (R.X T).full ≤ g.im ⊔ V := by
    have room := midBelow _ (ha.backη hc ht lt)
    have lo := h.diag_hit ha' hc' i p' (.inr ⟨rfl,rfl⟩) ht bd (highBelow _ room)
    rw [s.im]
    exact (h.cover (by rw [e]; exact room) rayη hl ht neq).trans (sup_le_sup le_rfl lo)
  have sd : shade R M δ 0 t ≤ U := by
    refine (Arr.map_le_iff_le_comap ?_).mp ((s.map rayδ 0 ht).trans ?_)
    · rw [s.on.src]; exact h.roof midPD rayδ ht 0
    · exact h.diag_hit ha' hc' i p' (.inl ⟨rfl,rfl⟩) ht bd
        (highBelow _ (midBelow _ (ha.backδ hc ht lt)))
  have ffill := (h.mid_fill ha hc hl ht lt ne r).trans (sup_le_sup le_rfl sd)
  have ceil : cell R M i b d ≤ U :=
    (Arr.map_le_iff_le_comap (by
      rw [s.on.src]; exact h.roofCell midPD i p.thinX p.thinY)).mp (s.cell i p.thinX p.thinY)
  refine ⟨U,ceil,sd,?_⟩
  have cost : q.codim (R.X (diag a c)) (f.comap U) = k * (b*d) := by
    rw [back_codim q r.on mU ffill, back_codim q s.on mV gfill]
    exact h.cell_cost ha' hc' i p'
  have low := h.roofCell (ha.both hc).toPD i p.thinX p.thinY
  have le : cell R (diag a c) i b d ≤ f.comap U :=
    (Arr.map_le_iff_le_comap (by rw [r.on.src]; exact low)).mp
      ((r.cell i p.thinX p.thinY).trans ceil)
  by_contra nx
  have ltq := (h.strict ha hc) low (Set.mem_Iic.mpr (by
    rw [← r.on.src]; exact f.comap_le_full U)) (le.lt_of_ne (Ne.symm nx))
  exact ltq.ne (sub_right_injective ((h.cell_cost ha hc i p).trans cost.symm))

private lemma separate_base {s : Finset J} {b d} (trial : Trial a c s b d) :
    Sep (R.X (diag a c)) (R.X (diag a c)).full s
      (fun i => cell R (diag a c) i (b i) (d i)) := by
  obtain ⟨t,ht,lt,bd⟩ := trial.bound
  obtain ⟨L,hl,room⟩ := ha.choose_mid hc (Thin.sum s trial.thinX) trial.total
  obtain ⟨j,ne⟩ := exists_ne (0 : J)
  obtain ⟨f,r⟩ := h.rise (ha.both hc).toPD rayδ j hl
    (B := mid a c L) (by rw [mid, add_sub_cancel_right])
  choose! U cell_le sd eq using fun i (hi : i ∈ s) =>
    h.ascend ha hc hl ht lt ne r i (trial.spot ha.pos hc.pos hi) (bd i hi)
  have midPD := ha.medium hc hl
  have up : Sep _ _ s U :=
    (h.sep rayX s b trial.thinX midPD room).mono le_rfl (Finset.Subset.refl _)
      (fun i hi => le_sup_left.trans (cell_le i hi))
  have down := up.pull r.on le_rfl (h.roof midPD rayδ ht 0) sd
    (h.mid_fill ha hc hl ht lt ne r)
  rw [Arr.comap_full r.on.tgt, r.on.src] at down
  exact down.mono le_rfl (Finset.Subset.refl _) (fun i hi => (eq i hi).le)

/-- Ordinary rectangle directness, including a shortening pulse. -/
theorem separate {t} (ht : Thin t) (lt : t < a)
    {s : Finset J} {b d} (trial : Trial (a-t) c s b d) {j} (hj : j ∉ s) :
    Sep (R.X (diag a c)) (shade R (diag a c) x j t) s
      (fun i => cell R (diag a c) i (b i) (d i)) := by
  have ha' := ha.sub ht lt
  obtain ⟨f,r⟩ := h.rise (ha'.both hc).toPD rayX j ht (sub_diagX a c t)
  refine (h.separate_base ha' hc trial).push r.on ?_
    (fun i hi => r.cell i (trial.thinX i hi) (trial.thinY i hi)) ?_
  · exact (f.map_le_im _).trans r.im.le
  intro i hi
  rw [sup_comm,r.im]
  have p := trial.spot ha'.pos hc.pos hi
  refine (h.cover (k := i) ?_ rayX ht p.thinX (by rintro rfl; contradiction)).trans
    (sup_le_sup le_rfl le_sup_left)
  rw [sub_diagX,sub_diagX]
  exact ((ha'.sub p.thinX p.thanX).both hc).toPD

end Geometry
end OAI.NumberTheory.BSD.RADCOM.Cones.Reed
