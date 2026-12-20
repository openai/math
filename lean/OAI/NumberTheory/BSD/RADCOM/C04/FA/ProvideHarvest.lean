module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest
public import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Defs
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Harvest.Deck
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# System recovered at all finite sets of axes
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Recovery Sheet WallDom

variable {V : Coh} [V.Zonal] {P : GoodSet} {E : Curve}
variable {A : HMat ℕ} {s : Finset ℕ} {p q : Wall ℤ} {v : QRow ℕ}

/-- Padded width corresponding to A on the given axes. -/
def pad (s : Finset ℕ) (A : HMat ℕ) := -HMat.diagId s + A

lemma pad_valid (ha : (rat s).Valid A) : (rat s).Valid (pad s A) :=
  (valid_diagId _ _).neg.add ha

lemma pad_rate (ha : (rat s).Valid A) : density (pad s A) = (A.restr s).detP := by
  rw [density_eq (pad_valid ha).on, pad, add_neg_cancel_left]

lemma pad_pos (ha : (rat s).Valid A) : 0 < density (pad s A) ↔ A.PosDefOn s := by
  rw [density_pos (pad_valid ha).on, pad, add_neg_cancel_left]

lemma pad_rich (ha : (rat s).Valid A) (h : A.PosDefOn s) : Rich (pad s A) :=
  ⟨(pad_valid ha).entries, (pad_pos ha).mpr h⟩

lemma pad_span (ha : (rat s).Valid A) (h : A.PosDefOn s) (hv : Probe s v) :
    A.span s v = extent (pad s A) v := by
  rw [extent_eq (pad_valid ha).on ((pad_rich ha h).pos) hv.cols hv.ne,
      pad, add_neg_cancel_left]

/-- Normalized wall index. -/
def move (p : Wall ℤ) := TI.wall' p.v p.j p.t

lemma edge (ha : (rat s).Valid A) (hp : (rat s).Step p) (w) :
    Edge P (pad s A, w) (pad s (A + p.wt), w) (move p) :=
  .mk' (pad_valid ha).entries
    (.wall hp.ray.entries hp.ray.ne p.j hp.scalar hp.nonneg)
    (by simp [move, pad, Wall.wt, add_assoc])

lemma edge_into (ha : (rat s).Valid A) (hp : (rat s).Step p) (w) :
    Edge P (pad s (A - p.wt), w) (pad s A, w) (move p) := by
  simpa using edge (P := P) (ha.back hp) hp w

lemma rate_rect (ha : (rat s).Valid A) (h : A.PosDefOn s)
    (hp : (rat s).Step p) (hq : (rat s).Step q) (he : p.v = q.v) :
    density (pad s (A + p.wt + q.wt)) + density (pad s A) =
      density (pad s (A + p.wt)) + density (pad s (A + q.wt)) := by
  rw [pad_rate ((ha.step hp).step hq), pad_rate ha, pad_rate (ha.step hp), pad_rate (ha.step hq)]
  unfold Wall.wt
  rw [he, add_assoc, ← add_smul]

  have aux {t : ℝ} (ht : 0 ≤ t) :
      ((A + t • q.v.sq).restr s).detP = (A.restr s).detP * (1 + t / A.span s q.v) := by
    rw [← sub_neg_eq_add, ← neg_smul, h.detP_restr_sub, neg_div, sub_neg_eq_add,
      max_eq_left (add_nonneg zero_le_one (div_nonneg ht (h.span_nonneg _)))]
  rw [aux (add_nonneg hp.nonneg hq.nonneg), aux hp.nonneg, aux hq.nonneg]
  ring

namespace Orchard.Stock

variable [V.RRegular P] {o : Orchard V P E} (S : o.Stock)

def hamper : Hamper V P E where
  X := S.obj
  d p A := S.arr A (A + p.wt) (move p)
  cone A := (S.deck A).cone

def system (s : Finset ℕ) := S.hamper.shift (-HMat.diagId s)

lemma d (p) (A) :
    (S.system s).d p A = S.arr (pad s A) (pad s (A + p.wt)) (move p) := by
  rw [pad, pad, ← add_assoc]
  rfl

lemma into (p) (A) :
    (S.system s).into p A = S.arr (pad s (A - p.wt)) (pad s A) (move p) := by
  rw [WallRep.into, S.d, sub_add_cancel]


lemma laws : (S.system s).Laws (rat s) where
  on ha hp := by rw [S.d]; exact S.on (edge ha hp)
  zero {A p} ha _ ht := by
    rw [S.d, Wall.wt_zero ht, add_zero, move, ht, map_zero]
    exact S.arr_zero (pad_valid ha).entries
  add {A p q} ha hp hq he := by
    rw [S.d, S.d, S.d, S.comp (edge ha hp) (edge (ha.step hp) hq),
      he.wt_add, ← add_assoc]
    simp only [move, Wall.v_add, Wall.t_add, Wall.j_add, he.1, he.2, map_add]
  comm {A p q} ha hp hq := by
    rw [S.d, S.d, S.d, S.d, S.comp (edge ha hp) (edge (ha.step hp) hq),
      S.comp (edge ha hq) (edge (ha.step hq) hp), add_right_comm A, add_comm (move p)]

lemma cover : (S.system s).Cover (rat s) := by
  intro A p q ha hp hq he hn
  have hl : 0 < (S.obj (pad s A)).rk :=
    (Ob.rk_nonneg _).lt_of_ne' (mt Ob.rk_eq_zero.mp hn)
  rw [S.rank (pad_valid ha).entries, pad_pos ha] at hl
  rw [S.d, S.d, add_right_comm A q.wt]
  refine S.sup_image_eq (edge ha hp) (edge (ha.step hp) hq) ?_
    (sup_wall he.2 hp.nonneg hq.nonneg _ _) (rate_rect ha hl hp hq he.1)
  rw [add_right_comm A]
  exact edge (ha.step hq) hp

lemma wall : (S.system s).IsRat s 1 where
  laws := S.laws
  cover := S.cover
  rk ha := by rw [one_mul, ← pad_rate ha]; exact S.rank (pad_valid ha).entries


lemma triangle : (S.system s).Triangle s := by
  intro i j hi hj hne k t hr ht hu
  let A := WallRep.triWidth s i j
  have h : ({i,j} : Finset ℕ) ⊆ s := by simp [Finset.insert_subset_iff, hi, hj]
  have h3 : RatReal (3 : ℝ) := ⟨3, by norm_num⟩
  have ha : (rat s).Valid A :=
    (valid_diagId _ _).add (((valid_diagId _ _).mono h).smul h3)
  have hd : A.PosDefOn s :=
    (HMat.posDefOn_diagId _).of_le
      (le_add_of_nonneg_right (smul_nonneg (by norm_num) (HMat.diagId_nonneg _)))
  unfold WallRep.im
  rw [S.into, S.into, S.into]
  exact S.image_le_sup
    (edge_into ha ⟨ray_unitRow_add _ hi hj, RatReal.one, zero_le_one⟩)
    (edge_into ha ⟨ray_unitRow _ hi, hr, ht.le⟩)
    (edge_into ha ⟨ray_unitRow _ hj, RatReal.one.sub hr, sub_nonneg.mpr hu.le⟩)
    (o.triangle ⟨pad_rich ha hd, zero_lt_one⟩ hne (neg_add_cancel_left _ _) k hr ht hu)

lemma basis (ha : (rat s).Valid A) (h : A.PosDefOn s) :
    (S.deck (pad s A)).Basis P o.T.C s A where
  ordinary hv := by
    rw [pad_span ha h hv]
    exact S.ordinary (pad_rich ha h) hv.toPrimitive
  pair hd hi hj hne := by
    rw [pad_span ha h (probe_unitRow hi), pad_span ha h (probe_unitRow hj)]
    exact S.paired (pad_rich ha h) ((HMat.Diagonal.diagId _).neg.add hd) hne

  grid v hv := by
    rw [show (fun i => A.span s (v i)) = fun i => extent (pad s A) (v i) from
      funext (fun i => pad_span ha h (hv i))]
    exact S.hasGrid (pad_rich ha h) v fun i => (hv i).toPrimitive

lemma valid : (S.system s).Valid s o.T.C where
  wall := S.wall
  triangle := S.triangle
  nonneg := o.valid.nonneg
  good hp := (o.good hp).1
  basis := S.basis
  along {A v p} ha h hv hp := by
    simp only [S.d]
    exact S.along (pad_rich ha h) hv.toPrimitive (edge ha hp)
  clear {A v t} ha h hv hr ht _ := by
    have hp : (rat s).Step (⟨v, 0, t⟩ : Wall ℤ) :=
      ⟨⟨hv.cols, hv.rat, hv.ne⟩, hr, ht.le⟩
    rw [pad_span ha h hv, S.into]
    exact S.clear (pad_rich ha h) hv.toPrimitive hr ht (edge_into ha hp)

end Orchard.Stock

public theorem harvest [SlotCompletion] : Harvest where
  harvest o := by
    obtain ⟨S⟩ := o.exists_stock
    exact ⟨S.hamper, fun _ => S.valid⟩

end OAI.NumberTheory.BSD.RADCOM.C04.FA
