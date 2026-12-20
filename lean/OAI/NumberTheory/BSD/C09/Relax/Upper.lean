module

public import OAI.NumberTheory.BSD.C09.Relax.UpperDefs
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Working with degree upper bounds and recovery

No surjectivity needed for most of these arguments.
`Degree.UpperLim.split` shows: if there is also a lower bound on a sum,
both terms recover. Used for instance in recovering nested cuts
(`rec_inf`, `rec_sup`, `rec_clamp`, `RLim.Relax.recover_between`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open Filter HeckeWeil.AR
open scoped Topology

variable {I : Type*} {U : Ultrafilter I}
variable {L : I → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
  {k : I → ℝ} {D : ∀ i, Degree (L i)} {E : Degree M}
  {q : (∀ i, L i) → M} {x y : ∀ i, L i} {s t : ℝ}

namespace Degree
namespace UpperLim

variable (h : UpperLim U k D E q)
include h

lemma bound (hs : E.extd (q x) < ↑s) :
    ∀ᶠ i in (U : Filter I), (D i).reg (x i) → k i * (D i).d (x i) < s := by
  by_contra! he
  exact hs.not_ge (h.upper fun _ ht => he.mono fun _ hi => ⟨hi.1, ht.le.trans hi.2⟩)

lemma bound_d (hs : E.d (q x) < s) :
    ∀ᶠ i in (U : Filter I), (D i).reg (x i) → k i * (D i).d (x i) < s :=
  h.bound (lt_of_not_ge fun hz => hs.not_ge (E.coe_le_extd.mp hz).2)

lemma reg (hp : Pays U k D x t) : E.reg (q x) := (E.coe_le_extd.mp (h.upper hp)).1

lemma le_d (hp : Pays U k D x t) : t ≤ E.d (q x) := (E.coe_le_extd.mp (h.upper hp)).2

lemma rec_of_pays (hp : Pays U k D x (E.d (q x))) :
    Recovers U k D E x (q x) where
  eventually_reg := hp.eventually_reg
  reg := h.reg hp
  tendsto := by
    rw [tendsto_order]
    constructor
    · intro s hs
      obtain ⟨t, hst, ht⟩ := exists_between hs
      filter_upwards [hp _ ht] with i hi using hst.trans_le hi.2
    · intro s hs
      filter_upwards [h.bound_d hs, hp.eventually_reg] with i hi using hi

lemma rec_iff_pays :
    Recovers U k D E x (q x) ↔ Pays U k D x (E.d (q x)) :=
  ⟨Recovers.pays, h.rec_of_pays⟩

end UpperLim

lemma Pays.weaken (hp : Pays U k D x t) (hst : s ≤ t) : Pays U k D x s :=
  fun _ hr => hp _ (hr.trans_le hst)

section Pair

variable {L' : I → Type*} {M' : Type*} [∀ i, RankLat (L' i)] [RankLat M']
  {k' : I → ℝ} {D' : ∀ i, Degree (L' i)} {E' : Degree M'}
  {q' : (∀ i, L' i) → M'} {x' : ∀ i, L' i}

variable (U k D x k' D' x') in
def PaysPair (t : ℝ) : Prop :=
  ∀ a : ℝ, a < t → ∀ᶠ i in (U : Filter I),
    (D i).reg (x i) ∧ (D' i).reg (x' i) ∧
    a ≤ k i * (D i).d (x i) + k' i * (D' i).d (x' i)

lemma Pays.add (hp : Pays U k D x s) (hq : Pays U k' D' x' t) :
    PaysPair U k D x k' D' x' (s + t) := by
  intro a ha
  obtain ⟨b,hb,hbs⟩ := exists_between (sub_lt_iff_lt_add.mpr ha)
  have hab : a - b < t := by cash
  filter_upwards [hp _ hbs, hq _ hab] with i hi hj
  exact ⟨hi.1, hj.1, by cash [hi.2, hj.2]⟩

lemma PaysPair.swap (hp : PaysPair U k D x k' D' x' t) :
    PaysPair U k' D' x' k D x t :=
  fun _ ha => (hp _ ha).mono fun _ hi => ⟨hi.2.1, hi.1, (add_comm _ _).subst hi.2.2⟩

lemma UpperLim.pays_right (h : UpperLim U k D E q)
    (hp : PaysPair U k D x k' D' x' t) : Pays U k' D' x' (t - E.d (q x)) := by
  intro a ha
  obtain ⟨b,hb,hbt⟩ := exists_between (lt_sub_iff_add_lt.mp ha)
  have hab : E.d (q x) < b - a := by cash
  filter_upwards [hp _ hbt, h.bound_d hab] with i hi hj
  exact ⟨hi.2.1, by cash [hi.2.2, hj hi.1]⟩

lemma UpperLim.upper_pair (h : UpperLim U k D E q) (h' : UpperLim U k' D' E' q')
    (hp : PaysPair U k D x k' D' x' t) :
    ↑t ≤ E.extd (q x) + E'.extd (q' x') := by
  have px := h'.pays_right hp.swap
  have px' := h.pays_right hp
  rw [E.extd_eq (h.reg px), E'.extd_eq (h'.reg px'), ← WithBot.coe_add, WithBot.coe_le_coe]
  exact sub_le_iff_le_add.mp (h.le_d px)

lemma UpperLim.split (h : UpperLim U k D E q) (h' : UpperLim U k' D' E' q')
    (hp : PaysPair U k D x k' D' x' (E.d (q x) + E'.d (q' x'))) :
    Recovers U k D E x (q x) ∧ Recovers U k' D' E' x' (q' x') := by
  rw [h.rec_iff_pays, h'.rec_iff_pays]
  exact ⟨by simpa using h'.pays_right hp.swap, by simpa using h.pays_right hp⟩

end Pair

lemma PaysPair.inf_sup (hp : PaysPair U k D x k D y t)
    (hk : ∀ᶠ i in (U : Filter I), 0 ≤ k i) :
    PaysPair U k D (fun i => x i ⊓ y i) k D (fun i => x i ⊔ y i) t := by
  intro a ha
  filter_upwards [hp _ ha, hk] with i hi hki
  obtain ⟨hx,hy,h⟩ := hi
  refine ⟨(D i).reg_inf hx hy, (D i).reg_sup hx hy, h.trans ?_⟩
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((D i).supermod hx hy) hki

namespace UpperLim

variable (h : UpperLim U k D E q)
include h

lemma rec_inf_sup (hx : Recovers U k D E x (q x)) (hy : Recovers U k D E y (q y))
    (he : E.d (q x) + E.d (q y) = E.d (q x ⊓ q y) + E.d (q x ⊔ q y)) :
    Recovers U k D E (fun i => x i ⊓ y i) (q fun i => x i ⊓ y i) ∧
    Recovers U k D E (fun i => x i ⊔ y i) (q fun i => x i ⊔ y i) := by
  apply h.split h
  rw [h.lim_inf, h.lim_sup, ← he]
  exact (hx.pays.add hy.pays).inf_sup h.nonneg

lemma rec_inf (hx : Recovers U k D E x (q x)) (hy : Recovers U k D E y (q y))
    (hle : q x ≤ q y) :
    Recovers U k D E (fun i => x i ⊓ y i) (q fun i => x i ⊓ y i) :=
  (h.rec_inf_sup hx hy (by rw [inf_eq_left.mpr hle, sup_eq_right.mpr hle])).1

lemma rec_sup (hx : Recovers U k D E x (q x)) (hy : Recovers U k D E y (q y))
    (hle : q x ≤ q y) :
    Recovers U k D E (fun i => x i ⊔ y i) (q fun i => x i ⊔ y i) :=
  (h.rec_inf_sup hx hy (by rw [inf_eq_left.mpr hle, sup_eq_right.mpr hle])).2

lemma rec_clamp {a b : ∀ i, L i} (ha : Recovers U k D E a (q a))
    (hb : Recovers U k D E b (q b)) (hx : Recovers U k D E x (q x))
    (hl : q a ≤ q x) (hr : q x ≤ q b) :
    Recovers U k D E (fun i => a i ⊔ x i ⊓ b i) (q fun i => a i ⊔ x i ⊓ b i) := by
  apply h.rec_sup ha (h.rec_inf hx hb hr)
  rwa [h.lim_inf, inf_eq_left.mpr hr]

end UpperLim
end Degree

namespace RLim.Relax

variable {r : RLim U k L M}
variable (h : r.Relax D E) {a b : ∀ i, L i} {v : M}
include h

lemma rec_inf (hx : r.Rec D E x) (hy : r.Rec D E y) (hle : r.lim x ≤ r.lim y) :
    r.Rec D E (fun i => x i ⊓ y i) :=
  h.upperLim.rec_inf hx hy hle

lemma rec_sup (hx : r.Rec D E x) (hy : r.Rec D E y) (hle : r.lim x ≤ r.lim y) :
    r.Rec D E (fun i => x i ⊔ y i) :=
  h.upperLim.rec_sup hx hy hle

lemma recover_between (ha : r.Rec D E a) (hb : r.Rec D E b) (hab : ∀ i, a i ≤ b i)
    (hv : E.reg v) (hl : r.lim a ≤ v) (hr : v ≤ r.lim b) :
    ∃ x, r.lim x = v ∧ r.Rec D E x ∧ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  obtain ⟨x,rfl,hx⟩ := h.recover hv
  refine ⟨_,?_,h.upperLim.rec_clamp ha hb hx hl hr,fun i =>
    ⟨le_sup_left, sup_le (hab i) inf_le_right⟩⟩
  rw [r.lim_sup, r.lim_inf, inf_eq_left.mpr hr, sup_eq_right.mpr hl]

lemma recover_between_all (ha : r.Rec D E a) (hb : r.Rec D E b)
    (ra : ∀ i, (D i).reg (a i)) (rb : ∀ i, (D i).reg (b i)) (hab : ∀ i, a i ≤ b i)
    (hv : E.reg v) (hl : r.lim a ≤ v) (hr : v ≤ r.lim b) :
    ∃ x, r.lim x = v ∧ r.Rec D E x ∧ (∀ i, (D i).reg (x i)) ∧
      ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  obtain ⟨x,rfl,hx,rx⟩ := h.recover_all hv
  refine ⟨_,?_,h.upperLim.rec_clamp ha hb hx hl hr,
    fun i => (D i).reg_sup (ra i) ((D i).reg_inf (rx i) (rb i)),
    fun i => ⟨le_sup_left, sup_le (hab i) inf_le_right⟩⟩
  rw [r.lim_sup, r.lim_inf, inf_eq_left.mpr hr, sup_eq_right.mpr hl]

end RLim.Relax
end OAI.NumberTheory.BSD
