module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Rows
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Correct
import Mathlib.Tactic.Linarith

/-!
# Corners and low-cost sites
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set

/-- Nonzero local corner. -/
@[ext]
structure Corner (R : Type*) [Ring R] [Lab R] where
  zone : Set ℕ
  p : R
  fin : zone.Finite
  on : On zone p
  idem : IsIdempotentElem p
  pos : 0 < rk p

lemma out.zero {R : Type*} [Ring R] [Lab R] (U : Cut R) : out 0 U = 0 :=
  le_antisymm ((le_rk ..).trans_eq Lab.rk_zero) (nn ..)

namespace Corner
variable {R : Type*} [Ring R] [Lab R]

def cut (A : Corner R) := im A.p

lemma mass_pos (A : Corner R) : 0 < mass A.cut := by
  rw [cut,mass_im]; exact A.pos
lemma loc (A : Corner R) : A.cut.Local A.zone := A.on.im

def move (A : Corner R) (σ : Equiv.Perm ℕ) : Corner R :=
  ⟨σ '' A.zone, ren σ A.p, A.fin.image _, A.on.rename _, A.idem.map _,
   by rw [Lab.rk_ren]; exact A.pos⟩

lemma cut_move (A : Corner R) (σ : Equiv.Perm ℕ) :
    (A.move σ).cut = A.cut.move σ := (Cut.move_im ..).symm

def join (A B : Corner R) (d : Disjoint A.zone B.zone) : Corner R :=
  ⟨A.zone ∪ B.zone, A.p*B.p, A.fin.union B.fin,
    (A.on.mono subset_union_left).mul (B.on.mono subset_union_right),
    commute_idem A.idem B.idem (A.on.comm B.on d),
    by rw [A.on.rk_mul B.on d]; exact mul_pos A.pos B.pos⟩

variable {A B : Corner R}

lemma cut_join (d : Disjoint A.zone B.zone) :
    (A.join B d).cut = A.cut ⊓ B.cut :=
  Cut.im_mul A.idem (A.on.comm B.on d)

lemma join_comm (d : Disjoint A.zone B.zone) :
    A.join B d = B.join A d.symm :=
  Corner.ext (union_comm ..) (A.on.comm B.on d)

lemma out_join (d : Disjoint A.zone B.zone) {f : R} (hf : On B.zoneᶜ f) :
    out f (A.join B d).cut = rk B.p * out f A.cut := by
  rw [cut_join]
  exact (A.loc.mono (subset_compl_iff_disjoint_right.mpr d)).out_inf_idem B.on
    disjoint_compl_left B.idem hf

lemma mass_join (d : Disjoint A.zone B.zone) :
    mass (A.join B d).cut = rk B.p * mass A.cut := by
  rw [cut_join]
  exact A.loc.mass_inf_idem B.on d B.idem

end Corner

variable {K L I : Type} [MetricSpace K] [Group K] [Fintype L]
variable {g : Grid K} {t : Tune g L}
variable {R : Type*} [Ring R] [Lab R]
variable {E : Input t R} {G : Web I t.d}

variable [LinearOrder I]

/-- Placement of sites in a corner where site cost is low on good sites. -/
structure Nice (W : Arena E G) (good : I → Prop) (A : Corner R) (s : I → ℕ) : Prop where
  inj : Function.Injective s
  mem : ∀ i, s i ∈ A.zone
  low {x y i} : good i → Away A.zone x y →
    W.cost s x y A.cut i - mass A.cut ≤ t.z * mass A.cut

variable {W : Arena E G} {good : I → Prop} {A B : Corner R}
  {s : I → ℕ} {x y : ℕ} {i : I}

lemma Arena.cost_same (W : Arena E G) (hs : ∀ i, s i ∈ A.zone)
    {x' y'} (h : Away A.zone x y) (h' : Away A.zone x' y') (i) :
    W.cost s x y A.cut i = W.cost s x' y' A.cut i := by
  obtain ⟨σ,hσ,rfl,rfl⟩ := Away.extend A.fin h h'
  conv_lhs => rw [← W.move_cost _ _ _ _ _ σ]
  rw [A.loc.fixed hσ, show σ ∘ s = s from funext fun i ↦ hσ (hs i)]

namespace Nice

lemma patch (h : Nice W good A s) (i) : G.patch s i ⊆ A.zone :=
  (G.patch_sub s i).trans (range_subset_iff.mpr h.mem)

lemma move (h : Nice W good A s) (σ : Equiv.Perm ℕ) :
    Nice W good (A.move σ) (σ ∘ s) where
  inj := σ.injective.comp h.inj
  mem i := mem_image_of_mem _ (h.mem i)
  low := by
    intro x y i hi ha
    obtain ⟨x,rfl⟩ := σ.surjective x
    obtain ⟨y,rfl⟩ := σ.surjective y
    rw [Corner.cut_move, W.move_cost, Cut.mass_move]
    exact h.low hi (Away.back ha)

lemma row_join (h : Nice W good A s) (d : Disjoint A.zone B.zone)
    (ha : Away B.zone x y) (i k) :
    out (W.row s x y i k) (A.join B d).cut = rk B.p * out (W.row s x y i k) A.cut :=
  Corner.out_join d (W.on ha.left ha.right
    ((h.patch i).trans (subset_compl_iff_disjoint_right.mpr d)) k)

lemma mean_join [Fintype I] (h : Nice W good A s) (d : Disjoint A.zone B.zone)
    (ha : Away B.zone x y) :
    W.mean s x y (A.join B d).cut = rk B.p * W.mean s x y A.cut := by
  simp only [Arena.mean, Arena.rows, h.row_join d ha, Finset.mul_expect]

lemma join (h : Nice W good A s) (d : Disjoint A.zone B.zone) :
    Nice W good (A.join B d) s where
  inj := h.inj
  mem i := Or.inl (h.mem i)
  low hi ha := by
    have hb := ha.mono (show B.zone ⊆ _ from subset_union_right)
    rw [Corner.mass_join, mul_left_comm t.z, Arena.cost]
    simp only [h.row_join d hb]
    rw [← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.low hi (ha.mono subset_union_left)) B.pos.le

lemma join_right (h : Nice W good B s) (d : Disjoint A.zone B.zone) :
    Nice W good (A.join B d) s :=
  Corner.join_comm d ▸ h.join d.symm

lemma pen (h : Nice W good A s) (hi : good i) (ha : Away A.zone x y) (c) :
    out (W.penalty s x y i c) A.cut ≤ t.z * mass A.cut :=
  (W.pen_bound ..).trans (h.low hi ha)

lemma leakage (h : Nice W good A s) (hi : good i) (hx : x ∉ A.zone) (a) :
    leak (E.p (s i) x a) A.cut ≤ t.z * mass A.cut := by
  obtain ⟨y,_,ha⟩ := Away.fresh (A.fin.insert x)
  have hy := ha.left
  exact (W.leak_bound s x y ..).trans
    (h.low hi ⟨hx,fun hm ↦ hy (.inr hm), fun he ↦ hy (.inl he.symm)⟩)

lemma link_pair (h : Nice W good A s) (hi : good i) (ha : Away A.zone x y)
    {u} (hu : u ∈ A.zone) (a b) :
    out (cm (E.p (s i) x a) (E.p u y b)) A.cut ≤ t.z * mass A.cut := by
  rcases eq_or_ne (s i) u with rfl|hne
  · exact h.pen hi ha (.fork a b)
  have d : Disjoint ({s i, x} : Set ℕ) {u,y} := by
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨⟨hne, fun he ↦ ha.right (he ▸ h.mem i)⟩, fun he ↦ ha.left (he ▸ hu), ha.ne⟩
  rw [cm_zero ((E.loc ..).comm (E.loc ..) d), out.zero]
  exact mul_nonneg t.hz.le A.mass_pos.le

lemma link_external (h : Nice W good A s) (hi : good i)
    (ha : Away A.zone x y) (u) (a c) :
    out (cm (E.p (s i) u a) (E.p x y c)) A.cut ≤ t.z * mass A.cut := by
  rcases eq_or_ne u x with rfl|hx
  · exact h.pen hi ha (.chain a c)
  rcases eq_or_ne u y with rfl|hy
  · exact h.pen hi ha (.join a c)
  have d : Disjoint ({s i, u} : Set ℕ) {x,y} := by
    simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨⟨fun he ↦ ha.left (he ▸ h.mem i), fun he ↦ ha.right (he ▸ h.mem i)⟩, hx, hy⟩
  rw [cm_zero ((E.loc ..).comm (E.loc ..) d), out.zero]
  exact mul_nonneg t.hz.le A.mass_pos.le

lemma bad (h : Nice W good A s) (hi : good i) (ha : Away A.zone x y)
    {j} (arc : G.Arc i j) {a c b} (hb : ¬W.test i j a c b) :
    out (E.p (s i) x a * E.p x y c * E.p (s j) y b) A.cut ≤ t.z * mass A.cut := by
  obtain ⟨o,rfl⟩ := G.cover arc
  simpa only [Arena.penalty, ite_eq_right hb] using h.pen hi ha (.bad o a c b)

end Nice
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
