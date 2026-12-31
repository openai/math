module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Charges
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Tropical symbols: the null quotient

Paper 2 §70 and Paper 3 §10. Before sheafification: at a decorated ring
we use the tropical space of its meromorphic ring (equality on some further
deletion ⇒ equality there; conversely by finite presentation).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} (d : Deco R)

/-- Sequence of tropical terms. -/
abbrev DSeq := ℕ → Trop k d.Mer

/-- One cost certificate covers all entries. -/
def DPays (x : d.DSeq) (e : ℕ → ℝ) : Prop :=
  ∃ c : Cost R, c.Valid d ∧ ∀ i, c.Covers d.mer |x i| (e i)

/-- Admissible. -/
def DOk (x : d.DSeq) : Prop := ∃ e, d.DPays x e

/-- Null. -/
def DNull (x : d.DSeq) : Prop :=
  ∃ e, d.DPays x e ∧ Tendsto e atTop (𝓝 0)


variable {d} {x y : d.DSeq} {e f : ℕ → ℝ}

namespace DPays

lemma ok (h : d.DPays x e) : d.DOk x := ⟨_, h⟩

lemma nonneg (h : d.DPays x e) : 0 ≤ e := by
  obtain ⟨_, _, h⟩ := h
  exact fun i => (h i).1

lemma le (h : d.DPays x e) (he : e ≤ f) : d.DPays x f := by
  obtain ⟨_, hc, h⟩ := h
  exact ⟨_, hc, fun i => (h i).le le_rfl (he i)⟩

lemma mono (h : d.DPays x e) (hy : |y| ≤ |x|) : d.DPays y e := by
  obtain ⟨_, hc, h⟩ := h
  exact ⟨_, hc, fun i => (h i).le (hy i) le_rfl⟩

lemma zero : d.DPays 0 0 := by
  refine ⟨⊥, Cost.valid_bot _, fun i => ?_⟩
  rw [Pi.zero_apply, abs_zero]
  exact .zero

lemma add (h : d.DPays x e) (h' : d.DPays y f) : d.DPays (x + y) (e + f) := by
  obtain ⟨_, hc, h⟩ := h
  obtain ⟨_, hc', h'⟩ := h'
  exact ⟨_, hc.sup hc', fun i =>
    (((h i).mono le_sup_left).add ((h' i).mono le_sup_right)).le (abs_add_le ..) le_rfl⟩

lemma neg (h : d.DPays x e) : d.DPays (-x) e := h.mono (abs_neg _).le


lemma abs_smul_le {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] [Module ℚ A] [IsOrderedModule ℚ A]
    (q : ℚ) (x : A) :
    |q • x| ≤ |q| • |x| := by
  have aux (r : ℚ) (hr : 0 ≤ r) : |r • x| ≤ r • |x| := by
    refine sup_le (smul_le_smul_of_nonneg_left (le_abs_self _) hr) ?_
    rw [← smul_neg]
    exact smul_le_smul_of_nonneg_left (neg_le_abs _) hr
  obtain h | h := le_total 0 q
  · rw [abs_of_nonneg h]; exact aux _ h
  · rw [abs_of_nonpos h, ← abs_neg (q • x), ← neg_smul]
    exact aux _ (neg_nonneg.mpr h)

lemma scale (h : d.DPays x e) (q : ℕ → ℚ) :
    d.DPays (fun i => q i • x i) (fun i => |(q i : ℝ)| * e i) := by
  obtain ⟨_, hc, h⟩ := h
  refine ⟨_, hc, fun i => ?_⟩
  dsimp only
  rw [← Rat.cast_abs]
  exact ((h i).smul (abs_nonneg _)).le (abs_smul_le ..) le_rfl

end DPays

namespace DOk

lemma mono (h : d.DOk x) (hy : |y| ≤ |x|) : d.DOk y :=
  h.elim fun _ hx => (hx.mono hy).ok

lemma zero : d.DOk 0 := DPays.zero.ok

lemma add (h : d.DOk x) (h' : d.DOk y) : d.DOk (x + y) :=
  h.elim fun _ hx => h'.elim fun _ hy => (hx.add hy).ok

lemma neg (h : d.DOk x) : d.DOk (-x) := h.mono (abs_neg _).le

lemma sub (h : d.DOk x) (h' : d.DOk y) : d.DOk (x - y) :=
  sub_eq_add_neg x y ▸ h.add h'.neg

lemma scale (h : d.DOk x) (q : ℕ → ℚ) : d.DOk (fun i => q i • x i) :=
  h.elim fun _ hx => (hx.scale q).ok

end DOk

namespace DNull

lemma ok (h : d.DNull x) : d.DOk x := h.elim fun _ hx => hx.1.ok

lemma mono (h : d.DNull x) (hy : |y| ≤ |x|) : d.DNull y :=
  h.elim fun _ hx => ⟨_, hx.1.mono hy, hx.2⟩

lemma zero : d.DNull 0 :=
  ⟨0, .zero, tendsto_const_nhds⟩

lemma add (h : d.DNull x) (h' : d.DNull y) : d.DNull (x + y) := by
  obtain ⟨_, hx, he⟩ := h
  obtain ⟨_, hy, hf⟩ := h'
  exact ⟨_, hx.add hy, by simpa only [add_zero] using! he.add hf⟩

lemma neg (h : d.DNull x) : d.DNull (-x) := h.mono (abs_neg _).le

lemma sub (h : d.DNull x) (h' : d.DNull y) : d.DNull (x - y) :=
  sub_eq_add_neg x y ▸ h.add h'.neg

lemma scale (h : d.DNull x) {q : ℕ → ℚ} {a : ℝ}
    (hq : Tendsto (fun i => (q i : ℝ)) atTop (𝓝 a)) :
    d.DNull (fun i => q i • x i) := by
  obtain ⟨_, hx, he⟩ := h

  exact ⟨_, hx.scale q, by simpa only [mul_zero] using hq.abs.mul he⟩

end DNull

variable (d)

def dAdm : AddSubgroup d.DSeq where
  carrier := {x | d.DOk x}
  zero_mem' := DOk.zero
  add_mem' := DOk.add
  neg_mem' := DOk.neg

def dNull : AddSubgroup d.dAdm where
  carrier := {x | d.DNull x.val}
  zero_mem' := DNull.zero
  add_mem' hx hy := DNull.add hx hy
  neg_mem' hx := DNull.neg hx

/-- Raw tropical symbols. -/
def DRaw := d.dAdm ⧸ d.dNull

instance : AddCommGroup d.DRaw :=
  inferInstanceAs (AddCommGroup (d.dAdm ⧸ d.dNull))

def dmk : d.dAdm →+ d.DRaw := QuotientAddGroup.mk' d.dNull

open Classical in
/-- Symbol represented by a sequence (junk if inadmissible). -/
def draw (x : d.DSeq) : d.DRaw :=
  if h : d.DOk x then d.dmk ⟨x,h⟩ else 0

variable {d}

lemma draw_eq_mk (hx : d.DOk x) : d.draw x = d.dmk ⟨x,hx⟩ := dite_eq_left hx

lemma exists_draw (w : d.DRaw) : ∃ x, d.DOk x ∧ d.draw x = w := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective d.dNull w
  exact ⟨x, x.2, (draw_eq_mk x.2).trans hx⟩

lemma draw_zero : d.draw 0 = 0 :=
  (draw_eq_mk DOk.zero).trans (map_zero _)

lemma draw_eq (hx : d.DOk x) (hy : d.DOk y) :
    d.draw x = d.draw y ↔ d.DNull (x - y) := by
  rw [draw_eq_mk hx, draw_eq_mk hy]

  exact QuotientAddGroup.eq_iff_sub_mem

lemma draw_zero_iff (hx : d.DOk x) : d.draw x = 0 ↔ d.DNull x := by
  rw [← draw_zero, draw_eq hx DOk.zero, sub_zero]

lemma draw_add (hx : d.DOk x) (hy : d.DOk y) :
    d.draw (x + y) = d.draw x + d.draw y := by
  rw [draw_eq_mk hx, draw_eq_mk hy, draw_eq_mk (hx.add hy), ← map_add]
  rfl

lemma draw_neg (hx : d.DOk x) : d.draw (-x) = - d.draw x := by
  rw [draw_eq_mk hx, draw_eq_mk hx.neg, ← map_neg]
  rfl

lemma draw_sub (hx : d.DOk x) (hy : d.DOk y) :
    d.draw (x - y) = d.draw x - d.draw y := by
  rw [sub_eq_add_neg, draw_add hx hy.neg, draw_neg hy, sub_eq_add_neg]


lemma DOk.null_of_tail (hx : d.DOk x) (he : x =ᶠ[atTop] 0) :
    d.DNull x := by
  classical
  obtain ⟨e,c,hc,hx⟩ := hx
  refine ⟨fun i => if x i = 0 then 0 else e i, ⟨c,hc,fun i => ?_⟩, ?_⟩
  · dsimp
    split
    · next h => rw [h, abs_zero]; exact .zero
    · exact hx i
  · refine tendsto_const_nhds.congr' (he.mono (fun i hi => ?_))
    exact (ite_eq_left hi).symm

lemma draw_of_tail (hx : d.DOk x) (hy : d.DOk y) (he : x =ᶠ[atTop] y) :
    d.draw x = d.draw y :=
  (draw_eq hx hy).mpr ((hx.sub hy).null_of_tail (he.mono (fun _ h => sub_eq_zero.mpr h)))

lemma exists_clip {A : Type*} [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] (x y : A) :
    ∃ z, |z| ≤ |x| ∧ |y - z| ≤ (|y| - |x|) ⊔ 0 := by
  let z := (y ⊓ |x|) ⊔ -|x|
  refine ⟨z, abs_le'.mpr ⟨sup_le inf_le_right (neg_le_self (abs_nonneg _)),
    neg_le.mp le_sup_right⟩, abs_le'.mpr ⟨?_,?_⟩⟩
  · have hb : y ⊓ |x| ≤ z := le_sup_left
    refine (sub_le_sub_left hb y).trans ?_
    rw [sub_inf, sub_self]
    exact sup_le le_sup_right ((sub_le_sub_right (le_abs_self y) _).trans le_sup_left)

  · rw [neg_sub]
    unfold z
    rw [sup_sub]
    refine sup_le ((sub_nonpos.mpr inf_le_left).trans le_sup_right) ?_
    rw [sub_eq_add_neg, add_comm, ← sub_eq_add_neg]
    exact (sub_le_sub_right (neg_le_abs y) _).trans le_sup_left

/-- For domination of symbols we may use literal pointwise absolute domination
of representatives, by truncation. Indeed a lattice quotient test says precisely
that the positive part of the difference is null. -/
lemma clip_iff (hx : d.DOk x) (hy : d.DOk y) :
    d.DNull ((|y| - |x|) ⊔ 0) ↔
      ∃ z, d.DOk z ∧ d.draw y = d.draw z ∧ |z| ≤ |x| := by
  have ha : 0 ≤ (|y| - |x|) ⊔ 0 := le_sup_right
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := exists_clip x y
    have hz' := hx.mono hz
    exact ⟨z, hz', (draw_eq hy hz').mpr (h.mono (he.trans (le_abs_self _))), hz⟩
  · rintro ⟨z, hz, he, h⟩
    apply ((draw_eq hy hz).mp he).mono
    rw [abs_of_nonneg ha]
    exact sup_le ((sub_le_sub_left h _).trans
      ((le_abs_self _).trans (abs_abs_sub_abs_le _ _))) (abs_nonneg _)

lemma draw_clip {x' : d.DSeq} (hx : d.DOk x) (hx' : d.DOk x')
    (he : d.draw x = d.draw x') (hy : |y| ≤ |x|) :
    ∃ z, d.DOk z ∧ d.draw y = d.draw z ∧ |z| ≤ |x'| := by
  apply (clip_iff hx' (hx.mono hy)).mp
  apply ((draw_eq hx hx').mp he).mono
  rw [abs_of_nonneg (le_sup_right : 0 ≤ (|y| - |x'|) ⊔ 0)]
  exact sup_le ((sub_le_sub_right hy _).trans
    ((le_abs_self _).trans (abs_abs_sub_abs_le _ _))) (abs_nonneg _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco
