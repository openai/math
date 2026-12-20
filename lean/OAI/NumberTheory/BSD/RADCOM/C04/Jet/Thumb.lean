module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Draw
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Blade

/-!
# Unary prefix projection matrices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open First Set Tape

namespace Page

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : Page T E ι) (i : ι)

def finger (P : E.Point KB) (d : ℝ) : Row p.dim :=
  p.rows (fun _ => P) (axisTest i d) 0

lemma rows_axisTest (P : E.Point KB) (d) :
    p.rows (fun _ => P) (axisTest i d) = fun _ => p.finger i P d := rfl

variable (q : Option Nat.Primes)

/-- Masked unary frame. -/
def thumb (P : E.Point KB) (d : ℝ) : IMat p.dim p.dim :=
  p.slice q {i} (fun _ => P) (p.pick (axisTest i d) 0)

lemma thumb_none (P d) : (p.thumb i none P d).row = p.finger i P d :=
  p.slice_none (readsOnly_axisTest (Finset.mem_singleton_self i) d) _ _

lemma Valid.thumb_row [JetRowThm] {p : Page T E ι} (hp : p.Valid)
    {P} (hP : P ∈ E.rational T.K) (d) :
    (p.thumb i q P d).row = p.finger i P d :=
  hp.slice_pick q (lower_axisTest ..) (readsOnly_axisTest (Finset.mem_singleton_self i) d)
    (fun _ => hP) 0

variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable (P : κ → E.Point KB) (d : κ → ℝ)

def sizes (k : ℕ) (j : κ) : ℕ := (p.slot k).count i (d j)

def pile (k : ℕ) :=
  stackRows (p.sizes i d k) fun j => jets T.K (P j) (p.deg k i) q

abbrev RackBack (k : ℕ) :=
  Matrix (Fin (p.deg k i)) ((j : κ) × Fin (p.sizes i d k j)) KB

/-- Unary projection matrix on the full frame. -/
def sticker {k : ℕ} (B : p.RackBack i d k) (j : κ) :=
  (p.slot k).blade i (stackProj (p.sizes i d k)
    (fun j => jets T.K (P j) (p.deg k i) q) B j)

variable {p}

lemma Valid.thumb_sticker (hp : p.Valid)
    {k : ℕ} {B : p.RackBack i d k} (hB : p.pile i q P d k * B = 1) (j l : κ) :
    p.thumb i q (P j) (d j) k * p.sticker i q P d B l =
      if j = l then p.thumb i q (P j) (d j) k else 0 := by
  rw [thumb, slice, mask_mul]
  ext x y
  by_cases hx : x ∈ p.pick (axisTest i (d j)) 0 k
  · have ho := stackProj_entry _ _ B hB l j (x.2 i) (y.2 i)
      (((p.slot k).pos_le_iff i (hp.pos i) _ _).mp hx)
    rw [mask_pos _ hx, frame, sticker,
      Slot.prod_blade_entry _ _ _ _ _ _ (if j = l then 1 else 0)]
    · split
      · rw [mask_pos _ hx, one_mul]
      · simp
    · rw [ops, ite_eq_left (Finset.mem_singleton_self _)]
      exact ho
  · rw [mask_neg _ hx]
    split
    · rw [mask_neg _ hx]
    · rfl

open Filter

omit [DecidableEq κ] in
lemma entry_le_sum {f : κ → ℝ} (hf : 0 ≤ f) (j : κ) :
    f j ≤ ∑ l, f l :=
  Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)

omit [DecidableEq κ] in
lemma Valid.sum_sizes (hp : p.Valid) (hd : 0 ≤ d) (hs : ∑ j, d j < p.span i) :
    ∀ᶠ k in limFilter, ∑ j, p.sizes i d k j < p.deg k i := by
  have hc (j : κ) := hp.toValid.tendsto_count (i := i)
    (d := d j) ⟨hd j, (entry_le_sum hd j).trans hs.le⟩
  filter_upwards [(tendsto_finsetSum _ fun j _ => hc j).eventually_lt (hp.tendsto i) hs] with k hk
  rw [← Finset.sum_div, div_lt_div_iff_of_pos_right (n_pos_real k)] at hk
  unfold sizes
  exact_mod_cast hk

lemma Valid.pile_right [JetRowThm] [RowStackThm.{0}]
    (hp : p.Valid) (hd : 0 ≤ d) (hs : ∑ j, d j < p.span i)
    (hP : Function.Injective P) :
    ∀ᶠ k in limFilter, ∃ B : p.RackBack i d k, p.pile i none P d k * B = 1 := by
  filter_upwards [hp.sum_sizes i d hd hs] with k hk
  exact stackRows_right hP (fun j => E.adapt_flag _ _) hk

private lemma row_sum_rank {n K : Type*} [Field K] [Fintype n]
    (A B : κ → Matrix n n K) (S : κ → Submodule K (n → K))
    (hS : ∀ j, S j = Submodule.span K (range (A j).row))
    (h : ∀ j l, A j * B l = if j = l then A j else 0) :
    Module.finrank K (⨆ j, S j : Submodule K (n → K)) =
      ∑ j, Module.finrank K (S j) := by
  rw [← Finset.sup_univ_eq_iSup]
  generalize (Finset.univ : Finset κ) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    let f := (B j).vecMulLinear
    have h1 : S j ≤ LinearMap.ker (LinearMap.id - f) := by
      rw [hS]
      rintro _ hm
      refine Submodule.span_le.mpr ?_ hm
      rintro _ ⟨i,rfl⟩
      change _ ∈ LinearMap.ker _
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      change _ = (A j * B j) i
      rw [h, ite_eq_left rfl]
      rfl
    have h2 : t.sup S ≤ f.ker := by
      refine Finset.sup_le fun l hl => ?_
      rw [hS]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      change (A l * B j) i = 0
      rw [h, ite_eq_right (ne_of_mem_of_not_mem hl hj)]
      rfl

    have hd : Disjoint (S j) (t.sup S) := by
      rw [Submodule.disjoint_def]
      intro x hx hx'
      have e := LinearMap.mem_ker.mp (h1 hx)
      rwa [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mem_ker.mp (h2 hx'), sub_zero] at e
    rw [Finset.sup_insert, Finset.sum_insert hj, ← ih,
      ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

omit [DecidableEq κ] in
lemma Valid.ratio_fingers [JetRowThm] [RowStackThm.{0}]
    (hp : p.Valid) (hd : 0 ≤ d) (hs : ∑ j, d j < p.span i)
    (hP : Function.Injective P) :
    Row.ratio (⨆ j, p.finger i (P j) (d j)) =
      ∑ j, (p.finger i (P j) (d j)).ratio := by
  classical
  apply tendsto_nhds_unique (Row.tendsto_ratio _)
  refine (tendsto_finsetSum _ (fun j _ => (p.finger i (P j) (d j)).tendsto_ratio)).congr' ?_
  filter_upwards [hp.pile_right i P d hd hs hP] with k hk
  obtain ⟨B,hB⟩ := hk
  rw [iSup_apply, row_sum_rank _ _ _ _ (hp.thumb_sticker i _ P d hB),
    Nat.cast_sum, Finset.sum_div]
  intro j
  rw [← p.thumb_none]; rfl

end Page

end OAI.NumberTheory.BSD.RADCOM.Jet
