module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Trial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Armor.Scene

/-!
# Transferring facet tests along any one Laurent leg

On bounded inputs, being faceted is equivalent to being faceted
after projection. And up to any linear depth we can lift a faceted beam
back through that same projection. Uses respectively:

* cost of π and its eventual depth preservation;
* high-overall-depth splitting (splitting on a finite rectangle,
  not on the full row!);
* low-overall-depth splitting.

For both splittings we keep only one Laurent leg, by using the
**empty** depth window on all other legs. So given the upper depth cut
`d` for Y, we also cut all legs there, then open just the desired leg
down to `k ≤ d`. Overall depth is `(#legs)*d + k − d`; high splitting
by taking d sufficiently high (given k), low splitting by taking k
sufficiently low (given d). All windows stay linear.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Preadditive Limits BSDSpec Ports Laurent

namespace BSD.P4.Armor

open Trial Overflow _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
open scoped Weights

variable {P : Plaza} {Λ : Alphabet P} {C : Chamber Λ} {D : Dock C.Z}
variable {I : Type} {G : I → Grain C.R}

/-! Package a cost condition with polynomial-size and linear window bounds. -/

theorem clear {L Y : I → Reel C D} {T : Trial I}
    {a b d : I → ℤ} {g : I → ℝ} {x : Beam G L} {y : Beam G Y} {m : ℕ}
    (hx : T.Faceted x) (hs : Sparse L)
    (ha : T.lin a) (hb : T.lin b) (hd : T.lin d)
    (hg : Poly T.u g)
    (q : ∀ i j k, ((L i).slot k).Map ((Y i).slot j))
    (h : ∀ i j k, Cost m (g i) ((L i).d k) ((Y i).d j) (q i j k))
    (e : ∀ i j, |(Y i).d j| ≤ d i → ∀ p n, T.see i p n →
      y i p n ≫ (Y i).read p n j =
        ∑ k ∈ window (L i) (a i) (b i),
          (x i p n ≫ (L i).read p n k) ≫ (q i j k).red p n) :
    T.Clear y d := by
  refine hx.clear_window ha hb hs q ?_ (by simpa only [Category.assoc] using e)
  intro J r j k hj hk
  exact weight_of_cost (fun i => h _ _ _) (hg.comp r)
    (ha.moderate_comp_mem hb r hk) (hd.moderate_comp_le r hj)

/-! Two linear algebra facts. -/

theorem sends_sum {L Y : Reel C D} (π : Roll L Y) {p n} {k d : ℤ}
    (h : Sends (π.map p n) d d) {Z} {x : Z ⟶ L.tape p n}
    (hx : Deep k x) {j} (hj : Y.d j < d) :
    (x ≫ π.map p n) ≫ Y.read p n j =
      ∑ i ∈ window L k d, (x ≫ L.read p n i) ≫ (π.entry j i).red p n := by
  simpa only [Roll.cell, Category.assoc] using h.sum hx hj

section

variable {U V : Reel C D}

/-- A rectangle inverse at the archimedean level gives recovery
on reductions through the rectangle. -/
theorem recover {s : Finset U.ι} {t : Finset V.ι}
    {a : ∀ j i, (U.slot i).Map (V.slot j)} {b : ∀ i j, (V.slot j).Map (U.slot i)}
    (h : ∀ k ∈ s, ∀ i ∈ s,
      ∑ j ∈ t, (a j k).arch ≫ (b i j).arch = delta U.slot i k)
    {Z : P.Δ} {p n}
    (x : ∀ i, Z ⟶ (U.slot i).red p n) (y : ∀ j, Z ⟶ (V.slot j).red p n)
    (e : ∀ j ∈ t, y j = ∑ k ∈ s, x k ≫ (a j k).red p n)
    {i} (hi : i ∈ s) :
    x i = ∑ j ∈ t, y j ≫ (b i j).red p n := by
  let g k := ∑ j ∈ t, a j k ≫₉ b i j
  symm
  calc
    _ = ∑ j ∈ t, ∑ k ∈ s, (x k ≫ (a j k).red p n) ≫ (b i j).red p n :=
      Finset.sum_congr rfl fun j hj => by rw [e j hj, sum_comp]
    _ = ∑ k ∈ s, x k ≫ (g k).red p n := by
      rw [Finset.sum_comm]
      simp only [g, Category.assoc, Grain.Map.red_sum, Grain.Map.red_chain, comp_sum]
    _ = x i := by
      rw [Finset.sum_eq_single_of_mem i hi]
      · have : g i = Grain.Map.id _ := Grain.Map.arch_ext (by simp [g, h i hi i hi, delta])
        rw [this, Grain.Map.red_id, Category.comp_id]
      · intro k hk hne
        have : g k = 0 := Grain.Map.arch_ext (by simp [g, h k hk i hi, delta, hne])
        rw [this, Grain.Map.red_zero, comp_zero]

end

/-! ## One-leg slices of the splitting statements -/

section

variable {V : Type}

open Classical in
def cut (v : V) (k d : ℤ) : V → ℤ := fun w => if w = v then k else d

lemma cut_le (v : V) {k d : ℤ} (h : k ≤ d) (w) : cut v k d w ≤ d := by
  unfold cut
  split <;> omega

lemma cut_self (v : V) (k d : ℤ) : cut v k d v = k := _root_.ite_eq_left rfl

variable [Fintype V]

lemma cut_sum (v : V) (k d : ℤ) :
    ∑ w, cut v k d w = Fintype.card V * d + k - d := by
  classical
  have this (w) : cut v k d w = d + if w = v then k - d else 0 := by
    unfold cut; split <;> omega
  simp_rw [this, Finset.sum_add_distrib]
  simp [add_sub_assoc]

lemma poly_cut {T : Trial I} {r : I → ℝ} (hr : ∀ i, Real.exp |r i| ≤ T.f i)
    (v : V) {k d} (hk : T.lin k) (hd : T.lin d) :
    Poly T.u (fun i => Overflow.size (r i) (cut v (k i) (d i))) := by
  apply (poly_of_exp_le hr).abs.add
  generalize (Finset.univ : Finset V) = s
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact .const _ _
  | cons w s h ih =>
    simp only [Finset.sum_cons]
    refine Poly.add ?_ ih
    unfold cut
    split
    · exact hk.moderate
    · exact hd.moderate

variable {L : V → Reel C D} {Y : Reel C D}
variable {π : ∀ v, Roll (L v) Y} {σ : ∀ v, Roll Y (L v)}
variable {n : ℕ} {r : ℝ} {H : ℤ} (hp : Page π σ n r H)
variable (v : V) {k d : ℤ}

include hp in
theorem slice_high (hy : Y.Nonneg) (hd : H ≤ d) (hk : k ≤ d)
    (hb : H ≤ Fintype.card V * d + k - d) :
    ∃ q : ∀ i j, (Y.slot j).Map ((L v).slot i),
      (∀ i j, Cost n (Overflow.size r (cut v k d)) (Y.d j) ((L v).d i) (q i j)) ∧
      ∀ i ∈ window (L v) k d, ∀ l ∈ window (L v) k d,
        ∑ j ∈ window Y 0 d, ((π v).entry j i).arch ≫ (q l j).arch =
          delta (L v).slot l i := by
  obtain ⟨q, c, hq⟩ := hp.2.2.high (cut v k d) ((cut_sum v k d).symm ▸ hb)
  refine ⟨fun i j => q ⟨v, i⟩ j, fun i j => c.1 ⟨v, i⟩ j, ?_⟩
  obtain ⟨t, ht, h⟩ := hq d hd (cut_le v hk)
  have : t = window Y 0 d := by
    ext j
    rw [ht, mem_window, Set.mem_Ico, and_iff_right (hy j)]
  subst t
  intro i hi l hl
  refine (h ⟨v, i⟩ ⟨v, l⟩ ?_ ?_).trans ?_
  · simp only [cut_self]; exact mem_window.mp hi
  · simp only [cut_self]; exact mem_window.mp hl
  · by_cases e : i = l
    · subst l; simp [delta]
    · simp [delta, e]

include hp in
theorem slice_low (hd : H ≤ d) (hk : k ≤ d)
    (hb : Fintype.card V * d + k - d ≤ -H) :
    ∃ q : ∀ i j, (Y.slot j).Map ((L v).slot i),
      (∀ i j, Cost n (Overflow.size r (cut v k d)) (Y.d j) ((L v).d i) (q i j)) ∧
      (∀ i j, (L v).d i < k → q i j = 0) ∧
      ∀ j ∈ window Y 0 d, ∀ l ∈ window Y 0 d,
        ∑ i ∈ window (L v) k d, (q i j).arch ≫ ((π v).entry l i).arch =
          delta Y.slot l j := by
  obtain ⟨q, c, hq⟩ := hp.2.2.low (cut v k d) ((cut_sum v k d).symm ▸ hb)
  refine ⟨fun i j => if (L v).d i < k then 0 else q ⟨v, i⟩ j, ?_,
    fun i _ hi => _root_.ite_eq_left hi, ?_⟩
  · intro i j
    beta_reduce
    split
    · intro h _
      rw [Grain.Map.arch_zero, ← ocost_eq_cost, ocost_zero]
      exact zero_le
    · exact c.1 ⟨v, i⟩ j
  obtain ⟨t, ht, h⟩ := hq d hd (cut_le v hk)
  intro j hj l hl
  refine Eq.trans ?_ (h j l (mem_window.mp hj).2 (mem_window.mp hl).2)
  refine Finset.sum_bij (fun i _ => ⟨v, i⟩) ?_ ?_ ?_ ?_
  · intro i hi
    rw [ht]
    simp only [cut_self]
    exact mem_window.mp hi
  · simp
  · rintro ⟨w, i⟩ hi
    rw [ht] at hi
    simp only [cut] at hi
    split at hi
    · subst w; exact ⟨i, mem_window.mpr hi, rfl⟩
    · omega
  · intro i hi
    simp only [_root_.ite_eq_right (mem_window.mp hi).1.not_gt]

end

/-! ## Thresholds -/

variable {K : Sky Λ} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}
variable (A : Shield D K s) (X : M.Entries S) (a : Test)

lemma has_level :
    ∃ H : ℝ → ℤ, (∀ r, 0 < H r) ∧
      (∃ c : ℝ, ∀ r, H r ≤ c * (1 + Real.exp r)) ∧
      ∃ n, ∀ r, Page (A.i.π X a r) (A.i.σ X a r) n r (H r) := by
  obtain ⟨c, n, h⟩ := A.overflow X a
  choose H p b a using h
  exact ⟨H, p, ⟨c, b⟩, n, a⟩

public def threshold : ℝ → ℤ := (has_level A X a).choose

public lemma threshold_pos (r : ℝ) : 0 < threshold A X a r :=
  (has_level A X a).choose_spec.1 r

public lemma threshold_bound : ∃ c : ℝ, ∀ r, threshold A X a r ≤ c * (1 + Real.exp r) :=
  (has_level A X a).choose_spec.2.1

def budget : ℕ := (has_level A X a).choose_spec.2.2.choose

lemma page (r) :
    Page (A.i.π X a r) (A.i.σ X a r) (budget A X a) r (threshold A X a r) :=
  (has_level A X a).choose_spec.2.2.choose_spec r

public lemma bijective (r v) : Function.Bijective (A.i.L X a r v).d :=
  (page A X a r).1 v

public lemma sparseL (r : I → ℝ) (v) : Sparse (fun i => A.i.L X a (r i) v) :=
  .of_injective fun i => (bijective A X a (r i) v).1

public lemma sparseY (r : I → ℝ) : Sparse (fun i => A.i.Y X a (r i)) :=
  .of_emb fun i => (page A X a (r i)).2.1

public lemma sends_pi (r v p n) {k} (h : threshold A X a r ≤ k) :
    Sends ((A.i.π X a r v).map p n) k k := by
  apply Roll.sends
  intro j i hi hj
  obtain ⟨l, e, g⟩ := (page A X a r).2.2.deepX ⟨v, i⟩ (h.trans hi)
  exact g.2.2.1 j (by rintro rfl; exact (hj.trans_le hi).ne e.symm)

public lemma sends_sigma (r v p n) {k} (h : threshold A X a r ≤ k) :
    Sends ((A.i.σ X a r v).map p n) k k := by
  apply Roll.sends
  intro j i hi hj
  obtain ⟨l, e, g⟩ := (page A X a r).2.2.deepY i (h.trans hi)
  exact g.2.2.2 ⟨v, j⟩ (by rintro rfl; exact (hj.trans_le hi).ne e)

/-! ## Transfer -/

variable (v : s.W.V) (T : Trial I) {r : I → ℝ} (hr : ∀ i, Real.exp |r i| ≤ T.f i)

include hr

public lemma lin_threshold : T.lin (fun i => threshold A X a (r i)) := by
  obtain ⟨c, hc⟩ := threshold_bound A X a
  refine ⟨|c| * 2, fun i => ?_⟩
  rw [abs_of_pos (by exact_mod_cast threshold_pos A X a (r i)),
    mul_assoc, two_mul]
  apply (hc (r i)).trans
  gcongr
  · exact le_abs_self _
  · exact T.one_real i
  · exact (Real.exp_le_exp.mpr (le_abs_self _)).trans (hr i)

/-- Facets on a bounded Laurent beam are equivalent to facets on its
projection. In the reverse implication use a high splitting, taking k
low enough to capture the input and all desired read depths, d high
enough to force high total. -/
public theorem faceted_pi {x : Beam G (fun i => A.i.L X a (r i) v)} (hx : T.Bounded x) :
    T.Faceted x ↔
      T.Faceted (x.post (fun i p n => (A.i.π X a (r i) v).map p n)) := by
  obtain ⟨m, hm, hb⟩ := hx
  let H i := threshold A X a (r i)
  have hH : T.lin H := lin_threshold A X a T hr
  constructor
  · intro hx D' hD'
    refine clear hx (sparseL A X a r v) hm (hH.max (hD'.add (T.lin_const 1))) hD'
      (poly_of_exp_le hr) (fun i => (A.i.π X a (r i) v).entry)
      (fun i j k => (page A X a (r i)).2.2.costP j ⟨v, k⟩) ?_
    intro i j hj p n see
    replace hj := abs_le.mp hj
    exact sends_sum _ (sends_pi A X a (r i) v p n (le_max_left ..))
      (hb i p n see) (by omega)
  · intro hy D' hD'
    let k i := -max |m i| (D' i)
    let d i := H i - k i
    have hk : T.lin k := (hm.abs.max hD').neg
    have hd : T.lin d := hH.sub hk
    have hpos i : 0 < H i := threshold_pos A X a (r i)
    have hHd i : H i ≤ d i := by unfold d k; rw [abs_eq_max_neg]; omega
    have hkd i : k i ≤ d i := by have := hpos i; unfold d k; rw [abs_eq_max_neg]; omega
    have hi i : H i ≤ Fintype.card s.W.V * d i + k i - d i := by
      have := nontrivial s A.guarded
      have le : 2 * d i ≤ (Fintype.card s.W.V : ℤ) * d i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.one_lt_card (α := s.W.V))
          ((hpos i).le.trans (hHd i))
      unfold d at *
      omega
    choose q cost high using fun i =>
      slice_high (page A X a (r i)) v (A.rules.nonneg X a (r i)) (hHd i) (hkd i) (hi i)
    refine clear hy (sparseY A X a r) (T.lin_const 0) hd hD' (poly_cut hr v hk hd) q cost ?_
    intro i j hj p n see
    replace hj := abs_le.mp hj
    have hj' : (A.i.L X a (r i) v).d j ∈ Set.Ico (k i) (d i) := by
      have := hpos i
      unfold d k
      rw [Set.mem_Ico]
      omega
    refine recover (high i) (fun l => x i p n ≫ (A.i.L X a (r i) v).read p n l)
      _ ?_ (mem_window.mpr hj')
    intro l hl
    exact sends_sum _ (sends_pi A X a (r i) v p n (hHd i))
      ((hb i p n see).mono (by unfold k; rw [abs_eq_max_neg]; omega)) (mem_window.mp hl).2

/-- Fill any linear initial segment from a single leg (preserving
facets). Use a low splitting, through a sufficiently low k. -/
public theorem fill {y : Beam G (fun i => A.i.Y X a (r i))} (hy : T.Faceted y)
    {d} (hd : T.lin d) :
    ∃ x : Beam G (fun i => A.i.L X a (r i) v),
      T.Bounded x ∧ T.Faceted x ∧ ∀ i p n, T.see i p n →
        Deep (d i) (y i p n - x i p n ≫ (A.i.π X a (r i) v).map p n) := by
  let H i := threshold A X a (r i)
  let b i := max (H i) (d i)
  let k i := -(Fintype.card s.W.V * b i : ℤ)
  have hb : T.lin b := (lin_threshold A X a T hr).max hd
  have hk : T.lin k := (hb.const_mul _).neg
  have hHb i : H i ≤ b i := le_max_left ..
  have hkb i : k i ≤ b i := by
    have hb' := (threshold_pos A X a (r i)).le.trans (hHb i)
    exact (neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) hb')).trans hb'
  have lo i : Fintype.card s.W.V * b i + k i - b i ≤ -H i := by
    unfold k b
    omega
  choose q cost null low using fun i =>
    slice_low (page A X a (r i)) v (hHb i) (hkb i) (lo i)
  let z i p n j := ∑ l ∈ window (A.i.Y X a (r i)) 0 (b i),
    (y i p n ≫ (A.i.Y X a (r i)).read p n l) ≫ (q i j l).red p n
  have hz i p n j (hj : (A.i.L X a (r i) v).d j < k i) : z i p n j = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [null i j l hj, Grain.Map.red_zero, comp_zero]
  choose x e using fun i p n => (A.i.L X a (r i) v).writes p n (k i) _ (hz i p n)
  have hx i p n : Deep (k i) (x i p n) := fun j hj => (e i p n j).trans (hz i p n j hj)
  refine ⟨x, ⟨k, hk, fun i p n _ => hx i p n⟩, ?_, ?_⟩
  · intro t ht
    exact clear hy (sparseY A X a r) (T.lin_const 0) hb ht (poly_cut hr v hk hb)
      q cost (fun i j _ p n _ => e i p n j)
  · intro i p n _ j hj
    have hj' : (A.i.Y X a (r i)).d j ∈ Set.Ico 0 (b i) :=
      ⟨A.rules.nonneg X a (r i) j, hj.trans_le (le_max_right ..)⟩
    rw [sub_comp, sub_eq_zero, sends_sum _ (sends_pi A X a (r i) v p n (hHb i)) (hx i p n) hj'.2]
    exact recover (low i) (fun l => y i p n ≫ (A.i.Y X a (r i)).read p n l)
      _ (fun l _ => e i p n l) (mem_window.mpr hj')

end BSD.P4.Armor

end OAI.NumberTheory.BirchSwinnertonDyer
