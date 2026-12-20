module

public import OAI.NumberTheory.BSD.C04.Face.Cap
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
public import OAI.NumberTheory.BSD.Cat.Compose
public import Mathlib.Basic.Real.Star
import Mathlib.Algebra.Order.Star.Real

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.C05.Amp

variable {C : Stage}

/--
Let X be the space at the thick point at initial width, with a cut U of
discrepancies. Its image at the thin point along `p` gives the original
discrepancies. Let Y be the space at the thick point after raising width,
with discrepancies V there. If multiplication by the wall (`a`) and by an
alternate (`b`) are compatible with discrepancy, the length has at least
doubled.

Here `q` restricts to the thin point at raised width. We use that the thin
wall kills at the thin point and the alternate injects there. Furthermore at
thick points we need the kernel of the thin-wall multiplication to restrict
to zero at the thin point.
-/
theorem double_len {X Y P Q : C.Obj}
    (U : X.Cut) (V : Y.Cut) (p : X ⟶ₒ P) (q : Y ⟶ₒ Q)
    (a b : X ⟶ₒ Y) (b' : P ⟶ₒ Q)
    (ha : a.map U ≤ V) (hb : b.map U ≤ V)
    (hz : q ∘ₒ a = 0) (hker : a.ker ≤ p.ker)
    (hsq : q ∘ₒ b = b' ∘ₒ p) (hinj : Function.Injective b') :
    2 * len (p.map U) ≤ len V := by
  rw [two_mul, ← q.rank V]
  refine add_le_add ?_ ?_
  · rw [← Hom.len_map_of_injective hinj (p.map U), ← Hom.comp_map, ← hsq, Hom.comp_map]
    exact len_mono (q.map_mono hb)
  · calc
      len (p.map U) ≤ len (a.map U) := by
        rw [p.len_map, a.len_map]
        exact gap_anti_right _ hker
      _ ≤ _ := len_mono (le_inf ha
        (Hom.map_le.mpr fun x _ => Hom.mem_ker.mpr (DFunLike.congr_fun hz x)))

/-! ## Iterating the doubling rule -/

variable {ι : Type}

/-- Point faces (`dim = 0`). -/
abbrev Pt (ι : Type) := {f : Face ι ℝ // f.dim = 0}

/-- `g` obtained from `f` by doubling thickness at one wall `w`. -/
structure Doubled (f g : Face ι ℝ) (w : Wall ι) (t : ℝ) : Prop where
  pos : 0 < t
  thick : f.thick w = t
  twice : g.thick w = t + t
  erase : g.erase w = f.erase w
  le : g ≤ f

theorem Doubled.cost {f g : Face ι ℝ} {w t} (h : Doubled f g w t) :
    g.cost = f.cost + t • w.sq ℝ := by
  have hmem : w ∈ f.support := Face.mem_support.mpr (h.thick.symm ▸ h.pos.ne')
  have hw := Face.free_erase hmem
  have ef : (f.erase w).add w t = f := by rw [← h.thick, Face.add_erase]
  have eg : (f.erase w).add w (t+t) = g := by rw [← h.erase, ← h.twice, Face.add_erase]
  calc g.cost
    _ = ((f.erase w).add w (t+t)).cost := by rw [eg]
    _ = ((f.erase w).add w t).cost + t • w.sq ℝ := by
      rw [hw.cost_add (add_nonneg h.pos.le h.pos.le), hw.cost_add h.pos.le, add_smul, add_assoc]
    _ = _ := by rw [ef]

section Mask

-- Definitions hidden inside the proof of iteration.
variable [DecidableEq (Wall ι)]

private def rate (x : Pt ι) (s : Finset (Wall ι)) (w : Wall ι) : ℝ :=
  if w ∈ s then 2 * x.val.thick w else x.val.thick w

private theorem rate_pos (x : Pt ι) (s : Finset (Wall ι)) :
    ∀ w ∈ x.val.support, 0 < rate x s w := by
  intro w hw
  unfold rate
  split
  · exact mul_pos zero_lt_two (Face.thick_pos hw)
  · exact Face.thick_pos hw

private def grow (x : Pt ι) (s : Finset (Wall ι)) : Pt ι :=
  ⟨x.val.rerate (rate x s), by
    rw [Face.dim, Face.support_rerate (rate_pos x s)]
    exact x.2⟩

private theorem grow_support (x : Pt ι) (s) :
    (grow x s).val.support = x.val.support :=
  Face.support_rerate (rate_pos x s)

private theorem grow_thick (x : Pt ι) (s w) :
    (grow x s).val.thick w = if w ∈ s then 2 * x.val.thick w else x.val.thick w := by
  by_cases h : w ∈ x.val.support
  · simp only [grow, Face.rerate_of_mem _ h, max_eq_right (rate_pos x s w h).le]
    rfl
  · simp [grow, Face.rerate_of_notMem _ h, Face.thick_zero h]

private theorem grow_empty (x : Pt ι) : grow x ∅ = x := by
  apply Subtype.ext
  ext
  simp [grow_thick]

private theorem grow_step {x : Pt ι} {w} (hw : w ∈ x.val.support)
    {s : Finset (Wall ι)} (h : w ∉ s) :
    Doubled (grow x s).val (grow x (insert w s)).val w (x.val.thick w) where
  pos := Face.thick_pos hw
  thick := by rw [grow_thick, ite_eq_right h]
  twice := by rw [grow_thick, ite_eq_left (Finset.mem_insert_self ..), two_mul]
  erase := by
    ext v
    by_cases hv : v = w
    · rw [hv, Face.erase_self, Face.erase_self]
    · simp [Face.erase_of_ne _ hv, grow_thick, hv]
  le := by
    refine Face.le_def.mpr ⟨by rw [grow_support, grow_support], ?_⟩
    intro v _
    rw [grow_thick, grow_thick]
    by_cases hv : v = w
    · rw [hv, ite_eq_right h, ite_eq_left (Finset.mem_insert_self ..), two_mul]
      exact le_add_of_nonneg_right (Face.thick_pos hw).le
    · simp [hv]

private theorem grow_cost (x : Pt ι) :
    (grow x x.val.support).val.cost = (2 : ℝ) • x.val.cost := by
  rw [Face.cost, Face.cost, grow_support, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w hw => by rw [grow_thick, ite_eq_left hw, mul_smul]

end Mask

variable [Finite ι]

private theorem growth_step (R : Pt ι → ℝ)
    (h : ∀ (x y : Pt ι) {w t}, Doubled x.val y.val w t → 2 * R x ≤ R y)
    (x : Pt ι) :
    ∃ y : Pt ι, y.val.cost = (2 : ℝ) • x.val.cost ∧ 2 ^ Nat.card ι * R x ≤ R y := by
  classical
  refine ⟨_, grow_cost x, ?_⟩
  rw [← Face.dim_add_card x.val, x.2, zero_add]
  suffices ∀ s ⊆ x.val.support, 2 ^ s.card * R x ≤ R (grow x s) from this _ (by rfl)
  intro s hs
  induction s using Finset.induction_on with
  | empty => simp [grow_empty]
  | @insert w s hw ih =>
    rw [Finset.card_insert_of_notMem hw, pow_succ', mul_assoc]
    rcases Finset.insert_subset_iff.mp hs with ⟨hw', hs'⟩
    exact le_trans (mul_le_mul_of_nonneg_left (ih hs') zero_le_two) (h _ _ (grow_step hw' hw))

theorem double_growth (R : Pt ι → ℝ)
    (h : ∀ (x y : Pt ι) {w t}, Doubled x.val y.val w t → 2 * R x ≤ R y)
    (x : Pt ι) (n : ℕ) :
    ∃ y : Pt ι, y.val.cost = ((2 : ℝ)^n) • x.val.cost ∧
      (2 ^ n) ^ Nat.card ι * R x ≤ R y := by
  induction n with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨y, ey, hy⟩ := ih
    obtain ⟨z, ez, hz⟩ := growth_step R h y
    rw [ey, smul_smul] at ez
    rw [pow_succ', mul_pow, mul_assoc]
    exact ⟨z, ez, le_trans (mul_le_mul_of_nonneg_left hy (pow_nonneg zero_le_two _)) hz⟩

/-- For ranks indexed by horizontal width and point, the doubling step
and a subleading growth bound along every positive dyadic ray
(pretested on costs) imply vanishing (more precisely nonpositivity). -/
theorem vanish (R : Herm ι ℝ → Pt ι → ℝ)
    (h : ∀ (x y : Pt ι) {w t}, Doubled x.val y.val w t →
      ∀ W, 2 * R W x ≤ R (W + t • w.sq ℝ) y)
    (B : Herm ι ℝ → ℝ) (hB : ∀ W x, R W x ≤ B W)
    (hsmall : ∀ W (x : Pt ι) (r : ℝ), 0 < r → ∃ n : ℕ,
      B (W + ((2 : ℝ)^n) • x.val.cost) < (2^n) ^ Nat.card ι * r)
    (W) (x) : R W x ≤ 0 := by
  by_contra! hpos
  obtain ⟨n, hn⟩ := hsmall (W - x.val.cost) x _ hpos
  let S (y : Pt ι) := R (W - x.val.cost + y.val.cost) y
  obtain ⟨y, hy, hl⟩ := double_growth S (by
    intro y z w t hd
    simp only [S, hd.cost, ← add_assoc]
    exact h _ _ hd _) x n
  exact hn.not_ge <| by
    rw [← hy]
    have hR := hl.trans (hB _ y)
    simpa only [S, sub_add_cancel] using hR


/-! ## Linear algebra of agreement

At fixed width we have an array of agreement tests `a i x = b i y`.
Restricting to a subarray, consider violations at a given test. This gives
a cut of discrepancies. Record functoriality, vanishing criterion and an
upper bound on discrepancy length.

Since we impose infinitely many conditions at once, the agreement cut
is an abstract intersection; we use it to prove statements **on arrows**,
not elements.
-/

/-- An array of agreement tests. -/
structure Tests (C : Stage) (I : Type) where
  X : C.Obj
  Y : C.Obj
  Z : I → C.Obj
  a (i) : X ⟶ₒ Z i
  b (i) : Y ⟶ₒ Z i

namespace Tests

variable [C.Full] {I : Type}
variable (T : Tests C I) (S : I → Prop)

private def δ (i) : (T.X ×ₒ T.Y) ⟶ₒ T.Z i :=
  T.a i ∘ₒ fst _ _ - T.b i ∘ₒ snd _ _

private def agree : (T.X ×ₒ T.Y).Cut :=
  ⨅ j, ⨅ (_ : S j), (T.δ j).ker

/-- Discrepancy cut at an index, for pairs agreeing on S. -/
def discrepancy (i : I) : (T.Z i).Cut :=
  (T.δ i).map (T.agree S)

private theorem agree_at (i) (hi : S i) {z : T.X ×ₒ T.Y} (hz : z ∈ T.agree S) :
    T.a i z.1 = T.b i z.2 := by
  have h : T.agree S ≤ (T.δ i).ker := iInf₂_le i hi
  exact sub_eq_zero.mp (h hz)

private theorem le_agree {U : (T.X ×ₒ T.Y).Cut}
    (h : ∀ i, S i → ∀ z ∈ U, T.a i z.1 = T.b i z.2) :
    U ≤ T.agree S :=
  le_iInf₂ fun i hi z hz => sub_eq_zero.mpr (h i hi z hz)

/-- Evaluating a further test by mapping an earlier one. -/
theorem map_index {i j : I} (q : T.Z i ⟶ₒ T.Z j)
    (ha : q ∘ₒ T.a i = T.a j) (hb : q ∘ₒ T.b i = T.b j) :
    q.map (T.discrepancy S i) = T.discrepancy S j := by
  have h : q ∘ₒ T.δ i = T.δ j := by
    ext z
    simp only [δ, ← ha, ← hb, Hom.comp_apply, Hom.sub_apply, map_sub]
  unfold discrepancy
  rw [← Hom.comp_map, h]

/-- Functoriality. -/
theorem map_morphism (T' : Tests C I)
    (p : T.X ⟶ₒ T'.X) (q : T.Y ⟶ₒ T'.Y) (r : ∀ i, T.Z i ⟶ₒ T'.Z i)
    (ha : ∀ i, r i ∘ₒ T.a i = T'.a i ∘ₒ p)
    (hb : ∀ i, r i ∘ₒ T.b i = T'.b i ∘ₒ q) (i) :
    (r i).map (T.discrepancy S i) ≤ T'.discrepancy S i := by
  have hu : (p.prodMap q).map (T.agree S) ≤ T'.agree S := by
    refine le_agree _ _ ?_
    intro j hj z hz
    obtain ⟨w, hw, rfl⟩ := Hom.mem_map.mp hz
    change T'.a j (p w.1) = T'.b j (q w.2)
    rw [← Hom.comp_apply, ← ha, ← Hom.comp_apply (T'.b j), ← hb,
      Hom.comp_apply, Hom.comp_apply, T.agree_at S j hj hw]
  have h : r i ∘ₒ T.δ i = T'.δ i ∘ₒ p.prodMap q := by
    ext w
    change r i (T.a i w.1 - T.b i w.2) = _
    rw [map_sub, ← Hom.comp_apply, ← Hom.comp_apply (r i), ha, hb]
    rfl
  unfold discrepancy
  rw [← Hom.comp_map, h, Hom.comp_map]
  exact Hom.map_mono _ hu

variable {A : C.Obj}

private theorem range_le (x : A ⟶ₒ T.X) (y : A ⟶ₒ T.Y)
    (h : ∀ j, S j → T.a j ∘ₒ x = T.b j ∘ₒ y) :
    (x.prod y).range ≤ T.agree S := by
  refine le_agree _ _ ?_
  intro j hj z hz
  obtain ⟨w, rfl⟩ := Hom.mem_range.mp hz
  exact DFunLike.congr_fun (h j hj) w

theorem agree_of_len (x : A ⟶ₒ T.X) (y : A ⟶ₒ T.Y)
    (h : ∀ j, S j → T.a j ∘ₒ x = T.b j ∘ₒ y)
    (i : I) (hi : len (T.discrepancy S i) ≤ 0) :
    T.a i ∘ₒ x = T.b i ∘ₒ y := by
  have h0 : T.discrepancy S i = ⊥ :=
    len_eq_zero.mp (le_antisymm hi (Cut.len_nonneg _))
  ext z
  have hz : T.δ i (x.prod y z) ∈ T.discrepancy S i :=
    (T.δ i).map_mem (T.range_le S x y h ((x.prod y).range_mem z))
  rw [h0] at hz
  exact sub_eq_zero.mp hz

/-- Suppose A embeds on the X side, with a companion on the Y side agreeing
at every test. If some test in S detects Y, discrepancies are bounded by
the remaining space in X. -/
theorem len_le (x : A ⟶ₒ T.X) (y : A ⟶ₒ T.Y) (hx : Function.Injective x)
    (h : ∀ j, T.a j ∘ₒ x = T.b j ∘ₒ y)
    (hdet : ∃ j, S j ∧ Function.Injective (T.b j)) (i : I) :
    len (T.discrepancy S i) ≤ T.X.vol - A.vol := by
  rw [discrepancy, Hom.len_map, gap]
  apply sub_le_sub
  · obtain ⟨j, hj, hbj⟩ := hdet
    have hi : T.agree S ⊓ (fst _ _).ker = ⊥ := by
      apply le_bot_iff.mp
      intro z hz
      have h1 : z.1 = 0 := hz.2
      have h2 : z.2 = 0 := hbj (by rw [← T.agree_at S j hj hz.1, h1, map_zero, map_zero])
      exact Prod.ext h1 h2
    rw [← (fst _ _).rank (T.agree S), hi, Cut.len_bot, add_zero]
    exact Cut.len_le_vol _
  · have hi : Function.Injective (x.prod y) := fun _ _ e =>
      hx (congrArg Prod.fst e)
    rw [Obj.vol, ← Hom.len_map_of_injective hi ⊤]
    apply len_mono
    refine le_inf (T.range_le S x y (fun j _ => h j)) ?_
    exact Hom.map_le.mpr fun z _ => sub_eq_zero.mpr (DFunLike.congr_fun (h i) z)

end Tests

end OAI.NumberTheory.BSD.C05.Amp
