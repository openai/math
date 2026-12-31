module

public import OAI.Geometry.Langlands.EF.Tag.Stock.StockOps
import OAI.Geometry.Langlands.EF.Obar.ObarRules
import OAI.Geometry.Langlands.EF.CheapRules
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Algebra of local reductions

We package a way to expand a tensor under catalysts:

* a four-bar expansion,
* with a price bound in terms of load and shifts for each leaf,
* where the leaf-indexed tensor itself is realized in low trivalent
  volume with a stock plugged in. There is an associated load
  on this stock; we have a support guarantee relating it to
  the load of the leaf.

In use, we'll get such reductions first for tiles with the stock
being a Post; then for a whole cell with a stock of all these Posts;
then we can apply a packing theorem when we have a bound on
total load in a pool of cells.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tag

variable {k : ℕ} {d r g : ℝ} {v h : ℕ}
variable {A B L α β : Type} [Bits A] [Bits B] [Bits L] [Bits α] [Bits β]
variable {w : L → Obar.Weight} {load : L → ℕ}
variable {S : Stock} {points : S.Port → ℕ} {T : α → ℤ}
variable {I : Type} [Finite I]

@[expose] public section

/-- Realization from stock with a support guarantee. -/
def Factored (v h : ℕ) (S : Stock) (points : S.Port → ℕ)
    (l : α → ℕ) (T : α → ℤ) : Prop :=
  ∃ F : α × S.Port → ℤ, TBox v h F ∧
    (∀ x p, F (x, p) ≠ 0 → points p ≤ l x) ∧
    ∀ x, T x = ∑ᶠ p, F (x, p) * S.value p

/-- A reduction of `T`. The catalyst wires use pins `A` on each axis.
`d` gives the price discount per unit of load. `r` gives the price
penalty per unit of shift mass. `g` is an extra price allowance.

`v` is a TV budget (excluding the stock); `h` the height budget,
same for the four-bar expansion and the tensor with stock unplugged. -/
def Reduction (k : ℕ) (d r g : ℝ) (v h : ℕ)
    (A : Type) [Bits A] (w : L → Obar.Weight) (load : L → ℕ)
    (S : Stock) (points : S.Port → ℕ)
    (T : α → ℤ) : Prop :=
  ∃ leaf : L × (Axis k → A) × α → ℤ,
    (∀ a x, Obar.Four h w (T x * catalyst a) (fun z => leaf (z, a, x))) ∧
    (∀ z, CheapCtx
      (2 * (k : ℝ) * width A + g - d * load z + r * Obar.mass (w z))
      (fun a x => (leaf (z, a, x) : ℚ))) ∧
    Factored v h S points (fun x => load x.1) leaf

end

namespace Factored
variable {l : α → ℕ}

lemma product (ht : Factored v h S points l T)
    {f : I → β → α} (rf : ∀ i, Rewire (f i)) :
    Factored (Nat.card I * v) (Nat.card I * h)
      (S.copies I) (fun p => ∑ᶠ i, points (p i))
      (fun x => ∑ᶠ i, l (f i x)) (fun x => ∏ᶠ i, T (f i x)) := by
  obtain ⟨F, box, sup, eq⟩ := ht
  refine ⟨fun y => ∏ᶠ i, F (f i y.1, y.2 i), TBox.finprod₀
    (fun i => box.rewire (((rf i).comp .fst).pair (.comp (.eval i) .snd))), ?_, ?_⟩
  · intro x p ne
    exact FS.sum_le fun i => sup _ _ (FS.ne_of_prod_ne ne i)
  · intro x
    simp only [eq, FS.prod_sum, FS.prod_mul]
    rfl

/-- If a new stock can supply the old stock under a load promise,
then it can realize our tensor, under that promise. -/
lemma plug (ht : Factored v h S points l T)
    (bound : ℕ) {new : Stock} {v' h' : ℕ}
    {R : S.Port → ℤ} (hr : new.Makes v' h' R)
    (ok : ∀ p, points p ≤ bound → R p = S.value p) :
    ∃ P : α → ℤ, new.Makes (v + v' + width S.Port) (h + h' + width S.Port) P ∧
      ∀ x, l x ≤ bound → P x = T x := by
  obtain ⟨F, box, sup, eq⟩ := ht
  refine ⟨_, ((hr.rewire .snd).mul_left box).trace, fun x hx => ?_⟩
  rw [eq]
  apply finsum_congr
  intro p
  by_cases h : F (x, p) = 0
  · rw [h, zero_mul, zero_mul]
  · rw [ok p ((sup x p h).trans hx)]

variable {v' h' : ℕ} {l' : β → ℕ}

lemma pull (ht : Factored v h S points l T)
    {f : β → α} (rf : Rewire f)
    {K : β → ℤ} (box : TBox v' h' K)
    (keep : ∀ y p, K y ≠ 0 → points p ≤ l (f y) → points p ≤ l' y) :
    Factored (v' + v) (h' + h) S points l' (fun y => K y * T (f y)) := by
  obtain ⟨F, old, sup, eq⟩ := ht
  refine ⟨_, (box.rewire .fst).mul (old.rewire ((rf.comp .fst).pair .snd)), ?_, ?_⟩
  · intro y p ne
    obtain ⟨ne1, ne2⟩ := mul_ne_zero_iff.mp ne
    exact keep y p ne1 (sup _ p ne2)
  · intro y
    simp only [eq, mul_finsum, mul_assoc]

lemma trace {U : β → α → ℤ}
    (ht : Factored v h S points (fun y : β × α => l' y.1) (fun y => U y.1 y.2)) :
    Factored (v + width α) (h + width α) S points l' (fun y => ∑ᶠ x, U y x) := by
  obtain ⟨F, box, sup, eq⟩ := ht
  refine ⟨_, (box.rewire (.pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst))).trace, ?_, ?_⟩
  · intro y p ne
    obtain ⟨x, hx⟩ := FS.exists_ne_of_sum_ne ne
    exact sup (y, x) p hx
  · intro y
    have e (x) := eq (y, x)
    simp only [e, finsum_mul]
    exact FS.sum_comm _

end Factored

namespace Reduction

/-- Place a matrix at the center. -/
lemma center (red : Reduction k d r g v h A w load S points T)
    {v' h' : ℕ} {K : β × α → ℤ} (box : TBox v' h' K) :
    Reduction k d r g (v' + v + width α) (h' + h + width α)
      A w load S points (fun y => ∑ᶠ x, K (y, x) * T x) := by
  obtain ⟨leaf, four, cheap, fact⟩ := red
  refine ⟨fun z => ∑ᶠ x, K (z.2.2, x) * leaf (z.1, z.2.1, x), ?_, ?_, ?_⟩
  · intro a y
    simp only [finsum_mul, mul_assoc]
    rw [add_comm _ (width α)]
    exact Obar.Four.sum (Bits.card _).le fun x =>
      (four a x).scale (by exact_mod_cast box.bound (y, x))
  · intro z
    simp only [FS.intCast_sum, Int.cast_mul]
    exact (cheap z).center (fun y x => K (y, x))
  · apply Factored.trace
    exact fact.pull (.pair (.comp .fst .fst) (.pair (.comp .fst (.comp .snd .fst)) .snd))
      (box.rewire (.pair (.comp .snd (.comp .snd .fst)) .snd)) (fun _ _ _ h => h)

lemma copies (I : Type) [Finite I]
    (red : Reduction k d r g v h A w load S points T) :
    Reduction k d r (Nat.card I * g) (Nat.card I * v) (Nat.card I * h)
      (I → A) (fun z : I → L => ∑ᶠ i, w (z i)) (fun z => ∑ᶠ i, load (z i))
      (S.copies I) (fun p => ∑ᶠ i, points (p i))
      (fun x : I → α => ∏ᶠ i, T (x i)) := by
  obtain ⟨leaf, four, cheap, fact⟩ := red
  let proj (i : I) (z : (I → L) × (Axis k → I → A) × (I → α)) :=
    (z.1 i, fun j => z.2.1 j i, z.2.2 i)
  refine ⟨fun z => ∏ᶠ i, leaf (proj i z), ?_, ?_, fact.product (f := proj) ?_⟩
  · intro a x
    have hc : catalyst a = ∏ᶠ i, catalyst (fun j => a j i) := by
      simp only [catalyst, ← iv_forall, funext_iff]; rw [forall_comm]
    rw [hc, ← FS.prod_mul, show Nat.card I * h = ∑ᶠ _ : I, h by simp [FS.sum_const]]
    exact Obar.Four.prod fun i => four _ _
  · intro z
    let := Fintype.ofFinite I
    have pr := CheapCtx.prod fun i => cheap (z i)
    simp only [proj, Int.cast_prod, finprod_eq_prod_of_fintype]
    apply pr.mono
    apply le_of_eq
    rw [Obar.mass_finsum, width_fun, Nat.cast_mul, Nat.card_eq_fintype_card]
    simp only [finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  · intro i
    apply Rewire.of_zero
    unfold proj
    tvolume
    simp

/-- Coarsen leaves without increasing reported load. Must show
we'll still cover the stock points. -/
lemma collect (red : Reduction k d r g v h A w load S points T)
    {L' : Type} [Bits L'] {w' : L' → Obar.Weight} {load' : L' → ℕ}
    (hd : 0 ≤ d) (f : L → L') {u : ℕ}
    (tv : TV u (fun x : L × L' => iv (f x.1 = x.2)))
    (hw : ∀ z, w' (f z) = w z)
    (hl : ∀ z, load' (f z) ≤ load z)
    (cover : ∀ z p, points p ≤ load z → points p ≤ load' (f z)) :
    Reduction k d r (g + 2 * k * width L) (u + v + width L) (h + width L)
      A w' load' S points T := by
  classical
  obtain ⟨leaf, four, cheap, fact⟩ := red
  refine ⟨fun z' => ∑ᶠ z, iv (f z = z'.1) * leaf (z, z'.2), ?_, ?_, ?_⟩
  · intro a x
    apply Obar.Four.mono _ (Nat.le_add_right ..)
    apply (four a x).coarsen f (fun z _ => hw z)
    simp [iv, ite_mul]
  · intro z'
    let := Fintype.ofFinite L
    simp only [finsum_eq_sum_of_fintype, Int.cast_sum]
    rw [show
      2 * (k : ℝ) * width A + (g + 2 * k * width L) - d * load' z' +
      r * Obar.mass (w' z') =
      (2 * (k : ℝ) * width A + g - d * load' z' + r * Obar.mass (w' z')) +
        2 * k * width L from by ring]
    apply CheapCtx.sum _ (by rw [← Nat.card_eq_fintype_card, Bits.card])
    intro z
    by_cases e : f z = z'
    · subst z'
      simp only [iv_true, one_mul, hw]
      exact (cheap z).mono (by gcongr; exact hl z)
    · simp only [e, iv_false, zero_mul, Int.cast_zero]
      exact .zero
  · apply Factored.trace
    rw [← zero_add h]
    refine fact.pull (.pair .snd (.comp .snd .fst))
      (tv.ibox.rewire (.pair .snd (.comp .fst .fst))) ?_
    rintro ⟨⟨z', a, x⟩, z⟩ p hne
    have e : f z = z' := by
      by_contra hn
      exact hne (show iv (f z = z') = 0 by simp [hn])
    subst z'
    exact cover z p

lemma buffer : TBox (k * width A) 0 (catalyst (k := k) (A := A)) := by
  apply TV.ibox
  simp only [iv_forall]
  tvolume
  simp [FS.sum_const]

/-- Use wider catalysts by tensoring in padding. -/
lemma pad (red : Reduction k d r g v h A w load S points T)
    (hw : width A ≤ width B) :
    Reduction k d r g (k * width B + v) h B w load S points T := by
  let C := BitVec (width B - width A)
  have hc : width A + width C = width B := by simp [C, Nat.add_sub_cancel' hw]
  obtain ⟨e, re, _⟩ := Rewire.exists_equiv (α := B) (β := C × A)
    (by rw [width_prod, add_comm, hc])
  let F (b : Axis k → B) := fun i => (e (b i)).1
  let G (b : Axis k → B) := fun i => (e (b i)).2
  have rf : Rewire F := .pi fun i => .comp .fst (re.comp (.eval i))
  have rg : Rewire G := .pi fun i => .comp .snd (re.comp (.eval i))
  have buf : TBox (k * width B) 0 (fun b => catalyst (F b)) :=
    (buffer.rewire rf).mono (Nat.mul_le_mul_left _ (by omega)) le_rfl

  obtain ⟨leaf, four, cheap, fact⟩ := red
  refine ⟨fun z => catalyst (F z.2.1) * leaf (z.1, G z.2.1, z.2.2), ?_, ?_, ?_⟩
  · intro b x
    have split : catalyst b = catalyst (F b) * catalyst (G b) := by
      simp [catalyst, ← iv_and, ← forall_and, F, G, ← Prod.ext_iff]
    rw [split, mul_left_comm, ← zero_add h]
    exact (four (G b) x).scale (by exact_mod_cast buf.bound b)
  · intro z
    have star : CheapCtx (2 * (k : ℝ) * width C)
        (fun c : Axis k → C => fun _ : Unit => (catalyst c : ℚ)) :=
      .star (Bits.card _).le
    simp only [Int.cast_mul]
    refine ((star.mul (cheap z)).pull (fun _ => e) (fun x => ((), x))).mono ?_
    conv_rhs => rw [← hc, Nat.cast_add]
    exact le_of_eq (by ring)
  · rw [← zero_add h]
    exact fact.pull (.pair .fst (.pair (rg.comp (.comp .fst .snd)) (.comp .snd .snd)))
      (buf.rewire (.comp .fst .snd)) (fun _ _ _ hx => hx)

end Reduction

/-!
## From local reductions to cell expansions

Here we apply the rules just proved, with budget constants chosen
for the intended application; indeed the cell volume gauge will be
chosen so that the many separate costs (even arising in rather
different parts of the proof) can each be billed at one gauge unit.
-/

namespace Cell

variable {X : Stock} {s : Scale} {q b f H n M z : ℕ}

@[expose] public section

/-- `X` can make `B` copies of `S`, assuming not too many points.
`z` is the gauge unit per copy of `S`. -/
def Packs (X S : Stock) (points : S.Port → ℕ) (B z : ℕ) : Prop :=
  ∃ R : (Fin B → S.Port) → ℤ,
    X.Makes (B * z) (B * z) R ∧
      ∀ p, (∑ᶠ i, points (p i)) ≤ 64 * (B * z) →
        R p = ∏ᶠ i, S.value (p i)

/-- Collect fine leaf vectors into marks, keeping total shifts
and the total load (up to a cap). -/
def Collects (s : Scale) (M y f : ℕ) (w : L → Obar.Weight) (load : L → ℕ) : Prop :=
  ∃ F : (Fin M → L) → Mark s,
    TV y (fun p : (Fin M → L) × Mark s => iv (F p.1 = p.2)) ∧
      (∀ a, wt s (F a) = ∑ᶠ i, w (a i)) ∧
        ∀ a, score s (f * y) (F a) = min (∑ᶠ i, load (a i)) (f * y)

end

/-- Reindex a packing for nested pools. -/
lemma Packs.nested (pack : Packs X S points (n * M) z) (hi : Nat.card I = n) :
    ∃ R : (I → Fin M → S.Port) → ℤ,
      X.Makes (n * (M * z)) (n * (M * z)) R ∧
        ∀ p, (∑ᶠ i, ∑ᶠ j, points (p i j)) ≤ n * (64 * (M * z)) →
          R p = ∏ᶠ i, ∏ᶠ j, S.value (p i j) := by
  obtain ⟨R, hr, ok⟩ := pack
  obtain ⟨e⟩ : Nonempty (Fin (n * M) ≃ I × Fin M) :=
    Finite.card_eq.mp (by rw [Nat.card_prod, hi, Nat.card_fin, Nat.card_fin])
  rw [mul_assoc] at hr
  refine ⟨fun p => R (fun j => p (e j).1 (e j).2),
    hr.rewire (.pi fun j => .comp (.eval (e j).2) (.eval (e j).1)),
    fun p hp => ?_⟩
  beta_reduce
  rw [ok]
  · calc
      _ = ∏ᶠ j : I × Fin M, S.value (p j.1 j.2) := finprod_comp_equiv e
      _ = _ := FS.prod_prod_type _
  · calc
      _ = ∑ᶠ j : I × Fin M, points (p j.1 j.2) := finsum_comp_equiv e
      _ ≤ n * (64 * (M * z)) := by rw [FS.sum_prod_type]; exact hp
      _ = _ := by ac_rfl

/-- From the cell reduction with composite stock to an expansion,
using pooling. -/
lemma finish (hy : vol s q b = M * z)
    (ws : width S.Port ≤ z)
    (pack : Packs X S points ((f * q ^ k) * M) z)
    (ha : width A = cap s q b)
    (red : Reduction k d (d / (128 * H)) g v h A
      (wt s) (score s (f * vol s q b)) (S.copies (Fin M))
      (fun p => ∑ᶠ i, points (p i)) T)
    (hg : g ≤ d * (8 * vol s q b))
    (hv : v + 2 * vol s q b ≤ 2 * s.t * vol s q b)
    (hh : h + 2 * vol s q b ≤ 2 * H * vol s q b) :
    ∃ leaf : Mark s → (Axis k → A) → α → ℤ, Expansion s k q b f H d T X leaf := by
  obtain ⟨leaf, four, cheap, fact⟩ := red
  refine ⟨fun z a x => leaf (z, a, x),
    fun a x => (four a x).mono (by omega), fun z => (cheap z).mono ?_, ?_⟩
  · rw [ha]
    conv_rhs =>
      rw [mul_add d, mul_sub d, ← add_assoc, ← add_sub_assoc,
        ← mul_div_assoc, ← div_mul_eq_mul_div]
    gcongr
  · intro I _ hI
    obtain ⟨R, hr, ok⟩ := pack.nested hI
    rw [← hI, ← hy] at hr ok
    obtain ⟨P, hp, eq⟩ := (fact.product (fun i : I => Rewire.eval i)).plug _ hr ok
    have bound {x t : ℕ} (hx : x + 2 * vol s q b ≤ t) :
        Nat.card I * x + Nat.card I * vol s q b +
          width ((S.copies (Fin M)).copies I).Port ≤ Nat.card I * t := by
      have le : width ((S.copies (Fin M)).copies I).Port ≤ Nat.card I * vol s q b := by
        change width (I → Fin M → S.Port) ≤ _
        rw [width_fun, width_fun, Nat.card_fin, hy]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ws)
      rw [two_mul, ← add_assoc] at hx
      refine le_trans ?_ (Nat.mul_le_mul_left _ hx)
      rw [mul_add, mul_add]
      exact Nat.add_le_add_left le _
    exact ⟨P, hp.mono (bound hv) (bound hh), eq⟩

/-- A cell with stock `old` reduces through `M` tiles.
One tile has a reduction with stock `S` (intended: a Post).
`X` is the new stock we can use at **pool** level.

Gauge per tile is `z`. We charge several distinct costs
at most this each. The TV of the reduction at a single tile
can be larger, up to `R` times. -/
public theorem expand {old tile : Stock} {R : ℕ}
    (hq : 2 ≤ q) (hd : 0 ≤ d) (hy : vol s q b = M * z)
    (hR : R + k + 8 ≤ s.t) (hH : 7 ≤ H)
    (wold : width old.Port ≤ vol s q b)
    (wtile : width tile.Port ≤ z)
    (ws : width S.Port ≤ z)
    (maxPts : ∀ p, points p ≤ f * z)
    (wa : 2 * width A ≤ z)
    (wl : width L ≤ z)
    (few : (k : ℝ) * width L ≤ d * z)
    (radix : (tile.copies (Fin M)).Makes (vol s q b) (vol s q b) old.value)
    (red : Reduction k d (d / (128 * H)) (d * (6 * z))
      (R * z) z A w load S points tile.value)
    (collect : Collects s M (vol s q b) f w load)
    (pack : Packs X S points ((f * q ^ k) * M) z)
    (ready : Ready s q b H old T) :
    Expands s k q b f H d T X := by
  intro B _ hw
  -- Plug the radix decomposition, giving a realization by tiles.
  obtain ⟨K, box, eq⟩ := Stock.makes_iff.mp (Stock.Makes.plug ready radix)

  -- Repeat the single-tile reduction, apply K at center, collect.
  obtain ⟨F, tv, fw, fl⟩ := collect
  have cover (a) (p : Fin M → S.Port)
      (hp : (∑ᶠ i, points (p i)) ≤ ∑ᶠ i, load (a i)) :
      (∑ᶠ i, points (p i)) ≤ score s (f * vol s q b) (F a) := by
    rw [fl]
    refine le_min hp ((FS.sum_le (fun i => maxPts (p i))).trans ?_)
    simp [FS.sum_const, hy]
    exact le_of_eq (by ac_rfl)
  have copies := red.copies (Fin M)
  rw [Nat.card_fin] at copies
  have coarse := (copies.center box).collect hd F tv fw
    (fun a => (fl a).trans_le (min_le_left ..)) cover

  -- Pad catalysts.
  have wle : width B ≤ vol s q b := by
    rw [hw]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have wge : vol s q b ≤ 2 * width B := by
    rw [hw, cap, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have room : width (Fin M → A) ≤ width B := by
    rw [width_fun, Nat.card_fin]
    have h := Nat.mul_le_mul_left M wa
    rw [mul_left_comm M, ← hy] at h
    omega
  rw [funext eq]
  have wL' := Nat.mul_le_mul_left M wl
  have wt' := Nat.mul_le_mul_left M wtile
  rw [← hy] at wL' wt'
  refine finish hy ws pack hw (coarse.pad room) ?_ ?_ ?_
  · -- Price overhead for collecting.
    rw [hy, width_fun, Nat.card_fin, Nat.cast_mul, Nat.cast_mul]
    calc
      _ = (M : ℝ) * (d * (6 * z) + 2 * (k * width L : ℝ)) := by ring
      _ ≤ M * (d * (6 * z) + 2 * (d * z)) := by gcongr
      _ = _ := by ring
  · -- TV
    rw [width_fun, width_fun, Nat.card_fin, mul_left_comm M R, ← hy,
      mul_assoc 2 s.t]
    have bill := Nat.mul_le_mul_right (vol s q b) hR
    rw [add_mul, add_mul] at bill
    have := Nat.mul_le_mul_left k wle
    omega
  · -- Height
    rw [width_fun, width_fun, Nat.card_fin, ← hy, mul_assoc 2 H]
    have := Nat.mul_le_mul_right (vol s q b) hH
    omega

end Cell

end OAI.Geometry.Langlands.EF.Tag
