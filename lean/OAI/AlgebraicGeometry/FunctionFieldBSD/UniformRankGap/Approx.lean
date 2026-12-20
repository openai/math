module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Master
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.LevelPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Motion
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Pushed
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassProd
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Frobenius
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.MotionCompression
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.ShoreBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.ShoreCompress
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassBound

/-!
# Uniform regularization of an alphabet

For large coding size n, the n²-fold rows on a regularized alphabet
constitute a `Batch` with bound n³-c. Here regularization is push by
high absolute Frobenius, applied to a finite-range alphabet at any
fixed level. The required push exponent may depend on all the data
(level, alphabet and n), not on the individual weight or choice of row.

Key steps:
* At fixed level and n, before push, all balanced looms up to the
  required number of inputs admit some bound by finiteness.
* Under Frobenius push this bound is compressed to O(number of
  inputs) with universal constant (depending only on the board).
* Each row flattens as n² inputs.
-/

/-!
# Part I: Balanced products at a level

A class has weight a if its charge is g^a, referring to a fixed level L.
We frequently form products over a warp G, with a correction in the twisted
positions:

  `L.loom G a E = ∏ j, (if twist j then Q^* E_j * c^{a_j} else E_j)`.

If E has the prescribed weights and the exponent sum (with q-multipliers
in twisted positions) is zero, i.e. `G.Bal a`, this product is neutral.
Under a compatible push, the products vary by `Motion`.

`L.Batch` is a batch of inputs with a uniform regularity bound on
each input at the shore (on the reduced curve) and on each small balanced product on X.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open Scheme Scheme.TC Surf

variable {I J : Type} {q : ℕ}

namespace Surf.Warp

/-- An all-plain warp. -/
def plainWarp (J : Type) [Nonempty J] (h : 0 < q) : Warp J q :=
  ⟨fun _ => false, h, by simp⟩

/-- Repeat each position. -/
def widen (G : Warp J q) (I : Type) [Nonempty I] : Warp (J × I) q :=
  ⟨fun p => G.twist p.1, G.pos, by
    exact ⟨(G.spindle, Classical.ofNonempty), G.twist_spindle⟩⟩

variable [Fintype J] (G : Warp J q)

def Bal (a : J → ℤ) : Prop :=
  (∑ j, G.scale j * a j) = 0

lemma bal_zero : G.Bal (fun _ => 0) := by simp [Bal]

lemma Bal.mul {G : Warp J q} {a} (h : G.Bal a) (x : ℤ) :
    G.Bal (fun j => a j * x) := by
  unfold Bal at *
  simp only [← mul_assoc, ← Finset.sum_mul, h, zero_mul]

lemma weight_plainWarp [Nonempty J] (h : 0 < q) :
    (plainWarp J h).weight = Fintype.card J := by simp [weight, scale, plainWarp]

lemma bal_plainWarp [Nonempty J] (h : 0 < q) (a : J → ℤ) :
    (plainWarp J h).Bal a ↔ (∑ j, a j) = 0 := by simp [Bal, scale, plainWarp]

lemma bal_widen [Fintype I] [Nonempty I] (a : J × I → ℤ) :
    (G.widen I).Bal a ↔ G.Bal (fun j => ∑ i, a (j, i)) := by
  simp only [Bal, Fintype.sum_prod_type, Finset.mul_sum]
  rfl

end Surf.Warp

namespace Board.Level

variable {k : Type} [Field k] {d : ℕ} {B : Board k d q} (L : B.Level)

def Weight (z : ℤ) (E : B.X.TC) : Prop :=
  E.Charge (L.g ^ z)

def dye (b : Bool) (z : ℤ) : B.X.TL :=
  if b then L.c ^ z else 1

def wrap (b : Bool) (z : ℤ) (E : B.X.TC) :=
  (B.swing b).tcMap E * ofTL (L.dye b z)

lemma dye_sum [Fintype I] (b : Bool) (a : I → ℤ) :
    L.dye b (∑ i, a i) = ∏ i, L.dye b (a i) := by
  cases b <;> simp [dye, ModSh.zpow_sum]

lemma map_dye [EtIntegralBC.{1}] (n : ℕ) (b : Bool) (z : ℤ) :
    (B.ι n).tlMap (L.dye b z) = 1 := by
  cases b <;> simp [dye, L.c_thick]

lemma wrap_false (z : ℤ) (E : B.X.TC) : L.wrap false z E = E := by
  simp [wrap, swing, dye]

lemma weight_zero (E : B.X.TC) : L.Weight 0 E ↔ E.Neutral := by
  simp [Weight, Neutral]

lemma weight_one : L.Weight 0 1 :=
  (L.weight_zero _).mpr neutral_one

section

variable {L} {E : B.X.TC} {z : ℤ}

lemma Weight.calm [EtIntegralBC.{1}] (h : L.Weight z E) : B.Calm E := by
  intro n _
  simpa [L.g_thick] using Charge.pull h (B.ι n)

lemma Weight.tag (h : L.Weight z E) (t : ℤ) : L.Weight z (E * tag B.F.H t) :=
  Charge.tag h _ _

lemma weight_prod [Fintype I] {E : I → B.X.TC} {a : I → ℤ}
    (h : ∀ i, L.Weight (a i) (E i)) :
    L.Weight (∑ i, a i) (∏ i, E i) := by
  rw [Weight, ModSh.zpow_sum]
  exact charge_prod fun i _ => h i

lemma Weight.push [EtIntegralBC.{0}] [EtIntegralBC.{1}] {f : B.X ⟶ B.X} {L' : B.Level}
    (h : L.Weight z E) (ht : L.Transport f L') (hf : f.TCFinite) :
    L'.Weight z (f.tcPush E) :=
  Charge.push (by rw [map_zpow, ht.g]; exact h) hf

end

lemma dye_curv (G : Warp J q) (j : J) (z : ℤ) :
    (B.swing (G.twist j)).gerbMap (L.g ^ z) * (L.dye (G.twist j) z).curv =
    L.g ^ (G.scale j * z) := by
  unfold Warp.scale
  cases G.twist j <;> simp [swing, dye, L.curv, div_zpow, zpow_mul]

lemma swing_tag (G : Warp J q) (j : J) (t : ℤ) :
    (B.swing (G.twist j)).tcMap (tag B.F.H t) = tag B.F.H (G.scale j * t) := by
  unfold Warp.scale
  cases G.twist j
  · simp [swing]
  · exact tcMap_tag_pow B.Q.line_H _

variable [Fintype J] (G : Warp J q)

/-- Product with the corrections from a level. -/
def loom (a : J → ℤ) (E : J → B.X.TC) :=
  ∏ j, L.wrap (G.twist j) (a j) (E j)

lemma loom_one : L.loom G (fun _ => 0) (fun _ => 1) = 1 := by simp [loom, wrap, dye]

lemma loom_plainWarp [Nonempty J] (h : 0 < q) (a : J → ℤ) (E : J → B.X.TC) :
    L.loom (Warp.plainWarp J h) a E = ∏ j, E j := by
  simp [loom, Warp.plainWarp, wrap_false]

lemma loom_widen [Fintype I] [Nonempty I] (a : J × I → ℤ) (E : J × I → B.X.TC) :
    L.loom (G.widen I) a E =
    L.loom G (fun j => ∑ i, a (j, i)) (fun j => ∏ i, E (j, i)) := by
  simp only [loom, wrap, dye_sum, map_prod, ← Finset.prod_mul_distrib, Fintype.prod_prod_type]
  rfl

lemma loom_tag (a : J → ℤ) (E : J → B.X.TC) (t : ℤ) :
    L.loom G a (fun j => E j * tag B.F.H t) = L.loom G a E * tag B.F.H (G.weight * t) := by
  rw [loom, loom, Warp.weight, Finset.sum_mul, tag_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [wrap, wrap, map_mul, swing_tag, mul_right_comm]

/-- Isolate the spindle and the product of all corrections. This allows
incorporating the corrections in the spindle input (during motion). -/
lemma loom_eq (a : J → ℤ) (E : J → B.X.TC) :
    L.loom G a E =
    E G.spindle * ofTL (∏ j, L.dye (G.twist j) (a j)) * B.residual G E := by
  rw [map_prod, mul_right_comm]
  simp only [loom, wrap, Finset.prod_mul_distrib]
  rw [G.prod_eq, G.twist_spindle]
  simp [swing, residual]

variable {G}

lemma balance_inv {a} (ha : G.Bal a) :
    (B.balance G (fun j => L.g ^ (a j)))⁻¹ =
    L.g ^ (a G.spindle) * (∏ j, L.dye (G.twist j) (a j)).curv := by
  have e : (∏ j, (B.swing (G.twist j)).gerbMap (L.g ^ (a j))) *
      (∏ j, L.dye (G.twist j) (a j)).curv = 1 := by
    simp only [map_prod, ← Finset.prod_mul_distrib, dye_curv]
    rw [← ModSh.zpow_sum, ha, zpow_zero]
  rw [G.prod_eq, G.twist_spindle, mul_right_comm] at e
  apply Eq.symm
  apply eq_inv_of_mul_eq_one_left
  simpa [swing, balance] using e

variable {L} {a : J → ℤ} {E : J → B.X.TC}

lemma neutral_loom (h : ∀ j, L.Weight (a j) (E j)) (ha : G.Bal a) : (L.loom G a E).Neutral := by
  rw [← L.weight_zero, ← show (∑ j, G.scale j * a j) = 0 from ha]
  refine weight_prod (fun j => ?_)
  rw [Weight, ← dye_curv]
  exact (Charge.pull (h j) _).mul (charge_ofTL _)

/-- Motion under push of all inputs. For this formal step `f` need not
even be assumed to commute with Q; commutation will be used to obtain
the transported level and to analyze the motion. -/
lemma Transport.motion [EtIntegralBC.{0}] [EtIntegralBC.{1}] {L' : B.Level} {f : B.X ⟶ B.X}
    (ht : L.Transport f L') (hf : f.TCFinite)
    (h : ∀ j, L.Weight (a j) (E j)) (ha : G.Bal a) :
    B.Motion G f (L.loom G a E) (L'.loom G a (fun j => f.tcPush (E j))) := by
  have ec : f.tlMap (∏ j, L'.dye (G.twist j) (a j)) = ∏ j, L.dye (G.twist j) (a j) := by
    rw [map_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    cases G.twist j <;> simp [dye, ht.c]
  rw [loom_eq, loom_eq]
  refine ⟨(fun j => L'.g ^ (a j)), E, _, fun j => ?_, ?_, rfl, ?_⟩
  · rw [map_zpow, ht.g]
    exact h j
  · rw [← map_inv, balance_inv _ ha, map_mul, map_zpow, ht.g, ← Hom.curv_tlMap, ec]
    exact Charge.mul (h _) (charge_ofTL _)
  · rw [← ec, ← tcMap_ofTL, hf.proj]

variable {α : Type}

/-- Batch: bounded inputs for small balanced words at a level.
The `shore` bound on individual inputs only refers to D. On X the
individual inputs need not be neutral. -/
structure Batch (L : B.Level) (b : ℤ) (a : α → ℤ) (E : α → B.X.TC) : Prop where
  weight : ∀ i, L.Weight (a i) (E i)
  shore : ∀ i, B.Shore (E i) b
  bound : ∀ {J : Type} [Fintype J] (G : Warp J q) (sel : J → α),
    G.weight ≤ 2 * q → G.Bal (a ∘ sel) → (L.loom G (a ∘ sel) (E ∘ sel)).Bound B.F.H b

section

variable {b : ℤ} {a : α → ℤ} {E : α → B.X.TC}

lemma Batch.reindex (h : L.Batch b a E) (f : I → α) :
    L.Batch b (a ∘ f) (E ∘ f) :=
  ⟨fun _ => h.weight _, fun _ => h.shore _, fun G sel => h.bound G (f ∘ sel)⟩

lemma Batch.zero (h : L.Batch b a E) {i : α} (hi : a i = 0) : (E i).Bound B.F.H b := by
  have := B.Q.pos
  simpa [loom_plainWarp] using h.bound (Warp.plainWarp Unit this) (fun _ => i)
    (by rw [Warp.weight_plainWarp, Fintype.card_unit]; omega) (by simp [Warp.bal_plainWarp, hi])

lemma Batch.pair (h : L.Batch b a E) {i j : α} (he : a i + a j = 0) :
    (E i * E j).Bound B.F.H b := by
  have := B.Q.pos
  simpa [loom_plainWarp, Fintype.prod_bool] using
    h.bound (Warp.plainWarp Bool this) (fun b => if b then i else j)
      (by rw [Warp.weight_plainWarp, Fintype.card_bool]; omega)
      (by simpa [Warp.bal_plainWarp, Fintype.sum_bool])

end

/-! ### Finiteness for the raw alphabet -/

variable (L)

/-- A finite pool containing all looms of bounded size with inputs in a
given finite set and weights arbitrary. The pool can depend on the level.
Here it matters that `c` is torsion. -/
lemma finite_pool (m : ℕ) {S : Set B.X.TC} (hS : S.Finite) :
    ∃ T : Set B.X.TC, T.Finite ∧
      ∀ {J : Type} [Fintype J] (G : Warp J q) (a : J → ℤ) (E : J → B.X.TC),
      Fintype.card J ≤ m → (∀ j, E j ∈ S) → L.loom G a E ∈ T := by
  have hfin : IsOfFinOrder L.c :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨L.N, Nat.pos_of_ne_zero (fun h => L.nz (by rw [h, Nat.cast_zero])), L.c_pow⟩
  -- Enlarge S to a finite set W containing all wraps.
  let W := S ∪ Set.image2 (fun E c => B.Q.hom.tcMap E * ofTL c) S (Subgroup.zpowers L.c)
  have hW : W.Finite := hS.union (hS.image2 _ hfin.finite_zpowers)
  have hw (b : Bool) (z : ℤ) {E} (h : E ∈ S) : L.wrap b z E ∈ W := by
    cases b
    · rw [wrap_false]
      exact .inl h
    · exact .inr ⟨E, h, L.c ^ z, ⟨z, rfl⟩, rfl⟩
  -- Pool products of bounded size.
  have := hW.fintype
  refine ⟨⋃ n ∈ Set.Iic m, Set.range (fun f : Fin n → W => ∏ i, (f i).val),
    (Set.finite_Iic _).biUnion (fun _ _ => Set.finite_range _), ?_⟩
  intro J _ G a E hm hE
  apply Set.mem_biUnion (Set.mem_Iic.mpr hm)
  let e := (Fintype.equivFin J).symm
  exact ⟨fun i => ⟨_, hw _ _ (hE (e i))⟩, e.prod_comp (fun j => L.wrap (G.twist j) (a j) (E j))⟩

end Board.Level
end OAI.AlgebraicGeometry.FunctionFieldBSD

end
end

/-! # Part II: Approximation -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open Scheme Scheme.TC Surf Level

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)

/-- Approximation guarantee at coding size n, valid at any positive
thickness h. Uses the gauge `E` supplied on the curve. -/
@[expose] public def Approx [Fact (ringChar k).Prime] (n : ℕ) (β : ℤ) : Prop :=
  ∀ (L : B.Level) {I : Type} [Fintype I] [DecidableEq I] (G : ℤ → B.X.TB I),
    (Set.range G).Finite → (∀ z, (G z).Charge (L.g ^ z)) →
    ∀ᶠ e : ℕ in atTop,
      ∀ {h : ℕ}, 0 < h →
      ∀ {M : Type} [Fintype M] [DecidableEq M] (E : ℤ → (B.D h).TB M),
        (∀ z, Pushed (B.frobD e h) ((G z).pull (B.ι _)) (E z)) →
      ∀ (J : Type) [Fintype J] [DecidableEq J], Fintype.card J = n ^ 2 →
        ∃ (L' : B.Level) (F : (J → ℤ) → B.X.TC),
          (∀ x, L.Bad x → L'.Bad x) ∧
          L'.Batch β (fun f => ∑ j, f j) F ∧
          ∀ f, (row E f).cls = B.tcD h (F f)

/-! ### Raw alphabet control -/

variable {B} {L L' : B.Level} {A : ℤ → B.X.TC}

/-- Uniform bounds referring to a fixed code size n. -/
private structure Raw (L : B.Level) (n : ℕ) (A : ℤ → B.X.TC) (b : ℤ) : Prop where
  weight : ∀ z, L.Weight z (A z)
  shore : ∀ z, B.Shore (A z) b
  bound : ∀ {J : Type} [Fintype J] (G : Warp J q) (a : J → ℤ),
    Fintype.card J ≤ 2 * q * n ^ 2 → G.Bal a → (L.loom G a (A ∘ a)).Bound B.F.H b

private lemma eventually_raw [EtIntegralBC.{1}] (n : ℕ)
    (hA : ∀ z, L.Weight z (A z)) (fin : (Set.range A).Finite) :
    ∀ᶠ b in atTop, Raw L n A b := by
  obtain ⟨T, hT, h⟩ := L.finite_pool (2 * q * n ^ 2) fin
  have hb : ∀ᶠ b in atTop, ∀ D ∈ T, D.Neutral → D.Bound B.F.H b := by
    rw [hT.eventually_all]
    intro D _
    rw [eventually_all]
    exact fun hd => hd.eventually_bound B.polarized_X
  have hs : ∀ᶠ b in atTop, ∀ D ∈ Set.range A, B.Shore D b := by
    rw [fin.eventually_all]
    rintro _ ⟨z, rfl⟩
    exact (hA z).calm.eventually_shore
  filter_upwards [hb, hs] with b hb hs
  exact ⟨hA, fun z => hs _ ⟨z, rfl⟩, fun G a hj ha =>
    hb _ (h G a _ hj (fun j => ⟨_, rfl⟩)) (neutral_loom (fun _ => hA _) ha)⟩

/-! ### Choice of n

Here x is a cost constant for compression and for products at the
shore. The two displayed inequalities account for the length of words
and for products of n² letters, respectively.
-/

private structure Cost (q : ℕ) (x : ℤ) (n : ℕ) (β : ℤ) : Prop where
  pos : 0 < n
  x0 : 0 ≤ x
  main : 1 + (2 * q * (n : ℤ) ^ 2) * x ≤ β
  shore : (n : ℤ) ^ 2 * ((1 + x) + x) ≤ β

private lemma quadratic (a b : ℤ) :
    ∀ᶠ n : ℕ in atTop, b + a * (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 3 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (a + 1)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop b)]
    with n hn hb
  have : (n : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (n : ℤ))]

private lemma eventually_cost (q : ℕ) {x} (hx : 0 ≤ x) (c : ℤ) :
    ∀ᶠ n : ℕ in atTop, Cost q x n ((n : ℤ) ^ 3 - c) := by
  filter_upwards [eventually_gt_atTop 0, quadratic (2 * q * x) (c + 1), quadratic (1 + x + x) c]
    with n hn h₁ h₂
  exact ⟨hn, hx, by linarith, by linarith⟩

/-! ### A single push -/

private def ProdShore (B : Board k d q) (c : ℤ) : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] {A : α → B.X.TC} {b : ℤ},
    (∀ i, B.Shore (A i) b) → B.Shore (∏ i, A i) (Fintype.card α * (b + c))

section

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    {r n : ℕ} {T : B.Tilt r} {x β : ℤ}

private lemma raw_bound
    (cost : Cost q x n β)
    (cx : B.Compress T x)
    (tr : L.Transport T.hom L')
    (raw : Raw L n A r)
    {J : Type} [Fintype J] (G : Warp J q) (a : J → ℤ)
    (small : Fintype.card J ≤ 2 * q * n ^ 2) (bal : G.Bal a) :
    (L'.loom G a (fun j => T.hom.tcPush (A (a j)))).Bound B.F.H β := by
  -- Compression of the flattened word.
  have lower : (L.loom G a (A ∘ a)).Bound B.F.H (r * (1 : ℤ)) := by
    rw [mul_one]
    exact raw.bound G a small bal
  have move := tr.motion T.tcFinite (fun j => raw.weight (a j)) bal
  apply (cx move lower).mono
  refine le_trans (add_le_add le_rfl ?_) cost.main
  apply mul_le_mul_of_nonneg_right _ cost.x0
  exact_mod_cast small

private lemma raw_batch
    (cost : Cost q x n β)
    (cx : B.Compress T x)
    (cd : T.CompressShore x) (prod : ProdShore B x)
    (tr : L.Transport T.hom L')
    (raw : Raw L n A r)
    {I : Type} [Fintype I] (size : Fintype.card I = n ^ 2) :
    L'.Batch β (fun f : I → ℤ => ∑ i, f i) (fun f => ∏ i, T.hom.tcPush (A (f i))) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [size]; exact pow_pos cost.pos 2)
  constructor
  · exact fun f => weight_prod (fun i => (raw.weight _).push tr T.tcFinite)
  · -- Each pushed letter costs at most 1+x at the shore.
    intro f
    have s (i) : B.Shore (T.hom.tcPush (A (f i))) (1 + x) :=
      cd (by rw [mul_one]; exact raw.shore _)
    exact (prod s).mono (by rw [size, Nat.cast_pow]; exact cost.shore)
  · -- Flatten: each row in the loom contributes n² letters.
    intro J _ G sel small bal
    let a : J × I → ℤ := fun p => sel p.1 p.2
    have b := raw_bound cost cx tr raw (G.widen I) a
      (by
        rw [Fintype.card_prod, size]
        apply Nat.mul_le_mul_right
        exact_mod_cast G.card_le_weight.trans small)
      ((G.bal_widen _).mpr bal)
    rw [loom_widen] at b
    exact b

end

/-! ### Absolute Frobenius and rows on a thick curve -/

variable [Fact (ringChar k).Prime]
local notation "p" => ringChar k

private def Absolute (e : ℕ) (T : B.Tilt (p ^ e)) : Prop :=
  T.hom = B.X.iterateFrobenius p (B.π.charP p) e

private lemma exists_absolute (B : Board k d q) [PerfectField k] :
    ∃ T : B.Tilt p, ∀ e, Absolute e (T.pow e) := by
  have := B.smooth_X
  have hs : ∃ T : B.Tilt (p ^ 1), T.hom = B.X.iterateFrobenius p (B.π.charP p) 1 :=
    ⟨B.absTilt p 1, rfl⟩
  rw [pow_one] at hs
  obtain ⟨T, h⟩ := hs
  refine ⟨T, fun e => ?_⟩
  unfold Absolute
  induction e with
  | zero => rw [T.pow_zero_hom, Scheme.iterateFrobenius_zero]
  | succ e ih => rw [T.pow_succ_hom, ih, h, Scheme.iterateFrobenius_add]

private lemma Absolute.sync {e} {T : B.Tilt (p ^ e)} (h : Absolute e T) :
    B.Sync T.hom := by
  rw [h]
  exact (iterateFrobenius_naturality ..).symm

variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

private lemma Absolute.row_eq {e} {T : B.Tilt (p ^ e)} (ha : Absolute e T)
    {h : ℕ} (hh : 0 < h)
    {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Fintype J] [DecidableEq J]
    {G : ℤ → B.X.TB I} (calm : ∀ z, B.Calm (G z).cls)
    {E : ℤ → (B.D h).TB M}
    (push : ∀ z, Pushed (B.frobD e h) ((G z).pull (B.ι _)) (E z))
    (f : J → ℤ) :
    (row E f).cls = B.tcD h (∏ j, T.hom.tcPush (G (f j)).cls) := by
  have sq : IsPullback (B.ι _) (B.frobD e h) T.hom (B.ι h) := by
    rw [ha]
    exact (B.X.thickFrob_sq p _ e B.F.reg_x h).flip
  rw [row, cls_tprod, map_prod]
  exact Finset.prod_congr rfl fun j _ =>
    (push (f j)).cls_sq sq (Nat.mul_pos hh T.pos) hh (calm _) rfl

public theorem eventually_approx (B : Board k d q) [PerfectField k] (c : ℤ) :
    ∀ᶠ n : ℕ in atTop, B.Approx n ((n : ℤ) ^ 3 - c) := by
  obtain ⟨T, ha⟩ := exists_absolute B
  have hp : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have sync : B.Sync T.hom := T.pow_one_hom ▸ (ha 1).sync
  -- Choose a cost constant valid for compression by all powers of T,
  -- and for forming products at the shore.
  obtain ⟨x, hx, cx, cd, prod⟩ := ((eventually_ge_atTop 0).and
    ((eventually_compress sync hp).and
      ((T.eventually_compress_shore hp).and B.eventually_prod_shore))).exists
  filter_upwards [eventually_cost q hx c] with n cost
  intro L I _ _ G fin charge
  let A (z) := (G z).cls
  have wt (z) : L.Weight z (A z) := charge z
  have finA : (Set.range A).Finite := by
    rw [show A = TB.cls ∘ G from rfl, Set.range_comp]
    exact fin.image _
  -- Only now choose the threshold on e, depending also on L and G.
  have lim : Tendsto (fun e : ℕ => ((p ^ e : ℕ) : ℤ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hp)
  filter_upwards [lim.eventually (eventually_raw n wt finA)] with e raw
  obtain ⟨L', tr⟩ := L.exists_transport (T.pow e) (ha e).sync
  intro h hh M _ _ E push J _ _ size
  refine ⟨L', _, fun _ => tr.bad, raw_batch cost (cx e) (cd e) prod tr raw size, ?_⟩
  exact (ha e).row_eq hh (fun z => (wt z).calm) push

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
