module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
public import OAI.NumberTheory.Langlands.AbelRat
public import OAI.NumberTheory.Langlands.Tensor.Law
import OAI.NumberTheory.Langlands.Tensor.Tariff.Op

/-! # Ordinary rational price extracted from a directed price
By using rational multiples of identity with empty ports. In particular,
local matrices act by preparing a single-site coefficient array then erasing
the old index matched to one of the indices in that array.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price

open scoped Ac
open Tensor (Format Tariff)

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
  {p : Price C H} {good : C → Prop} (hp : p.Law good)
  {L K : Type} [Finite L] [Finite K]
  {F : Format (H × ℝ) L} {G : Format (H × ℝ) K} {s : L → ℝ} {t : K → ℝ}

@[expose] public section

/-- The unit costs nothing even multiplied by any nonzero rational. -/
def Cheap (p : Price C H) : Prop :=
  ∀ q : ℚ, q ≠ 0 → p.scalar (q • aid _) = 0

/-- Directed price on rational data with empty ports. -/
abbrev quoteRat (p : Price C H) (F : Format (H × ℝ) L) (s) (a : L → ℚ) :=
  p.val .one .one F s (fun i => a i • aid (tUnit C))

omit [Zero H] [Finite L] in
theorem allowed_quoteRat (hs : F.LocalSum s) (a : L → ℚ) :
    Allowed good .one .one F s (fun i => a i • aid (tUnit C)) :=
  ⟨.one, .one, hs, fun _ => .instant (t := 0) (c := 0) (d := 0) .one .one _⟩

end

include hp in
private theorem padded {a b} (i : L → K) (h : Tensor.Pads F a G b i) :
    p.quoteRat F 0 a = p.quoteRat G 0 b :=
  (hp.pad (allowed_quoteRat (.const 0) a) i h.injective h.fmt (.const 0)
    (fun _ => rfl)
    (g := fun j => b j • aid (tUnit C))
    (fun l => by rw [h.coeff])
    (fun j hj => by rw [h.zero j hj, zero_smul])).symm

open Classical in
/-- Ordinary rational price underlying a directed price. -/
public def ordinary (p : Price C H) : Tensor.Price (H × ℝ) ℚ :=
  if h : ∃ g, p.Law g then
    Tensor.Test.lift (fun F => p.quoteRat F 0) (fun i => padded h.choose_spec i)
  else fun _ => ⊥

namespace Law

include hp

public theorem ordinary_eval (F : Format (H × ℝ) L) (a : L → ℚ) :
    p.ordinary.eval F a = p.quoteRat F 0 a := by
  unfold Tensor.Price.eval ordinary
  erw [dite_eq_left ⟨good, hp⟩, Tensor.Test.lift_mk]

public theorem ordinary_width :
    p.ordinary.width .trivial = p.width := by
  funext w
  unfold Tensor.Price.width
  split
  · rename_i hw
    rw [hp.ordinary_eval, quoteRat]
    simp only [one_smul, hp.diag, Tariff.side_trivial, sub_zero]
    simp [Nat.card_eq_fintype_card, (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  · rename_i hw
    rw [Finset.not_nonempty_iff_eq_empty.mp hw, hp.width_empty]

omit hp in
private theorem unpack (r q : ℚ) :
    (tLUnit _).inv ≫ₐ ((r • aid (tUnit C)) ⊗ₐ (q • aid (tUnit C))) ≫ₐ
      (tLUnit _).hom = (r * q) • aid _ := by
  have : (r • aid (tUnit C)) ⊗ₐ (q • aid (tUnit C)) =
      r • (aid (tUnit C) ⊗ₐ (q • aid (tUnit C))) :=
    map_rat_smul (AddMonoidHom.mk' (· ⊗ₐ (q • aid (tUnit C))) (fun _ _ => add_tMap ..)) r _
  rw [this, Mor.qsmul_seq, Mor.seq_qsmul, tLUnit_nat, IsoA.inv_hom_seq, mul_smul]

public theorem quoteRat_prod (hs : F.LocalSum s) (ht : G.LocalSum t)
    (a : L → ℚ) (b : K → ℚ) :
    p.quoteRat (F.prod G) (fun i => s i.1 + t i.2) (fun i => a i.1 * b i.2) =
      p.quoteRat F s a + p.quoteRat G t b := by
  have ha : Allowed good .. := allowed_quoteRat hs a
  have hb : Allowed good .. := allowed_quoteRat ht b
  unfold quoteRat
  rw [← hp.tensor ha hb, ← hp.rewire (ha.tensor hb) (.symm (.lunit _)) (.lunit _)]
  congr 1
  exact funext fun i => (unpack _ _).symm

private theorem prod (F : Format (H × ℝ) L) (G : Format (H × ℝ) K) (a : L → ℚ) (b : K → ℚ) :
    p.ordinary.eval (F.prod G) (fun i => a i.1 * b i.2) =
      p.ordinary.eval F a + p.ordinary.eval G b := by
  rw [hp.ordinary_eval, hp.ordinary_eval, hp.ordinary_eval]
  simpa using! hp.quoteRat_prod (F := F) (G := G) (.const 0) (.const 0) a b

private theorem bottom : p.ordinary.eval F 0 = ⊥ := by
  rw [hp.ordinary_eval, quoteRat]
  simpa using! hp.zero (F := F) .one .one (.const 0)

variable (cheap : p.Cheap)

section
include cheap

private theorem scalar (q : ℚ) :
    p.scalar (q • aid _) = Tariff.trivial.charge q := by
  rcases eq_or_ne q 0 with rfl | h
  · rw [Tariff.charge_zero, ← bottom hp (F := (.triv : Format _ Unit)), hp.ordinary_eval]
    rfl
  rw [cheap q h, Tariff.charge_trivial h]

private theorem ordSingle (x : H × ℝ) (a : L → ℚ) :
    p.ordinary.eval (.single x) a = Tariff.trivial.vec a := by
  rw [hp.ordinary_eval, quoteRat, hp.single]
  simp only [Pi.zero_apply, WithBot.coe_zero, add_zero, scalar hp cheap]
  exact le_antisymm
    (ciSup_le' (fun i => Tariff.trivial.charge_le_vec a i))
    ((Tariff.trivial.vec_le_nonarch rfl).mpr (le_ciSup (Set.finite_range _).bddAbove))

end

private theorem trim (a : L → ℚ) (r : L → Option K)
    (drop : ∀ i, r i = none → ∃ x, ∀ j, F.eqAt x i j → r j = none)
    (loc : ∀ i j k l, r i = some k → r j = some l → ∀ x, F.eqAt x i j → G.eqAt x k l) :
    p.ordinary.eval G (eraseSum r a) ≤ p.ordinary.eval F a := by
  classical
  rw [hp.ordinary_eval, hp.ordinary_eval]
  have : (fun k => eraseSum r a k • aid (tUnit C)) =
      eraseSum r (fun i => a i • aid (tUnit C)) := by
    let := Fintype.ofFinite L
    funext k
    simp [eraseSum, finsum_eq_sum_of_fintype, Finset.sum_smul, ite_smul]
  unfold quoteRat
  rw [this]
  refine hp.erase_le (allowed_quoteRat (.const 0) a) r ⟨?_, fun i j _ _ => loc i j⟩
    (.const 0) (fun _ _ _ _ => le_rfl)
  intro i _ hi
  obtain ⟨x, hx⟩ := drop i hi
  exact ⟨x, fun j _ => hx j⟩

include cheap in
private theorem bot {a : L → ℚ} : p.ordinary.eval F a = ⊥ ↔ a = 0 := by
  classical
  refine ⟨fun e => funext fun k => ?_, fun h => h ▸ bottom hp⟩
  change a k = 0
  by_contra h
  let r := fun i => if i = k then some () else none
  have eq : eraseSum r a = (fun _ => a k) := by
    funext u
    exact eraseSum_eq_single k (by simp [r]) (by simp [r])
  have hle := trim hp (F := F) (G := .triv) a r (by
      simp only [r, ite_eq_right_iff, reduceCtorEq]
      intro i hi
      obtain ⟨x, hx⟩ := not_forall.mp (mt F.sep hi)
      exact ⟨x, fun j hj he => hx (he ▸ hj)⟩)
    (by simp)
  rw [e, eq, hp.ordinary_eval] at hle
  change p.scalar (a k • _) ≤ ⊥ at hle
  rw [cheap _ h] at hle
  exact (WithBot.bot_lt_coe (a := (0:ℝ))).not_ge hle

private theorem move (x y : H × ℝ) (G : Format (H × ℝ) K) (a : L × K → ℚ) :
    p.ordinary.eval ((Format.single y).prod G) a ≤
      p.ordinary.eval ((Format.single x).prod G) a +
        ↑(p.ordinary.gap .trivial x y * Real.log (Nat.card L)) := by
  classical
  rcases isEmpty_or_nonempty L with h|h
  · rw [show a = 0 from Subsingleton.elim _ _, bottom hp]
    exact bot_le
  let D : Format (H × ℝ) L := .diag {x, y} (by simp)
  let r : ((L × K) × L) → Option (L × K) :=
    fun i => if i.1.1 = i.2 then some i.1 else none
  have e : eraseSum r (fun i => a i.1 * 1) = a := by
    simp only [mul_one]
    funext k
    apply eraseSum_eq_single (k,k.1) (by simp [r])
    rintro ⟨⟨i,j⟩, l⟩
    by_cases h : i = l
    · subst l
      simp only [r, ↓reduceIte, Option.some.injEq]
      rintro rfl ne; exact (ne rfl).elim
    · simp [r, h]
  have cost : p.ordinary.eval D (fun _ => 1) = ↑(p.ordinary.gap .trivial x y *
      Real.log (Nat.card L)) := by
    rw [Tensor.Price.gap, hp.ordinary_width, hp.ordinary_eval, quoteRat]
    simp only [D, one_smul, hp.diag]
    congr
    exact Subsingleton.elim _ _
  rw [← cost, ← prod hp]
  nth_rw 1 [← e]
  apply trim hp
  · intro i hi
    refine ⟨x, fun j hj => ?_⟩
    simp only [r, ite_eq_right_iff, reduceCtorEq] at hi ⊢
    rw [hj.1.1 (by simp), hj.2 (by simp)] at hi
    exact hi
  · intro i j k l hik hjl z h
    dsimp [r] at hik hjl
    split at hik <;> cases hik
    split at hjl <;> cases hjl
    refine ⟨(Format.single_eqAt ..).mpr ?_, h.1.2⟩
    rintro rfl
    rw [‹i.1.1 = _›, ‹j.1.1 = _›, h.2 (by simp)]

include cheap in
private theorem matrix (x : H × ℝ) (M : Matrix K L ℚ) :
    p.ordinary.CostLE (.single x) (.single x) M (Tariff.trivial.op M) := by
  classical
  intro γ _ A a
  let r : (L × γ) × (K × L) → Option (K × γ) :=
    fun i => if i.1.1 = i.2.2 then some (i.2.1,i.1.2) else none
  have e : eraseSum r (fun i => a i.1 * M i.2.1 i.2.2) = Tensor.act M a := by
    let := Fintype.ofFinite L
    let := Fintype.ofFinite K
    let := Fintype.ofFinite γ
    ext ⟨k,y⟩
    simp [eraseSum, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, r, Tensor.act,
      ite_and, mul_comm]
  rw [← e, Tariff.op_nonarch _ rfl, ← ordSingle hp cheap x, ← prod hp]
  apply trim hp
  · intro i hi
    refine ⟨x, fun j hj => ?_⟩
    simp only [r, ite_eq_right_iff, reduceCtorEq] at hi ⊢
    rwa [hj.1.1 (by simp), hj.2 (by simp)] at hi
  · intro i j k l hik hjl z h
    dsimp [r] at hik hjl
    split at hik <;> cases hik
    split at hjl <;> cases hjl
    exact ⟨fun mem => congrArg (Prod.fst (β := L)) (h.2 mem), h.1.2⟩

omit hp [Tensor C] [QLinear C] in
private theorem on_one (w : Finset (H × ℝ)) : (Ports.one : Ports C).On w :=
  fun i => nomatch i

public theorem quoteRat_sum_le {ι : Type} [Fintype ι] (w : Finset (H × ℝ))
    (h : F.On w) (hs : F.LocalSum s) (a : ι → L → ℚ) :
    p.quoteRat F s (fun j => ∑ i, a i j) ≤
      Tensor.soft (p.width w) (fun i => p.quoteRat F s (a i)) := by
  have ha := hp.sum_le (fun i j => a i j • aid (tUnit C)) w .one .one hs
    (fun i => (allowed_quoteRat (good := good) hs (a i)).runs)
    (on_one w) (on_one w) h
  simpa [quoteRat, Finset.sum_smul, finsum_eq_sum_of_fintype] using ha

include cheap in
public theorem ordinary_law : p.ordinary.Law .trivial where
  matrix x M := matrix hp cheap x M
  bot_iff := bot hp cheap
  prod F G a b := prod hp F G a b
  move x y G a := move hp x y G a
  single x a := ordSingle hp cheap x a
  scalar q := by rw [hp.ordinary_eval]; exact scalar hp cheap q
  width_nonneg w := hp.ordinary_width ▸ hp.width_nonneg w
  direct w hw A hA a := by
    simp only [hp.ordinary_eval, hp.ordinary_width, Tariff.side_trivial, add_zero]
    exact hp.direct w hw hA .one .one (on_one w) (on_one w)
      (fun i => allowed_quoteRat (.const 0) (a i))
  sum_le {ι L} _ _ w _ _ h a := by
    let := Fintype.ofFinite ι
    simp only [hp.ordinary_eval, hp.ordinary_width, Tariff.side_trivial, mul_zero, add_zero,
      finsum_eq_sum_of_fintype]
    exact hp.quoteRat_sum_le w h (.const 0) a

end Law
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price
