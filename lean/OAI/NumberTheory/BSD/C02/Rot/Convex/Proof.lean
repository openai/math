module

public import OAI.NumberTheory.BSD.C02.Rot.Convex.API
import OAI.NumberTheory.BSD.C02.Rot.PF
import OAI.NumberTheory.BSD.C02.Rot.Convex.Cut

/-! # Proof of WarmConvexAPI

## Coupling recursion

Adapted from the idea of ERH/Price/Joint/Coupling, here as a
finite-step recurrence to retain explicit control of errors. The
profile uses only five prices per landscape.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Couple

/-- Five prices. The middle letter of each leg is its
interpolated placement (not necessarily the midpoint).
First letter = placements of old legs; second = placement of new leg. -/
structure Grid where
  mm : ℝ
  aa : ℝ
  am : ℝ
  bb : ℝ
  bm : ℝ

/-- Up to a shift r, retain target price (allowing error δ), gain at
corners, and gain at one mixed placement by pulling its leg. -/
def Pull (t δ c : ℝ) (f g : Grid) : Prop :=
  ∃ r : ℝ, f.mm + r ≤ g.mm + δ ∧
    g.aa ≤ f.aa + r ∧ g.bb ≤ f.bb + r ∧
    ((g.am ≤ f.am + r ∧ g.bm ≤ f.bb + r + (1 - t) * c) ∨
     (g.bm ≤ f.bm + r ∧ g.am ≤ f.aa + r - t * c))

/-- Aligned deficit. -/
def deficit (t : ℝ) (f : Grid) := f.mm - ((1-t) * f.aa + t * f.bb)

/-- Deficit holding new leg still. -/
def still (t : ℝ) (f : Grid) := f.mm - ((1-t) * f.am + t * f.bm)

/-- Movement bound for new leg. -/
def Lips (t D : ℝ) (f : Grid) :=
  f.am ≤ f.aa + t * D ∧ f.bm ≤ f.bb + (1 - t) * D

theorem grid {α : Type*} (F : α → Grid) {t δ D : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hlip : ∀ x, Lips t D (F x))
    (hpull : ∀ x c, |c| < D → ∃ y, Pull t δ c (F x) (F y))
    {E : ℝ} (hE : ∀ x, still t (F x) ≤ E)
    (x : α) (N : ℕ) :
    deficit t (F x) ≤ E + N * δ + D * (1/2) ^ N := by
  have h₀ := ht.1
  have h₁ := sub_nonneg.mpr ht.2
  have pull (x : α) (c : ℝ) : ∃ y, Pull t δ c (F x) (F y) := by
    rcases lt_or_ge (abs c) D with h|h
    · exact hpull x c h
    refine ⟨x, 0, by linarith only [hδ], by simp, by simp, ?_⟩
    rcases le_max_iff.mp h with h|h
    · exact .inl ⟨by simp, (hlip x).2.trans (by rw [add_zero]; gcongr)⟩
    · exact .inr ⟨by simp, (hlip x).1.trans (by rw [add_zero, sub_eq_add_neg, ← mul_neg]; gcongr)⟩
  have improve (x : α) : ∃ y, deficit t (F x) ≤ deficit t (F y) + δ ∧
      deficit t (F x) + still t (F x) ≤ 2 * (still t (F y) + δ) := by
    rcases eq_or_ne t 0 with rfl|ht₀
    · refine ⟨x, le_add_of_nonneg_right hδ, ?_⟩
      unfold deficit still
      linarith only [hδ, (hlip x).1]
    rcases eq_or_ne (1-t) 0 with h|ht₁
    · obtain rfl : t = 1 := by linarith only [h]
      refine ⟨x, le_add_of_nonneg_right hδ, ?_⟩
      unfold deficit still
      linarith only [hδ, (hlip x).2]
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (1-t) * ((F x).aa - (F x).am) + t * ((F x).bm - (F x).bb) =
        2 * t * (1-t) * c := ⟨_, (mul_div_cancel₀ _
          (mul_ne_zero (mul_ne_zero two_ne_zero ht₀) ht₁)).symm⟩
    obtain ⟨y, r, hm, ha, hb, h⟩ := pull x c
    refine ⟨y, ?_, ?_⟩
    · unfold deficit
      linarith only [hm, mul_le_mul_of_nonneg_left ha h₁, mul_le_mul_of_nonneg_left hb h₀]
    · unfold deficit still
      rcases h with ⟨h₁', h₂⟩|⟨h₂, h₁'⟩ <;>
        linarith only [hm, hc, mul_le_mul_of_nonneg_left h₁' h₁, mul_le_mul_of_nonneg_left h₂ h₀]
  have repeat_pull (n : ℕ) : ∃ y, deficit t (F x) ≤ deficit t (F y) + n * δ ∧
      deficit t (F x) ≤ still t (F y) + n * δ + D * (1/2)^n := by
    induction n with
    | zero =>
      refine ⟨x, by simp, ?_⟩
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one]
      have ha : (F x).am ≤ (F x).aa + D :=
        (hlip x).1.trans (by gcongr; exact mul_le_of_le_one_left hD ht.2)
      have hb : (F x).bm ≤ (F x).bb + D :=
        (hlip x).2.trans (by gcongr; exact mul_le_of_le_one_left hD (sub_le_self _ h₀))
      unfold deficit still
      linarith only [mul_le_mul_of_nonneg_left ha h₁, mul_le_mul_of_nonneg_left hb h₀]
    | succ n ih =>
      obtain ⟨y, ha, hb⟩ := ih
      obtain ⟨z, hc, hd⟩ := improve y
      refine ⟨z, ?_, ?_⟩
      · rw [Nat.cast_succ]
        linarith only [ha, hc]
      · rw [Nat.cast_succ, pow_succ]
        linarith only [ha, hb, hd]
  obtain ⟨y, -, h⟩ := repeat_pull N
  exact h.trans (by gcongr; exact hE y)

open Real RankCircuits HeckeWeil.T Transcendence.Tensor
open scoped Classical

variable {n : ℕ+} {p : Warm n} {s : Finset Site} {H : ℝ}
variable {X Y Z A R : Type} [Finite X] [Finite Y] [Finite Z]
variable {a b m : Site} {t E : ℝ}

/-- Arena allowance for folding two terms. -/
structure Allow (p : Warm n) (s : Finset Site) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  fold {X : Type} [Finite X] {L : Layout Site X} : L.supp ⊆ s → ∀ T U,
    p.val L (T + U) ≤ max (p.val L T) (p.val L U) + ↑H

lemma allow (hs : s.Nonempty) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ n (p : Warm n), Allow p s H := by
  let H := ((1 + ∑ i ∈ s, rho 0 i) + s.card * 1) * log (Nat.card Bool)
  have h : 0 ≤ H := by
    have := Finset.sum_nonneg (s := s) (fun i _ => rho_nonneg 0 i)
    exact mul_nonneg (by positivity) (log_natCard_nonneg _)
  refine ⟨H, h, fun n p => ⟨h, ?_⟩⟩
  intro X _ L hl T U
  have h₁ : (tariff n).c ≤ 1 := by
    rw [tariff_c]
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n.val from n.2)
    exact (div_le_self (by positivity) (by norm_num)).trans (inv_le_one_of_one_le₀ hn)
  have g := (p.perfect.crude hs).bound hl (fun i : Bool => if i then T else U)
    (c := max (p.val L T) (p.val L U)) (by rintro (_|_) <;> simp)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at g
  refine g.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right ?_
    (log_natCard_nonneg _))))
  exact add_le_add ((p.general.rate_le 0 hs).trans (add_le_add h₁ le_rfl))
    (mul_le_mul_of_nonneg_left h₁ (by positivity))

section
omit [Finite X] [Finite Y]
def Here (s : Finset Site) (L : Layout Site X) : Prop := L.supp ⊆ s

lemma Here.atom (ha : a ∈ s) : Here s (Layout.atom a X) :=
  (Layout.supp_atom a X).trans (Set.singleton_subset_iff.mpr ha)

lemma Here.prod {L : Layout Site X} {M : Layout Site Y} (hl : Here s L) (hm : Here s M) :
    Here s (L.prod M) :=
  (L.supp_prod M).trans (Set.union_subset hl hm)

end

section
variable (p)

lemma assoc (L : Layout Site X) (M : Layout Site Y) (N : Layout Site Z) (T) :
    p.real ((L.prod M).prod N) T =
      p.real (L.prod (M.prod N)) (T ∘ (Equiv.prodAssoc ..).symm) := by
  unfold Book.real
  exact congrArg _ (p.general.val_iso (Equiv.prodAssoc ..)
    (fun _ _ _ => and_assoc) (fun _ => rfl))

lemma comm (L : Layout Site X) (M : Layout Site Y) (T) :
    p.real (L.prod M) T = p.real (M.prod L) (T ∘ Prod.swap) := by
  unfold Book.real
  exact congrArg _ (p.general.val_iso (Equiv.prodComm ..)
    (fun _ _ _ => and_comm) (fun _ => rfl))

lemma move (L : Layout Site Y) (a b : Site) (T) :
    p.real ((Layout.atom b X).prod L) T ≤
      p.real ((Layout.atom a X).prod L) T + rho a b * log (Nat.card X) := by
  rcases eq_or_ne T 0 with rfl|h
  · rw [p.general.real_zero, p.general.real_zero, zero_add]
    exact mul_nonneg (rho_nonneg ..) (log_natCard_nonneg _)
  rw [← WithBot.coe_le_coe, WithBot.coe_add, p.general.coe_real _ h, p.general.coe_real _ h]
  exact p.general.move ..

lemma swapWire [Finite R] (L : Layout Site X) (a b : Site) (U) :
    p.val (L.prod (.wire a b R)) (flipWire U) = p.val (L.prod (.wire b a R)) U :=
  p.general.val_iso (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
    (fun _ _ _ => and_congr Iff.rfl and_comm) (fun _ => rfl)

lemma flip [Finite R] (L : Layout Site X) (a b : Site) (U) :
    p.real (L.prod (.wire a b R)) U = p.real (L.prod (.wire b a R)) (flipWire U) := by
  unfold Book.real; rw [swapWire]

lemma moveWire [Finite R] (L : Layout Site X) (x z a b : Site) (U) :
    p.real (L.prod (.wire a b R)) U ≤ p.real (L.prod (.wire x z R)) U +
      (rho x a + rho z b) * log (Nat.card R) := by
  have one (x a b : Site) (V) : p.real (L.prod (.wire a b R)) V ≤
      p.real (L.prod (.wire x b R)) V + rho x a * log (Nat.card R) := by
    rw [comm _ L, comm _ L]
    unfold Layout.wire
    rw [assoc, assoc]
    exact move ..
  rw [add_mul, add_comm (rho x a * _), ← add_assoc]
  refine (one x a b U).trans (add_le_add ?_ le_rfl)
  rw [flip _ _ x b, flip _ _ x z]
  exact one z b x _

end

/-- Iteration invariant for already threaded legs. -/
structure License (p : Warm n) (s : Finset Site) (t : ℝ)
    (L K M : Layout Site X) (E : ℝ) : Prop where
  ok : Here s M
  static {Y : Type} [Finite Y] (N : Layout Site Y) (h : Here s N) (T) :
    p.real (M.prod N) T - ((1-t) * p.real (L.prod N) T + t * p.real (K.prod N) T) ≤ E

variable {L K M : Layout Site X}

lemma unit (L K : Layout Site Unit) : L = K := by
  ext i x y
  exact iff_of_true ((L.equivalence i).refl _) ((K.equivalence i).refl _)

lemma ok_unit (L : Layout Site Unit) : Here s L := by
  rintro i ⟨x, y, h⟩
  exact (h ((L.equivalence i).refl x)).elim

lemma License.base (p : Warm n) (s : Finset Site) (t : ℝ) (L K M : Layout Site Unit) :
    License p s t L K M 0 := by
  refine ⟨ok_unit _, fun N _ T => ?_⟩
  rw [unit L M, unit K M, ← add_mul, sub_add_cancel, one_mul, sub_self]

lemma License.bound (h : License p s t L K M E) (T) :
    p.real M T - ((1-t) * p.real L T + t * p.real K T) ≤ E := by
  let N := Layout.atom (0 : Site) Unit
  have e (L : Layout Site X) : p.real (L.prod N) (T ∘ Prod.fst) = p.real L T := by
    unfold Book.real
    exact congrArg _ (p.general.val_iso (Equiv.prodPUnit _)
      (fun i _ _ => ⟨And.left, fun a => ⟨a, (N.equivalence i).refl _⟩⟩)
      (fun _ => rfl))
  simpa only [e] using h.static N (ok_unit N) (T ∘ Prod.fst)

lemma License.extend (h : License p s t L K M E) (N : Layout Site Y) (hn : Here s N) :
    License p s t (L.prod N) (K.prod N) (M.prod N) E where
  ok := h.ok.prod hn
  static B hb T := by
    rw [assoc, assoc, assoc]
    exact h.static _ (hn.prod hb) _

structure State (p : Warm n) (s : Finset Site) (t E : ℝ) (A : Type) where
  Y : Type
  [fin : Finite Y]
  L : Layout Site Y
  K : Layout Site Y
  M : Layout Site Y
  lic : License p s t L K M E
  T : A × Y → ℂ

attribute [local instance] State.fin

variable [Finite A]

local notation x " ⋆ " L => Layout.prod (Layout.atom x A) L

def prices (a b m : Site) (S : State p s t E A) : Grid where
  mm := p.real (m ⋆ S.M) S.T
  aa := p.real (a ⋆ S.L) S.T
  am := p.real (m ⋆ S.L) S.T
  bb := p.real (b ⋆ S.K) S.T
  bm := p.real (m ⋆ S.K) S.T

/-- Shared offset paid in Cut. -/
def offset (n : ℕ+) (d : ℝ) (A R : Type) :=
  (d + (tariff n).c) * log (Nat.card R) + 5 * (tariff n).c * log (Nat.card A)

/-- One-step error allowance. -/
def loss (p : Warm n) (H : ℝ) (a b : Site) (A : Type) :=
  H + 5 * (tariff n).c * log (Nat.card A) + Nat.card A * p.defect a b

omit [Finite A] in
lemma Allow.loss_nonneg (hH : Allow p s H) : 0 ≤ loss p H a b A :=
  add_nonneg (add_nonneg hH.nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (tariff n).c_nonneg) (log_natCard_nonneg _)))
    (mul_nonneg (by positivity) (p.defect_nonneg ..))

/-- Walk the cut, placing the two local maps at x, z so we only pay
transport along subsegments. Works with a, b in either order. -/
lemma pay (p : Warm n) [Finite R] {d c : ℝ} {T : A × Y → ℂ}
    {U : (A × Y) × R × R → ℂ} (ht : T ≠ 0) (hu : U ≠ 0)
    (h : Cut (tariff n) d c T U) (hd : 0 < d) (hc : c ≤ d * log (Nat.card A))
    (L : Layout Site Y) (x z : Site) (w : ℝ) (hw : 0 ≤ w)
    (r : rho x z = w * d) (q : rho x a + rho z b = d - w * d) :
    p.real ((x ⋆ L).prod (.wire a b R)) U ≤
      p.real (z ⋆ L) T + offset n d A R + w * c := by
  obtain ⟨B, _, _, M, size, fee, e, locality⟩ := h
  have h₁ : p.real ((x ⋆ L).prod (.wire x z R)) U ≤ p.real (z ⋆ L) T +
      p.rate {x, z} * log (Nat.card B) + 4 * (tariff n).c * log (Nat.card A) := by
    rw [← WithBot.coe_le_coe, WithBot.coe_add, WithBot.coe_add, p.general.coe_real _ hu,
      p.general.coe_real _ ht, ← p.general.val_wire, ← p.general.val_tmul, e]
    exact (p.general.val_mv (locality L x z) _).trans (add_le_add le_rfl fee)
  refine (moveWire p _ x z _ _ _).trans ((add_le_add h₁ le_rfl).trans ?_)
  have bound := p.general.rate_pair_le x z
  rw [r] at bound
  rw [q]
  unfold offset
  linarith only [
    mul_le_mul_of_nonneg_right bound (log_natCard_nonneg B),
    mul_le_mul_of_nonneg_left size hw,
    mul_le_mul_of_nonneg_left ((mul_le_mul_iff_right₀ hd).mp (size.trans hc)) (tariff n).c_nonneg]

lemma chooseCut [Nonempty A] (hH : Allow p s H) (ha : a ∈ s) (hb : b ∈ s)
    {L : Layout Site (A × Y)} (hl : Here s L) {T} (ht : T ≠ 0)
    (c : ℝ) (hc : |c| < rho a b * log (Nat.card A)) :
    ∃ (R : Type) (_ : Finite R) (U : (A × Y) × R × R → ℂ) (i j : Site) (v : ℝ),
      ((i = a ∧ j = b ∧ v = c) ∨ (i = b ∧ j = a ∧ v = -c)) ∧
      Cut (tariff n) (rho a b) v T U ∧ U ≠ 0 ∧
      p.real L T + offset n (rho a b) A R ≤
        p.real (L.prod (.wire i j R)) U + loss p H a b A := by
  let := Fintype.ofFinite A
  obtain ⟨R, _, _, U, V, e, size, hu, hv⟩ := cut (tariff n) T hc
  have g := hH.fold (L := L.prod (.wire a b R))
    (hl.prod ((Here.atom ha).prod (Here.atom hb))) U (flipWire V)
  rw [e, p.general.val_tmul, p.general.val_wire, ← p.general.coe_real _ ht, swapWire,
    ← WithBot.coe_add] at g
  let lhs := p.real L T + p.rate {a, b} * log (Nat.card R)
  have key (M : Layout Site ((A × Y) × R × R)) (T')
      (h : ↑lhs ≤ p.val M T' + ↑H) :
      T' ≠ 0 ∧ p.real L T + offset n (rho a b) A R ≤ p.real M T' + loss p H a b A := by
    have ht' : T' ≠ 0 := by
      rintro rfl
      simp [p.general.val_zero] at h
    rw [← p.general.coe_real _ ht', ← WithBot.coe_add, WithBot.coe_le_coe] at h
    unfold lhs at h
    refine ⟨ht', ?_⟩
    have bnd := mul_le_mul_of_nonneg_right size (p.defect_nonneg a b)
    unfold offset loss
    unfold Warm.defect at bnd ⊢
    linarith only [h, bnd]
  rw [← max_add_add_right, le_max_iff] at g
  rcases g with g|g
  · exact ⟨R, inferInstance, U, a, b, c, .inl ⟨rfl, rfl, rfl⟩, hu, key _ _ g⟩
  · exact ⟨R, inferInstance, V, b, a, -c, .inr ⟨rfl, rfl, rfl⟩, hv, key _ _ g⟩

lemma pull [Nonempty A] (hH : Allow p s H) (ht : t ∈ Set.Icc 0 1)
    (ha : a ∈ s) (hb : b ∈ s) (hm : m ∈ s)
    (hma : rho m a = t * rho a b) (hmb : rho m b = (1-t) * rho a b)
    (S : State p s t E A) (c : ℝ) (hc : |c| < rho a b * log (Nat.card A)) :
    ∃ S' : State p s t E A,
      Pull t (loss p H a b A) c (prices a b m S) (prices a b m S') := by
  have ht' := sub_nonneg.mpr ht.2
  by_cases hz : S.T = 0
  · refine ⟨S, 0, add_le_add le_rfl hH.loss_nonneg, by simp, by simp, ?_⟩
    simp only [prices, hz, p.general.real_zero, zero_add]
    rcases le_total 0 c with h|h
    · exact .inl ⟨le_rfl, mul_nonneg ht' h⟩
    · exact .inr ⟨le_rfl, sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 h)⟩
  obtain ⟨R, _, U, i, j, v, e, h, hu, bound⟩ := chooseCut hH ha hb
    (L := (m ⋆ S.M)) ((Here.atom hm).prod S.lic.ok) hz c hc
  have hi : i ∈ s := e.elim (fun g => g.1.symm ▸ ha) (fun g => g.1.symm ▸ hb)
  have hj : j ∈ s := e.elim (fun g => g.2.1.symm ▸ hb) (fun g => g.2.1.symm ▸ ha)
  have hv : v ≤ rho a b * log (Nat.card A) := by
    rcases e with g|g <;> rw [g.2.2]
    · exact (le_abs_self _).trans hc.le
    · exact (neg_le_abs _).trans hc.le
  have hd := pos_of_mul_pos_left ((abs_nonneg c).trans_lt hc) (log_natCard_nonneg _)
  let S' : State p s t E A := ⟨_, _, _, _,
    S.lic.extend (.wire i j R) ((Here.atom hi).prod (Here.atom hj)),
    U ∘ (Equiv.prodAssoc ..).symm⟩
  have pay' := pay (a := i) (b := j) p hz hu h hd hv
  have stay (L : Layout Site S.Y) (x : Site) (hx : rho x a + rho x b = rho a b) :
      p.real ((x ⋆ L).prod (.wire i j R)) U ≤
        p.real (x ⋆ L) S.T + offset n (rho a b) A R := by
    have r : rho x i + rho x j = rho a b - 0 * rho a b := by
      rcases e with g|g <;> rw [g.1, g.2.1, zero_mul, sub_zero, ← hx]
      exact add_comm ..
    simpa only [zero_mul, add_zero] using pay' L x x 0 le_rfl (by simp) r
  have hm' : rho m a + rho m b = rho a b := by rw [hma, hmb]; ring
  refine ⟨S', offset n (rho a b) A R, ?_⟩
  simp only [prices, S', ← assoc]
  refine ⟨bound, stay _ _ (by simp), stay _ _ (by rw [rho_self, add_zero, rho_comm]), ?_⟩
  rcases e with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩
  · exact .inl ⟨stay _ _ hm', pay' _ _ _ _ ht' hmb (by rw [hma, rho_self]; ring)⟩
  · refine .inr ⟨stay _ _ hm', ?_⟩
    rw [sub_eq_add_neg, ← mul_neg]
    exact pay' _ _ _ _ ht.1 hma (by rw [hmb, rho_self]; ring)

lemma License.add [Nonempty A] (h : License p s t L K M E)
    (hH : Allow p s H) (ht : t ∈ Set.Icc 0 1)
    (ha : a ∈ s) (hb : b ∈ s) (hm : m ∈ s)
    (hma : rho m a = t * rho a b) (hmb : rho m b = (1-t) * rho a b)
    (N : ℕ) :
    License p s t (a ⋆ L) (b ⋆ K) (m ⋆ M)
      (E + N * loss p H a b A + (rho a b * log (Nat.card A)) * (1/2)^N) where
  ok := (Here.atom hm).prod h.ok
  static B hb' T := by
    rw [assoc, assoc, assoc]
    let S : State p s t E A := ⟨_, _, _, _, h.extend B hb', T ∘ (Equiv.prodAssoc ..).symm⟩
    refine grid (prices a b m) ht hH.loss_nonneg
      (mul_nonneg (rho_nonneg ..) (log_natCard_nonneg _))
      ?_ (pull hH ht ha hb hm hma hmb) ?_ S N
    · intro S
      constructor
      · rw [← mul_assoc, ← hma, rho_comm m a]; exact move ..
      · rw [← mul_assoc, ← hmb, rho_comm m b]; exact move ..
    · intro S
      simp only [still, prices, comm _ (Layout.atom m A)]
      exact S.lic.static _ (Here.atom hm) _

end OAI.NumberTheory.BSD.C02.Rot.Couple
end

/-! ## Homogenization of the convexity estimate -/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Rot.Couple

open Filter Real RankCircuits HeckeWeil.T Transcendence.Tensor
open scoped Topology Classical

/-- Error coefficient per log alphabet size; q ≥ 2 is chosen block size. -/
def coeff (d H : ℝ) (n : ℕ+) (N q : ℕ) (gap : ℝ) : ℝ :=
  d * (1/2)^N + N * (H / log q + 5 * (tariff n).c + q / log q * gap)

section Limits

variable {ε : ℝ}

lemma log_atTop : Tendsto (fun q : ℕ => log q) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma pnat_atTop : Tendsto (fun n : ℕ+ => (n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (⟨k+1, Nat.succ_pos k⟩ : ℕ+)).mono fun _ h =>
      (Nat.le_succ k).trans h)

lemma choose_base (d H : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ N q, 1 < q ∧ coeff d H n N q 0 * √(n : ℝ) < ε := by
  let δ := ε/5
  have hd : 0 < δ := by unfold δ; positivity
  let N (n : ℕ+) := ⌈δ * √(n : ℝ)⌉₊
  have ts := (tendsto_sqrt_atTop.comp pnat_atTop).const_mul_atTop hd
  have tn : Tendsto N atTop atTop := tendsto_nat_ceil_atTop.comp ts
  have trat : Tendsto (fun n : ℕ+ => N n / √(n : ℝ)) atTop (𝓝 δ) := by
    rw [← mul_one δ]
    refine ((tendsto_nat_ceil_div_atTop.comp ts).const_mul δ).congr ?_
    intro n
    change δ * (N n / (δ * √(n : ℝ))) = _
    field_simp
  have main : Tendsto (fun n : ℕ+ =>
      (d * (1/2)^(N n) + N n * (0 + 5 * (tariff n).c)) * √(n : ℝ))
      atTop (𝓝 (d * (0/δ) + δ * (5/2))) := by
    have t : Tendsto (fun n => (N n : ℝ)^1 * (1/2)^(N n)) atTop (𝓝 0) :=
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by norm_num)).comp tn
    refine (((t.div trat hd.ne').const_mul d).add (trat.mul_const (5/2))).congr' ?_
    filter_upwards [tn.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Pi.div_apply, zero_add, tariff_c]
    field_simp
    rw [sq_sqrt (by positivity), mul_comm]
  have small : d * (0/δ) + δ * (5/2) < ε := by
    unfold δ
    rw [zero_div, mul_zero]
    linarith only [hε]
  filter_upwards [main.eventually (gt_mem_nhds small)] with n hn
  have t := (((((tendsto_const_nhds (x := H)).div_atTop log_atTop).add_const
    (5 * (tariff n).c)).const_mul (N n : ℝ)).const_add (d * (1/2)^(N n))).mul_const √(n : ℝ)
  obtain ⟨q, hq, h⟩ := ((eventually_gt_atTop 1).and (t.eventually (gt_mem_nhds hn))).exists
  exact ⟨N n, q, hq, by simpa [coeff] using h⟩

lemma c_limit : Tendsto (fun n => (tariff n).c) atTop (𝓝 0) := by
  simp only [tariff_c]
  simpa using pnat_atTop.inv_tendsto_atTop.div_const 2

lemma choose_dark (d H : ℝ) {gap : ℕ+ → ℝ} (hg : Tendsto gap atTop (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ N q, 1 < q ∧ coeff d H n N q (gap n) < ε := by
  have t : Tendsto (fun N : ℕ => d * (1/2)^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2)
      (by norm_num) (by norm_num)).const_mul d
  obtain ⟨N, hN⟩ := (t.eventually (gt_mem_nhds hε)).exists
  have t := (((tendsto_const_nhds (x := H)).div_atTop log_atTop).const_mul (N:ℝ)).const_add
    (d * (1/2)^N)
  simp only [mul_zero, add_zero] at t
  obtain ⟨q, hq, h⟩ := ((eventually_gt_atTop 1).and (t.eventually (gt_mem_nhds hN))).exists
  have t := ((((c_limit.const_mul 5).const_add (H/log q)).add
    (hg.const_mul (q / log q))).const_mul (N:ℝ)).const_add (d * (1/2)^N)
  simp only [mul_zero, add_zero] at t
  exact (t.eventually (gt_mem_nhds h)).mono fun n hn => ⟨N, q, hq, hn⟩

end Limits

variable {I : Type} [Fintype I]

lemma succInd {p : (I → ℕ) → Prop} (base : p 0)
    (step : ∀ (k : I → ℕ) (i : I), p k → p (k + Pi.single i 1)) (k) : p k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    by_cases h : ∀ i, k i = 0
    · rw [show k = 0 from funext h]
      exact base
    push Not at h
    obtain ⟨i, hi⟩ := h
    let l := k - Pi.single i 1
    have e : l + Pi.single i 1 = k := by
      ext j
      simp only [l, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split
      · subst j; omega
      · omega
    have lt : l < k := by
      rw [← e]
      constructor
      · intro j; simp
      · intro r; simpa using r i
    rw [← e]
    exact step _ _ (ih _ lt)

/-- Abstract homogenization: local embedding of each powered tensor
in any licensed layout bounds the amplified deficit. -/
lemma homogenize {X : Type} [Finite X] [Nonempty X] (L : Layout I X)
    (q : I → ℕ) (hq : ∀ i, 1 < q i) (r : I → ℝ) (hr : ∀ i, 0 ≤ r i)
    (P : ∀ {Y : Type} [Finite Y], Layout I Y → ℝ → Prop)
    (base : ∀ M : Layout I Unit, P M 0)
    (step : ∀ (i : I) {Y} [Finite Y] (M : Layout I Y) {E : ℝ}, P M E →
      P ((Layout.atom i (Fin (q i))).prod M) (E + r i * log (q i)))
    (x : ℝ)
    (useLicense : ∀ (n : ℕ) {Y} [Finite Y] (M : Layout I Y) {E : ℝ}, P M E →
      ∀ e : (Fin n → X) ↪ Y, (L.pow n).Local M e → n * x ≤ E) :
    x ≤ ∑ i, r i * log (Nat.card (L.Leg i)) := by
  have build (k : I → ℕ) : ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (M : Layout I Y),
      P M (∑ i, k i * (r i * log (q i))) ∧ ∀ i, Nat.card (M.Leg i) = q i ^ k i := by
    revert k
    apply succInd
    · let M : Layout I Unit := ⟨fun _ => Eq, fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩,
        fun _ => rfl, fun _ _ => ⟨(), fun _ => rfl⟩⟩
      refine ⟨_, inferInstance, inferInstance, M, by simpa using base M, fun i => ?_⟩
      simp
    · rintro k i ⟨Y, _, _, M, h, c⟩
      have : Nonempty (Fin (q i)) := ⟨⟨1, hq i⟩⟩
      refine ⟨_, inferInstance, inferInstance, (Layout.atom i (Fin (q i))).prod M, ?_, ?_⟩
      · simpa [add_mul, Pi.single_apply, ite_mul, Finset.sum_add_distrib] using step i M h
      · intro j
        rw [Layout.leg_card_prod, c, Pi.add_apply, Pi.single_apply]
        by_cases g : j = i
        · subst j; rw [Layout.leg_card_atom, Nat.card_fin, ite_eq_left rfl, pow_succ']
        · rw [Layout.leg_card_of_notMem _ (fun h => g (Layout.supp_atom _ _ h)),
            ite_eq_right g, one_mul, add_zero]
  by_contra! him
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((∑ i, r i * log (q i)) / (x - ∑ i, r i * log (Nat.card (L.Leg i))))
  rw [div_lt_iff₀ (sub_pos.mpr him), mul_sub, lt_sub_iff_add_lt] at hn
  let k i := ⌈n * log (Nat.card (L.Leg i)) / log (q i)⌉₊
  obtain ⟨Y, _, _, M, h, c⟩ := build k
  have hp i : 0 < log (q i) := log_pos (by exact_mod_cast hq i)
  have dim (i) : Nat.card ((L.pow n).Leg i) ≤ Nat.card (M.Leg i) := by
    rw [Layout.leg_card_pow, c]
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_pow]
    have h₁ := Nat.card_pos (α := L.Leg i)
    have h₂ : 0 < q i := lt_trans (by decide) (hq i)
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
    exact (div_le_iff₀ (hp i)).mp (Nat.le_ceil _)
  obtain ⟨e, he⟩ := (L.pow n).exists_local_embedding M dim
  apply hn.not_ge
  refine (useLicense n M h e he).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have s : 0 ≤ log (Nat.card (L.Leg i)) := log_nonneg (by exact_mod_cast Nat.card_pos)
  have k' := (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg n) s) (hp i).le)).le
  refine (mul_le_mul_of_nonneg_right k' (mul_nonneg (hr i) (hp i).le)).trans_eq ?_
  have := hp i
  field_simp
  ring

variable {X Y : Type} [Finite X] [Finite Y]
variable {n : ℕ+} {s : Finset Site} {p : Warm n} {H t : ℝ}

omit [Fintype I] in
lemma amplify (p : Warm n) (L : Layout I X) (M : Layout I Y) {T : X → ℂ} (ht : T ≠ 0)
    (k : ℕ) (e : (Fin k → X) ↪ Y) (he : (L.pow k).Local M e) (f : I → Site) :
    p.real (M.map f) (ExtendedRiemannHypothesis.View.push e (tpow T k)) = k * p.real (L.map f) T := by
  have h : p.val (M.map f) (ExtendedRiemannHypothesis.View.push e (tpow T k)) =
      p.val ((L.pow k).map f) (ExtendedRiemannHypothesis.View.push id (tpow T k)) :=
    p.general.val_match (fun _ _ _ _ _ => (he.map f).rel_iff e.injective _ _ _)
  have eq : (L.pow k).map f = (L.map f).pow k := Layout.map_pi ..
  rw [Book.real, h, eq, ExtendedRiemannHypothesis.View.push_id, p.general.val_tpow, ← p.general.coe_real _ ht,
    ← WithBot.coe_nsmul, WithBot.unbotD_coe, nsmul_eq_mul]

lemma mix {a b m : Site} (ht : t ∈ Set.Icc 0 1) (h : Scene.Mix t a b m) :
    rho m a = t * rho a b ∧ rho m b = (1-t) * rho a b := by
  cases h
  rw [rho_apt, rho_apt, rho_apt, ← AffineMap.lineMap_apply_module, dist_lineMap_left,
    dist_lineMap_right, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨rfl, rfl⟩

def rate (H : ℝ) (a b : Site) (N q : ℕ) (p : Warm n) : ℝ :=
  coeff (rho a b) H n N q (p.defect a b)

lemma rate_nonneg (hH : 0 ≤ H) (a b : Site) (N q : ℕ) (p : Warm n) :
    0 ≤ rate H a b N q p := by
  unfold rate coeff
  have := rho_nonneg a b
  have := (tariff n).c_nonneg
  have := p.defect_nonneg a b
  have hl : 0 ≤ log q := by simpa using log_natCard_nonneg (Fin q)
  positivity

lemma rate_mul (H : ℝ) (a b : Site) (N : ℕ) {q : ℕ} (hq : 1 < q) (p : Warm n) (E : ℝ) :
    E + rate H a b N q p * log q =
      E + N * loss p H a b (Fin q) + rho a b * log (Nat.card (Fin q)) * (1/2)^N := by
  have : 0 < log q := log_pos (by exact_mod_cast hq)
  rw [rate, coeff, loss, Nat.card_fin]
  field_simp
  ring

lemma bound (ha : Allow p s H) (ht : t ∈ Set.Icc 0 1)
    (a b m : I → Site) (h : ∀ i, Scene.Mix t (a i) (b i) (m i))
    (hs : ∀ i, a i ∈ s ∧ b i ∈ s ∧ m i ∈ s)
    (N q : I → ℕ) (hq : ∀ i, 1 < q i) (L : Layout I X) (T : X → ℂ) :
    p.real (L.map m) T - ((1-t) * p.real (L.map a) T + t * p.real (L.map b) T) ≤
      ∑ i, rate H (a i) (b i) (N i) (q i) p * log (Nat.card (L.Leg i)) := by
  by_cases hz : T = 0
  · simp only [hz, p.general.real_zero, mul_zero, add_zero, sub_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (rate_nonneg ha.nonneg ..) (log_natCard_nonneg _)
  have : Nonempty X := (not_forall.mp (mt funext hz)).nonempty
  refine homogenize L q hq _ (fun _ => rate_nonneg ha.nonneg ..)
    (fun M => License p s t (M.map a) (M.map b) (M.map m)) (fun _ => License.base ..) ?_ _ ?_
  · intro i Y _ M E hi
    have : Nonempty (Fin (q i)) := ⟨⟨1, hq i⟩⟩
    simp only [Layout.map_prod, Layout.map_atom]
    rw [rate_mul _ _ _ _ (hq i)]
    exact hi.add ha ht (hs i).1 (hs i).2.1 (hs i).2.2 (mix ht (h i)).1 (mix ht (h i)).2 _
  · intro k Y _ M E hm e he
    have g := hm.bound (ExtendedRiemannHypothesis.View.push e (tpow T k))
    simp only [amplify p L M hz k e he] at g
    exact (le_of_eq (by ring)).trans g

lemma rate_bounded (a b : Site) (N q : ℕ) :
    Mean.Bounded (rate (n := n) H a b N q) :=
  .add (.const _) (.mul (.const _) (.add (.const _) (.mul (.const _) (Warm.bounded_defect ..))))

lemma rate_small {F : NF} (P : PF F) (σ : Arch F) (H : ℝ) (a b : Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ N q, 1 < q ∧
      (P.arch n σ).avg (fun j => rate H a b N q (P.warm n σ j)) * bandwidth a b n < ε := by
  by_cases h : a ∈ Set.range loc ∧ b ∈ Set.range loc
  · rcases h with ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    simpa only [rate, Warm.defect_loc, Mean.const, bandwidth_loc] using
      choose_base (rho (loc x) (loc y)) H hε
  let gap (n) := (P.arch n σ).avg (fun j => (P.warm n σ j).defect a b)
  have tg : Tendsto gap atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => (P.arch n σ).ge_const ((Warm.bounded_defect ..).comp _)
        (fun _ => Warm.defect_nonneg ..))
      (fun n => P.avg_defect_le n σ a b)
    simpa using c_limit.const_mul (Fintype.card (Arch F) : ℝ)
  simpa only [bandwidth, ite_eq_right h, mul_one, rate, coeff, Mean.add, Mean.const, Mean.const_mul]
    using choose_dark (rho a b) H tg hε

public theorem result : WarmConvexAPI := by
  constructor
  intro F P σ I _ t ht a b m h ε hε
  let := Fintype.ofFinite I
  let s := insert 0 ((Finset.univ.image a ∪ Finset.univ.image b) ∪ Finset.univ.image m)
  have hs (i) : a i ∈ s ∧ b i ∈ s ∧ m i ∈ s := by simp [s]
  obtain ⟨H, hH, ha⟩ := allow (s := s) (Finset.insert_nonempty ..)
  let δ := ε / (Fintype.card I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_all.mpr (fun i => rate_small P σ H (a i) (b i) hδ)] with n hn
  choose N q hq g using hn
  refine ⟨fun p => ∑ i, rate H (a i) (b i) (N i) (q i) p * bandwidth (a i) (b i) n, ?_, ?_, ?_, ?_⟩
  · exact fun p => Finset.sum_nonneg fun i _ =>
      mul_nonneg (rate_nonneg hH ..) (le_trans zero_le_one (one_le_bandwidth ..))
  · exact Mean.Bounded.sum fun i _ => (rate_bounded ..).mul (.const _)
  · rw [Mean.sum]
    refine (Finset.sum_le_sum (g := fun _ => δ) (fun i _ => ?_)).trans ?_
    · rw [Mean.mul_const]
      exact (g i).le
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  · intro p X _ L T B _ hB
    rw [← sub_le_iff_le_add', Finset.sum_mul]
    refine (bound (ha _ p) ht a b m h hs N q hq L T).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_assoc, mul_comm _ B]
    exact mul_le_mul_of_nonneg_left (hB i) (rate_nonneg hH ..)

end OAI.NumberTheory.BSD.C02.Rot.Couple
