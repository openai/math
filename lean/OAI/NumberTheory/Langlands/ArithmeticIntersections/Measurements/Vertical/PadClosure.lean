module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Endpoint

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Total

/-!
# Degree accounting in the padded matrix
Entrywise tax comparison underlying Pad.Law.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Pad

noncomputable section

open Oscillator OC

variable {p : ℕ} [Fact p.Prime] {N L : Type} {c : LocalScene p N}
variable {K : Kit c.s p N L} {J : Type} [Finite J] (P : Pad J)

open MvPolynomial

@[simp] theorem deg_zero : P.deg 0 = 0 := by simp [deg]
theorem deg_add (d e : Ix) : P.deg (d+e) = P.deg d + P.deg e := by
  simp [deg, Finset.sum_add_distrib]

theorem deg_single (o : Var) (n : ℕ) :
    P.deg (Finsupp.single o n) = if o ∈ P.dom then n else 0 := by
  simp [deg, Finsupp.single_apply]

variable {P}

theorem Fresh.deg_zero (hf : P.Fresh K) {z : Poly p Var} (hz : Uses z K.osc.dom)
    {d : Ix} (hd : d ∈ z.support) : P.deg d = 0 := by
  refine Finset.sum_eq_zero fun o ho ↦ ?_
  by_contra h
  exact Finset.disjoint_left.mp hf (hz.support hd (Finsupp.mem_support_iff.mpr h)) ho

local notation "M" => Kit.osc (over P c K)

theorem Fresh.deg_powers (hf : P.Fresh K) (hk : K.Good) (l : L) (i : Ix)
    {d : Ix} (hd : d ∈ ((M).powers l i).support) : P.deg d = P.deg i := by
  induction i using Finsupp.induction_linear generalizing d with
  | zero =>
    simp at hd
    rw [hd]
  | add i j ih jh =>
    rw [Osc.powers_add] at hd
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
    rw [deg_add, deg_add, ih ha, jh hb]
  | single o n =>
    rw [Osc.powers_single] at hd
    by_cases h : o ∈ K.osc.dom
    · rw [deg_single, ite_eq_right (Finset.disjoint_left.mp hf h)]
      refine hf.deg_zero ?_ hd
      apply Uses.pow
      simp only [Osc.power, over, Kit.union, Osc.union, ite_eq_left h]
      exact (uses_X.mpr h).add hk.toValid.lower.delta_dom
    · have e : (M).power o l = X o := by
        simp [Osc.power, over, Osc.union, h]
      rw [e, support_X_pow, Finset.mem_singleton] at hd
      rw [hd]

variable (z : ℝ)
local notation "R" => Kit.osc (over (Pad.tax P z) c K)

private def moved (z : ℝ) (r : Port) : Port :=
  { r with bRow := r.bRow + z, bPower := r.bPower + z, base := r.base + z }

private theorem moved_zero (r : Port) : moved 0 r = r := by simp [moved]

private theorem Fresh.moved' (hf : P.Fresh K) (o : Var) :
    (R).port o = moved (if o ∈ P.dom then z else 0) ((M).port o) := by
  simp only [over, Kit.union, Osc.union, kit_osc]
  by_cases ho : o ∈ P.dom
  · have h : o ∉ K.osc.dom := Finset.disjoint_right.mp hf ho
    rw [ite_eq_right h, ite_eq_left ho, ite_eq_right h]
    obtain ⟨j,rfl⟩ := (P.mem_dom o).mp ho
    rw [osc_port, ← tax_name P z, osc_port]
    rfl
  · rw [ite_eq_right ho, moved_zero]
    rw [((P.osc p L).outside o ho).1, (((P.tax z).osc p L).outside o ho).1]

theorem Fresh.time (hf : P.Fresh K) (o : Var) (low : Bool) :
    ((R).port o).time low = ((M).port o).time low := by rw [hf.moved' z]; rfl

private theorem Fresh.row (hf : P.Fresh K) (y x : Ix) :
    (R).rowIx y x = (M).rowIx y x := by
  ext; rw [Osc.rowIx_apply, Osc.rowIx_apply, hf.moved' z]; rfl

theorem Fresh.extract (hf : P.Fresh K) (l : L) (y x : Ix) :
    (R).extract l y x = (M).extract l y x := by
  rw [Osc.extract, Osc.extract, hf.row z]
  rw [Osc.powerIx, Osc.powerIx, hf.row z]; rfl

section
variable {s : Scale} (f : Frame s) (A : Osc p L)

private def wire (y x : Ix) : ℝ :=
  ∑ o ∈ A.dom, ((A.rowIx x y o : ℝ) * (A.port o).bPower -
    (A.rowIx y x o : ℝ) * (A.port o).bRow)

private theorem wire_score (a : Caps) (i : s.ι)
    (y : f.Indices A.dom a.2 i) (x : f.Indices A.dom a.1 i) :
    ((f.lhs A noPenalty a).score i x + (f.rhs A noPenalty a).score i y) * f.k i =
      wire A (f.foot _ _ _ y) (f.foot _ _ _ x) := by
  change ((f.ports A noPenalty _ true).score i x +
    (f.ports A noPenalty _ false).score i y) * _ = _
  rw [Frame.ports_score, Frame.ports_score, ← Finset.sum_add_distrib, Finset.sum_mul, wire,
    ← Finset.sum_attach A.dom]
  refine Finset.sum_congr (by simp) fun o _ ↦ ?_
  have hk : (f.k i : ℝ) ≠ 0 := by exact_mod_cast (f.k_pos i).ne'
  cases h : (A.port o).rowFirst <;>
    simp [Port.score, Port.inScore, Port.outScore, Osc.rowIx_apply, h, noPenalty,
      Port.powerScore_none, Frame.pos, Port.rowScore] <;> field_simp <;> ring
end

private theorem deg_mul (d : Ix) :
    z * (P.deg d : ℝ) =
      ∑ o ∈ (M).dom, (d o : ℝ) * if o ∈ P.dom then z else 0 := by
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, deg, Nat.cast_sum, ← Finset.sum_mul]
  rw [mul_comm]
  congr 2
  ext; simp [over]

private theorem Fresh.wire_sub (hf : P.Fresh K) (y x : Ix) :
    wire M y x - wire R y x =
      z * (P.deg ((M).rowIx y x)) - z * (P.deg ((M).powerIx y x)) := by
  rw [deg_mul (K := K), deg_mul (K := K), wire, wire]
  change (∑ o ∈ (M).dom, _) - (∑ o ∈ (M).dom, _) = _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [hf.moved' z, hf.row z, hf.row z]
  simp only [Osc.powerIx, moved]
  ring

private theorem Fresh.weight (hf : P.Fresh K) (hk : K.Good) (y x : Ix) (l : L)
    (F : Poly p Var) (w : ℝ)
    (h : ∀ d ∈ F.support, w ≤ z * P.deg d)
    (ne : (M).extract l y x F ≠ 0) : w ≤ wire M y x - wire R y x := by
  have hm : (M).rowIx y x ∈ (F * (M).powers l ((M).powerIx y x)).support :=
    mem_support_iff.mpr ne
  obtain ⟨u,hu,v,hv,e⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  rw [hf.wire_sub z, ← e, deg_add, hf.deg_powers hk _ _ hv, Nat.cast_add,
    mul_add, add_sub_cancel_right]
  exact h u hu

open Literal Filter

variable {T U : Stamp c.s p N L}

variable (P c) in
@[expose] def TaxStamp (x : ℝ) (T U : Stamp c.s p N L) : Prop :=
  ∃ (b : T.tag.Val → ℝ) (ok : T.tag.fmt.LocalSum b),
    U = { T with tag := { T.tag with score := b, ok := ok } } ∧
    ∀ l t, ∀ᶠ i in c.s.U, ∀ y a, ∀ d ∈ (T.tile l t i y a).support,
      (b t - T.tag.score t) * c.frame.k i ≤ x * P.deg d

private def Fresh.route (hf : P.Fresh K) (n : Var → ℕ) (low : Bool) :
    Route (c.frame.ports R noPenalty n low) (c.frame.ports M noPenalty n low) where
  slot := .refl _
  grade _ := rfl
  time o := hf.time z o low
  wire _ _ := id
  row _ := id
  reads _ _ _ := rfl

variable {z}

private theorem pad_const {a b c d e f : ℝ} (h : a+b+c ≤ d+e+f) (u v : ℝ) :
    (a+u)+(b+v)+c ≤ (d+u)+(e+v)+f := by linarith

theorem TaxStamp.le [Process] [Finite L] (h : P.TaxStamp c z T U)
    (hf : P.Fresh K) (hp : P.Good) (hk : K.Good) (ht : T.Legal M) :
    c.frame.quote c.reader R U ≤ c.frame.quote c.reader M T := by
  classical
  obtain ⟨b,ok,he,hs⟩ := h
  apply iSup_mono; intro a
  have hv := Process.valid c.frame noPenalty a (hp.over hk hf).toValid ht
  let V : Stamp c.s p N L := { T with tag := { T.tag with score := b, ok := ok } }
  change U = V at he
  rw [he]
  let sx : Route (c.frame.src R noPenalty a V) (c.frame.src M noPenalty a T) :=
    (hf.route z a.1 true).pair (.refl _)
  let sy : Route (c.frame.dst R noPenalty a V) (c.frame.dst M noPenalty a T) :=
    (hf.route z a.2 false).pair (.refl _)
  have aux := c.readerLaw.thin (U := V.tag) hv sx sy
    some (fun _ ↦ True) ⟨by simp, by simp [V]⟩ (by simp) 0 (by
      rintro r hr l t _ ⟨⟩
      filter_upwards [hs l t] with i hi y x ne
      have g := hf.weight z hk (c.frame.foot _ _ _ y.1) (c.frame.foot _ _ _ x.1)
        l _ _ (hi y.2 x.2) ne
      erw [← wire_score c.frame M a i y.1 x.1, ← wire_score c.frame R a i y.1 x.1, ← sub_mul,
        mul_le_mul_iff_left₀ (Nat.cast_pos.mpr (c.frame.k_pos i))] at g
      refine le_trans ?_ (le_add_of_nonneg_right hr.le)
      rw [le_sub_iff_add_le', ← add_sub_assoc, sub_le_iff_le_add] at g
      simp only [Frame.src,Frame.dst,Bundle.score_pair]
      exact pad_const g _ _)
  have heq : c.frame.entries R a V = (fun l (u : T.tag.Val) i y x =>
      ∑ᶠ t, if some t = some u then c.frame.entries M a T l t i
        (sy.row i y) (sx.row i x) else 0) := by
    let := Fintype.ofFinite T.tag.Val
    funext l u i y x
    simp only [Option.some.injEq, finsum_eq_sum_of_fintype, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [Frame.entries, Frame.kernel, hf.extract z]; rfl
  rw [Frame.cap, heq]
  rw [EReal.coe_zero, Probe.shift_zero] at aux
  exact aux

theorem Fresh.stamp (hf : P.Fresh K) (hk : K.Good) (ht : T.Legal K.osc) :
    P.TaxStamp c z T T := by
  refine ⟨_, T.tag.ok, rfl, fun l t ↦ .of_forall fun i y a d hd ↦ ?_⟩
  rw [hf.deg_zero (ht.tile_dom hk.toValid l t i y a) hd]; simp

theorem TaxStamp.pair {T' U'} (h : P.TaxStamp c z T U) (h' : P.TaxStamp c z T' U') :
    P.TaxStamp c z (T.pair T') (U.pair U') := by
  obtain ⟨b,o,rfl,h⟩ := h
  obtain ⟨b',o',rfl,h'⟩ := h'
  refine ⟨_, o.prod o', rfl, fun l t ↦ ?_⟩
  filter_upwards [h l t.1, h' l t.2] with i hi hi' y a d hd
  obtain ⟨_,_,hh⟩ := T.tile_pair T'
  rw [hh] at hd
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [add_sub_add_comm, add_mul, deg_add, Nat.cast_add, mul_add]
  exact add_le_add (hi _ _ u hu) (hi' _ _ v hv)

theorem Rescore.token {a : Offer c.s p N L} {b} (h : P.Rescore c z a b) :
    P.TaxStamp c z {a with score := b}.token a.token := by
  refine ⟨_, a.token.tag.ok, rfl, fun l t ↦ ?_⟩
  filter_upwards [h] with i hi _ _ d
  rw [Stamp.tile_nil _ rfl]
  cases t
  · simp +contextual
  · exact hi l d

variable {S S' : Set (Offer c.s p N L)}

variable (P c z) in
@[expose] def Transfer (S S' : Set (Offer c.s p N L)) : Prop :=
  ∀ a ∈ S', ∃ b, {a with score := b} ∈ S ∧ P.Rescore c z a b

theorem Transfer.union {A A'} (h : P.Transfer c z S S') (h' : P.Transfer c z A A') :
    P.Transfer c z (S ∪ A) (S' ∪ A') := by
  rintro a (ha | ha)
  · obtain ⟨b,hb,hc⟩ := h a ha; exact ⟨b, .inl hb, hc⟩
  · obtain ⟨b,hb,hc⟩ := h' a ha; exact ⟨b, .inr hb, hc⟩

theorem Transfer.roll (h : P.Transfer c z S S') (ht : P.TaxStamp c z T U)
    {w} (hw : UsesStock S' w) :
    ∃ v, UsesStock S v ∧ P.TaxStamp c z (roll v T) (roll w U) := by
  induction w generalizing T U with
  | nil => exact ⟨[], usesStock_nil, ht⟩
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := usesStock_cons.mp hw
    obtain ⟨b,hb,hs⟩ := h a ha
    obtain ⟨v,hv,g⟩ := ih (hs.token.pair ht) hw
    exact ⟨_ :: v, usesStock_cons.mpr ⟨hb,hv⟩,g⟩

theorem Fresh.transfer (hf : P.Fresh K) (hk : K.Good) (hs : K.Legal S) :
    P.Transfer c z S S := by
  intro a ha
  refine ⟨a.score, ha, .of_forall fun i l d hd ↦ ?_⟩
  rw [hf.deg_zero ((hs a ha l).dom hk.toValid i) hd]; simp

theorem transfer_tax :
    P.Transfer c z (P.kit c L).stock ((P.tax z).kit c L).stock := by
  intro a ha
  rw [kit_stock, Set.mem_iUnion] at ha
  obtain ⟨j,q,rfl⟩ := ha
  refine ⟨q * P.center j, P.kit_full c j ⟨q,rfl⟩, ?_⟩
  filter_upwards [c.frame.cast_len q] with i hi l d hd
  simp only [Offer.step_val, tax_name, power, support_X_pow, Finset.mem_singleton] at hd
  rw [hd, deg_single, ite_eq_left (P.name_mem _), hi, Offer.step_score, tax_center]
  exact le_of_eq (by ring)

theorem Transfer.bill_le [Finite L] [Process] (h : P.Transfer c z S S')
    (hp : P.Good) (hk : K.Good) (hf : P.Fresh K)
    (hs : (P.over c K).Legal S) (ht : T.Legal K.osc) :
    bill c (((P.tax z).over c K).add S') T ≤ bill c ((P.over c K).add S) T := by
  have H := ((hf.transfer hk hk.legal).union transfer_tax).union h
  apply bill_le_iff.mpr
  intro w hw
  obtain ⟨v,hv,g⟩ := H.roll (hf.stamp hk ht) hw
  exact (g.le hf hp hk (hv.roll_legal ((hp.over hk hf).add hs).legal
    ((P.sub_over c K).legal_stamp hk (hp.over hk hf) ht))).trans
    (roll_le_bill (K := (P.over c K).add S) hv)

end

end Pad

open Oscillator Literal

/-- Pad law including taxation, via entrywise support. -/
theorem padLaw [StripAPI] [GateAPI] [Process] [Helpers] : Pad.Law where
  atScene c := {
    bounded := fun _ hp bg _ hk hf ↦ hp.bounded c bg hk hf
    cost_sum := fun _ hp ↦ hp.cost_sum c
    tax_le := by
      intro _ _ _ _ _ hp _ hk hf _ _ _ hs _ h _ ht
      exact Pad.Transfer.bill_le h hp hk hf hs ht }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
