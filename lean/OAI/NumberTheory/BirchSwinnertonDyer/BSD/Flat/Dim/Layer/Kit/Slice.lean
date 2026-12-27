module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Material

/-!
## From template to slice palette

Use fixed cable lanes. Width n uses the first n lanes.
Check canonicality on demands at both endpoints, and on supplies
at source. This allows summation over all (even noncanonical)
supply words. On demand, wire predicate takes canonicality
into account too, so we immediately have approximation even on
noncanonical inputs.

We pad palette indexing sets too: to the full cube of brief codes.
-/

set_option synthInstance.maxSize 4096
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
noncomputable section

open Motif

variable {s : Kit}
variable {P D S : Type} {dem : D → Bool → P} {sup : S → Bool → P}

/-- Motif material for one repetition. -/
structure Source (s : Kit) (dem : D → Bool → P) (sup : S → Bool → P)
    [Fintype P] [Fintype S] [DecidableEq S] (R : ℕ) where
  w : D → ℕ
  fits (i) : w i ≤ s.cap
  t : Template dem sup w
  good : s.F.Micro s.D R s.e t

def headMask (s : Kit) (n : ℕ) (i : s.Slice) := decide (i.val < n)

namespace Pad
variable {n : ℕ} (h : n ≤ s.cap)

def cut (h : n ≤ s.cap) (x : s.Slice → Bool) : BitVec n :=
  (vecBits n).symm (fun i ↦ x (Fin.castLE h i))

def put (h : n ≤ s.cap) (x : BitVec n) : s.Slice → Bool :=
  scatter (Fin.castLEEmb h) (vecBits n x)

@[simp] theorem cut_put (x) : cut h (put h x) = x := by
  apply (vecBits n).injective
  funext i
  rw [cut, Equiv.apply_symm_apply]
  exact scatter_at (Fin.castLEEmb h) _ i

theorem range_put (x) :
    x ∈ Set.range (put h) ↔ Canon (s.headMask n) x := by
  have e : put h = scatter (Fin.castLEEmb h) ∘ vecBits n := rfl
  rw [e, EquivLike.range_comp]
  apply range_scatter
  intro i
  change i ∈ Set.range (Fin.castLE h) ↔ _
  simp [Fin.range_castLE, headMask]

theorem put_canon (x) : Canon (s.headMask n) (put h x) :=
  (range_put h _).mp ⟨x,rfl⟩

theorem put_cut {x} (can : Canon (s.headMask n) x) :
    put h (cut h x) = x := by
  obtain ⟨v,rfl⟩ := (range_put h x).mpr can
  rw [cut_put]

theorem cut_eq {x y} (e : restrict (s.headMask n) x = restrict (s.headMask n) y) :
    cut h x = cut h y := by
  unfold cut
  congr 1
  funext i
  simpa [headMask,restrict] using congrFun e (Fin.castLE h i)

end Pad

namespace Source
variable [Fintype P] [Fintype S] [DecidableEq S]
variable {R : ℕ} (d : s.Source dem sup R)

def mask (i) := s.headMask (d.w i)

/-- Demand ports chopped to template widths. -/
def chopped (x : Ports s.Slice D) : Ends d.w :=
  fun i b ↦ Pad.cut (d.fits i) (x i b)

def OK (x : Ports s.Slice D) : Prop :=
  ∀ i b, Canon (d.mask i) (x i b)

theorem wires_pad (x : Ports s.Slice D) :
    wires d.mask x = test (d.OK x) * wireId (d.chopped x) := by
  change _ = test _ * test _
  rw [wires, ← test_and]
  congr 1
  apply propext
  constructor
  · intro h
    refine ⟨?_,fun i ↦ congrArg (Pad.cut (d.fits i)) (h i).1⟩
    rintro i (_|_)
    · exact (h i).2
    · rw [← (h i).1]; exact (h i).2
  · rintro ⟨can,e⟩ i
    refine ⟨?_,can i false⟩
    exact (Pad.put_cut (d.fits i) (can i false)).symm.trans
      ((congrArg (Pad.put (d.fits i)) (e i)).trans (Pad.put_cut _ (can i true)))

/-- Brief code for valid choices. -/
def enc : d.t.Choice ↪ s.Code :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [show Fintype.card s.Code = 2^s.bits from card_bitVec _]
    exact d.good.card))

theorem choice_exists : Nonempty d.t.Choice := by
  by_contra! h
  let x : Ends d.w := fun _ _ ↦ 0
  have e := (d.good.valid x).sum
  simp [wireId,x] at e

def dec : s.Code → d.t.Choice :=
  Function.extend d.enc id (fun _ ↦ Classical.choice d.choice_exists)

@[simp] theorem dec_enc (a) : d.dec (d.enc a) = a :=
  d.enc.injective.extend_apply ..

def move (c) := d.t.move (d.dec c)

def live (c j) := s.headMask ((d.move c).width j)

theorem supFits (c j) : (d.move c).width j ≤ s.cap :=
  calc
    _ ≤ ∑ i, (d.move c).width i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ s.F.C * s.e := d.good.width _
    _ ≤ _ := by lane_cost s

def cropped (c) (y : Ports s.Slice S) : Ends (d.move c).width :=
  fun j b ↦ Pad.cut (d.supFits c j) (y j b)

/-- Local support check. -/
def pass (c : s.Code) (p : P) (x : Ports s.Slice D) (y : Ports s.Slice S) : Prop :=
  c ∈ Set.range d.enc ∧
  (∀ i b, dem i b = p → Canon (d.mask i) (x i b)) ∧
  (∀ j, sup j false = p → Canon (d.live c j) (y j false))

/-- Slice panel for brief code c. If no choice is encoded, reuse
some choice but make the contribution zero. -/
def slice (c : s.Code) : Panel s.Slice dem sup where
  mask := d.live c
  gate p x y := test (d.pass c p x y) * (d.move c).ker p (d.chopped x) (d.cropped c y)
  dig _ _ _ := (test_dig _).mul ((d.move c).digit ..)
  canonical j ne := (test_ne.mp (left_ne_zero_of_mul ne)).2.2 j rfl
  loc := by
    intro p x x' y y' hx hs ht
    congr 1
    · congr 1
      apply propext
      unfold pass
      refine and_congr_right fun _ ↦ and_congr
        (forall_congr' fun i ↦ forall_congr' fun b ↦ forall_congr' fun e ↦ ?_)
        (forall_congr' fun j ↦ forall_congr' fun e ↦ ?_)
      · rw [hx i b e]
      · rw [hs j e]
    · refine (d.move c).loc (fun i b e ↦ congrArg (Pad.cut (d.fits i)) (hx i b e)) ?_
      rintro j (_|_) e
      · exact congrArg (Pad.cut (d.supFits c j)) (hs j e)
      · exact Pad.cut_eq _ (ht j e)
  stamp := Stamp.of (d.t.charge (d.dec c)) (d.move c).power

theorem slice_width (c j) : (d.slice c).width j = (d.move c).width j :=
  pop_initial (Equiv.refl s.Slice) (d.supFits c j)

theorem slice_charge (c) :
    (d.slice c).stamp.charge = ∑ i, d.t.charge (d.dec c) i := rfl

theorem slice_bound (c i) : (d.slice c).stamp i ≤ (R^3+1)*s.e := by
  have h : (d.move c).power.natAbs ≤ R^3*s.e := d.good.power _
  rw [add_mul, one_mul]
  rcases i with b | (_|_)
  · change d.t.charge _ b ≤ _
    rw [Expansion.charge, d.good.size]; split <;> omega
  · change (d.move c).power.toNat ≤ _; omega
  · change (-(d.move c).power).toNat ≤ _; omega

variable [Nonempty P]

theorem eval (c x) :
    (d.slice c).eval x =
    test (c ∈ Set.range d.enc ∧ d.OK x) * (d.move c).eval (d.chopped x) := by
  let put (v : Words (d.move c).width) j := Pad.put (d.supFits c j) (v j)
  let read (y : S → s.Slice → Bool) j := Pad.cut (d.supFits c j) (y j)
  have inv : Function.LeftInverse read put := fun v ↦ funext fun _ ↦ Pad.cut_put ..
  symm
  rw [Panel.eval, Move.eval, Finset.mul_sum]
  refine Fintype.sum_of_injective put inv.injective _ _ ?_ ?_
  · intro y hy
    by_contra h
    have can := (d.slice c).canonical_run h
    exact hy ⟨read y, funext fun j ↦ Pad.put_cut _ (can j)⟩
  intro v
  have data : d.cropped c (both (put v)) = v.ends :=
    funext fun _ ↦ funext fun _ ↦ Pad.cut_put ..
  have ok : (∀ p, d.pass c p x (both (put v))) ↔ c ∈ Set.range d.enc ∧ d.OK x :=
    ⟨fun h ↦ ⟨(h (Classical.ofNonempty)).1, fun i b ↦ (h (dem i b)).2.1 i b rfl⟩,
     fun ⟨l,r⟩ _ ↦ ⟨l,fun i b _ ↦ r i b,fun _ _ ↦ Pad.put_canon _ _⟩⟩
  change _ = ∏ p, test (d.pass c p x (both (put v))) *
    (d.move c).ker p (d.chopped x) (d.cropped c (both (put v)))
  rw [Finset.prod_mul_distrib, data, ← test_all, ok]

open AddMonoidAlgebra (single)

theorem slice_palette (x) :
    palette d.slice x =
    sc (test (d.OK x)) * ∑ j, single (d.t.charge j) ((d.t.move j).value (d.chopped x)) := by
  symm
  rw [palette, Finset.mul_sum]
  refine Fintype.sum_of_injective d.enc d.enc.injective _ _ ?_ ?_
  · intro c hc
    simp [d.eval,hc]
  intro j
  rw [d.eval, test_and, test_pos (Set.mem_range_self j), one_mul,
    sc_mul_single, Stamp.term, single_mul_sc]
  have ej : (d.slice (d.enc j)).stamp =
      Stamp.of (d.t.charge j) (d.t.move j).power := by
    simp [slice,move]
  rw [ej, Stamp.f_of, Stamp.exponent_of, move, dec_enc, Move.value,
    mul_left_comm]

/-- One-slice accuracy, arbitrary variation of source through the batch. -/
theorem accurate {r : ℕ} (hr : Expansion.rate s.A r s.D ≤ R)
    {X : Type} (family : X → s.Source dem sup R) (x : X → Ports s.Slice D) :
    Accurate s.D s.A s.e r
      (fun a ↦ wires (family a).mask (x a))
      (fun a ↦ palette (family a).slice (x a)) := by
  simp_rw [wires_pad,slice_palette]
  refine Accurate.mul_dig ?_ _ (fun _ ↦ test_dig _)
  exact Accurate.ofExpansion (fun a ↦ (family a).t.toExpansion)
    _ hr (fun a ↦ (family a).good.size.le)
    (fun a ↦ (family a).good.valid _)

end Source

/-! Hardware by LUT after all fixed-size motifs chosen -/

def small (s : Kit) := s.B^1000 * (s.e + s.R₁ + s.R₂ + 1)^100

theorem small_le (s : Kit) : s.small ≤ s.n :=
  (Nat.lt_two_pow_self.trans_le s.fixed).le

variable {Ω : Type} {Γ : Info Ω}

theorem lookup (s : Kit) {X Y : Type} [View X] [View Y] [Fintype X]
    {x : Ω → X} (h : Pay Γ 0 x) (f : X → Y)
    {u v : ℕ} (w : Thin u X) (z : Fits v f)
    (hu : u ≤ s.small) (hv : v ≤ s.n^2) :
    Pay Γ (s.n^5) (fun ω ↦ f (x ω)) := by
  have c := (card_thin (w.mono hu)).trans s.fixed
  refine (h.lutFits f w z).mono ?_
  kit_bounds s [s.small_le,c,hu,hv]

open Fintype (card)

theorem Source.computesSlice
    [Fintype P] [Fintype S] [DecidableEq S] [Fintype D]
    {R : ℕ}
    (d : s.Color → s.Source dem sup R)
    (dSmall : card D ≤ s.B^8)
    (sSmall : card S ≤ s.B^8)
    (rSmall : R^100 ≤ s.n)
    {c : Ω → s.Color} (hc : Pay Γ 0 c)
    {l : Ω → s.Code} (hl : Pay Γ 0 l) :
    Computes Γ (fun ω ↦ (d (c ω)).slice (l ω)) (s.n^5) := by
  classical
  let panel (a : s.Color × s.Code) := (d a.1).slice a.2
  have w := s.thinColor.prod (Thin.bitVec s.bits)
  have z := thinArr Bool (thinBits s.Slice)
  constructor
  case' mask =>
    refine s.lookup (hc.both hl) (fun a ↦ (panel a).mask)
      w ((thinArr S (thinBits s.Slice)).fits _) ?_ ?_
  case' stamp =>
    refine s.lookup (hc.both hl) (fun a ↦ (panel a).stamp)
      w (fits_stamp (n := s.low) (fun a i ↦ ((d a.1).slice_bound a.2 i).trans_lt ?_)) ?_ ?_
  case' gate =>
    intro p x y hx hy
    refine s.lookup ((hc.both hl).both (hx.both hy))
      (fun a ↦ signBits ((panel a.1).gate p a.2.1 a.2.2))
      (w.prod ((thinArr D z).prod (thinArr S z))) (thin_sign.fits _) ?_ ?_
  all_goals lane_cost s (unfold := [small]) [dSmall,sSmall,rSmall]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Kit
