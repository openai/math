module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Palette
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forge.ForgeComplement
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSizeFinite

/-!
# Upgrading small tests to generic position

The `Spry` hypothesis for one full array says that given finitely
many proper predicates we can find a nonzero predicate as small as
desired, meeting each in arbitrarily small *relative* rank. Our use
of interpolation will be arranged to give this even for arrays via
a pencil trick.

Here we strengthen this up to attainment of generic position for
arbitrary prescribed rank, simultaneously against any finite list.
The steps are:

* exact complements (using the manuscript's approximate complement
  argument),
* upgrade small tests to have *zero* overlap with the list,
* extend by such pieces until we have a generic-position predicate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter

variable {S : Space} {P : Palette S} {a : Shape}

def Spry (P : Palette S) (a : Shape) : Prop :=
  ∀ {ι : Type} [Finite ι] [Nonempty ι] (x : ι → Cut S),
    (∀ i, Gen P a (x i) ∧ x i ≠ (P.arr a).hi) →
    ∀ {σ δ : ℝ}, 0 < σ → 0 < δ →
    ∃ y, Gen P a y ∧ (P.arr a).size y ≤ δ ∧
      ∀ i, (P.arr a).size (x i ⊓ y) < σ * (P.arr a).size y

namespace Spry

local notation "I" => P.arr a

private lemma natural (h : Spry P a) :
    Forge.Natural I {x | Gen P a x} where
  has := Gen.has
  closed := gen_closed
  sup := Gen.sup
  new x hx _ hs := by
    obtain ⟨y,hy,-,he⟩ := h x hx hs zero_lt_one
    exact ⟨y,hy,he⟩


private lemma min_exists {p : Set (Cut S)} (h : IsClosed p)
    {x} (hx : x ∈ p) : ∃ y, y ≤ x ∧ Minimal (· ∈ p) y := by
  change IsClosed (X := (Cut S)ᵒᵈ) p at h
  refine zorn_le_nonempty₀ (α := (Cut S)ᵒᵈ) p ?_ x hx
  intro c cp ch y hy
  obtain ⟨u,hu⟩ := Ranked.exists_isLUB c ⟨_,hy⟩ (OrderTop.bddAbove c)
  have : Nonempty c := ⟨⟨_,hy⟩⟩
  have : IsDirectedOrder c := ch.directedOn.isDirectedOrder
  exact ⟨u, h.mem_of_tendsto (SupConvergenceClass.tendsto_coe_atTop_isLUB u c hu)
    (.of_forall fun z => cp z.2), hu.1⟩

variable {x : Cut S}

/-- Exact complement from the approximate complement argument. -/
theorem complement (h : Spry P a) (hx : Gen P a x) :
    ∃ y, Gen P a y ∧ x ⊔ y = (I).hi ∧ x ⊓ y = (I).lo := by
  let p : Set (Cut S) := {y | Gen P a y} ∩ {y | x ⊔ y = (I).hi}
  have hp : IsClosed p :=
    gen_closed.inter (isClosed_eq (continuous_const.sup continuous_id) continuous_const)
  obtain ⟨y,-,⟨hy,hxy⟩,mn⟩ := min_exists hp (x := (I).hi)
    ⟨Gen.hi _, sup_of_le_right hx.has.2⟩
  change Gen P a y at hy
  change x ⊔ y = (I).hi at hxy
  refine ⟨y,hy,hxy,?_⟩
  have gm := hx.inf hy
  apply gm.has.size_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) gm.has.size_nonneg
  obtain ⟨c,hc,-,⟨-,e⟩,bound⟩ :=
    h.natural.complement (fun _ : Unit => x ⊓ y) (fun _ => gm) (Gen.lo _) he
  change Gen P a c at hc
  change c ⊔ (x ⊓ y) = (I).hi at e
  have eq : x ⊓ y ⊔ (c ⊓ y) = y := by
    rw [← sup_inf_assoc_of_le _ inf_le_right, sup_comm, e,
      inf_of_le_right hy.has.2]
  have cp : c ⊓ y ∈ p := by
    refine ⟨hc.inf hy, ?_⟩
    calc
      x ⊔ (c ⊓ y) = x ⊔ (x ⊓ y ⊔ (c ⊓ y)) := by rw [← sup_assoc,sup_inf_self]
      _ = (I).hi := by rw [eq,hxy]
  have hc' : x ⊓ y ≤ c :=
    inf_le_right.trans ((mn cp inf_le_right).trans inf_le_left)
  simpa only [inf_of_le_right hc', inf_of_le_left gm.has.1, Ivl.size_lo] using bound ()

variable {ι : Type} [Finite ι]

/-- Exact avoidance: split off the sum of the losses inside a test. -/
theorem avoid (h : Spry P a) [Nonempty ι] (X : ι → Cut S)
    (hx : ∀ i, Gen P a (X i) ∧ X i ≠ (I).hi) {δ : ℝ} (hd : 0 < δ) :
    ∃ y, Gen P a y ∧ 0 < (I).size y ∧ (I).size y ≤ δ ∧
      ∀ i, X i ⊓ y = (I).lo := by
  let := Fintype.ofFinite ι
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨y,hy,hy',he⟩ := h X hx (inv_pos.mpr hc) hd
  let z := Finset.univ.sup (fun i => X i ⊓ y)
  have hz : Gen P a z := by
    unfold z
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty]
    exact Finset.sup'_induction _ _ (fun _ u _ v => u.sup v) (fun i _ => (hx i).1.inf hy)
  have hzy : z ≤ y := Finset.sup_le fun _ _ => inf_le_right
  have hl : (I).size z < (I).size y := calc
    _ ≤ ∑ i, (I).size (X i ⊓ y) :=
      Ivl.size_univ_sup_le fun i => ((hx i).1.inf hy).has
    _ < ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * (I).size y :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => he i
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hc.ne']
  obtain ⟨w,hw,h₁,h₂⟩ := h.complement hz
  refine ⟨w ⊓ y,hw.inf hy,?_,((I).size_mono inf_le_right).trans hy',fun i => ?_⟩
  · have h' := hz.has.size_sup_le (hw.has.inf hy.has)
    rw [← sup_inf_assoc_of_le _ hzy,h₁,inf_of_le_right hy.has.2] at h'
    linarith only [hl,h']
  · rw [inf_comm w, ← inf_assoc]
    refine le_antisymm ((inf_le_inf_right _ ?_).trans_eq h₂)
      (((hx i).1.inf hy).inf hw).has.1
    exact Finset.le_sup (f := fun i => X i ⊓ y) (Finset.mem_univ i)

/-- Generic position in a full array. -/
theorem generic_full (h : Spry P a) (X : ι → Cut S) (hx : ∀ i, Gen P a (X i))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ (I).rk) :
    ∃ y, Gen P a y ∧ (I).size y = r ∧
      ∀ i, X i ⊓ y = (I).lo ∨ X i ⊔ y = (I).hi := by
  let p := {y | Gen P a y} ∩ ({y | (I).size y ≤ r} ∩
    {y | ∀ i, X i ⊓ y = (I).lo ∨ X i ⊔ y = (I).hi})
  have hp : IsClosed p := by
    have c : Continuous (I).size := Cut.continuous_rk.sub continuous_const
    refine gen_closed.inter ((isClosed_le c continuous_const).inter ?_)
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      (isClosed_eq (continuous_const.inf continuous_id) continuous_const).union
      (isClosed_eq (continuous_const.sup continuous_id) continuous_const)
  have bd : BddAbove p := ⟨_,fun _ m => (Gen.has m.1).2⟩
  have ne : (I).lo ∈ p :=
    ⟨Gen.lo _,(I).size_lo.trans_le hr,fun i => Or.inl (inf_of_le_right (hx i).has.1)⟩
  obtain ⟨y,-,⟨hy,yr,he⟩,mx⟩ := Forge.exists_maximal hp bd ne
  change Gen P a y at hy
  refine ⟨y,hy,le_antisymm yr ?_,he⟩
  by_contra! lt
  have ny : y ≠ (I).hi := hy.has.size_eq_rk.not.mp (lt.trans_le hr').ne
  let X' : Option {i // X i ⊔ y ≠ (I).hi} → Cut S :=
    Option.elim' y (fun i => X i ⊔ y)
  have h' : ∀ j, Gen P a (X' j) ∧ X' j ≠ (I).hi
    | none => ⟨hy,ny⟩
    | some i => ⟨(hx i).sup hy,i.property⟩
  obtain ⟨z,hz,pos,bdz,e⟩ := h.avoid X' h' (sub_pos.mpr lt)
  have ez : y ⊓ z = (I).lo := e none
  have sz := (I).size_sup_add_size_inf y z
  rw [ez,Ivl.size_lo,add_zero] at sz
  have m : y ⊔ z ∈ p := by
    refine ⟨hy.sup hz, sz.trans_le (by linarith only [bdz]), fun i => ?_⟩
    by_cases hi : X i ⊔ y = (I).hi
    · right
      rw [← sup_assoc, hi, sup_of_le_left hz.has.2]
    · left
      have hi' : (X i ⊔ y) ⊓ z = (I).lo := e (some ⟨i,hi⟩)
      -- clamp into X i ⊔ y; z disappears
      calc
        _ = X i ⊓ ((y ⊔ z) ⊓ (X i ⊔ y)) := by rw [inf_left_comm, inf_sup_self, inf_comm]
        _ = X i ⊓ y := by
          rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm z, hi', sup_of_le_left hy.has.1]
        _ = _ := (he i).resolve_right hi
  rw [le_antisymm (mx m le_sup_left) le_sup_left] at sz
  linarith only [sz,pos]

private theorem meet_size {J : Ivl S} {x y : Cut S}
    (hx : J.Has x) (hy : J.Has y) (hxy : x ⊓ y = J.lo ∨ x ⊔ y = J.hi) :
    J.size (x ⊓ y) = max 0 (J.size x + J.size y - J.rk) := by
  have e := J.size_sup_add_size_inf x y
  refine le_antisymm ?_ (max_le (hx.inf hy).size_nonneg ?_)
  · rcases hxy with h | h
    · rw [h,Ivl.size_lo]; exact le_max_left ..
    · rw [h,Ivl.size_hi] at e
      exact le_trans (by linarith only [e]) (le_max_right 0 (J.size x + J.size y - J.rk))
  · linarith only [e,(hx.sup hy).size_le]

/-- Generic position in any subquotient. -/
theorem generic (h : Spry P a) {J} (j : Obj P a J)
    (X : ι → Cut S) (hx : ∀ i, Gen P a (X i) ∧ J.Has (X i))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ J.rk) :
    ∃ y, Gen P a y ∧ J.Has y ∧ J.size y = r ∧
      ∀ i, J.size (X i ⊓ y) = max 0 (J.size (X i) + r - J.rk) := by
  let r' := r + ((I).rk - (I).size J.hi)
  have e : J.rk = (I).size J.hi - (I).size J.lo := J.size_change I J.hi
  let X' := Option.elim' J.lo (Option.elim' J.hi X)
  have h' : ∀ k, Gen P a (X' k) ∧ J.Has (X' k)
    | none => ⟨j.lo,J.has_lo⟩
    | some none => ⟨j.hi,J.has_hi⟩
    | some (some i) => hx i
  have pos : 0 ≤ r' := add_nonneg hr (sub_nonneg.mpr j.hi.has.size_le)
  have bd : r' ≤ (I).rk := by
    dsimp [r']
    linarith only [e,hr',j.lo.has.size_nonneg]
  obtain ⟨z,hz,sz,g⟩ := h.generic_full X' (fun k => (h' k).1) pos bd
  have eq (k) : (I).size (X' k ⊓ z) = max 0 (J.size (X' k) + r - J.rk) := by
    rw [meet_size (h' k).1.has hz.has (g k), sz, J.size_change I, e]
    congr 1
    unfold r'; ring
  have el : (I).size (J.lo ⊓ z) = 0 := (eq none).trans (max_eq_left (by
    change J.size J.lo + r - J.rk ≤ 0
    rw [Ivl.size_lo,zero_add]; exact sub_nonpos.mpr hr'))
  have m (k) : J.size (X' k ⊓ J.clamp z) = max 0 (J.size (X' k) + r - J.rk) := by
    have ⟨l,u⟩ := (h' k).2
    rw [Ivl.clamp, ← inf_sup_assoc_of_le _ l, inf_comm z, ← inf_assoc, inf_of_le_left u,
      J.size_change I, Ivl.size_sup, (I).gap_eq_size_sub_size]
    rw [inf_comm _ J.lo, ← inf_assoc, inf_of_le_left l, el, sub_zero, eq]
    exact add_sub_cancel_right ..
  refine ⟨J.clamp z,(hz.inf j.hi).sup j.lo,J.has_clamp _,?_,fun i => m (some (some i))⟩
  have t : J.size (J.hi ⊓ J.clamp z) = max 0 (J.size J.hi + r - J.rk) := m (some none)
  rwa [inf_of_le_right (J.has_clamp z).2, Ivl.size_hi, add_sub_cancel_left, max_eq_right hr] at t

end Spry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
