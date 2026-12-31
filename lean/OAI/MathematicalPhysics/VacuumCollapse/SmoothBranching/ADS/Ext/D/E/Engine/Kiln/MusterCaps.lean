module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Batch

/-!
# Keys for clearing batches

Placements on all (or all-but-one) legs recover the chip up
to the date restriction. Likewise for price and lattice tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Aurora
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

omit [Forecast] [Zoom] in
private theorem two_legs {I : Finset Part} (hI : Fintype.card Part ≤ I.card + 1) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j := by
  apply Finset.one_lt_card.mp
  rw [ZMod.card] at hI
  have := dims.big
  omega

omit [Forecast] [Zoom] in
private theorem one_held {I : Finset Part} (hI : Fintype.card Part ≤ I.card + 1) (t : Option Tag) :
    ∃ i ∈ I, held i t := by
  rcases t with _ | t
  · obtain ⟨i, hi, -⟩ := two_legs hI
    exact ⟨i, hi, trivial⟩
  · by_contra! hn
    have : I.card ≤ dims.base :=
      (Finset.card_le_card (t := {i | ¬ dims.sees i t})
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn i hi⟩)).trans
          (dims.hidden_bound t)
    rw [ZMod.card] at hI
    have := dims.big
    have := dims.base_bound
    omega

variable {a : Atlas b} {I : Finset Part}

/-- With at most one part missing, each digit is read at some valid part. -/
theorem readOn (hI : Fintype.card Part ≤ I.card + 1) {m : Menu} (h : Ask m) (d) :
    ∃ i ∈ I, ∀ x : Chit m K, h.node.Dated x → x d = (h.hit i).cap x d := by
  obtain ⟨i, hi, hheld⟩ := one_held hI (tagAt h.node.date d)
  refine ⟨i, hi, fun x hx => ?_⟩
  rw [Ray.cap_at]
  split
  · rfl
  · rename_i hn
    refine hx d fun hd => hn ⟨hd, ?_⟩
    change held (dims.part (dims.hit h.edge i)) (tagAt h.node.date d)
    rw [dims.part_hit]
    exact hheld

theorem legs_exact (hI : Fintype.card Part ≤ I.card + 1)
    {h h' : Ask b.page} {c c' : a.Cell} {x x' : Chit b.page K}
    (hx : h.node.Dated x) (hx' : h'.node.Dated x')
    (e : ∀ i ∈ I, leg c h x i = leg c' h' x' i) :
    c = c' ∧ h = h' ∧ x = x' := by
  obtain ⟨i, hi, j, hj, hij⟩ := two_legs hI
  refine ⟨congrArg Prod.fst (e _ hi), ?_⟩
  have hh : h = h' := by
    have hr p hp : h.hit p = h'.hit p := congrArg (·.2.1) (e p hp)
    have hn : h.node = h'.node := congrArg Ray.node (hr _ hi)
    obtain ⟨n, a⟩ := h
    obtain ⟨n', a'⟩ := h'
    change n = n' at hn
    subst n'
    have he p (hp : p ∈ I) : dims.hit a p = dims.hit a' p := by
      have hr' : Ray.mk n (dims.hit a p) = Ray.mk n (dims.hit a' p) := hr p hp
      injection hr'
    rw [dims.linear hij (he _ hi) (he _ hj)]
  subst h'
  refine ⟨rfl, ?_⟩
  funext d
  obtain ⟨p, hp, hr⟩ := readOn hI h d
  rw [hr x hx, hr x' hx']
  exact congrArg (fun k => k.2.2 d) (e _ hp)

private theorem cost_third (hf : 0 < b.f) {w : ℝ} (hw : w ≤ 1) :
    cost b w ≤ b.i 3 := by
  refine ((cost_strict hf).monotone hw).trans ?_
  unfold cost Book.i
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by eprice []) hf.le

theorem placement_bound (hf : 0 < b.f) {j : Jar b} {s : Show j} (hs : s.Sound)
    {f : Kick j.a} (h : s.Contract f) {k} (ne : f k ≠ 0) :
    CartInt k.x ∧ Price (-b.i 3) k.x :=
  let hp := (h.call.setUp.fit ne).budget
  ⟨cartInt_pi.mpr (fun d => cartInt_k.mpr (hp.int d)),
    hp.price.mono (neg_le_neg (cost_third hf hs.program.level.2))⟩

/-- If all these placements are used, the digit vector is an integral
one within the standard bounds. -/
theorem chip_bound (hf : 0 < b.f) {j : Jar b} {s : Show j} (hs : s.Sound)
    {F : Batch j.a} (hF : ∀ i, s.Contract (F i)) (hI : Fintype.card Part ≤ I.card + 1)
    {h : Ask b.page} {c x} (hx : h.node.Dated x)
    (used : ∀ i ∈ I, F.strike c h x i ≠ 0) :
    CartInt x ∧ Price (-b.i 3) x := by
  constructor
  · refine cartInt_pi.mpr fun d => ?_
    obtain ⟨i, hi, hr⟩ := readOn hI h d
    rw [hr x hx]
    exact cartInt_pi.mp (placement_bound hf hs (hF i) (used i hi)).1 d
  · intro d
    obtain ⟨i, hi, hr⟩ := readOn hI h d
    rw [hr x hx]
    exact (placement_bound hf hs (hF i) (used i hi)).2 d

/-- Date restriction is liftable on lattice inputs. -/
theorem lifts_dated {T R : Type} [Reps T R] {s : Set T} {m : Menu} (n : Node m)
    {f : T → Chit m K} (hf : LiftsOn f s) (hi : ∀ p ∈ s, CartInt (f p)) :
    LiftsOn (fun p => n.Dated (f p)) s := by
  have cap : LiftsOn (fun p => n.dateCap (f p)) s := by
    apply LiftsOn.pi
    intro d
    by_cases hd : n.Live d
    · simpa [Node.dateCap, hd] using hf.apply d
    · simp only [Node.dateCap, hd, ite_false]; exact .const _
  have ci : ∀ p ∈ s, CartInt (n.dateCap (f p)) := fun p hp =>
    cartInt_pi.mpr fun d => by
      unfold Node.dateCap
      split
      · exact cartInt_pi.mp (hi p hp) d
      · exact .zero
  exact (cap.eq_cartInt hf ci hi).congr fun p _ =>
    propext ⟨fun e => e ▸ (n.dated (f p)), fun h => h.eq⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
