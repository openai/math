module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty

/-!
# Temperate scalar calculus

This simple layer suffices on the private disk for much of
the probe work: fields are often bounded at scale zero and
the probe scales have no block conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo Silo.Tabs

variable [Zoom]

structure Fair (s : Scale) : Prop extends s.Legal where
  block : s.block = ∅

theorem fair_arc : Fair arc := ⟨arc_legal, rfl⟩

variable {s : Scale}

theorem Fair.little (h : Fair s) {E : Type} [Prices E] [Sub E] {p : ℝ} {f : s.I → E}
    (v : ∀ i ∈ s.dom, High p (f i - f s.o)) : s.Little p f :=
  ⟨v, by rw [h.block]; exact fun _ h => h.elim⟩

namespace Temper
variable {f g : s.I → K}

theorem quiet (h : Temper s f) : s.Quiet 0 f := ⟨h.ok, h.little⟩
theorem gate (h : Temper s f) : s.Gate f := Or.inr h.quiet

theorem firm (h : Temper s f) (hl : Low 0 (f s.o)) : s.Firm 0 f :=
  ⟨0, ⟨h.price, hl⟩, (zero_add (0 : ℝ)).symm ▸ h.little⟩

theorem clear (h : Temper s f) (hl : Low 0 (f s.o)) : Clear s 0 f := ⟨h.ok, h.firm hl⟩

theorem high (h : Temper s f) {i} (hi : i ∈ s.dom) : High 0 (f i - f s.o) := h.little.1 _ hi

theorem bound (h : Temper s f) {i} (hi : i ∈ s.dom) : Price 0 (f i) := by
  simpa only [sub_add_cancel] using (h.high hi).price.add h.price

theorem congr (hf : Temper s f) (h : Fair s) (e : ∀ i ∈ s.dom, f i = g i) : Temper s g where
  price := e _ h.root ▸ hf.price
  ok := h.congr hf.ok (fun i hi => e i hi)
  little := h.little (fun i hi => by rw [← e i hi, ← e _ h.root]; exact hf.high hi)

theorem const (h : Fair s) {c : K} (pc : Price 0 c) : Temper s (fun _ => c) :=
  ⟨pc, h.const _, h.little (fun _ _ => by rw [sub_self]; exact .zero)⟩

theorem zero (h : Fair s) : Temper s (fun _ => 0) := const h .zero

theorem one (h : Fair s) : Temper s (fun _ => 1) := const h .one

theorem add (hf : Temper s f) (h : Fair s) (hg : Temper s g) :
    Temper s (fun i => f i + g i) :=
  ⟨hf.price.add hg.price, h.add hf.ok hg.ok, h.little (fun i hi => by
    rw [add_sub_add_comm]
    exact (hf.high hi).add (hg.high hi))⟩

theorem mul (hf : Temper s f) (h : Fair s) (hg : Temper s g) :
    Temper s (fun i => f i * g i) where
  price := by simpa only [add_zero] using hf.price.mul hg.price
  ok := h.mul hf.ok hg.ok
  little := h.little fun i hi => by
    have v := (hf.high hi).mul_price (hg.bound hi)
    have w := hf.price.mul_high (hg.high hi)
    rw [add_zero, sub_mul] at v
    rw [add_zero, mul_sub] at w
    exact v.sub_trans w

theorem neg (hf : Temper s f) (h : Fair s) : Temper s (fun i => -f i) := by
  simpa only [neg_one_mul] using (const h Price.one.neg).mul h hf

theorem sub (hf : Temper s f) (h : Fair s) (hg : Temper s g) :
    Temper s (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add h (hg.neg h)

theorem sq (hf : Temper s f) (h : Fair s) : Temper s (fun i => f i ^ 2) := by
  simpa only [pow_two] using hf.mul h hf

variable {α : Type}

theorem sum (h : Fair s) {A : Finset α} {u : s.I → α → K}
    (hu : ∀ a ∈ A, Temper s (fun i => u i a)) :
    Temper s (fun i => ∑ a ∈ A, u i a) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero h
  | @insert a A ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hu _ (Finset.mem_insert_self ..)).add h
      (ih (fun b hb => hu b (Finset.mem_insert_of_mem hb)))

theorem dotProduct [Fintype α] (h : Fair s) {u v : s.I → α → K}
    (hu : ∀ a, Temper s (fun i => u i a))
    (hv : ∀ a, Temper s (fun i => v i a)) :
    Temper s (fun i => u i ⬝ᵥ v i) :=
  sum h (fun a _ => (hu a).mul h (hv a))

open scoped Matrix in
theorem mulVec {β : Type} [Fintype β] (h : Fair s)
    {M : s.I → Matrix α β K} {v : s.I → β → K}
    (hM : ∀ a b, Temper s (fun i => M i a b)) (hv : ∀ b, Temper s (fun i => v i b))
    (a : α) : Temper s (fun i => (M i *ᵥ v i) a) :=
  dotProduct h (hM a) hv

theorem little_pi [Finite α] (h : Fair s) {u : s.I → α → K}
    (hu : ∀ a, Temper s (fun i => u i a)) : s.Little 0 u :=
  h.little (fun _ hi => high_pi_iff.mpr (fun a => (hu a).high hi))

theorem little_matrix [Finite α] {β : Type} [Finite β] (h : Fair s)
    {u : s.I → Matrix α β K} (hu : ∀ a b, Temper s (fun i => u i a b)) :
    s.Little 0 u :=
  h.little (fun _ hi => high_matrix_iff.mpr (fun a b => (hu a b).high hi))

theorem exact_disc (hf : Temper s f) (hl : Low 0 (f s.o)) (t)
    (ht : t ∈ disc 0 (f s.o)) : ExactPrice 0 t := by
  simpa only [add_sub_cancel] using (ExactPrice.mk hf.price hl).add (mem_disc.mp ht)

variable [ArcTheory]

theorem post (hf : Temper s f) (h : Fair s) {u : K → K}
    (hu : Hol u (disc 0 (f s.o))) (pu : ∀ t ∈ disc 0 (f s.o), Price 0 (u t)) :
    Temper s (fun i => u (f i)) where
  price := pu _ mem_disc_self
  ok := by
    have v : Hol (fun x => (u x : KC)) (disc 0 (f s.o)) :=
      fun _ ha m => (hu ha m).ofK
    simpa only [KC.ofK_re] using (h.post v hf.quiet).1
  little := h.little (fun _ hi => mem_disc.mp (hu.mapsTo_disc pu (hf.high hi)))

theorem inv (hf : Temper s f) (h : Fair s) (hl : Low 0 (f s.o)) :
    Temper s (fun i => (f i)⁻¹) :=
  hf.post h (Hol.id.inv (hf.exact_disc hl)) (fun x hx => by
    simpa only [neg_zero] using (hf.exact_disc hl x hx).low.inv)

theorem div (hf : Temper s f) (h : Fair s) (hg : Temper s g) (hl : Low 0 (g s.o)) :
    Temper s (fun i => f i / g i) := by
  simpa only [div_eq_mul_inv] using hf.mul h (hg.inv h hl)

omit [ArcTheory] in
private lemma var {a : K} {u : K → K} (m : Set.MapsTo u delta (disc 0 a))
    (t) (ht : t ∈ delta) : Price 0 (u t - u 0) :=
  ((mem_disc.mp (m ht)).sub_trans (mem_disc.mp (m zero_mem_delta)).sub_symm).price

variable [ElemTheory]

theorem sqrt (hf : Temper s f) (h : Fair s) (hl : Low 0 (f s.o)) :
    Temper s (fun i => K.sqrt (f i)) :=
  hf.post h
    (fun _ ha m => ha.sqrt (hf.exact_disc hl _ (m zero_mem_delta)).low (var m))
    (fun x hx => by simpa only [zero_div] using (hf.exact_disc hl x hx).price.sqrt)

theorem sin (hf : Temper s f) (h : Fair s) : Temper s (fun i => K.sin (f i)) :=
  hf.post h (fun _ ha m => ha.sin (var m)) (fun x _ => Price.sin x)

theorem cos (hf : Temper s f) (h : Fair s) : Temper s (fun i => K.cos (f i)) :=
  hf.post h (fun _ ha m => ha.cos (var m)) (fun x _ => Price.cos x)

theorem smoothTransition (hf : Temper s f) (h : Fair s) : Temper s (fun i => K.smoothTransition (f i)) :=
  hf.post h (fun _ ha m => ha.smoothTransition (var m)) (fun x _ => Price.smoothTransition x)

end Temper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty
