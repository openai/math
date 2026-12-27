module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gear.Wheel

/-!
# Wheel estimates

* Joint prices on rolling maps for frozen families.
* Split epimorphism, with prices, for short activations
  and for thickness reduction.
* Likewise rationally for increases by pins. Here we allow a colder
  price plot on AQ for the unbounded budget: we only need to be
  able to send the ordinary AQ estimates into this colder plot at
  budget zero.

We reduce by Kronecker induction and freezing to single-axis estimates.
Re-using the same auxiliary support across the axes works because the
tensor products here are of **sections** of maps already supported
without using the auxiliary axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Gear
open SharedCat P2 Log

def Rotor.Short (d : Pole) (p : Cut Leg) : Prop :=
  0 < d.width ∧ ∃ (a t : ℝ) (m : ℕ), a ≤ t ∧ p.val = m • Leg.band a t ∧
    m * (Real.exp t - Real.exp a) < d.width

namespace Wheel

variable {C : Context} {I J : Type}

/-- Extra hypotheses on a warp: same base; short fresh activations.
T extra support for a section, which we require infinite only if
there are actual activations. -/
structure Pay (w v : Wheel C) (T : Set ℝ) : Prop where
  axes : T ⊆ C.model.axes
  apart : Disjoint v.foot T
  same : w.base = v.base
  fresh : ∀ x ∈ v.face, x ∉ w.face → Rotor.Short (v.base x) (v.cut x) ∧ T.Infinite

structure Pin (w v : Wheel C) : Prop where
  face : w.face = v.face
  cuts : ∀ x ∈ w.face, w.cut x = v.cut x
  pins : ∀ x, (v.base x - w.base x).IsPin

theorem Pay.trim {w v : Wheel C} {T} (h : Pay w v T) (s) :
    Pay (w.trim s) (v.trim s) T := by
  refine ⟨h.axes, h.apart.mono_left (by rw [foot_trim]; exact Set.inter_subset_left),
    congrArg (Box.trim · s) h.same, fun x hx hn => ?_⟩
  obtain ⟨m, r⟩ := (v.mem_face_trim ..).mp hx
  rw [base_trim, Box.trim_mem _ r]
  exact h.fresh x m (fun a => hn ((w.mem_face_trim ..).mpr ⟨a, r⟩))

theorem Pin.trim {w v : Wheel C} (h : Pin w v) (s) :
    Pin (w.trim s) (v.trim s) where
  face := Finset.ext fun _ => by simp [h.face]
  cuts x hx := h.cuts x (((w.mem_face_trim ..).mp hx).1)
  pins x := by by_cases hx : x ∈ s <;> simp [hx, h.pins, Pole.IsPin.zero]

structure Frozen (u : I → ℝ) (w : I → Wheel C) : Prop where
  valid : ∀ i, (w i).Valid
  card : Bound.Poly u (fun i => (w i).foot.ncard)
  base : ∃ s : Set Pole, s.Finite ∧ ∀ i x, (w i).base x ∈ s
  cut : ∃ s : Set (Cut Leg), s.Finite ∧ ∀ i x, x ∈ (w i).face → (w i).cut x ∈ s

variable {u : I → ℝ} {w v : I → Wheel C}

theorem Frozen.pull (h : Frozen u w) (r : J → I) : Frozen (u ∘ r) (w ∘ r) :=
  ⟨fun _ => h.valid _, h.card.comp r, let ⟨_, a, b⟩ := h.base; ⟨_, a, fun _ => b _⟩,
    let ⟨_, a, b⟩ := h.cut; ⟨_, a, fun _ => b _⟩⟩

theorem Frozen.trim (h : Frozen u w) (t : I → Set ℝ) :
    Frozen u (fun i => (w i).trim (t i)) where
  valid i := (h.valid i).trim _
  card := h.card.of_le' (fun i => by
    rw [abs_of_nonneg (by positivity), Nat.cast_le, foot_trim]
    exact Set.ncard_le_ncard Set.inter_subset_left (w i).finite)
  base := by
    obtain ⟨_, a, b⟩ := h.base
    exact ⟨_, a.insert C.R.ref, fun i x => by by_cases hx : x ∈ t i <;> simp [hx, b]⟩
  cut :=
    let ⟨_, a, b⟩ := h.cut
    ⟨_, a, fun i x hx => b i x (((w i).mem_face_trim ..).mp hx).1⟩

def bit (w : Wheel C) (x : ℝ) : Pole × Option (Cut Leg) :=
  (w.base x, if x ∈ w.face then some (w.cut x) else none)

theorem Frozen.bits (h : Frozen u w) (x : I → ℝ) :
    (Set.range fun i => (w i).bit (x i)).Finite := by
  obtain ⟨_, a, b⟩ := h.base
  obtain ⟨_, c, d⟩ := h.cut
  apply (a.prod ((c.image some).insert none)).subset
  refine Set.range_subset_iff.mpr fun i => ⟨b i _, ?_⟩
  by_cases m : x i ∈ (w i).face
  · exact Or.inr ⟨_, d i _ m, (ite_eq_left m).symm⟩
  · exact Or.inl (ite_eq_right m)

/-!
### Leaves of Kronecker induction

On a single axis, with the two poles fixed and optional legs fixed,
we can price at budget zero! (`trial_atom`. Axis, support may vary.)
Indeed each gear is a plain factor or a unary slot, and we have
all the unary estimates available.
-/

private structure Trial (w v : I → Wheel C) : Prop where
  good : C.R.plot.Buy (.basic 0) (fun i => .exact ((w i).gear.res (v i).gear))
  paid : ∀ {T : I → Set ℝ}, (∀ i, Pay (w i) (v i) (T i)) →
    C.R.plot.Buy (.basic 0) (fun i => sec (.clear _) (T i) (w i) (v i))
  pin : (∀ i, Pin (w i) (v i)) →
    (Glass.rat C.R).plot.Buy (.basic 0) (fun i => sec (.rat _) ∅ (w i) (v i))

theorem bit_none {w : Wheel C} {x d} (c : w.foot ⊆ {x}) (e : w.bit x = (d, none)) :
    w.gear = Rotor.plain C x d ∧ x ∉ w.face := by
  obtain ⟨rfl, h⟩ : w.base x = d ∧ x ∉ w.face := by simpa [bit] using e
  exact ⟨(congrArg _ (trim_self _ _ c).symm).trans (trim_plain h), h⟩

theorem Valid.bit_some {w : Wheel C} (h : w.Valid) {x d p} (c : w.foot ⊆ {x})
    (e : w.bit x = (d, some p)) :
    w.gear = Rotor.slot C x d 1 p ∧ x ∈ w.face ∧ w.cut x = p ∧ w.foot = {x} := by
  have m : x ∈ w.face := by by_contra n; simp [bit, n] at e
  simp [bit, m] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨(congrArg _ (trim_self _ _ c).symm).trans (h.trim_slot m), m, rfl,
    c.antisymm (Set.singleton_subset_iff.mpr (w.face_foot m))⟩

private theorem buy_stay (h : ∀ i, Roll (w i) (v i))
    (e : ∀ i, (w i).gear = (v i).gear)
    (good : C.R.plot.Buy (.basic 0) (fun i => .exact ((w i).gear.res (v i).gear)))
    (g : Glass C.R) (T : I → Set ℝ) :
    g.plot.Buy (.basic 0) (fun i => sec g (T i) (w i) (v i)) := by
  have n (i) := (h i).right.gear.res_id
  have p : C.R.plot.Good (.basic 0) (VP.matrices fun i => 𝟙 (v i).gear.raw) :=
    Plot.buy_exact.mp (good.congr fun i => by rw [e, n])
  have q : g.plot.Buy (.basic 0) (fun i =>
      .sec (ring g ((v i).foot ∪ T i)) (𝟙 ((v i).gear.rawG g))) :=
    ⟨fun _ => 𝟙 _, fun i => ⟨fun _ _ =>
      g.live.mono (C.model.spread_mono Set.subset_union_left) ((h i).targetG g ..),
      Category.id_comp _⟩, g.map.map_good p⟩
  exact q.congr (fun i => by rw [sec, e, n]; rfl)

open Rotor in
private theorem trial_atom (h : ∀ i, Roll (w i) (v i)) (k : I)
    (x : I → ℝ) (hx : ∀ i, x i ∈ C.model.axes) (c : ∀ i, (v i).foot ⊆ {x i})
    {d d' p q} (a : ∀ i, (w i).bit (x i) = (d, p)) (b : ∀ i, (v i).bit (x i) = (d', q)) :
    Trial w v := by
  let r : Rotor C I := core x hx
  let plus (T : I → Set ℝ) : Rotor C I :=
    ⟨x, hx, fun i => {x i} ∪ T i, fun _ => Or.inl rfl⟩
  have e := (show (w k).base (x k) = d from congrArg Prod.fst (a k))
  have f := (show (v k).base (x k) = d' from congrArg Prod.fst (b k))
  have cw i := (h i).foot.trans (c i)
  have hd : 0 ≤ d.width := e ▸ (h k).left.plain.width _
  cases p with
  | none =>
    have e₁ i := (bit_none (cw i) (a i)).1
    have n := (bit_none (cw k) (a k)).2
    obtain rfl : d' = d := by rw [← f, ← e, (h k).off _ n]
    cases q with
    | none =>
      have e₂ i := (bit_none (c i) (b i)).1
      have stay i := (e₁ i).trans (e₂ i).symm
      refine (fun good =>
        ⟨good, fun _ => buy_stay h stay good _ _, fun _ => buy_stay h stay good _ _⟩)
        ((Plot.buy_exact.mpr (r.good_plain hd)).congr (fun i => by rw [e₁, e₂]; rfl))

    | some q =>
      have m i := (h i).right.bit_some (c i) (b i)
      have e₂ i := (m i).1
      constructor
      · exact (Plot.buy_exact.mpr (r.good_start hd q)).congr (fun i => by rw [e₁, e₂]; rfl)
      · intro T t
        have fresh i := (t i).fresh _ (m i).2.1 (bit_none (cw i) (a i)).2
        have inf i : Set.Infinite ((plus T).aux i ∩ C.model.axes) :=
          (fresh i).2.mono (Set.subset_inter Set.subset_union_right (t i).axes)
        have sh := (fresh k).1
        rw [f, (m k).2.2.1] at sh
        obtain ⟨pos, _, _, _, l, band, lt⟩ := sh
        exact (((plus T).buy_start inf l _ band pos).2 lt).congr (fun i => by
          rw [sec, e₁, e₂, (m i).2.2.2]
          rfl)
      · intro pin
        exact (n ((pin k).face.ge (m k).2.1)).elim

  | some p =>
    have m₁ i := (h i).left.bit_some (cw i) (a i)
    have old := (m₁ k).2.1
    cases q with
    | none => exact ((bit_none (c k) (b k)).2 ((h k).face old)).elim
    | some q =>
      have m₂ i := (h i).right.bit_some (c i) (b i)
      have e₁ i := (m₁ i).1
      have e₂ i := (m₂ i).1
      have le : d ≤ d' := by rw [← e, ← f]; exact (h k).base _
      have cut := (h k).cut _ old
      rw [(m₂ k).2.2.1, (m₁ k).2.2.1] at cut
      constructor
      · exact (Plot.buy_exact.mpr (r.good_res 1 le cut)).congr (fun i => by rw [e₁, e₂]; rfl)
      · intro T t
        have eq : d' = d := by rw [← f, ← e, (t k).same]
        exact ((plus T).buy_reduce 1 d cut).congr (fun i => by
          rw [sec, e₁, e₂, (m₂ i).2.2.2, eq]
          rfl)
      · intro pin
        have eq := (pin k).cuts _ old
        rw [(m₂ k).2.2.1, (m₁ k).2.2.1] at eq
        have isPin : (d' - d).IsPin := by rw [← e, ← f]; exact (pin k).pins _
        exact (r.buy_pin 1 p le isPin).congr (fun i => by
          rw [sec, e₁, e₂, (m₂ i).2.2.2, ← eq, Set.union_empty]
          rfl)

theorem Valid.axis {w : Wheel C} (h : w.Valid) (s : w.foot.Subsingleton) :
    ∃ x ∈ C.model.axes, w.foot ⊆ {x} := by
  rcases Set.eq_empty_or_nonempty w.foot with e | ⟨x, hx⟩
  · let x : C.model.axes := Classical.ofNonempty
    exact ⟨_, x.prop, by simp [e]⟩
  · exact ⟨_, h.block.subset hx, fun _ hy => s hy hx⟩

theorem zero_basic (u : I → ℝ) : (Budget.basic 0).Le (.basic u) :=
  let p := Bound.Poly.const u (Bound.scale 0 / Bound.scale 0)
  ⟨Bound.Poly.const u 0, p, p⟩

/-!
### Induction and conclusions

`from_atom` does the heavy lifting: choose a type of estimate (bid),
show that this estimate follows from Trial, and show the Kronecker
join law for this bid type for all trims. Then we apply
`trial_atom` at all the leaves (finite subdivision to fix the base
pair and cuts). Kronecker pricing does the rest.
-/

variable (hw : Frozen u w) (hv : Frozen u v)
variable (h : ∀ i, Warp (w i) (v i))

include hw hv h

private theorem from_atom {R : Type*} [Ring R] {L : Plot R}
    (bid : I → Set ℝ → Bid R)
    (atom : ∀ {J : Type} (r : J → I) (t : J → Set ℝ),
      Trial (fun j => (w (r j)).trim (t j)) (fun j => (v (r j)).trim (t j)) →
      L.Buy (.basic 0) (fun j => bid (r j) (t j)))
    (join : ∀ i t s, Roll ((w i).trim t) ((v i).trim t) →
      (bid i t).Join (bid i (t ∩ s)) (bid i (t ∩ sᶜ))) :
    L.Buy (.basic u) (fun i => bid i Set.univ) := by
  have roll (i) : Roll (w i) (v i) := ⟨h i, hw.valid i, hv.valid i⟩
  refine Plot.Buy.kron _ (fun i => (v i).finite) hv.card bid ?_
    (fun i t s => join i t s ((roll i).trim t))
  intro J r t sub
  choose x hx c using fun j =>
    ((hv.valid (r j)).trim (t j)).axis (by simpa only [foot_trim] using sub j)
  refine Plot.Buy.freeze (fun j => (((w (r j)).trim (t j)).bit (x j),
      ((v (r j)).trim (t j)).bit (x j))) ?_ ?_
  · exact ((((hw.pull r).trim t).bits x).prod (((hv.pull r).trim t).bits x)).subset
      (Set.range_subset_iff.mpr fun j => ⟨Set.mem_range_self j, Set.mem_range_self j⟩)
  · rintro K p ⟨⟨d, a⟩, d', b⟩ k e
    exact (atom (r ∘ p) (t ∘ p) (trial_atom (fun i => (roll _).trim _)
      k (x ∘ p) (fun _ => hx _) (fun _ => c _)
      (fun i => congrArg Prod.fst (e i)) (fun i => congrArg Prod.snd (e i)))).mono
      (zero_basic _)

theorem good :
    C.R.plot.Good (.basic u) (VP.matrices fun i => (w i).gear.res (v i).gear) := by
  have m := from_atom hw hv h
    (fun i t => .exact (((w i).trim t).gear.res ((v i).trim t).gear))
    (fun _ _ ht => ht.good)
    (fun _ _ s roll => by
      rw [← trim_trim, ← trim_trim, ← trim_trim, ← trim_trim]
      exact Bid.Join.exact (roll.splits s))
  exact Plot.buy_exact.mp (m.congr (fun i => by rw [trim_univ, trim_univ]))

private theorem buy_sec {T : I → Set ℝ} (g : Glass C.R) (L : Plot g.K)
    (axes : ∀ i, T i ⊆ C.model.axes) (d : ∀ i, Disjoint (v i).foot (T i))
    (atom : ∀ {J : Type} (r : J → I) (t : J → Set ℝ),
      Trial (fun j => (w (r j)).trim (t j)) (fun j => (v (r j)).trim (t j)) →
      L.Buy (.basic 0) (fun j => sec g (T (r j)) ((w (r j)).trim (t j)) ((v (r j)).trim (t j)))) :
    L.Buy (.basic u) (fun i => sec g (T i) (w i) (v i)) := by
  have m := from_atom hw hv h
    (fun i t => sec g (T i) ((w i).trim t) ((v i).trim t))
    atom (fun i _ s roll => by
      simpa only [trim_trim] using roll.join g (axes i)
        ((d i).mono_left (by rw [foot_trim]; exact Set.inter_subset_left)) s)
  simpa only [trim_univ] using m

theorem paid {T : I → Set ℝ} (p : ∀ i, Pay (w i) (v i) (T i)) :
    C.R.plot.Buy (.basic u) (fun i =>
      .sec (C.inBlock ((v i).foot ∪ T i)) ((w i).gear.res (v i).gear)) :=
  buy_sec hw hv h (.clear _) C.R.plot (fun i => (p i).axes) (fun i => (p i).apart)
    (fun _ _ ht => ht.paid (fun _ => (p _).trim _))

theorem pinned (p : ∀ i, Pin (w i) (v i))
    (L : Plot (Glass.rat C.R).K)
    (transfer : ∀ {J : Type} {m n : J → Log.Shape} {a : CMat _ m n},
      (Glass.rat C.R).plot.Good (.basic 0) a → L.Good (.basic 0) a) :
    L.Buy (.basic u) (fun i =>
      .sec (ring (.rat _) (v i).foot) ((Glass.rat C.R).push.map ((w i).gear.res (v i).gear))) := by
  have buy := buy_sec hw hv h (.rat _) L (fun _ => Set.empty_subset _) (fun _ => by simp)
    (fun _ _ ht =>
      let ⟨f, hf, g⟩ := ht.pin (fun _ => (p _).trim _)
      ⟨f, hf, transfer g⟩)
  exact buy.congr (fun i => by rw [sec, Set.union_empty])

end Wheel
end BSD.P4.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
