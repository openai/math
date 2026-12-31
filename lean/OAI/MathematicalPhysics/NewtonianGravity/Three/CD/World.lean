module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticNC
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Macro.Exec
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Maneuvers on the static tablet

We reason existentially: a pair of tablet states can be joined, with the
same domain of applicability throughout, by an accessible family of
short plans with predictable intermediate behavior. Within a `World`
(two computational contexts) we strictly separate what is public (used
in the plan itself) from what is private (used predicting motion). When
making a query we also reason at intermediate levels of information
(`View`s): a bit is recoverable cheaply if given access to just the data
on readable stacks, certain memory bits and the public information.

The joining relation is stable under composition, reversal, loops and
framing; there are no quantitative costs left to track in such constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD
open CB NC Filter Macro

structure World (α β : Type) where
  C : Ctx α
  D : Ctx β
  p : β → α
  ext : Ext C D p
  tendsto : Tendsto C.n C.l atTop

namespace World

variable {α β γ : Type} (W : World α β) {A : Ctx γ} {i : γ → β}

/-- Size on private instances, spelled using public data. -/
def n : β → ℕ := W.C.n ∘ W.p

@[nc] lemma large : Large W.D W.n :=
  ⟨W.ext.n, W.tendsto.comp W.ext.tendsto⟩

lemma largeC : Large W.C W.C.n := ⟨fun _ => rfl, W.tendsto⟩

/-- Access to public data. -/
structure View (A : Ctx γ) (i : γ → β) : Prop where
  tendsto : Tendsto i A.l W.D.l
  ext : Ext W.C A (fun a => W.p (i a))

lemma view : W.View W.D (fun x => x) := ⟨tendsto_id, W.ext⟩

variable {W}

lemma View.large (v : W.View A i) : Large A (fun a => W.n (i a)) :=
  W.largeC.lift v.ext

lemma View.lift {δ : Type} {B : Ctx δ} {p} (v : W.View A i) (e : Ext A B p) :
    W.View B (fun b => i (p b)) :=
  ⟨v.tendsto.comp e.tendsto, v.ext.trans e⟩

section Over

variable (W) {l : α → ℕ} (h : W.C.Small l)

/-- Push a public loop index. -/
def over : World (α × ℕ) (β × ℕ) where
  C := W.C.over l h
  D := W.D.over (fun b => l (W.p b)) (W.ext.small h)
  p b := (W.p b.1, b.2)
  ext := (W.ext.trans (Ext.over _)).of_over (Runs.index _)
    (W.D.eventually_over.mpr (Eventually.of_forall fun _ _ => id))
  tendsto := W.tendsto.comp (Ext.over h).tendsto

lemma extC : Ext W.C (W.over h).C Prod.fst := Ext.over h
lemma extD : Ext W.D (W.over h).D Prod.fst := Ext.over (W.ext.small h)

lemma runs_i : Runs .nc (W.over h).C Prod.snd := Runs.index h
lemma runs_iD : Runs .nc (W.over h).D Prod.snd := Runs.index (W.ext.small h)

lemma lt : ∀ᶠ a in (W.over h).C.l, a.2 < l a.1 :=
  (W.C.eventually_over (h := h)).mpr (Eventually.of_forall fun _ _ => id)

lemma ltD : ∀ᶠ a in (W.over h).D.l, a.2 < l (W.p a.1) :=
  (W.D.eventually_over (h := W.ext.small h)).mpr (Eventually.of_forall fun _ _ => id)

variable {W h} {j : γ → β × ℕ}

lemma View.parent (v : (W.over h).View A j) : W.View A (fun a => (j a).1) :=
  ⟨(W.extD h).tendsto.comp v.tendsto, (W.extC h).trans v.ext⟩

lemma View.index (v : (W.over h).View A j) : Runs .nc A (fun a => (j a).2) :=
  (W.runs_i h).lift v.ext

lemma View.of_over (v : (W.over h).View A j) (e : Ext W.D A (fun a => (j a).1)) :
    Ext (W.over h).D A j :=
  e.of_over (h := W.ext.small h) v.index (v.tendsto.eventually (W.ltD h))

end Over

section Budget
variable (K : Knobs)

/-- Operand rates. -/
abbrev slow := Mode.rate (K.lo 33000)

/-- Prediction rate. -/
abbrev fast := Mode.rate (K.lo 32800)

structure Budget : Prop where
  compile : K.lo 33000 ≤ K.lo 32995
  query : K.lo 33000 + K.lo 32900 ≤ K.lo 32800
  drain : K.lo 33000 + K.lo 32850 ≤ K.lo 32800
  length : K.lo 32970 ≤ K.lo 32950

lemma eventually_budget : ∀ᶠ K in hierarchy, Budget K := by
  have h : ∀ᶠ K in hierarchy, K.lo 33000 ≤ K.lo 32995 ∧
      K.lo 33000 + K.lo 32900 ≤ K.lo 32800 ∧
      K.lo 33000 + K.lo 32850 ≤ K.lo 32800 ∧ K.lo 32970 ≤ K.lo 32950 := by knobs
  exact h.mono fun _ ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩

variable {K}

lemma Budget.below (h : Budget K) : Below (slow K) (fast K) :=
  (le_add_of_nonneg_right (K.lo_pos _).le).trans h.query

lemma Budget.qLen_le (h : Budget K) (i : ℕ) : qLen K i ≤ drainLen K i :=
  Nat.pow_le_pow_right (by decide)
    (Nat.ceil_mono (mul_le_mul_of_nonneg_right h.length (Nat.cast_nonneg _)))

end Budget

variable {d : ℕ} {G : Alphabet d} (W) (E : Engine G) (K : Knobs)

/-- There is a maneuver. Plans live over the public context; predictions
over the private one. Length is bounded by the unit of cost `drainLen`
times a polynomial. -/
def Can (dom : β → Set (Pairs d ℂ)) (s t : β → State d) : Prop :=
  ∃ (plan : α → Plan d) (b : α → ℕ), W.C.Poly b ∧
    (∀ᶠ a in W.C.l, (plan a).length ≤ b a * drainLen K (W.C.n a)) ∧
    Index .nc W.C plan ∧
    Exec (fast K) W.D (fun i => fmt E K (W.n i)) (fun i => plan (W.p i)) dom s t

variable {W E K}

namespace Can
variable {dom dom' : β → Set (Pairs d ℂ)} {s t u v : β → State d} {plan : α → Plan d}

lemma of_short (index : Index .nc W.C plan)
    (len : ∀ᶠ a in W.C.l, (plan a).length ≤ drainLen K (W.C.n a))
    (exec : Exec (fast K) W.D (fun i => fmt E K (W.n i)) (fun i => plan (W.p i)) dom s t) :
    W.Can E K dom s t :=
  ⟨plan, _, .const 1, by simpa only [one_mul], index, exec⟩

lemma of_poly (index : Index .nc W.C plan) (len : W.C.Poly (fun a => (plan a).length))
    (exec : Exec (fast K) W.D (fun i => fmt E K (W.n i)) (fun i => plan (W.p i)) dom s t) :
    W.Can E K dom s t :=
  ⟨plan, _, len, .of_forall fun _ => Nat.le_mul_of_pos_right _ (drainLen_pos ..), index, exec⟩

lemma nil (hs : RunsState (fast K) W.D s)
    (ok : ∀ᶠ i in W.D.l, (s i).In (fmt E K (W.n i)) (dom i)) :
    W.Can E K dom s s :=
  of_poly (plan := fun _ => []) (by nc) (.const 0) (.nil hs ok)

lemma trans (h : W.Can E K dom s t) (h' : W.Can E K dom t u) :
    W.Can E K dom s u := by
  obtain ⟨p, b, hb, h₁, i, e⟩ := h
  obtain ⟨q, c, hc, h₂, j, f⟩ := h'
  refine ⟨_, _, hb.add hc, ?_, i.append j, e.append f⟩
  exact (h₁.and h₂).mono fun _ h => by
    rw [List.length_append, add_mul]
    exact Nat.add_le_add h.1 h.2

lemma rev (h : W.Can E K dom s t) : W.Can E K dom t s := by
  obtain ⟨p, b, hb, l, i, e⟩ := h
  exact ⟨_, _, hb, by simpa only [length_undo], index_undo i, e.rev⟩

lemma congr (h : W.Can E K dom s t) (he : ∀ᶠ i in W.D.l, s i = u i ∧ t i = v i) :
    W.Can E K dom u v := by
  obtain ⟨p, b, hb, l, i, e⟩ := h
  exact ⟨_, _, hb, l, i, e.congr (he.mono fun _ h => ⟨rfl, h⟩)⟩

lemma src (h : W.Can E K dom s t) (he : s =ᶠ[W.D.l] u) : W.Can E K dom u t :=
  h.congr (he.mono fun _ h => ⟨h, rfl⟩)

lemma dst (h : W.Can E K dom s t) (he : t =ᶠ[W.D.l] u) : W.Can E K dom s u :=
  h.congr (he.mono fun _ h => ⟨rfl, h⟩)

lemma mono (h : W.Can E K dom s t) (hd : ∀ᶠ i in W.D.l, dom' i ⊆ dom i) :
    W.Can E K dom' s t := by
  obtain ⟨p, b, hb, l, i, e⟩ := h
  exact ⟨_, _, hb, l, i, e.mono hd⟩

lemma frame (h : W.Can E K dom s t) {x} (hx : RunsLift (fast K) W.D x)
    (hm : ∀ᶠ i in W.D.l, Set.MapsTo (x i).f (dom' i) (dom i)) :
    W.Can E K dom' (fun i => (s i).frame (x i)) (fun i => (t i).frame (x i)) := by
  obtain ⟨p, b, hb, l, i, e⟩ := h
  exact ⟨_, _, hb, l, i, e.frame hx hm⟩

/-- Extract with a longer length, padded with idle operations.
May be one shorter than the given exponential, to reserve a gateway. -/
lemma pad (h : W.Can E K dom s t) {r : ℝ} (hr : K.lo 32950 < r)
    {len} (hl : Runs .nc W.C len)
    (bound : ∀ᶠ a in W.C.l, 2 ^ ⌈r * W.C.n a⌉₊ - 1 ≤ len a) :
    ∃ plan : α → Plan d,
      Index .nc W.C plan ∧ (∀ a, (plan a).length = len a) ∧
      Exec (fast K) W.D (fun i => fmt E K (W.n i)) (fun i => plan (W.p i)) dom s t := by
  obtain ⟨p, b, hb, l, i, e⟩ := h
  refine ⟨_, i.fit hl (Runs.const .skip), fun _ => length_fit ..,
    e.pad (hl.lift W.ext) (W.ext.tendsto.eventually (show ∀ᶠ a in W.C.l, (p a).length ≤ len a from ?_))⟩
  have rate := hb.size_polylog.rate.size_mul (rate_drainLen K)
  rw [zero_add] at rate
  filter_upwards [l, bound, rate.eventually_lt_mul W.tendsto hr] with a ha h₁ h₂
  exact ha.trans ((Nat.le_sub_one_of_lt
    (Nat.size_le.mp (Nat.cast_le.mp (h₂.le.trans (Nat.le_ceil _))))).trans h₁)

/-- A polynomial-length loop. Use one more public operand, the loop index;
construct a maneuver uniformly in that index. -/
lemma loop {l} (hl : Runs .nc W.C l) (pl : W.C.Poly l)
    (pos : ∀ᶠ a in W.C.l, 0 < l a)
    (x : β → ℕ → State d)
    (step : (W.over hl.small).Can E K (fun i => dom i.1)
      (fun i => x i.1 i.2) (fun i => x i.1 (i.2 + 1))) :
    W.Can E K dom (fun i => x i 0) (fun i => x i (l (W.p i))) := by
  let V := W.over hl.small
  obtain ⟨p, b, ⟨m, hm⟩, len, index, exec⟩ := step
  let k a := (W.C.n a + 2) ^ m * drainLen K (W.C.n a)
  have hk : Runs .nc W.C k := by unfold k; nc
  have he : ∀ᶠ a in V.C.l, (p a).length ≤ k a.1 :=
    (len.and hm).mono fun _ h => h.1.trans (Nat.mul_le_mul_right _ h.2)
  have hk' := hk.lift (W.extC hl.small)
  have index := index.fit hk' (Runs.const .skip)
  have exec := exec.pad (hk'.lift V.ext) (V.ext.tendsto.eventually he)
  let g a j := fit (k a) .skip (p (a, j))
  refine ⟨fun a => sweep (l a) (g a), _, pl.mul (IsPoly.base m), ?_, index_sweep hl hk ?_,
    .sweep_pos (g := fun i => g (W.p i)) (hl.lift W.ext) (hk.lift W.ext) x
      (W.ext.tendsto.eventually pos) ?_⟩
  · refine .of_forall fun a => ?_
    have hl : ∀ j < l a, (g a j).length = k a := fun _ _ => length_fit ..
    rw [length_sweep hl, mul_assoc]
  · intro γ A i e j hj lt
    exact ⟨.of_forall fun _ => length_fit .., index.lift (e.of_over (h := hl.small) hj lt)⟩
  · intro γ A i e j hj lt
    have res := exec.lift (e.of_over (h := W.ext.small hl.small) hj lt)
    exact ⟨.of_forall fun _ => length_fit .., res⟩

/-! ## Elementary maneuvers -/

/-- Ask for a bit, toggling onto a public address. The value is
recoverable provided we can read memory except at that address, and
the stacks. -/
lemma query (bgt : Budget K) (r : Reader E K)
    {t : α → ℕ} {l : α → Lens d} {m : β → ℕ} {a : β → Stacks d} {bit : β → Bool}
    (ht : Runs .nc W.C t) (hl : Runs .nc W.C l)
    (hm : Runs (slow K) W.D m) (ha : Runs (slow K) W.D a)
    (valid : ∀ᶠ i in W.D.l,
      ValidQ K (W.n i) (t (W.p i)) (l (W.p i)) (m i) (a i))
    (easy : ∀ {γ : Type} {A : Ctx γ} {i}, W.View A i →
      Runs .nc A (fun j => blank (t (W.p (i j))) (m (i j))) →
      Runs .nc A (fun j => a (i j)) →
      Runs (slow K) A (fun j => bit (i j))) :
    W.Can E K (fun i => box K (W.n i) (l (W.p i)))
      (fun i => ⟨m i, place K (W.n i) (l (W.p i)) (a i)⟩)
      (fun i => ⟨Rev.toggle (m i) (t (W.p i)) (bit i), place K (W.n i) (l (W.p i)) (a i)⟩) := by
  -- Give the bit algorithm access to the public data.
  obtain ⟨p, ret⟩ := r.compile (bit := bit) W.large.tendsto
    (W.C.small.pull W.ext.tendsto) valid (by
      intro C hn hf hin _ _ hb hs
      have hi : Tendsto id C.l W.D.l := hf ▸ tendsto_id
      have v : W.View C id :=
        ⟨hi, congrFun hn.symm, W.ext.tendsto.comp hi, hin⟩
      have le : Below (slow K) (.rate (K.lo 32995)) := bgt.compile
      exact le.runs (easy v hb hs))
  exact of_short (r.index W.largeC (.const p) Runs.inp ht hl)
    (.of_forall fun _ => (r.length ..).le.trans (bgt.qLen_le _))
    (r.exec bgt.query (K.lo_pos _).le W.large (.const p) W.ext.inp
      (ht.lift W.ext) (hl.lift W.ext) hm ha (valid.and ret))

lemma drain (bgt : Budget K) (r : Drainer E K)
    {h : α → ℕ} {g : α → Drivers d} {m : β → ℕ} {a : β → Stacks d}
    (hh : Runs .nc W.C h) (hg : Runs .nc W.C g)
    (hm : Runs (slow K) W.D m) (ha : Runs (slow K) W.D a)
    (ok : ∀ᶠ i in W.D.l, h (W.p i) ≤ W.n i ∧ (m i).size ≤ K.width (W.n i) / 2 ∧
      Fits (fun _ => h (W.p i)) (a i)) :
    W.Can E K (fun i => box K (W.n i) (fun _ => h (W.p i)))
      (fun i => ⟨m i, place K (W.n i) (fun _ => h (W.p i)) (a i)⟩)
      (fun i => ⟨m i, drained K (W.n i) (h (W.p i)) (a i) (g (W.p i))⟩) :=
  of_short (r.index W.largeC hh hg) (.of_forall fun _ => (r.length ..).le)
    (r.exec bgt.drain (K.lo_pos _).le W.large (hh.lift W.ext) (hg.lift W.ext) hm ha ok)

lemma mint {R : ℕ} (ready : Ready E K) (r : CC.Mint d R)
    {s : α → Shape d} {neg : α → Bool} {depth : α → ℕ} {en : α → Rev.Wire}
    {m : β → ℕ}
    (hs : Runs .nc W.C s) (hn : Runs .nc W.C neg) (hd : Runs .nc W.C depth)
    (he : Runs .nc W.C en) (hm : Runs (fast K) W.D m)
    (ok : ∀ᶠ i in W.D.l,
      let j := W.p i
      let f := fmt E K (W.n i)
      (en j).Fits f.width ∧ (m i).size ≤ f.width ∧
      depth j ≤ R * f.shift ∧
      ((en j).read (m i) → (s j).degree < 2 → 6 * f.shift ≤ depth j)) :
    W.Can E K (fun i => {z | ‖z‖ ≤ (fmt E K (W.n i)).unit ^ 3})
      (fun i => ⟨m i, 1⟩)
      (fun i =>
        let j := W.p i
        ⟨m i, (s j).lift (if (en j).read (m i) then CC.coin (neg j) (depth j) else 0)⟩) := by
  have hshift : W.C.Poly (fun j => (fmt E K (W.C.n j)).shift) :=
    (rate_shift E K).poly
  have start := W.large.eventually
    (ready.tendsto_shift.eventually (eventually_ge_atTop r.start))
  refine of_poly (r.index ?_ hshift hs hn hd he) ?_
    (r.exec (runs_fmt E K W.large.runs) (W.ext.poly hshift)
      (hs.lift W.ext) (hn.lift W.ext) (hd.lift W.ext) (he.lift W.ext) hm (start.and ok))
  · nc
  · simp only [r.length]
    exact (IsPoly.const _).mul (hshift.add (.const 1))

lemma single {o : α → Token d} (ho : Runs .nc W.C o)
    (hs : RunsState (fast K) W.D s) (ht : RunsState (fast K) W.D t)
    {w} (hw : Runs (fast K) W.D w)
    (ok : ∀ᶠ i in W.D.l, (s i).mem.size ≤ K.width (W.n i) ∧
      Step (fmt E K (W.n i)) (o (W.p i)) (dom i) (s i) (t i) (w i)) :
    W.Can E K dom s t :=
  of_poly (plan := fun a => [o a]) (by nc) (.const 1) (.single hs ht hw ok)

end Can
end World
end OAI.MathematicalPhysics.NewtonianGravity.Three.CD
