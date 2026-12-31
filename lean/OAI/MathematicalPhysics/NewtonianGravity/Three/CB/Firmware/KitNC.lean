module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Firmware.Kit
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NC
public import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonRate

/-!
# Specialization and computations for the digital kit

* Computing the panel, bits of packet fields, canonical tape words, times.
* Given a universal machine `M`, for any NC schedule of panels (not even
  necessarily expressed via tokens), specialize the firmware. This gives
  `Engine.Specializes`.
* Elementary bounds on duration.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Firmware

open NC Rev Filter

variable {d : ℕ} {A : Alphabet d}

instance : Encode (Piece A) := .finite

@[expose] def tuple (p : Panel A) := (p.setting, p.choice, p.target, p.safe, p.x, p.y)

instance : Encode (Panel A) := .via tuple

universe u
variable {α : Type u} {C : Ctx α} {m : Mode}

private theorem mk {s c t b x y}
    (hs : Runs m C s) (hc : Runs m C c) (ht : Runs m C t)
    (hb : Runs m C b) (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => (⟨s a, c a, t a, b a, x a, y a⟩ : Panel A)) :=
  hs.pair (hc.pair (ht.pair (hb.pair (hx.pair hy))))

variable {p : α → Panel A}

private theorem runs_tuple (h : Runs m C p) : Runs m C (fun a => tuple (p a)) := h

private theorem runs_wire (h : Runs m C p) (s : Socket) :
    Runs m C (fun a => (p a).wire s) := by
  have g := (runs_tuple h).snd.snd
  cases s with
  | target => exact g.fst
  | x => exact g.snd.snd.fst
  | y => exact g.snd.snd.snd

private theorem mask_eq (w : Wire) (i : ℕ) : (mask w).testBit i = decide (w = .bit i) := by
  cases w <;> simp [mask, Nat.testBit_two_pow]

/-- Random access; the mask itself need not be small. -/
private theorem data_bit (h : Runs m C p)
    (f : Field A) {i : α → ℕ} (hi : Runs m C i) :
    Runs m C (fun a => ((p a).data f).testBit (i a)) := by
  have t := runs_tuple h
  cases f with
  | setting k =>
    cases k
    · exact t.fst.fst.testBit hi
    · exact t.fst.snd.fst.testBit hi
    · exact t.fst.snd.snd.testBit hi
  | choice c => exact (t.snd.fst.eq (.const c)).decide.bool_toNat.testBit hi
  | safe => exact t.snd.snd.snd.fst.bool_toNat.testBit hi
  | mask s =>
    simp only [Panel.data, mask_eq]
    exact ((runs_wire h s).eq (Wire.runs_bit hi)).decide
  | bypass s => exact (Wire.runs_read (runs_wire h s) (.const 0)).bool_toNat.testBit hi

variable {f : α → Format} {r : α → ℕ}

private theorem runs_count (hf : Runs m C f) (hr : Runs m C r)
    {v : α → Pulse d} (hv : Runs m C v) :
    Runs m C (fun a => pulseCount (f a) (r a) (v a)) := by
  refine hv.finite_bind (g := fun a => pulseCount (f a) (r a)) ?_
  intro i
  cases i with
  | move => exact (Runs.const 2).mul (Format.runs_shift hf)
  | mix => exact hr
  | _ => exact .const 0

private theorem gate (A : Alphabet d) {g : α → Gate} (hg : Runs m C g) :
    Runs m C (fun a => ordinary A (f a) (r a) (.gate (g a))) :=
  let t := Wire.runs_bit (Gate.runs_target hg)
  let x := Gate.runs_x hg
  let y := Gate.runs_y hg
  mk (.const _) (.const _) t ((x.bne t).bool_and (y.bne t)) x y

private theorem pulse (A : Alphabet d) (hf : Runs m C f) (hr : Runs m C r)
    {v s w} (hv : Runs m C v) (hs : Runs m C s) (hw : Runs m C w) :
    Runs m C (fun a => ordinary A (f a) (r a) (.pulse (v a) (s a) (w a))) :=
  let h := runs_count hf hr hv
  mk ((Runs.const 0).pair (h.pair h))
    ((hv.pair hs).finite (fun q => (.inl (.pulse q.1 q.2) : Medium A)))
    (.const _) (.const _) hw (.const _)

private theorem read (A : Alphabet d) {x j b t w}
    (hx : Runs m C x) (hj : Runs m C j) (hb : Runs m C b) (ht : Runs m C t)
    (hw : Runs m C w) :
    Runs m C (fun a => ordinary A (f a) (r a) (.read (x a) (j a) (b a) (t a) (w a))) :=
  let k : Runs m C (fun a => bandBit A (b a)) := hb.minNat (.const A.bands)
  mk ((Runs.const 0).pair (hj.pair hj))
    ((hx.pair k).finite (fun q => (.inl (.read q.1 q.2) : Medium A)))
    (Wire.runs_bit ht) (hw.bne (Wire.runs_bit ht)) hw (.const _)

private theorem runs_ordinary (A : Alphabet d) (hf : Runs m C f) (hr : Runs m C r)
    {t} (ht : Runs m C t) :
    Runs m C (fun a => ordinary A (f a) (r a) (t a)) := by
  apply Token.runs_cases ht
  · intro _ _ _ _ h
    exact (Runs.const (ordinary A default 0 .skip)).congr (h.mono fun _ ha => by rw [ha]; rfl)
  · intro _ _ q _ _ hg h
    exact (gate (f := f ∘ q) (r := r ∘ q) A hg).congr
      (h.mono fun _ ha => by rw [ha]; rfl)
  · intro _ _ _ e _ _ _ hv hs hw h
    exact (pulse A (hf.lift e) (hr.lift e) hv hs hw).congr
      (h.mono fun _ ha => by rw [ha])
  · intro _ _ q _ _ _ _ _ _ hx hj hb ht hw h
    exact (read (f := f ∘ q) (r := r ∘ q) A hx hj hb ht hw).congr
      (h.mono fun _ ha => by rw [ha]; rfl)

@[nc] theorem runs_gateway (hr : Runs m C r) {g : α → Gateway A} (hg : Runs m C g) :
    Runs m C (fun a => gateway (r a) (g a)) :=
  let k := Gateway.runs_mag hg
  let s := Gateway.runs_slide hg
  let l := Gateway.runs_label hg
  mk ((k.sub hr).pair ((k.sub s).pair s)) l.inr
    (l.finite (fun i => if (A.slide i).isSome then Wire.bit 1 else Wire.const false))
    (.const _) (.const _) (.const _)

@[nc] theorem runs_panel (hf : Runs m C f) (hr : Runs m C r)
    {t : α → Op A} (ht : Runs m C t) :
    Runs m C (fun a => panel (f a) (r a) (t a)) := by
  apply ht.sum_cases
  · intro _ _ _ e _ ht h
    exact (runs_ordinary A (hf.lift e) (hr.lift e) ht).congr
      (h.mono fun _ ha => by rw [ha]; rfl)
  · intro _ _ _ e _ hg h
    exact (runs_gateway (hr.lift e) hg).congr
      (h.mono fun _ ha => by rw [ha]; rfl)

/-! ## Tape words -/

open Dig

variable {b : α → Boot} {c : α → Clock} {x : α → ℕ}

/-- We know how to compute all entries of a finite table. This is enough for
the computed table to be used as a parameter. No encoding of tables needed. -/
private theorem table {ι β γ : Type} [Finite ι] [Finite β] [Encode β] [Encode γ]
    (y : α → (ι → β) → γ) {z : α → ι → β}
    (hy : ∀ t, Runs m C (fun a => y a t)) (hz : ∀ i, Runs m C (fun a => z a i)) :
    Runs m C (fun a => y a (z a)) := by
  have hp (t : ι → β) : Runs m C (fun a => z a = t) :=
    (Runs.finite_exists (fun i => (hz i).ne (.const (t i)))).not.iff_congr
      (Eventually.of_forall (fun a => by simp [funext_iff]))
  exact Runs.cover hp (Eventually.of_forall (fun _ => ⟨_, rfl⟩))
    (fun t => ((hy t).on _).congr
      (C.mem_on.mono (fun a ha => congrArg (y a) (Eq.symm ha))))

private abbrev CellTuple :=
  ((Bool × Bool) × (Bool × Bool)) × ((Bool × Bool) × Bool)

private def cell (b : Boot) (c : Clock) (x : ℕ) (j : Fin b.width) : CellTuple :=
  mainTrack.cells (header b c x) j

private theorem to_cell {w y : α → ℕ} {j : ∀ a, Fin (w a)}
    (h : Runs m C (fun a => (y a).testBit (j a))) :
    Runs m C (fun a => (BitVec.ofNat (w a) (y a)).getLsbD (j a)) :=
  h.congr (Eventually.of_forall (fun a => by
    rw [BitVec.getLsbD_ofNat, decide_eq_true (j a).isLt, Bool.true_and]))

private theorem runs_cell (hb : Runs m C b) (hc : Runs m C c) (hx : Runs m C x)
    {j : ∀ a, Fin (b a).width} (hj : Runs m C (fun a => (j a).val)) :
    Runs m C (fun a => cell (b a) (c a) (x a) (j a)) :=
  let hn := to_cell ((Boot.runs_n hb).testBit hj)
  let hw := to_cell ((Boot.runs_width hb).testBit hj)
  let hd := to_cell ((Boot.runs_data hb).testBit hj)
  let hp := to_cell ((Boot.runs_prog hb).testBit hj)
  let ht := (Clock.runs_lane hc).pair (to_cell ((Clock.runs_idx hc).testBit hj))
  let h := ((hn.pair hw).pair (hd.pair hp)).pair (ht.pair (to_cell (hx.testBit hj)))
  h

private theorem runs_word {w : α → ℕ} {k : ℕ}
    (hw : Runs m C w) (hp : C.Poly w) (t : ∀ a, Fin (w a) → Ink k)
    (ht : ∀ {δ : Type u} {D : Ctx δ} {p}, Ext C D p →
      ∀ j : ∀ a, Fin (w (p a)), Runs .nc D (fun a => (j a).val) → Runs m D (fun a => t (p a) (j a))) :
    Runs m C (fun a => word (t a)) := by
  have bp : Runs m C (fun a => (blanks (w a) : List (Glyph k))) :=
    (hw.sub (.const 1)).replicate (hp.mono (Eventually.of_forall (fun _ => Nat.sub_le ..)))
      (.const _)
  unfold word
  refine Runs.append (.append (.append (.append (.const _) bp) ?_) bp) (.const _)
  refine hw.ofFn hp ?_
  intro _ _ _ e j hj
  exact (ht e j hj).inr

theorem runs_head (k : ℕ) (hb : Runs m C b) (hc : Runs m C c) (hx : Runs m C x)
    (hw : C.Poly (fun a => (b a).width)) :
    Runs m C (fun a => word (head k (b a) (c a) (x a))) := by
  refine runs_word (Boot.runs_width hb) hw _ ?_
  intro _ _ _ e j hj
  exact (runs_cell (hb.lift e) (hc.lift e) (hx.lift e) hj.up).finite (ink k)

private theorem runs_stage_cell (k : ℕ)
    (hb : Runs m C b) (hc : Runs m C c) (hp : Runs m C p) (hx : Runs m C x)
    {j : ∀ a, Fin (b a).width} (hj : Runs m C (fun a => (j a).val)) :
    Runs m C (fun a => stage k (b a) (c a) (p a) (x a) (j a)) :=
  table (fun a (t : Field A → Bool) => ink k (cell (b a) (c a) (x a) (j a), t))
    (z := fun a f => ((p a).packet (b a).width f).getLsbD (j a))
    (fun t => (runs_cell hb hc hx hj).finite (fun z => ink k (z, t)))
    (fun f => to_cell (data_bit hp f hj))

theorem runs_stage (k : ℕ)
    (hb : Runs m C b) (hc : Runs m C c) (hp : Runs m C p) (hx : Runs m C x)
    (hw : C.Poly (fun a => (b a).width)) :
    Runs m C (fun a => word (stage k (b a) (c a) (p a) (x a))) := by
  refine runs_word (Boot.runs_width hb) hw _ ?_
  intro _ _ _ e j hj
  exact runs_stage_cell k (hb.lift e) (hc.lift e) (hp.lift e) (hx.lift e) hj.up

/-! ## Specialization -/

private def test (p : Panel A) (w i : ℕ) :=
  decide (∃ f : Field A, slot f = i / w ∧ (p.data f).testBit (i % w))

private def size (A : Alphabet d) (w : ℕ) :=
  Fintype.card (Field A) * w

private def answer (p : Panel A) (w : ℕ) := bits (size A w) (test p w)

private theorem addr_lt (f : Field A) {j w} (hj : j < w) :
    slot f * w + j < size A w :=
  (Nat.add_lt_add_left hj _).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (number A f).isLt)

private theorem answer_bit (p : Panel A) (f : Field A) {j w} (hj : j < w) :
    (answer p w).testBit (slot f * w + j) = (p.data f).testBit j := by
  rw [answer, testBit_bits, ite_eq_left (addr_lt f hj), test]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have he : ∀ x : Field A, slot x = slot f ↔ x = f := fun _ =>
    (Fin.val_injective.comp (number A).injective).eq_iff
  have hw : 0 < w := Nat.zero_le j |>.trans_lt hj
  rw [Nat.mul_comm (slot f)]
  simp only [Nat.mul_add_div hw, Nat.mul_add_mod, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj, Nat.add_zero, he]
  exact ⟨by rintro ⟨x, rfl, h⟩; exact h, fun h => ⟨f, rfl, h⟩⟩

private theorem runs_test {w i : α → ℕ}
    (hp : Runs m C p) (hw : Runs m C w) (hi : Runs m C i) :
    Runs m C (fun a => test (p a) (w a) (i a)) := by
  unfold test
  apply Runs.decide
  exact Runs.finite_exists (fun f =>
    ((Runs.const (slot f)).eq (hi.div hw)).and
      ((data_bit hp f (hi.mod hw)).eq (.const true)))

private theorem poly_size (A : Alphabet d) {w : α → ℕ} (h : C.Poly w) :
    C.Poly (fun a => size A (w a)) :=
  (IsPoly.const _).mul h

private theorem runs_answer (hp : Runs m C p) {w : α → ℕ}
    (hw : Runs m C w) (h : C.Poly w) :
    Runs m C (fun a => answer (p a) (w a)) := by
  unfold answer
  refine Runs.bits ((Runs.const _).mul hw) (poly_size _ h) ?_
  intro _ _ _ e _ hi _
  exact runs_test (hp.lift e) (hw.lift e) hi.up

private theorem rate_zero_le {l : Filter α} {n s : α → ℕ}
    (hs : RateBound l n 0 s) (hn : Tendsto n l atTop) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ a in l, (s a : ℝ) ≤ v * n a := by
  obtain ⟨k, hk⟩ := hs _ (half_pos hv)
  obtain ⟨t, ht⟩ := exists_nat_ge (k / (v / 2))
  filter_upwards [hk, hn.eventually (eventually_ge_atTop t)] with a ha ht'
  rw [zero_add] at ha
  have h := (div_le_iff₀' (half_pos hv)).mp (ht.trans (Nat.cast_le.mpr ht'))
  refine ha.trans ((add_le_add (le_refl _) h).trans ?_)
  rw [← add_mul, add_halves]

theorem specialize {M : Machine} {K} (u : M.Universal K) (hn : Tendsto C.n C.l atTop)
    (hi : ∀ᶠ a in C.l, (b a).n = C.n a ∧ C.inp a = code (b a, c a))
    (hw : C.Poly (fun a => (b a).width))
    (hl : ∃ ν : ℝ, 0 < ν ∧ ∀ᶠ a in C.l, ν * C.n a ≤ ((b a).width : ℝ))
    (hp : Runs .nc C p) :
    ∃ prog : ℕ, ∀ᶠ a in C.l, (b a).prog = prog → Decodes M (b a) (c a) (p a) := by
  have h : Runs .nc C (fun a => (b a, c a)) :=
    Runs.of_encode (Runs.inp.congr (hi.mono (fun _ ha => ha.2)))
  have ans := (runs_answer hp (Boot.runs_width h.fst) hw).up (m := .rate 0)
  obtain ⟨prog, _, s, hs, good⟩ := ans.universal_pad u (poly_size A hw)
  rw [max_self, mul_zero] at hs
  obtain ⟨ν, hv, hl⟩ := hl
  refine ⟨prog, ?_⟩
  filter_upwards [hi, hl, rate_zero_le hs hn hv, good] with a ha hl hs good
  intro he i j hj
  have halt := good _ (addr_lt i hj)
  rw [code_nat, ha.2, answer_bit _ i hj] at halt
  rw [ha.1, he]
  exact halt.mono (Nat.cast_le.mp (hs.trans hl)) (Set.subset_univ _)

/-! ## Duration functions -/

structure Cost (f : ℕ → ℕ) : Prop where
  bound : ∃ k : ℕ, ∀ w, f w ≤ 2 ^ (k * (w + 1))
  runs : ∀ {β : Type} {D : Ctx β} {μ w}, Runs μ D w → D.Poly w →
    Runs μ D (fun a => f (w a))

namespace Cost

theorem const (n) : Cost (fun _ => n) :=
  ⟨⟨n, fun _ => Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))⟩,
    fun _ _ => .const _⟩

private theorem base (n : ℕ) : 2 ^ n ≤ 2 ^ (1 * (n + 1)) :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem width : Cost id :=
  ⟨⟨1, fun _ => Nat.lt_two_pow_self.le.trans (base _)⟩, fun h _ => h⟩

theorem exp : Cost (fun n => 2 ^ n) :=
  ⟨⟨1, base⟩, fun h hp => h.two_pow hp⟩

section

variable {s t : ℕ → ℕ}

theorem mul (h : Cost s) (g : Cost t) : Cost (fun n => s n * t n) where
  bound := by
    obtain ⟨i, hi⟩ := h.bound
    obtain ⟨j, hj⟩ := g.bound
    refine ⟨i + j, fun n => ?_⟩
    rw [Nat.add_mul, Nat.pow_add]
    exact Nat.mul_le_mul (hi n) (hj n)
  runs := fun r p => (h.runs r p).mul (g.runs r p)

theorem add (h : Cost s) (g : Cost t) : Cost (fun n => s n + t n) where
  bound := by
    obtain ⟨i, hi⟩ := h.bound
    obtain ⟨j, hj⟩ := g.bound
    let k := max i j
    refine ⟨k + 1, fun n => ?_⟩
    have p (v) (hv : v ≤ k) : 2 ^ (v * (n + 1)) ≤ 2 ^ (k * (n + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hv)
    refine (Nat.add_le_add ((hi n).trans (p _ (le_max_left ..)))
      ((hj n).trans (p _ (le_max_right ..)))).trans ?_
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega)
  runs := fun r p => (h.runs r p).add (g.runs r p)

theorem sub (h : Cost s) (g : Cost t) : Cost (fun n => s n - t n) where
  bound := by
    obtain ⟨i, hi⟩ := h.bound
    exact ⟨i, fun n => (Nat.sub_le ..).trans (hi n)⟩
  runs := fun r p => (h.runs r p).sub (g.runs r p)

theorem pow (h : Cost s) (n : ℕ) : Cost (fun w => s w ^ n) := by
  induction n with
  | zero => simp only [Nat.pow_zero]; exact const 1
  | succ n ih => simp only [Nat.pow_succ]; exact ih.mul h

end

theorem tape : Cost len :=
  let h := width.sub (.const 1)
  (((h.add (.const 1)).add width).add h).add (.const 1)

private theorem span : Cost Source.span :=
  (const 8).mul tape

private theorem iter {s} (h : Cost s) :
    Cost (fun n => Source.span n + ((Source.span n + 1 + Source.span n) * s n) +
      Source.span n) :=
  (span.add (((span.add (.const 1)).add span).mul h)).add span

theorem scaler : Cost hum := iter exp

private theorem duration {s} (h : Cost s) : Cost (Tour.duration s) :=
  let g := span.add (iter (h.mul h))
  (g.add span).add g

private theorem decode (M : Machine) (ι : Type) : Cost (Decode.time M ι) :=
  let p := exp.mul exp
  duration ((p.mul ((const (Nat.card (Option M.PC))).mul
    ((exp.pow (Nat.card M.Reg)).mul p))).pow (Nat.card ι))

theorem service (A : Alphabet d) (M : Machine) : Cost (work A M) :=
  (span.add (decode M (Field A))).add span

end Cost

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Firmware
