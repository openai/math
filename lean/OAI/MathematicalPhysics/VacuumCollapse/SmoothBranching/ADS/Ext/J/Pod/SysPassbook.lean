module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.SysWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cold

/-!
# Regularity and symmetry of the bills

ADS jbelt + janchor. Operations on tallies of readings
of the prescribed-amplitude system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate

variable [Zoom] {σ : Type} [Finite σ] {b : Book} {cap : ℕ}

theorem waves_count (b : Book) (σ : Type) (m : Ink b.Wave) (w : Weight) [DecidableEq Weight] :
    waves (σ := σ) b m (.inl (.wave w)) =
      (m.map (fun a => b.weight a.2)).count w := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    rw [← Multiset.singleton_add, waves_add, waves_singleton, Pi.add_apply,
      ih, Multiset.map_add, Multiset.count_add, Multiset.map_singleton]
    simp [Degree.ofToken, MI.basis, Multiset.count_singleton]

omit [Finite σ] in
theorem lifts_waves (hw : Lifts b.weight) : Lifts (waves (σ := σ) b) := by
  classical
  refine .pi fun i => ?_
  by_cases h : ∃ w, i = .inl (.wave w)
  · obtain ⟨w, rfl⟩ := h
    simp only [waves_count]
    refine (LiftsOn.id.ms_map ?_).count (.const _)
    exact hw.comp (.snd (.snd .id)) (fun _ _ => Set.mem_univ _)
  · exact (LiftsOn.const _).congr (fun m _ => (waves_support _ _ (not_exists.mp h)).symm)

variable {A R : Type} [Reps A R] {U : Set A}

/-- Joint lifting of a family known to lift one degree at a time.
Requires a bounded degree input. -/
theorem cellwise_eval
    {u : A → Degree σ} (hu : LiftsOn u U)
    (bound : ∀ x ∈ U, (u x).size ≤ cap)
    {f : Degree σ → A → KC}
    (hf : ∀ d, d.size ≤ cap → LiftsOn (f d) U) :
    LiftsOn (fun x => f (u x) x) U := by
  classical
  have hl : LiftsOn (fun x => ∑ d ∈ MI.cap cap, if u x = d then f d x else 0) U :=
    .sum fun d hd => (hu.eq (.const _)).if_then_else (hf _ (MI.mem_cap.mp hd)) (.const _)
  exact hl.congr fun x hx => by simp [bound x hx]

/-- Reindex a settlement when its nonzero contributions have been
located on a set of special rows. -/
theorem settle_rows [GenericTheory] {μ : MeasureZ A} [μ.Finite] (hm : μ.Counts)
    {f : Degree σ → Ink b.Wave → KC} (hf : Cellwise b cap f)
    {d : A → Degree σ} (hd : LiftsOn d μ.set) (bound : ∀ x ∈ μ.set, (d x).size ≤ cap)
    {m : A → Ink b.Wave} (hl : LiftsOn m μ.set) (len : ∀ x ∈ μ.set, (m x).card ≤ cap)
    (inj : μ.set.InjOn (fun x => (d x, m x)))
    (rows : ∀ i, i.size ≤ cap → ∀ j, j.card ≤ cap → f i j ≠ 0 →
      ∃ x ∈ μ.set, d x = i ∧ m x = j) :
    settle b cap f = ∫ᶻ x, f (d x) (m x) ∂μ := by
  classical
  let F x i j := if d x = i ∧ m x = j then f i j else 0
  calc
    _ = settle b cap (fun i j => ∫ᶻ x, F x i j ∂μ) := by
      refine settle_congr fun i hi j hj => ?_
      by_cases h : f i j = 0
      · simp only [F, h, ite_self, integralZ_zero]
      obtain ⟨x, hx, rfl, rfl⟩ := rows _ hi _ hj h
      exact ((hm.single hx (fun _ hy e =>
        ite_eq_right (fun s => e (inj hy hx (Prod.ext s.1 s.2))))).trans
          (ite_eq_left ⟨rfl,rfl⟩)).symm
    _ = ∫ᶻ x, settle b cap (F x) ∂μ := by
      refine (integralZ_settle (fun i hi => ?_)).symm
      refine .if_then_else (.and ?_ ?_) ((hf _ hi).comp (.snd .id) (fun _ h => h.2)) (.const _)
      · exact (hd.comp (.fst .id) (fun _ h => h.1)).eq (.const _)
      · exact (hl.comp (.fst .id) (fun _ h => h.1)).eq (.snd .id)
    _ = _ := integralZ_congr fun x hx =>
      (settle_single (f := F x) (bound _ hx) (len _ hx)
        (fun _ _ _ _ h => ite_eq_right (fun s => h ⟨s.1.symm, s.2.symm⟩))).trans (ite_eq_left ⟨rfl,rfl⟩)

variable [Request] [Design] [Forecast] {s : Stage}

namespace Bill

/-- Regularity and reading restrictions. -/
structure Smooth (s : Stage) (P : Bill b) : Prop where
  jump (i) : Soft.Pad s.bandN (P.jump i)
  free (i) : Soft.keep s i (P.jump i) = P.jump i
  pay (i a) : P.pay i a ≠ 0 → i.1 = 0
  ww (i l) : Rot s b l → P.ww i l ≠ 0 → i.1 = 0
  lifts_jump : Lifts (Function.uncurry P.jump)
  lifts_pay : Lifts (Function.uncurry P.pay)
  lifts_ww (l) : Rot s b l → Lifts (fun i => P.ww i l)
  lifts_wws (l : b.Wave → b.Wave → K) : Lifts (Function.uncurry l) →
    (∀ j, Rot s b (l j)) →
    Lifts (fun z : Beat × b.Wave => P.ww z.1 (l z.2))

structure Real (s : Stage) (P : Bill b) : Prop where
  jump (i) : P.jump (-i) = Soft.conjR (P.jump i)
  pay (i a) : P.pay (-i) (-a.1,a.2) = conj (P.pay i a)
  ww (i l) : Rot s b l → P.ww (-i) l = conj (P.ww i l)

structure Reversible (s : Stage) (P : Bill b) : Prop where
  jump (i) : P.jump (-i) = Soft.revR (P.jump i)
  pay (i a) : P.pay (-i) (-a.1,a.2) = P.pay i a
  ww (i l) : Rot s b l → P.ww (-i) l = P.ww i l

@[expose] def Band (s : Stage) (w : ℝ) (P : Bill b) : Prop :=
  ∀ i k, k.Allowed s → P i k ≠ 0 → s.Allows w i

end Bill

namespace Tree

variable {T : Tree σ b} {w : ℝ} {r : Row b}

/-- Basic tally context. -/
structure Ticket (s : Stage) (r : Row b) (w : ℝ)
    (T : Tree σ b) (cap : ℕ) : Prop where
  stage : s.Valid
  book : b.Valid s
  harvest (d) : d.size ≤ cap → T.Harvest s r w d

omit [Finite σ] in
theorem Harvest.lifts_read {d} (h : T.Harvest s r w d)
    {p : Path b} (hp : p.Allowed s) :
    Lifts (fun z : Ink b.Wave × Beat => T.read d z.1 z.2 p) := by
  cases p with
  | jump a => exact h.lifts_jump.comp (.pair (.fst .id) (.pair (.snd .id) (.const _))) (fun _ _ => Set.mem_univ _)
  | pay a => exact h.lifts_pay.comp (.pair (.fst .id) (.pair (.snd .id) (.const _))) (fun _ _ => Set.mem_univ _)
  | ww l => exact h.lifts_ww _ hp

namespace Ticket

variable (h : T.Ticket s r w cap) {f : Degree σ → Ink b.Wave → KC}

include h in
theorem nonzero {i : Beat} {p : Path b} (hp : p.Allowed s)
    (ne : T.tally cap f i p ≠ 0) :
    ∃ d, d.size ≤ cap ∧ ∃ m, f d m ≠ 0 ∧ T.read d m (i - b.cue m) p ≠ 0 ∧
      Fruit s r w d m (i - b.cue m) := by
  by_contra! g
  refine ne ((settle_congr (fun d hd m _ => ?_)).trans (settle_zero _ _))
  rw [mul_eq_zero]
  exact or_iff_not_imp_left.mpr fun hf => not_not.mp fun hne =>
    g d hd m hf hne ((h.harvest d hd).support m _ p hp hne)

include h in
theorem band {w' : ℝ}
    (lift : ∀ d, d.size ≤ cap → ∀ m, f d m ≠ 0 → ∀ i,
      Fruit s r w d m i → s.Allows w' (tone b m i)) :
    Bill.Band s w' (T.tally cap f) := by
  intro i p hp hn
  obtain ⟨d,hd,m,n,_,u⟩ := h.nonzero hp hn
  simpa [tone, add_comm] using lift _ hd _ n _ u

variable (hf : Cellwise b cap f)
include h hf

theorem cellwise (i : Beat) {p : Path b} (hp : p.Allowed s) :
    Cellwise b cap (fun d m => f d m * T.read d m (i - b.cue m) p) :=
  cellwise_tally h.book h.stage hf i
    (fun d hd => ((h.harvest d hd).lifts_read hp).mono (Set.subset_univ _))

variable [GenericTheory]

theorem price (i : Beat) {p : Path b} (hp : p.Allowed s) {q : ℝ}
    (fee : ∀ d, d.size ≤ cap → ∀ m, f d m ≠ 0 →
      T.read d m (i - b.cue m) p ≠ 0 → Fruit s r w d m (i - b.cue m) →
      Price (q + m.card * s.volume) (f d m * T.read d m (i - b.cue m) p)) :
    Price q (T.tally cap f i p) := by
  refine price_settle h.book.toStructural (h.cellwise hf i hp) (fun d hd m _ => ?_)
  by_cases n : f d m = 0
  · rw [n, zero_mul]
    exact Price.zero
  by_cases g : T.read d m (i - b.cue m) p = 0
  · rw [g, mul_zero]
    exact Price.zero
  exact fee d hd m n g ((h.harvest d hd).support m _ p hp g)

private theorem lifted {path : A → Path b}
    (g : ∀ d, d.size ≤ cap →
      Lifts (fun z : Ink b.Wave × Beat × A => T.read d z.1 z.2.1 (path z.2.2))) :
    Lifts (fun z : Beat × A => T.tally cap f z.1 (path z.2)) := by
  apply liftsOn_settle
  intro d hd
  refine ((hf d hd).comp (.snd .id) (fun _ hx => hx.2)).mul ?_
  refine (g d hd).comp (.pair (.snd .id) (.pair ?_ (.snd (.fst .id)))) (fun _ _ => Set.mem_univ _)
  exact (.sub (.fst (.fst .id)) ((h.book.lifts_cue h.stage).comp (.snd .id) (fun _ _ => Set.mem_univ _)))

theorem smooth : Bill.Smooth s (T.tally cap f) := by
  have lj := h.lifted hf (path := Path.jump) fun d hd => (h.harvest d hd).lifts_jump
  refine ⟨?_, ?_, ?_, ?_, lj,
    h.lifted hf (path := Path.pay) (fun d hd => (h.harvest d hd).lifts_pay), ?_, ?_⟩
  · intro i
    refine ⟨lj.comp (f := fun a => (i,a)) (.pair (.const i) .id) (fun _ _ => Set.mem_univ _), fun a n => ?_⟩
    obtain ⟨d,hd,m,_,ne,_⟩ := h.nonzero (i := i) (f := f) (p := .jump a) trivial n
    exact ((h.harvest d hd).jump m _).freq a ne
  · intro i
    funext a
    unfold Soft.keep Soft.mask
    split
    · rfl
    rename_i na
    symm
    refine not_not.mp fun n => ?_
    obtain ⟨d,hd,m,_,ne,_⟩ := h.nonzero (i := i) (f := f) (p := .jump a) trivial n
    have v := congrFun ((h.harvest d hd).free m (i - b.cue m)) a
    rw [show tone b m (i - b.cue m) = i by simp [tone, add_comm]] at v
    exact ne (v.symm.trans (ite_eq_right na))
  · intro i a n
    obtain ⟨d,hd,m,_,ne,_⟩ := h.nonzero (i := i) (f := f) (p := .pay a) trivial n
    simpa [tone, add_comm] using ((h.harvest d hd).pay _ _ _ ne).2
  · intro i l hl n
    obtain ⟨d,hd,m,_,ne,_⟩ := h.nonzero (i := i) (f := f) (p := .ww l) hl n
    simpa [tone, add_comm] using (h.harvest d hd).ww _ _ _ hl ne
  · intro l hl
    refine (h.lifted hf (path := fun _ : Beat => .ww l) (fun d hd => ?_)).comp (f := fun x => (x,x))
      (.pair .id .id) (fun _ _ => Set.mem_univ _)
    exact ((h.harvest d hd).lifts_ww l hl).comp
      (f := fun z : _ × _ × Beat => (z.1,z.2.1)) (.pair (.fst .id) (.fst (.snd .id)))
      (fun _ _ => Set.mem_univ _)
  · intro l hl g
    exact h.lifted hf (path := fun i => .ww (l i))
      (fun d hd => (h.harvest d hd).lifts_wws l hl g)

omit h hf [Request] [Design] [Forecast] in
theorem settle_twist (g : Degree σ → Ink b.Wave → KC) (hg : Cellwise b cap g)
    (e : Degree σ → Degree σ) (perm : Function.Involutive e) (size : ∀ d, (e d).size = d.size) :
    settle b cap (fun d m => g (e d) m.flip) = settle b cap g := by
  refine Finset.sum_bij' (fun d _ => e d) (fun d _ => e d)
    (fun d hd => MI.mem_cap.mpr ((size d).trans_le (MI.mem_cap.mp hd)))
    (fun d hd => MI.mem_cap.mpr ((size d).trans_le (MI.mem_cap.mp hd)))
    (fun d _ => perm d) (fun d _ => perm d) ?_
  exact fun d hd => Ink.countZ_flip (hg _ ((size d).trans_le (MI.mem_cap.mp hd)))

private theorem twist_eq (i : Beat) {p : Path b} (hp : p.Allowed s)
    (e : Degree σ → Degree σ) (perm : Function.Involutive e) (size : ∀ d, (e d).size = d.size) :
    T.tally cap f (-i) p =
      settle b cap (fun d m => f (e d) m.flip * T.read (e d) m.flip (-(i - b.cue m)) p) :=
  (settle_twist _ (h.cellwise hf _ hp) e perm size).symm.trans
    (settle_congr (fun _ _ m _ => by rw [h.book.cue_flip h.stage m, neg_sub']))

theorem real
    (e : Degree σ → Degree σ) (perm : Function.Involutive e) (size : ∀ d, (e d).size = d.size)
    (bar : ∀ d, d.size ≤ cap → ∀ m, m.card ≤ cap → f (e d) m.flip = conj (f d m))
    (mirror : ∀ d, d.size ≤ cap → ∀ m i, Mirror s T T d (e d) m i) :
    Bill.Real s (T.tally cap f) := by
  have g (i : Beat) (p q : Path b) (hp : p.Allowed s)
      (eq : ∀ d m j, Mirror s T T d (e d) m j →
        T.read (e d) m.flip (-j) p = conj (T.read d m j q)) :
      T.tally cap f (-i) p = conj (T.tally cap f i q) := by
    rw [h.twist_eq hf i hp e perm size, tally, ← settle_conj]
    refine settle_congr (fun d hd m hm => ?_)
    rw [map_mul, bar d hd m hm, eq _ _ _ (mirror d hd m _)]
  constructor
  · exact fun i => funext fun a => g i (.jump a) (.jump a) trivial
      (fun _ _ _ n => congrFun n.jump a)
  · exact fun i a => g i _ _ trivial (fun _ _ _ n => n.pay a)
  · exact fun i l hl => g i _ _ hl (fun _ _ _ n => n.ww hl)

end Ticket

theorem Ticket.reversible [GenericTheory]
    {T : Tree Empty b} (h : T.Ticket s r w cap)
    {f : Degree Empty → Ink b.Wave → KC}
    (hf : Cellwise b cap f)
    (rev : ∀ d, d.size ≤ cap → ∀ m, m.card ≤ cap → f d m.flip = f d m)
    (sym : ∀ d, d.size ≤ cap → ∀ m i, Cold.Reversal s T T d m i) :
    Bill.Reversible s (T.tally cap f) := by
  have g (i : Beat) (p : Path b) (hp : p.Allowed s) :
      T.tally cap f (-i) p =
        settle b cap (fun d m => f d m * T.read d m.flip (-(i - b.cue m)) p) :=
    (h.twist_eq hf i hp id (fun _ => rfl) (fun _ => rfl)).trans
      (settle_congr fun d hd m hm => by rw [id_eq,rev _ hd _ hm])
  constructor
  · intro i
    funext a
    refine (g i (.jump a) trivial).trans ?_
    unfold Soft.revR Bill.jump tally
    split
    · rename_i e
      rw [← settle_neg]
      refine settle_congr fun d hd m _ => ?_
      rw [← mul_neg]
      exact congrArg _ ((congrFun (sym d hd m _).jump a).trans (ite_eq_left e))
    · rename_i e
      exact settle_congr fun d hd m _ =>
        congrArg _ ((congrFun (sym d hd m _).jump a).trans (ite_eq_right e))
  · intro i a
    exact (g i (.pay (-a.1,a.2)) trivial).trans (settle_congr fun d hd m _ =>
      congrArg _ ((sym d hd m _).pay a))
  · intro i l hl
    exact (g i (.ww l) hl).trans (settle_congr fun d hd m _ =>
      congrArg _ ((sym d hd m _).ww hl))

end Tree

variable [ColdTheory]

theorem Prism.Valid.ticket {π : Prism s b} (h : π.Valid)
    {r : Row b} {w} (hr : r.Valid s w)
    (hc : cap ≤ s.shelves) : (π.brew r).Ticket s r w cap :=
  ⟨h.stage, h.book, fun _ hd => (h.sound hr).harvest (hd.trans hc)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
