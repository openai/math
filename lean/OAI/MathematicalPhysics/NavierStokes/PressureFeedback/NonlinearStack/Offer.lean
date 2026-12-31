module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Paid
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField SymbolAlgebra DifferentialLayer Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ} {w : World I}
variable {b : Banner I J} {l : Pantry w} {i : Slot J} {a : ℝ}

variable {τ : Terms J} {u : Isle w J}

/-! ## The multiplier in the stress formula -/

namespace Isle

theorem hear_smul (js : List I) (f : w.Sym) (c : 𝓡) :
    w.avgList js (c • f) = c • w.avgList js f :=
  w.avgList_mul (fun k _ => A.indep_const k c) f

theorem hear_disc (js : List I) {f : 𝓡 → w.Sym} (hf : Disc f) :
    Disc (fun z => w.avgList js (f z)) := by
  induction js with
  | nil => exact hf
  | cons j js ih => exact ih.map (w.avgCL j)

theorem blast_axpy (hf : b.Fits w) {x y} (hx : b.Ratchet i x) (hy : b.Ratchet i y)
    (c : 𝓡) : u.blast i (x + c • y) = u.blast i x + c • u.blast i y := by
  have v : w.printZ (x + c • y) = w.printZ x + c • w.printZ y :=
    hf.world.ext fun _ hp => by
      rw [hf.printZ (hx.add (hy.smul c)).toNice hp, A.add_apply, A.smul_apply,
        hf.printZ hx.toNice hp, hf.printZ hy.toNice hp]
      rfl
  apply Matrix.ext
  intro j k
  let m := w.avgList Finset.univ.toList
  change m (_ * _) = m (_ * _) + c • m (_ * _)
  rw [v, add_mul, smul_mul_assoc, map_add, hear_smul]

public theorem blast_smul (u : Isle w J) (hf : b.Fits w) {x} (hx : b.Ratchet i x) (c : 𝓡) :
    u.blast i (c • x) = c • u.blast i x := by
  -- Use additivity with +x on both sides.
  have d := blast_axpy (u := u) hf hx (hx.smul c) 1
  rw [one_smul, one_smul, blast_axpy hf hx hx] at d
  exact (add_right_inj _).mp d.symm

theorem offer_formula (hf : b.Fits w) {x} (hx : b.Legal i x) :
    ∃ m, b.Ratchet i m ∧
      (∀ z ∈ b.S, m z = (u.jar i).reed.turn x z ^ 2) ∧
      u.offer i x = u.blast i m := by
  let c : 𝓡 := if (u.jar i).reed.weak then 1 else 0
  refine ⟨1 + c • x, Banner.Ratchet.one.add (hx.toRatchet.smul c), ?_, ?_⟩
  · intro z hz
    unfold c Reed.turn
    split
    · rw [hx.sq_rotate hz, one_smul]; rfl
    · simp
  · rw [offer, blast_axpy hf .one hx.toRatchet, reply]
    unfold c
    split <;> simp

end Isle

/-!
## Through a stack

Calculating the leading stress of an embedded island before averaging.
-/

section

variable {z : Venue I}

omit [Scale] in
/-- Backward through any range of slots. -/
theorem rewind (P : Node J → Prop) {m n} (le : m ≤ n) (init : P n)
    (step : ∀ k : Slot J, m ≤ k.castSucc → k.succ ≤ n → P k.succ → P k.castSucc) :
    P m := by
  suffices ∀ j, m ≤ j → j ≤ n → P j from this m le_rfl le
  intro j
  induction j using Fin.reverseInduction with
  | last => exact fun _ h => (h.antisymm (Fin.le_last n)).symm ▸ init
  | cast k ih =>
    intro lo hi
    rcases hi.eq_or_lt with h | h
    · exact h.symm ▸ init
    have e := Fin.castSucc_lt_iff_succ_le.mp h
    exact step k lo e (ih (lo.trans Fin.castSucc_lt_succ.le) e)

namespace SingleAngleGeometry

variable {c : SingleAngleGeometry w} {v : DifferentialLayer.Vec w.Sym} {S T : DifferentialLayer.Mat3 w.Sym}

theorem via_smul_path (hw : w.OK) (hz : z.1 ∈ w.W)
    (h : c.StrokeFacts v z) {r : 𝓡}
    (e : ∀ t ∈ w.U, w.pathM z S t = r • w.pathM z T t) :
    ∀ t ∈ w.U, w.pathM z (c.via v S) t = r • w.pathM z (c.via v T) t := by
  intro t ht
  rw [h.via S t ht, h.via T t ht]
  exact h.solver.via_smul h.good hw.start (hw.pathM hz T) ht (fun _ => e _)

variable {C : Slot J → SingleAngleGeometry w} {m : Slot J → DifferentialLayer.Vec w.Sym}

/-- Silent path transmits as zero. -/
theorem reel_zero (hw : w.OK) (hz : z.1 ∈ w.W) {n} (le : n ≤ i.castSucc)
    (uses : ∀ k, n ≤ k.castSucc → k < i →
      (C k).StrokeFacts (m k) z ∨ (C k).Quiet (m k) z)
    (zero : ∀ t ∈ w.U, w.pathM z S t = 0) :
    ∀ t ∈ w.U, w.pathM z (reel C m i S n) t = 0 := by
  refine rewind (fun n => ∀ t ∈ w.U, w.pathM z (reel C m i S n) t = 0) le
    (by rw [spool]; exact zero) ?_
  intro k lo hi ih t ht
  have lt := Fin.succ_le_castSucc_iff.mp hi
  rw [play lt]
  rcases uses k lo lt with g | g
  · exact (via_smul_path hw hz g (r := 0) (T := S)
      (fun t ht => by rw [zero_smul, ih t ht]) t ht).trans (zero_smul ..)
  · exact (g.via _ t ht).trans (ih t ht)

theorem load_path (c : SingleAngleGeometry w) (v z t) :
    w.pathM z (c.load v) t =
    let y := w.pathM z c.F.1 t *ᵥ w.pathV z (c.v v) t
    vecMulVec y y := by
  rw [World.pathM, load, A.mat_vecMulVec, A.vec_mulVec]

theorem Rep.station {s : Score w J} {B} (r : c.Rep s B i)
    (hs : s.OK) : c.Station s i :=
  ⟨r.good, hs, r.settles⟩

theorem Rep.quietAt {s : Score w J} {B} (r : c.Rep s B i)
    (hs : s.OK) (hz : z.1 ∈ w.W) (ha : ¬s.Active i z) : c.Quiet (B.m i) z :=
  ((r.station hs).slot r.launch).quiet hs.world hz ha

end SingleAngleGeometry

public theorem Jar.m_strong {j : Jar w} (hs : ¬j.reed.weak) (x) : j.m x = j.m 0 := by
  simp [m, Reed.voice, Reed.turn, hs]

namespace Isle

public structure AtSlot (u : Isle w J) (b : Banner I J) (l : Pantry w)
    (τ : Terms J) (a : ℝ) (i : Slot J) : Prop where
  ready : u.Ready b l τ a i.succ
  lower : u.start ≤ i.castSucc

namespace AtSlot

variable (h : u.AtSlot b l τ a i)
include h
local notation "j" => u.jar i
local notation "s" => b.staff w

public theorem here : u.Step b l τ a i := h.ready i h.lower le_rfl

theorem earlier {k} (lo : u.start ≤ k.castSucc) (lt : k < i) : u.AtSlot b l τ a k :=
  ⟨h.ready.mono (Fin.succ_le_succ_iff.mpr lt.le), lo⟩

theorem vertical (hz : z.1 ∈ w.W) {t} (ht : t ∈ w.U) :
    w.pathV z ((j).m 0) t = u.amp i z • asymptoticUnitVec 2 := by
  rw [Jar.m, Reed.voice_zero]
  exact h.here.issue.fits.vertical_eval h.here.issue.voice.toNice ⟨ht, hz, trivial⟩

variable [PantryAPI]

theorem still : (j).Play b l τ i a 0 := h.here.issue.play .zero

theorem hush (hz : z.1 ∈ w.W) (zero : ∀ t ∈ w.U, w.pathM z ((j).load 0) t = 0) :
    ∀ t ∈ w.U, w.pathM z (u.sound i) t = 0 := by
  apply SingleAngleGeometry.reel_zero h.here.issue.world hz h.lower _ zero
  intro k lo lt
  have cell := (h.earlier lo lt).still
  exact (em _).imp (cell.stroke hz) (cell.quiet hz)

theorem load_zero (hz : z.1 ∈ w.W) (zero : u.amp i z = 0) :
    ∀ t ∈ w.U, w.pathM z ((j).load 0) t = 0 := by
  intro t ht
  have v : w.pathV z ((j).cup.v ((j).m 0)) t = 0 := by
    by_cases ha : (s).Active i z
    · have eq : Set.EqOn (w.pathV z ((j).m 0)) 0 w.U :=
        fun _ he => by rw [h.vertical hz he, zero, zero_smul]; rfl
      have c := h.still.stroke hz ha
      exact c.solver.uniq (c.v.congr eq) (.zero ..) ht
    · exact (h.still.slot.dormant hz ha ht).2.2.1
  simp only [Jar.load, SingleAngleGeometry.load_path, v, mulVec_zero, zero_vecMulVec]

theorem no_emission (hz : z.1 ∈ w.W) (zero : u.amp i z = 0) :
    ∀ t ∈ w.U, w.pathM z (u.sound i) t = 0 :=
  h.hush hz (h.load_zero hz zero)

theorem active (hz : z.1 ∈ w.W) (ne : u.amp i z ≠ 0) : (s).Active i z := by
  by_contra ha
  have ht := h.here.issue.world.start
  have zero := (h.still.slot.dormant hz ha ht).1
  rw [h.vertical hz ht] at zero
  exact ne (by simpa [asymptoticUnitVec] using congrFun zero 2)

variable {B : Batch w.Sym J} {x : Rack I J}
  (hx : u.Legal b i.succ x) (g : u.Embedded b B x i.succ)
  {C : Slot J → SingleAngleGeometry w}
  (rep : ∀ k, k < i → (C k).Rep (b.staff w) B k)
  (eq : ∀ k, u.start ≤ k.castSucc → k < i → C k = (u.jar k).cup)
include hx g rep eq

local notation "r" => Reed.turn (Jar.reed j) (x i)
local notation "R" => SingleAngleGeometry.reel C B.m i (Jar.load j (x i))

/-- Transmission through prior slots, before averaging, at fixed label and angles. -/
theorem compare (hz : z.1 ∈ w.W) :
    ∀ t ∈ w.U, w.pathM z (R 0) t = r z ^ 2 • w.pathM z (u.sound i) t := by
  have hs := h.here.issue.scoreOK
  have dial := hx i h.lower le_rfl
  have turn := h.here.issue.turn dial
  have start : ∀ t ∈ w.U, w.pathM z ((j).load (x i)) t =
      r z ^ 2 • w.pathM z ((j).load 0) t := by
    intro t ht
    have er := h.here.issue.fits.printZ turn.toNice (p := (t, z)) ⟨ht, hz, trivial⟩
    rw [(h.here.issue.scale dial).2.2, World.pathM, A.mat_smul, sq, A.mul_apply, er, sq]
  by_cases silent : u.amp i z = 0
  · -- No emission. Both sides vanish.
    have zero := h.load_zero hz silent
    intro t ht
    rw [h.hush hz zero t ht, smul_zero]
    refine SingleAngleGeometry.reel_zero hs.world hz (Fin.zero_le _) ?_ (fun t ht => ?_) t ht
    · intro k _ lt
      have d := rep k lt
      exact (em _).imp (fun ha => (d.station hs).strokeFacts hz ha _) (d.quietAt hs hz)
    · rw [start t ht, zero t ht, smul_zero]
  have active := h.active hz silent
  -- Inside island, every prior slot is strong or dormant.
  let inside n := ∀ t ∈ w.U,
    w.pathM z (R n) t = r z ^ 2 • w.pathM z (u.roll i n) t
  have inner : inside u.start := by
    refine rewind inside h.lower ?_ ?_
    · simpa only [inside, roll, SingleAngleGeometry.spool] using start
    intro k lo hi ih
    have lt := Fin.succ_le_castSucc_iff.mp hi
    have ck := (h.earlier lo lt).still
    intro t ht
    rw [SingleAngleGeometry.play lt, roll, SingleAngleGeometry.play lt]
    by_cases ha : (s).Active k z
    · have strong := fun weak => h.here.apart hz active k lo lt weak ha
      rw [eq k lo lt, (g.inside k lo (Fin.succ_le_succ_iff.mpr lt.le)).1, Jar.m_strong strong]
      exact SingleAngleGeometry.via_smul_path hs.world hz (ck.stroke hz ha) ih t ht
    · rw [((rep k lt).quietAt hs hz ha).via _ t ht, (ck.quiet hz ha).via _ t ht]
      exact ih t ht
  -- Before island, all dormant.
  refine rewind (fun n => ∀ t ∈ w.U, w.pathM z (R n) t =
    r z ^ 2 • w.pathM z (u.sound i) t) (Fin.zero_le u.start) inner ?_
  intro k _ hi ih t ht
  have lt := Fin.succ_le_castSucc_iff.mp (hi.trans h.lower)
  have shut := g.blank hz (h.here.shore hz active) k (Fin.castSucc_lt_succ.trans_le hi)
  rw [SingleAngleGeometry.play lt, ((rep k lt).quietAt hs hz shut).via _ t ht]
  exact ih t ht

omit rep eq

/-- Leading contribution in the stack. -/
theorem embedded : lead (s).stack B i = u.offer i (x i) := by
  have hs := h.here.issue.scoreOK
  have inside := g.inside i h.lower le_rfl
  have dial := hx i h.lower le_rfl
  have slot := (h.here.issue.play dial).slot
  have pick (k : Slot J) : ∃ c : SingleAngleGeometry w, k < i →
      c.Rep s B k ∧ (u.start ≤ k.castSucc → c = (u.jar k).cup) := by
    rcases lt_or_ge k.castSucc u.start with lo | lo
    · obtain ⟨c, hc⟩ := g.prior k lo
      exact ⟨c, fun _ => ⟨hc, fun le => (lo.not_ge le).elim⟩⟩
    · exact ⟨_, fun lt => ⟨(g.inside k lo (Fin.succ_le_succ_iff.mpr lt.le)).2,
        fun _ => rfl⟩⟩
  choose D hD using pick
  refine (SingleAngleGeometry.collapse (a := D) (S := (j).load (x i)) (js := Finset.univ.toList)
    hs ?_ ?_ (fun k m => (slot.load k m).1) (by simp)).trans ?_
  · intro k lt
    have d := (hD k lt).1
    exact ⟨d.good, d.settles, d.launch, d.suits, d.seat⟩
  · rw [inside.2.seat, inside.1]
    exact (slot.fits inside.2.suits).sigma
  · have hf := h.here.issue.fits
    obtain ⟨m, hm, e, form⟩ := offer_formula (u := u) hf dial
    rw [form, blast]
    congr 1
    apply Matrix.ext
    intro k l'
    apply hs.world.ext
    rintro ⟨t, z⟩ hp
    rw [Matrix.smul_apply, smul_eq_mul, A.mul_apply, hf.printZ hm.toNice hp, e _ (hf.mem hp)]
    exact congrArg (· k l') (h.compare hx g (fun k lt => (hD k lt).1)
      (fun k lo lt => (hD k lt).2 lo) hp.2.1 t hp.1)

end AtSlot
end Isle

end

/-!
## Properties of island offsets and offers

Remaining local (independent of embedding) checks for `Isle`.
-/

namespace Isle

local notation "s" => b.staff w

/-! ### Deformation -/

theorem tide_view (n x z t) :
    w.pathF z (u.tide x n) t = ∑ k ∈ u.reach n, w.pathF z ((u.jar k).offset (x k)) t := by
  apply Prod.ext
  · simp only [tide, World.pathF, World.pathM, Prod.fst_sum, A.mat_sum]
  · simp only [tide, World.pathF, World.pathM, Prod.snd_sum, A.mat_sum]

theorem muted {j : Jar w} {x} (p : j.Play b l τ i a x)
    {z} (hz : z.1 ∈ w.W) (ha : ¬(s).Active i z) {t} (ht : t ∈ w.U) :
    w.pathF z (j.offset x) t = 0 :=
  Prod.ext ((p.quiet hz ha).change t ht).1 ((p.quiet hz ha).change t ht).2

public theorem tide_facts [PantryAPI] {n} (h : u.Ready b l τ a n) : u.TideFacts b l a n := by
  have cell {x} (hx : u.Legal b n x) {k} (hk : k ∈ u.reach n) :
      (u.jar k).Play b l τ k a (x k) := by
    have ⟨lo, hi⟩ := (Finset.mem_filter.mp hk).2
    exact (h k lo hi).issue.play (hx k lo hi)
  constructor
  · intro x hx z hz off t ht
    rw [tide_view]
    refine Finset.sum_eq_zero fun k hk => muted (cell hx hk) hz ?_ ht
    have ⟨lo, hi⟩ := (Finset.mem_filter.mp hk).2
    exact fun ha => off ((h k lo hi).shore hz ha)
  · intro x hx
    constructor
    · intro j m
      rw [tide, Prod.fst_sum, Matrix.sum_apply]
      exact Score.pref_sum fun k hk =>
        Score.pref_mono ((cell hx hk).slot.offset.1 j m).1 (Finset.mem_filter.mp hk).2.2
    · intro j m
      rw [tide, Prod.snd_sum, Matrix.sum_apply]
      exact Score.pref_sum fun k hk =>
        Score.pref_mono ((cell hx hk).slot.offset.2 j m).1 (Finset.mem_filter.mp hk).2.2
  · exact fun hx => l.stock.F.sum_bound fun _ hk => (cell hx hk).F_bound
  · intro x y p hx hy le
    rw [tide, tide, ← Finset.sum_sub_distrib]
    refine l.stock.F.sum_bound fun k hk => ?_
    have ⟨lo, hi⟩ := (Finset.mem_filter.mp hk).2
    exact (h k lo hi).issue.lip (hx k lo hi) (hy k lo hi) (le k lo hi)
  · intro x hx hd
    refine Disc.sum (f := fun k z => (u.jar k).offset (x z k)) _ fun k hk => ?_
    have ⟨lo, hi⟩ := (Finset.mem_filter.mp hk).2
    have g := ((h k lo hi).issue.mark
      (fun z hz => hx z hz k lo hi) (hd k lo hi)).offset
    exact Mark.ana.defo.mp g

namespace AtSlot
variable (h : u.AtSlot b l τ a i)
include h

public theorem suits [PantryAPI] {x F} (hx : u.Legal b i.castSucc x)
    (hp : DifferentialLayer.DPred ((s).stack.pref i.castSucc) F)
    (matchOn : ∀ {z}, z.1 ∈ w.W → z.1 ∈ u.shore → ∀ t ∈ w.U,
      w.pathF z F t = w.pathF z (u.ref x i.castSucc) t) :
    (u.jar i).cup.Suits s i F := by
  refine ⟨hp, ?_⟩
  intro z hz ha t ht
  have v : w.pathF z (u.tide x i.castSucc) t = w.pathF z (u.tide 0 i.castSucc) t := by
    rw [tide_view, tide_view]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases weak : (u.jar k).reed.weak
    · have ⟨lo, hi⟩ := (Finset.mem_filter.mp hk).2
      have lt := Fin.succ_le_castSucc_iff.mp hi
      have shut := h.here.apart hz ha k lo lt weak
      have g := (h.earlier lo lt).here.issue
      exact (muted (g.play (hx k lo hi)) hz shut ht).trans (muted (g.play .zero) hz shut ht).symm
    · rw [Jar.offset, Jar.m_strong weak]; rfl
  have e : w.pathF z F t = w.pathF z (u.jar i).cup.F t := by
    rw [matchOn hz (h.here.shore hz ha) t ht, h.here.ref]
    have add (y) : w.pathF z (u.ref y i.castSucc) t =
        w.pathF z u.base t + w.pathF z (u.tide y i.castSucc) t := rfl
    rw [add, add, v]
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-! ### Sound -/

theorem qnn : 0 ≤ τ.q := by
  obtain ⟨_, _, _, tq, _, hp, _⟩ := h.here.issue.bill
  exact (mul_nonneg (by norm_num) hp.pos.le).trans tq

variable [PantryAPI]

theorem sound_price : l.stock.S.B (u.sound i) τ.total := by
  have bound := rewind (fun n => l.stock.S.B (u.roll i n) (((J : ℝ) + 2 - n.val) * τ.q)) h.lower
  refine (bound ?_ ?_).mono (mul_le_mul_of_nonneg_right
    (sub_le_self _ (Nat.cast_nonneg _)) h.qnn)
  · rw [roll, SingleAngleGeometry.spool]
    have hi : (i.castSucc.val : ℝ) ≤ J := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    exact h.still.load_bound.mono (le_mul_of_one_le_left h.qnn (by linarith))
  · intro k lo hi ih
    have lt := Fin.succ_le_castSucc_iff.mp hi
    rw [roll, SingleAngleGeometry.play lt]
    refine ((h.earlier lo lt).still.via ih).mono ?_
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem sound_seal (j k) : (s).Seal (u.sound i j k) := by
  rintro ⟨t, z⟩ hp off
  refine congrArg (fun M : AsymptoticMatrix3 => M j k) (h.hush (z := z) hp.2.1 ?_ t hp.1)
  intro v hv
  exact Matrix.ext fun r d => (h.still.slot.load r d).2 (v, z) ⟨hv, hp.2⟩ off

/-! ### Blast and offer -/

theorem blast_price {x p} (hx : b.Ratchet i x) (hp : ∀ z ∈ b.S, ‖x z‖ ≤ Real.exp p) :
    Audible b l (u.blast i x) (p + τ.total) := by
  have hs := h.here.issue.scoreOK
  have kit := h.here.issue.pantry.kit
  constructor
  · intro j k
    change (s).stack.compactAt 0 (w.avgList Finset.univ.toList (w.printZ x * u.sound i j k))
    constructor
    · exact hs.pref_zero_iff.mpr (fun _ _ => w.indep_avgList (by simp) _)
    · exact w.avgList_induction (P := (s).Seal)
        (fun d _ _ g => g.avg hs d) ((h.sound_seal j k).mul _)
  · intro j k
    exact w.avgList_induction (P := fun f => (l.stock.test 2 2).B f (p + τ.total))
      (fun d _ _ g => (kit.avg _ _ d g).mono (add_zero _).le)
      (kit.stockOK.test_smul (h.here.issue.test hx hp) (h.sound_price j k))

theorem reply_price {x p} (hx : b.Ratchet i x) (hp : ∀ z ∈ b.S, ‖x z‖ ≤ Real.exp p) :
    Audible b l (u.reply i x) (p + τ.total) := by
  unfold reply
  split
  · exact h.blast_price hx hp
  · exact ⟨fun _ _ => ⟨(s).pref_const _ 0, (s).seal_zero⟩, l.stock.S.zero⟩

end AtSlot

theorem reply_move (hf : b.Fits w) {x y} (hx : b.Ratchet i x) (hy : b.Ratchet i y)
    (c : 𝓡) : u.reply i (x + c • y) = u.reply i x + c • u.reply i y := by
  unfold reply
  split
  · exact blast_axpy hf hx hy _
  · rw [smul_zero, add_zero]

theorem AtSlot.facts [PantryAPI]
    (h : u.AtSlot b l τ a i) : u.Facts b l τ i := by
  have hf := h.here.issue.fits
  refine ⟨h.suits, h.embedded, h.blast_price, h.reply_price, ?_, ?_, ?_, reply_move hf, ?_⟩
  · intro x hx
    obtain ⟨m, hm, e, form⟩ := offer_formula (u := u) hf hx
    have le (z) (hz : z ∈ b.S) : ‖m z‖ ≤ Real.exp 0 := by
      rw [e z hz, norm_pow, Jar.Issue.unit_turn hx z hz, one_pow, Real.exp_zero]
    rw [form]
    simpa only [zero_add] using h.blast_price hm le
  · have v := reply_move (u := u) (i := i) hf .zero .zero 1
    rw [smul_zero, add_zero, one_smul] at v
    exact add_eq_left.mp v.symm
  · intro x y hx hy e
    have v : w.printZ x = w.printZ y := hf.world.ext fun _ hp => by
      rw [hf.printZ hx hp, hf.printZ hy hp, e (hf.mem hp)]
    simp only [offer, reply, blast, v]
  · intro x hx hd
    apply Disc.add (Disc.const _)
    by_cases weak : (u.jar i).reed.weak
    · simp only [reply, ite_eq_left weak]
      have d := hf.disc_printZ (fun z hz => (hx z hz).toNice) hd
      apply Mark.ana.mat.mp
      intro j k
      change Disc (fun z => w.avgList Finset.univ.toList (w.printZ (x z) * u.sound i j k))
      exact hear_disc Finset.univ.toList (d.mul (Disc.const (u.sound i j k)))
    · simp only [reply, ite_eq_right weak]
      exact Disc.const _

end Isle

namespace Isle
open Set

/-! ## Pointwise chains -/

namespace AtSlot

variable (h : u.AtSlot b l τ a i)
include h
local notation "j" => u.jar i
local notation "s" => b.staff w

variable {z : Venue I} (hz : z.1 ∈ w.W)
include hz

variable [PantryAPI] (ne : u.amp i z ≠ 0)
include ne

theorem terminal (flat : (u.stroke i z).Flat w.U (u.rate i z)) :
    u.Pays i z i.castSucc (unit (u.stroke i z)) := by
  intro t ht
  have c := h.still.stroke hz (h.active hz ne)
  rw [roll, SingleAngleGeometry.spool, Jar.load, SingleAngleGeometry.load_path,
    flat.instant_eq c.good h.here.issue.world.start c.v ht, Stroke.instant,
    h.vertical hz ht, mulVec_smul, mulVec_smul, smul_vecMulVec, vecMulVec_smul, sq, mul_smul]
  rfl

theorem via {k} (lo : u.start ≤ k.castSucc) (lt : k < i)
    (ha : (s).Active k z) {op}
    (sol : (u.stroke k z).Solver w.U w.start (u.rate k z) op)
    {S} (pay : u.Pays i z k.succ S) :
    u.Pays i z k.castSucc ((u.stroke k z).via op w.start S) := by
  have c := (h.earlier lo lt).still.stroke hz ha
  have hw := h.here.issue.world
  have r := hw.pathM hz (u.roll i k.succ)
  have reg : RegularOn S w.U :=
    ((RegularOn.const (u.amp i z ^ 2)⁻¹).smul r).congr fun t ht => by
      dsimp only
      rw [pay t ht, inv_smul_smul₀ (pow_ne_zero 2 ne)]
  intro t ht
  have e : (u.stroke k z).via ((u.jar k).cup.pathSolve z) w.start S t =
      (u.stroke k z).via op w.start S t := by
    unfold Stroke.via
    rw [← sol.uniq (c.solver.force c.good hw.start reg) (sol.force c.good hw.start reg) ht]
    rfl
  rw [roll, SingleAngleGeometry.play lt, c.via _ t ht, ← e]
  exact c.solver.via_smul c.good hw.start reg ht (fun _ => pay _)

theorem chain : u.Chain i b z where
  active := h.active hz ne
  congr p e t ht := by rw [p t ht, e ht]
  terminal := h.terminal hz ne
  via lo lt ha _ sol _ p := h.via hz ne lo lt ha sol p
  pass lo lt ha flat _ p :=
    h.via hz ne lo lt ha (flat.solver ((h.earlier lo lt).still.stroke hz ha).good
      h.here.issue.world.start) p
  blank := by
    intro k lo lt off S p t ht
    rw [roll, SingleAngleGeometry.play lt]
    have slot := (h.earlier lo lt).still
    by_cases ha : (s).Active k z
    · have zero := off.resolve_left (not_not_intro ha) t ht
      unfold stroke at zero
      rw [(slot.stroke hz ha).via _ t ht, Stroke.via,
        Stroke.N, zero, mulVec_zero, DifferentialLayer.odot,
        zero_vecMulVec, vecMulVec_zero, add_zero, add_zero]
      exact p t ht
    · rw [(slot.quiet hz ha).via _ t ht]
      exact p t ht

end AtSlot

/-! ## Book and additivity -/

theorem AtSlot.book [PantryAPI] (h : u.AtSlot b l τ a i) {x} (hx : x ∈ w.W) :
    u.Book i x b := by
  have hf := h.here.issue.fits
  have hw := hf.world
  let js := (Finset.univ (α := I)).toList
  let v t θ := w.pathM (x, θ) (u.sound i) t
  have nv {t} (ht : t ∈ w.U) : NearlyInternal (v t) :=
    (hw.reg_mat _).ni.comp ((NearlyInternalOn.const t).prod
      ((NearlyInternalOn.const x).prod NearlyInternalOn.id))
      (fun _ _ => ⟨ht, hx, trivial⟩)
  constructor
  · exact fun _ ne => h.chain hx ne
  · intro q c S hq wt pay
    refine ⟨hq, fun t ht => ?_⟩
    have e (θ) : q θ • v t θ = (q θ * u.amp i (x, θ) ^ 2) • S t := by
      by_cases h0 : q θ = 0
      · simp [h0]
      unfold v
      by_cases silent : u.amp i (x, θ) = 0
      · simp [h.no_emission hx silent t ht, silent]
      rw [sound, pay θ h0 silent t ht, mul_smul]
    exact (congrArg mean (funext e)).trans ((Masks.avg_stress js wt.ni (S t) 0).trans
      (congrArg (· • S t) wt.mean_eq))
  · intro L l q S bills
    refine ⟨.sum fun y hy => (bills y hy).ni, fun t ht => ?_⟩
    simp only [Finset.sum_smul]
    exact (Masks.avg_sum js l (fun y hy => (bills y hy).ni.smul (nv ht)) 0).trans
      (Finset.sum_congr rfl fun y hy => (bills y hy).avg t ht)
  · intro d e q S hq bills
    refine ⟨(hq.comp
      (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) fun _ hp => ⟨hp.2, hp.1⟩).isum,
      fun t ht => ?_⟩
    have take (θ) : (isum d e fun y => q y θ) • v t θ =
        isum d e fun y => q y θ • v t θ :=
      (isum_map
        (hq.comp (NearlyInternalOn.id.prod (NearlyInternalOn.const θ)) (fun _ hy => ⟨hy, trivial⟩))
        (NearlyInternalOn.id.smul (.const (v t θ))) (fun _ _ => sub_smul ..)).symm
    exact (congrArg mean (funext take)).trans
      ((Masks.avg_isum js (F := fun y θ => q y θ • v t θ) d e
        (hq.smul ((nv ht).after NearlyInternalOn.id.snd)) 0).trans
        (isum_congr fun y hy => (bills y hy).avg t ht))
  · intro q q' S S' bill hq same eq
    refine ⟨hq, fun t ht => ?_⟩
    rw [← eq ht, ← bill.avg t ht]
    refine congrArg mean (funext fun θ => ?_)
    by_cases mem : u.amp i (x, θ) = 0
    · rw [h.no_emission hx mem t ht]; simp
    · rw [same θ mem]
  · intro g S hg bill θ t ht
    -- Blast independent of the angles: evaluate at 0.
    let M := w.printZ g • u.sound i
    have reset : w.pathM (x, θ) (u.blast i g) t = w.pathM (x, 0) (u.blast i g) t :=
      Matrix.ext fun j k => hw.eq_of_indep (p := (t, x, 0)) ⟨ht, hx, trivial⟩
        fun _ _ => w.indep_avgList (by simp) (M j k)
    refine reset.trans ((Masks.hear_mat hw hx ht js M 0).trans (Eq.trans ?_ (bill.avg t ht)))
    refine congrArg mean (funext fun φ => ?_)
    rw [show M = w.printZ g • _ from rfl, World.pathM, A.mat_smul, hf.printZ hg ⟨ht, hx, trivial⟩]

end Isle
end PressureFeedback.NonlinearStack

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField

public theorem Isle.theory [PantryAPI] : Isle.Theory where
  tide h _ := Isle.tide_facts h
  slot h _ lo hi := Isle.AtSlot.facts ⟨h.mono hi, lo⟩
  book h _ lo hi _ hx := Isle.AtSlot.book ⟨h.mono hi, lo⟩ hx

end PressureFeedback.NonlinearStack

end OAI.MathematicalPhysics.NavierStokes
