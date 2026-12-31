module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Local
import OAI.Analysis.AsymptoticField.Ultrametric
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade

/-! ## A triangular map lemma -/

/-- Describes a sup-norm product by its coordinate operations. -/
structure Bus (E ι : Type) [SeminormedAddCommGroup E] where
  earlier : ι → ι → Prop
  wf : WellFounded earlier
  Row : ι → Type
  read : (i : ι) → E → Row i
  mux : (ι → E) → E
  row (i) (f) : read i (mux f) = read i (f i)
  ext {x y} : (∀ i, read i x = read i y) → x = y
  mux_dist (f g) {C : ℝ} :
    (∀ i, dist (f i) (g i) ≤ C) → dist (mux f) (mux g) ≤ C

namespace Bus

open Function Set
open scoped Topology Classical

variable {E ι : Type} [SeminormedAddCommGroup E] (b : Bus E ι)

/-- Strict triangularity with respect to the row order. -/
def Dag (S : E → E) : Prop :=
  ∀ (i : ι) (x y : E), (∀ j, b.earlier j i → b.read j x = b.read j y) →
    b.read i (S x) = b.read i (S y)

lemma unique {S : E → E} (d : b.Dag S) {x y} (hx : x = S x) (hy : y = S y) : x = y := by
  apply b.ext
  intro i
  induction i using b.wf.induction with
  | h i ih => rw [hx, hy]; exact d _ _ _ ih

lemma mux_const (x : E) : b.mux (fun _ => x) = x :=
  b.ext fun i => b.row i _

lemma mux_norm (f : ι → E) {C} (h : ∀ i, ‖f i‖ ≤ C) : ‖b.mux f‖ ≤ C := by
  rw [← dist_zero_right, ← b.mux_const 0]
  exact b.mux_dist _ _ (by simpa)

variable [Fintype ι]

lemma continuous_mux : Continuous b.mux := by
  refine LipschitzWith.continuous (K := 1) <| lipschitzWith_iff_dist_le_mul.mpr fun f g => ?_
  simpa using b.mux_dist f g (dist_le_pi_dist f g)

/-! ### Sweeping with paths -/

/-- Paths starting at zero. -/
abbrev Start (E : Type) [SeminormedAddCommGroup E] := {p : C(ℝ, E) // p 0 = 0}

def lift (f : ι → Start E) : Start E :=
  ⟨⟨fun t => b.mux fun i => (f i).val t, b.continuous_mux.comp
    (continuous_pi fun i => (f i).val.continuous)⟩,
   (congrArg b.mux (funext fun i => (f i).prop)).trans (b.mux_const _)⟩

variable [NormedSpace ℝ E] {R ε : ℝ}
  {S : ℝ → E → E}
  (osc : ∀ (p : Start E) (t : ℝ), ‖p.val t‖ ≤ R → ∀ᶠ u in 𝓝 t, ‖p.val u‖ ≤ R →
    dist (if t = 0 then 0 else S t (p.val t)) (S u (p.val u)) ≤ ε)

include osc

/-- On a path of inputs, provide a path of outputs within tolerance wherever
inputs are within radius. Pin also at 1, regardless of radius. -/
lemma advance (p : Start E) :
    ∃ q : Start E, q.val 1 = S 1 (p.val 1) ∧
      ∀ t, ‖p.val t‖ ≤ R → dist (q.val t) (S t (p.val t)) ≤ ε := by
  let goal (t : ℝ) := if t = 0 then 0 else S t (p.val t)
  let T (t : ℝ) := {z | (‖p.val t‖ ≤ R → dist z (S t (p.val t)) ≤ ε) ∧
                        (t = 0 ∨ t = 1 → z = goal t)}
  have convexT : ∀ t, Convex ℝ (T t) := by
    intro t z hz w hw a c ha hc hac
    exact ⟨fun ht => convex_closedBall _ _ (hz.1 ht) (hw.1 ht) ha hc hac,
      fun hp => by rw [hz.2 hp, hw.2 hp, ← add_smul, hac, one_smul]⟩
  have loc (t) : ∃ z, ∀ᶠ u in 𝓝 t, z ∈ T u := by
    refine ⟨goal t, Filter.Eventually.and ?_ ?_⟩
    · by_cases ht : ‖p.val t‖ ≤ R
      · exact osc p t ht
      · filter_upwards [p.val.continuous.norm.continuousAt.eventually
          (lt_mem_nhds (not_le.mp ht))] with u hu hu' using (not_lt_of_ge hu' hu).elim
    · have pin (v : ℝ) : ∀ᶠ u in 𝓝 t, u = v → t = u := by
        by_cases h : t = v
        · exact Filter.Eventually.of_forall fun _ e => h.trans e.symm
        · exact (eventually_ne_nhds h).mono fun _ hu e => (hu e).elim
      filter_upwards [pin 0, pin 1] with u a c h using congrArg _ (h.elim a c)
  obtain ⟨q, h⟩ := exists_continuous_forall_mem_convex_of_local_const convexT loc
  have h₀ : q 0 = 0 := ((h 0).2 (.inl rfl)).trans (ite_eq_left rfl)
  exact ⟨⟨q, h₀⟩, ((h 1).2 (.inr rfl)).trans (ite_eq_right one_ne_zero), fun t => (h t).1⟩

/-- No crossing even with discontinuous triangular map. Oscillation condition
checks locally along paths on the closed ball (pin to zero at 0); the same
precision must suffice for strict interior. -/
lemma solve (hS : ∀ t, b.Dag (S t)) (hR : 0 ≤ R)
    (interior : ∀ t x, ‖x‖ ≤ R → dist x (S t x) ≤ ε → ‖x‖ < R) :
    ∃ x : Start E, x.val 1 = S 1 (x.val 1) ∧
      ∀ t, ‖x.val t‖ ≤ R ∧ dist (x.val t) (S t (x.val t)) ≤ ε := by
  -- Back-substitution in paths; rows selected at truncated inputs.
  choose g endpt close using advance osc
  let z : Start E := ⟨0, rfl⟩
  obtain ⟨f, hf⟩ := exists_fill b.wf z (fun a _ => g (b.lift a))
  let x := b.lift f
  let prior i j := if b.earlier j i then f j else z
  let p i := b.lift (prior i)
  have trunc t i : (p i).val t = b.mux (fun j => if b.earlier j i then x.val t else 0) := by
    refine b.ext fun j => ?_
    change b.read j (b.mux fun j => (prior i j).val t) = _
    rw [row, row]
    dsimp only [prior]
    split
    · exact (b.row j (fun i => (f i).val t)).symm
    · rfl
  -- So both the path and the supplies are assembled from those truncated tests.
  have path t : x.val t = b.mux (fun i => (g (p i)).val t) :=
    congrArg b.mux (funext fun i => congrArg (fun q => q.val t) (hf i))
  have out t : S t (x.val t) = b.mux (fun i => S t ((p i).val t)) := by
    refine b.ext fun i => ?_
    rw [row, trunc]
    exact hS t _ _ _ fun j hj => by rw [row, ite_eq_left hj]
  refine ⟨x, ?_, ?_⟩
  · rw [out, path]
    simp only [endpt]
  have near t (ht : ‖x.val t‖ ≤ R) : dist (x.val t) (S t (x.val t)) ≤ ε := by
    rw [out, path]
    refine b.mux_dist _ _ (fun i => close _ _ ?_)
    rw [trunc]
    refine b.mux_norm _ fun j => ?_
    split
    · exact ht
    · simpa
  -- No exit from radius.
  intro u
  suffices h : ‖x.val u‖ ≤ R from ⟨h, near _ h⟩
  by_contra! h
  obtain ⟨t, ht⟩ := (isPreconnected_range x.val.continuous.norm).ordConnected.out
    (mem_range_self 0) (mem_range_self u)
    (show R ∈ Icc _ _ from ⟨by simpa [x.prop], h.le⟩)
  exact ne_of_lt (interior _ _ ht.le (near _ ht.le)) ht

end Bus

open SlotShape

namespace RawSlot

variable {w m : ℕ} {C : Type} (s : RawSlot w m C)

/-! ## Wiring into epochs -/

@[expose] public section

/-- Backward histories, newest first. -/
abbrev Tape := ℕ → s.Row

/-- Slot input of age a assembled from an epoch history (newest first).
The slot can thus be run on its own, even through all the remaining epochs,
but only its output up to this age is used. -/
def view (h : s.Tape) (a : Fin (w + 1 + 1)) : s.Row :=
  (ZPort.take a (fun i => (h i.val).1),
   fun q t => if q ≤ a.val then (h (a.val - q)).2 t q else s.blank)

/-- Supplies due in the newest epoch. -/
def give (h : s.Tape) : s.Z := ZPort.give (fun i => s.supply (s.view h i))

/-- Exact epoch equation, at the newest epoch (only). -/
def Solved (h : s.Tape) : Prop := (h 0).1 = s.give h

variable {s}

set_option backward.isDefEq.respectTransparency false in
theorem view_msg (h : s.Tape) (a : Fin (w + 1 + 1)) (l : Label w m)
    (hle : l.dst.val ≤ a.val) :
    s.read l (s.view h a).1 = s.read l (h (a.val - l.dst.val)).1 := by
  cases l <;>
    simp only [Label.dst, Fin.val_zero, Fin.val_succ, Fin.val_castSucc,
      Nat.succ_le_iff] at hle ⊢
  · rw [Nat.sub_zero]; rfl
  all_goals
    simp only [view, ZPort.take, SlotShape.read, ZPort.j, ZPort.k, ite_eq_left hle]

theorem view_ctrl (h : s.Tape) (a : Fin (w + 1 + 1)) (q t : ℕ) (hq : q ≤ a.val) :
    (s.view h a).2 q t = (h (a.val - q)).2 t q :=
  ite_eq_left hq

theorem give_msg (h : s.Tape) (l : Label w m) :
    s.read l (s.give h) = s.read l (s.supply (s.view h l.src)) := by cases l <;> rfl

/-- Prepend an epoch (controls and candidate port). -/
def push (h : s.Tape) (c : ℕ → ℕ → C) (z : s.Z) : s.Tape
  | 0 => (z, c)
  | n + 1 => h n

end

/-! ## Causality gives triangularity -/

def bus : Bus s.Z (Label w m) where
  earlier l m := l.at < m.at
  wf := wellFounded_lt.onFun
  Row := s.Fiber
  read := s.read
  mux f := ZPort.mk
    (fun a i => (f (.reg a i)).k a i)
    (fun a i => (((f (.sing a i)).j a i).1, ((f (.rate a i)).j a i).2))
    (f .packet).b
  row l _ := by cases l <;> rfl
  ext h := ZPort.ext
    (fun a => funext fun i => h (.reg a i))
    (fun a => funext fun i => Prod.ext (h (.sing a i)) (h (.rate a i)))
    (h .packet)
  mux_dist f g c h := by
    have hc := dist_nonneg.trans (h .packet)
    simp only [Prod.dist_eq, max_le_iff, dist_pi_le_iff hc] at h ⊢
    exact ⟨fun a i => (h (.reg a i)).1 a i, fun a i =>
      ⟨((h (.sing a i)).2.1 a i).1, ((h (.rate a i)).2.1 a i).2⟩, (h .packet).2.2⟩

variable {s} {h g : s.Tape}

/-- Agreement on the epoch tape before a stamp (newest epoch)
specializes to slot agreement before that stamp. -/
lemma agree_view (a : Fin (w + 1 + 1)) (r : Stamp)
    (past : ∀ n, h (n + 1) = g (n + 1))
    (ctrl : ∀ t, ctrlAt t < r → (h 0).2 t = (g 0).2 t)
    (msg : ∀ l : Label w m, l.at < r → s.read l (h 0).1 = s.read l (g 0).1) :
    s.Agree a r (s.view h a) (s.view g a) := by
  -- Access is approved at an earlier stamp. If an older year,
  -- use the past. Otherwise it is this year and approved by the epoch clock.
  have lag {X : Type} {b : ℕ} {q : Stamp} (lt : moment b q < moment a r)
      (f : s.Row → X) (e : q < r → f (h 0) = f (g 0)) :
      b ≤ a.val ∧ f (h (a.val - b)) = f (g (a.val - b)) := by
    rcases (show b < a.val ∨ b = a.val ∧ q < r from Prod.lex_def.mp lt) with ht | ⟨rfl, ht⟩
    · refine ⟨ht.le, ?_⟩
      rw [← Nat.sub_add_cancel (Nat.sub_pos_of_lt ht), past]
    · rw [Nat.sub_self]
      exact ⟨le_rfl, e ht⟩
  constructor
  · intro l lt
    obtain ⟨le, h⟩ := lag lt (fun x => s.read l x.1) (msg l)
    rw [view_msg _ _ _ le, view_msg _ _ _ le]
    exact h
  · intro b i lt
    obtain ⟨le, h⟩ := lag lt (fun x => x.2 i b) (fun lt => congrFun (ctrl i lt) b)
    rw [view_ctrl _ _ _ _ le, view_ctrl _ _ _ _ le]
    exact h

/-- At solves all that agreement follows from agreement on past and
controls, by induction along the common message stamps. -/
lemma Causal.agree (hs : s.Causal) (hh : s.Solved h) (hg : s.Solved g)
    (past : ∀ n, h (n + 1) = g (n + 1)) (a : Fin (w + 1 + 1)) (r : Stamp)
    (ctrl : ∀ t, ctrlAt t < r → (h 0).2 t = (g 0).2 t) :
    s.Agree a r (s.view h a) (s.view g a) := by
  induction r using (wellFounded_lt (α := Stamp)).induction generalizing a with
  | h r ih =>
    refine agree_view a r past ctrl fun l hl => ?_
    rw [show (h 0).1 = _ from hh, show (g 0).1 = _ from hg, give_msg, give_msg]
    exact hs _ _ _ (ih _ hl _ fun t ht => ctrl t (ht.trans hl))

/-- In a solve, all the slot inputs are ready through this node
before consuming any current controls. -/
lemma Causal.ready (hs : s.Causal) (hh : s.Solved h) (hg : s.Solved g)
    (past : ∀ n, h (n + 1) = g (n + 1)) (a : Fin (w + 1 + 1)) (i : Fin (m + 1))
    (ctrl : ∀ t < i.val, (h 0).2 t = (g 0).2 t) :
    s.Agree a (ctrlAt i) (s.view h a) (s.view g a) :=
  hs.agree hh hg past a _ fun t ht => ctrl t <|
    (show Monotone ctrlAt from StrictMono.monotone (fun _ _ => Prod.Lex.left _ _)).reflect_lt ht

def rhs (h : s.Tape) (c : ℕ → ℕ → C) (z : s.Z) : s.Z :=
  s.give (push h c z)

/-- Thus too the strict triangularity for solving a new epoch's ports. -/
lemma Causal.dag (hs : s.Causal) (h : s.Tape) (c : ℕ → ℕ → C) :
    s.bus.Dag (rhs h c) := by
  intro l x y hxy
  change s.read l (s.give _) = s.read l (s.give _)
  rw [give_msg, give_msg]
  exact hs _ _ _ (agree_view _ _ (fun _ => rfl) (fun _ _ => rfl) hxy)

/-! ## Stability -/

section

variable (s)

@[expose] public section

/-- Zero ports and blank controls. -/
def padding : s.Tape := fun _ => s.padded

def Rough (R : ℝ) (h : s.Tape) : Prop := ∀ j, ‖(h j).1‖ ≤ R

/-- `δ` bounds all the epoch residuals. -/
structure Valid (R δ : ℝ) (h : s.Tape) : Prop where
  rough : s.Rough R h
  resid (j : ℕ) : dist (h j).1 (s.give (fun i => h (i + j))) ≤ δ

/-- Stability test on the player itself. The barrier checks residuals through a
finite (player-dependent) lag L. Local oscillation and smallness near zero
are tested using η only on the age window. -/
@[mk_iff] structure Bounds (R δ η : ℝ) (L : ℕ) : Prop where
  radius_pos : 0 < R
  interior : ∀ h, s.Rough R h →
    (∀ j ≤ L, dist (h j).1 (s.give (fun i => h (i + j))) ≤ δ) →
    ‖(h 0).1‖ ≤ R / 100
  pos : 0 < η
  oscillation : ∀ h g, s.Rough R h → s.Rough R g →
    (∀ j : Fin (w + 1 + 1), dist (h j).1 (g j).1 ≤ η) → dist (s.give h) (s.give g) ≤ δ
  small : ∀ h, s.Rough R h →
    (∀ j : Fin (w + 1 + 1), dist 0 (h j).1 ≤ η) → dist 0 (s.give h) ≤ δ

end

/-- Connected to zero through valid histories (no constraints on the controls
or how they vary). -/
def Safe (R δ : ℝ) (h : s.Tape) : Prop :=
  ∃ p : ℝ → s.Tape, p 1 = h ∧ (∀ t, s.Valid R δ (p t)) ∧
    ∀ j, Continuous (fun t => (p t j).1) ∧ (p 0 j).1 = 0

variable {s} {R : ℝ}

lemma Rough.view (H : s.Rough R h) (a : Fin (w + 1 + 1)) : ‖(s.view h a).1‖ ≤ R :=
  (ZPort.norm_take a (fun i => (h i.val).1)).trans
    ((pi_norm_le_iff_of_nonempty _).mpr (fun i => H i.val))

end

variable {R δ η : ℝ} {L : ℕ} {c : ℕ → ℕ → C} {x : s.Z}

lemma Rough.push (H : s.Rough R h) (hx : ‖x‖ ≤ R) : s.Rough R (RawSlot.push h c x)
  | 0 => hx
  | j + 1 => H j

lemma Valid.push (H : s.Valid R δ h)
    (hx : ‖x‖ ≤ R) (hd : dist x (rhs h c x) ≤ δ) :
    s.Valid R δ (RawSlot.push h c x) where
  rough := H.rough.push hx
  resid
    | 0 => hd
    | j + 1 => H.resid j

lemma Safe.valid (h : s.Safe R δ g) : s.Valid R δ g := by
  obtain ⟨_, rfl, valid, _⟩ := h
  exact valid _

lemma Bounds.tight (b : s.Bounds R δ η L) (h : s.Tape) (valid : s.Valid R δ h) :
    ‖(h 0).1‖ ≤ R / 100 :=
  b.interior _ valid.rough (fun j _ => valid.resid j)

lemma Bounds.pad (b : s.Bounds R δ η L) : s.Safe R δ s.padding := by
  have h : s.Rough R s.padding := fun _ => norm_zero.trans_le b.radius_pos.le
  have e := b.small _ h (fun _ => (dist_self _).trans_le b.pos.le)
  exact ⟨fun _ => _, rfl, fun _ => ⟨h, fun _ => e⟩, fun _ => ⟨continuous_const, rfl⟩⟩

/-- Extend a safe history at arbitrary controls. -/
lemma Bounds.extend (b : s.Bounds R δ η L) (hs : s.Causal)
    (hh : s.Safe R δ h) (c : ℕ → ℕ → C) :
    ∃ x, s.Safe R δ (push h c x) ∧ s.Solved (push h c x) := by
  obtain ⟨p, rfl, valid, moves⟩ := hh
  -- Paired paths push to moving histories.
  have path (z : Bus.Start s.Z) (j) :
      Continuous (fun t => ((push (p t) c (z.val t)) j).1) ∧
      ((push (p 0) c (z.val 0)) j).1 = 0 := by
    cases j
    · exact ⟨z.val.continuous, z.prop⟩
    · exact moves _
  let S t := rhs (p t) c
  have osc (z : Bus.Start s.Z) (t : ℝ) (ht : ‖z.val t‖ ≤ R) :
      ∀ᶠ u in nhds t, ‖z.val u‖ ≤ R →
      dist (if t = 0 then 0 else S t (z.val t)) (S u (z.val u)) ≤ δ := by
    let g t := push (p t) c (z.val t)
    have near (j : Fin (w + 1 + 1)) : ∀ᶠ u in nhds t, dist (g t j).1 (g u j).1 ≤ η :=
      ((path z j).1.continuousAt.eventually (Metric.closedBall_mem_nhds _ b.pos)).mono
        fun _ h => (dist_comm _ _).trans_le h
    filter_upwards [Filter.eventually_all.mpr near] with u hu hz
    split
    · subst t
      refine b.small (g u) ((valid u).rough.push hz) fun j => ?_
      have q : (g 0 j).1 = 0 := (path z j).2
      simpa only [q] using hu j
    · exact b.oscillation (g t) (g u) ((valid t).rough.push ht) ((valid u).rough.push hz) hu
  obtain ⟨z, solved, good⟩ := s.bus.solve osc (fun t => hs.dag (p t) c) b.radius_pos.le
    (fun t x hx hd => (b.tight (push (p t) c x) ((valid t).push hx hd)).trans_lt
      (div_lt_self b.radius_pos (by norm_num)))
  exact ⟨z.val 1, ⟨fun t => push (p t) c (z.val t), rfl,
    fun t => (valid t).push (good t).1 (good t).2, path z⟩, solved⟩

end RawSlot

namespace SlotFamily

open Analysis.AsymptoticField
open Real (exp)

variable {w : ℕ} {K J B : Type}
  [NormedAddCommGroup K] [NormedAddCommGroup J] [NormedAddCommGroup B]

/-! ## Assembly estimates -/

lemma assemble_zero {S : ZPort w K J B → ZPort w K J B} (hS : S 0 = 0) :
    ZPort.assemble S (fun _ => 0) = 0 := by
  simp only [ZPort.assemble, ZPort.take_zero, hS]; rfl

variable [Scale] {F : SlotFamily w} {enc : F.Ports → ZPort w K J B → Prop}

namespace Encoding
variable (c : F.Encoding enc) {x y : F.Ports} {X Y : ZPort w K J B}
include c

lemma near (hx : enc x X) {a} (b : Ev i, ‖y i‖ ≤ scalePower a i)
    {η : RepresentativeSequence ℝ} (rη : Rapid η)
    (h : Ev i, dist (x i) (y i) ≤ η i) : enc y X := by
  have rd : Rapid (x - y) := rη.mono (h.mono fun _ h => (dist_eq_norm ..).symm.trans_le
    (h.trans (le_abs_self _)))
  obtain ⟨Y, hy, _⟩ := c.ball b
  have q : X = Y := by
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    apply le_of_forall_gt_imp_ge_of_dense
    intro e he
    rw [← Real.exp_log he]
    exact (c.iso hx hy _).mpr (rd _)
  exact q.symm ▸ hy

lemma norm (hx : enc x X) (a) : ‖X‖ ≤ exp a ↔ x ≼ scalePower a := by
  simpa using c.iso hx c.zero a

end Encoding

variable {r : ℝ} {S : ZPort w K J B → ZPort w K J B}

namespace Calibration
variable (H : F.Calibration enc S r)
include H

lemma encode_rough {h : ∀ i, (F.slot i).Tape}
    (b : Ev i, (F.slot i).Rough (scalePower (-r) i) (h i)) :
    ∃ V : ℕ → ZPort w K J B, (∀ j, enc (fun i => (h i j).1) (V j)) ∧ ∀ j, ‖V j‖ ≤ exp (-r) := by
  choose V seen bound using fun j => H.encoding.ball (b.mono fun _ h => h j)
  exact ⟨V, seen, bound⟩

/-- Taylor passes to the supplies due this epoch. -/
lemma supply {h : ∀ i, (F.slot i).Tape}
    (b : Ev i, (F.slot i).Rough (scalePower (-r) i) (h i))
    (v : Fin (w + 1 + 1) → ZPort w K J B) (seen : ∀ a, enc (fun i => (h i a.val).1) (v a)) :
    ∃ Y, enc (fun i => (F.slot i).give (h i)) Y ∧
      ‖Y - ZPort.assemble S v‖ ≤ exp (-8 * r / 5) := by
  choose Y given near using fun a => H.taylor (fun i => (F.slot i).view (h i) a)
    (b.mono fun _ hi => hi.view a) _ (H.encoding.take a seen)
  refine ⟨_, H.encoding.give given, ?_⟩
  exact (ZPort.norm_give (Y - fun i => S (ZPort.take i v))).trans
    ((pi_norm_le_iff_of_nonempty _).mpr near)

/-! ## Transfer
A single tolerance at exponent `-1.5 r`, between Taylor error
and the threshold for coercivity to tighten to strictly within
the rough ball. Rapid scale for local variation.
-/

public theorem certified [IsUltrametricDist (ZPort w K J B)] :
    Ev i, ∃ η, (F.slot i).Bounds (scalePower (-r) i) (scalePower (-3 * r / 2) i) η i := by
  let a := -3 * r / 2
  have ha : -8 * r / 5 < a := by dsimp [a]; linarith only [H.pos]
  have hq : r / 20 + a < -r := by dsimp [a]; linarith only [H.pos]
  obtain ⟨η, pos, rapid⟩ := exists_pos_rapid
  suffices b : Ev i, (F.slot i).Bounds (scalePower (-r) i) (scalePower a i) (η i) i from
    b.mono fun _ b => ⟨_, b⟩
  let : ∀ i, Nonempty ((F.slot i).Tape) := fun i => ⟨(F.slot i).padding⟩
  simp only [RawSlot.bounds_iff, holds_and]
  refine ⟨holds_of_all fun _ => scalePower_pos .., ?_, holds_of_all pos, ?_, ?_⟩
  · -- barrier
    refine holds_all_dep.mpr fun h => holds_imp.mpr fun b => holds_imp.mpr fun res => ?_
    obtain ⟨V, seen, rough⟩ := H.encode_rough b
    obtain ⟨z, hz, hz'⟩ := exists_between hq
    suffices hh : Ev i, ‖(h i 0).1‖ < scalePower z i by
      filter_upwards [hh, holds_mul_scalePower_le hz' 100] with i hi hle
      exact hi.le.trans ((le_div_iff₀' (by norm_num)).mpr hle)
    refine Growth.lt_scalePower ((H.encoding.norm (seen 0) _).mp ?_) hz
    -- Coercivity on the entire backward history.
    rw [Real.exp_add]
    refine H.coercive V ⟨_, rough⟩ (exp a) fun j => ?_
    let g i k := h i (k + j)
    obtain ⟨Y, hY, hy⟩ := H.supply (h := g)
      (b.mono fun _ b k => b (k + j)) _ (fun _ => seen _)
    simp_rw [Nat.add_comm j]
    refine um_trans ((H.encoding.iso (seen j) hY _).mpr ?_)
      (hy.trans (Real.exp_le_exp.mpr ha.le))
    apply Growth.of_le_scalePower
    have lag : Ev i, j ≤ i := Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop j)
    filter_upwards [res, lag] with i hres hi
    exact (dist_eq_norm ..).symm.trans_le (hres j hi)
  · -- Local oscillation: the two model inputs here agree.
    refine holds_all_dep.mpr fun h => holds_all_dep.mpr fun g =>
      holds_imp.mpr fun b => holds_imp.mpr fun b' => holds_imp.mpr fun near => ?_
    obtain ⟨V, seen, _⟩ := H.encode_rough b
    obtain ⟨Y, hY, hy⟩ := H.supply b _ (fun _ => seen _)
    obtain ⟨Y', hY', hy'⟩ := H.supply b' _
      (fun j => H.encoding.near (seen _) (b'.mono fun _ h => h j) rapid
        (near.mono fun _ h => h j))
    exact (((H.encoding.iso hY hY' _).mp (um_trans' hy hy')).lt_scalePower ha).mono
      fun _ hi => (dist_eq_norm ..).trans_le hi.le
  · -- small, by the same argument comparing to zero
    refine holds_all_dep.mpr fun h => holds_imp.mpr fun b => holds_imp.mpr fun near => ?_
    obtain ⟨Y, hY, hy⟩ := H.supply b _
      (fun j => H.encoding.near H.encoding.zero (b.mono fun _ h => h j) rapid
        (near.mono fun _ h => h j))
    rw [assemble_zero H.zero, sub_zero] at hy
    exact (((H.encoding.norm hY _).mp hy).lt_scalePower ha).mono fun _ h =>
      (dist_zero_left _).trans_le h.le

end Calibration
end SlotFamily

/-! ## Transposition on the whole line -/

namespace RawSlot

@[expose] public section

variable {w m : ℕ} {C : Type} (s : RawSlot w m C)
variable (ep : ℤ → s.Row)

/-- Regroup an epoch recording by slot, indexed by birth epoch. -/
def slots (b : ℤ) : s.Row :=
  (ZPort.mk
    (fun a => (ep (b + a.val)).1.k a)
    (fun a => (ep (b + (a.val + 1 : ℕ))).1.j a)
    (ep b).1.b,
   fun a i => (ep (b + a)).2 i a)

lemma surj_slots : Function.Surjective s.slots := by
  intro x
  let ep (e : ℤ) : s.Row :=
    (ZPort.mk
      (fun a => (x (e - a.val)).1.k a)
      (fun a => (x (e - (a.val + 1 : ℕ))).1.j a)
      (x e).1.b,
     fun i a => (x (e - a)).2 a i)
  refine ⟨ep, funext fun b => ?_⟩
  simp [slots, ep, ZPort.k, ZPort.j, ZPort.b, ZPort.mk]

variable {s}

lemma slots_k (e) (a : Fin (w + 1)) :
    (s.slots ep (e - a.val)).1.k a = (ep e).1.k a := by
  simp [slots, ZPort.k]

lemma slots_j (e) (a : Fin (w + 1)) :
    (s.slots ep (e - (a.val + 1 : ℕ))).1.j a = (ep e).1.j a := by
  simp [slots, ZPort.j]

lemma slots_msg (b) (l : Label w m) :
    s.read l (s.slots ep b).1 = s.read l (ep (b + l.dst.val)).1 := by
  cases l
  · rw [Label.dst, Fin.val_zero, Nat.cast_zero, add_zero]; rfl
  all_goals rfl

lemma norm_slots (b : ℤ) {R : ℝ} (h : ∀ e ≥ b, ‖(ep e).1‖ ≤ R) :
    ‖(s.slots ep b).1‖ ≤ R :=
  (ZPort.norm_le _).mpr
    ⟨fun a => (ZPort.norm_k (ep (b + a.val)).1 a).trans (h _ (by omega)),
     fun a => (ZPort.norm_j (ep (b + (a.val + 1 : ℕ))).1 a).trans (h _ (by omega)),
     (ZPort.norm_b (ep b).1).trans (h b le_rfl)⟩

lemma norm_ep {R : ℝ} (h : ∀ b, ‖(s.slots ep b).1‖ ≤ R) (e) :
    ‖(ep e).1‖ ≤ R := by
  refine (ZPort.norm_le _).mpr
    ⟨fun a => ?_, fun a => ?_, (ZPort.norm_b (s.slots ep e).1).trans (h e)⟩
  · rw [← slots_k]
    exact (ZPort.norm_k _ _).trans (h _)
  · rw [← slots_j]
    exact (ZPort.norm_j _ _).trans (h _)

/-- Epoch prefix, newest first. -/
def through (e : ℤ) : s.Tape := fun i => ep (e - i)

/-- The view at age a and the full slot input agree through that age,
hence give the same supplies now. -/
lemma agree (e : ℤ) (a : Fin (w + 1 + 1)) (r : Stamp) :
    s.Agree a r (s.view (through ep e) a) (s.slots ep (e - a.val)) := by
  have old {q t} (lt : moment q t < moment a r) :
      q ≤ a.val ∧ through ep e (a.val - q) = ep (e - a.val + q) := by
    have le : q ≤ a.val := (Prod.lex_def.mp lt).elim le_of_lt (fun h => h.1.le)
    exact ⟨le, congrArg ep (by omega)⟩
  constructor
  · intro l h
    rw [view_msg _ _ _ (old h).1, (old h).2, slots_msg]
  · intro b i h
    rw [view_ctrl _ _ _ _ (old h).1, (old h).2]
    rfl

lemma due (ca : s.Causal) (e : ℤ) :
    s.give (through ep e) =
      ZPort.give (fun a => s.supply (s.slots ep (e - a.val))) := by
  have h (l : Label w m) := ca l _ _ (agree ep e l.src l.at)
  exact ZPort.ext
    (fun a => funext fun i => h (.reg a i))
    (fun a => funext fun i => Prod.ext (h (.sing a i)) (h (.rate a i)))
    (h .packet)

end

end RawSlot

/-! ## From slots to the board

Calculate the forecast from any controls, using the solve at one epoch
given the tape through the previous. The controls will be filled in
order (epochs, then knots), so prove strict causality. Thus though
we take entire input rows for convenience, also in verifying legal
displays, all operations needed on prefixes are known then. -/

namespace RawSlot

open Board

variable {w m : ℕ} {C : Type} (s : RawSlot w m C) (cs : Controls C)

@[expose] public section

/-- Put one more epoch on the tape. Solve the triangular system. -/
def tick (h : s.Tape) (c : ℕ → ℕ → C) : s.Tape :=
  push h c (Classical.epsilon fun x => s.Solved (push h c x))

/-- Tape before epoch e. -/
def tape : ℕ → s.Tape
  | 0 => s.padding
  | e + 1 => s.tick (tape e) (fun i => cs (stamp e i))

/-- Rows in epoch order including padded past. -/
def line (e : ℤ) : s.Row := s.tape cs (e + 1).toNat 0

/-- Full input rows (in slot order). -/
def rows : ℤ → s.Row := s.slots (s.line cs)

/-- Use them in the forecast. -/
def forecast (d : s.Row → ℕ → ℕ → Site C) : Forecast C :=
  fun cs e i a => d (s.rows cs (e - (a : ℤ))) a i

/-- Computation actually stays in bounds and solves at each epoch. -/
structure Script (r : ℝ) : Prop where
  cost (e : ℤ) : ‖(s.line cs e).1‖ ≤ r / 100
  solve (e : ℕ) : s.Solved (s.tape cs (e + 1))

end

lemma line_tape (e : ℕ) : s.tape cs (e + 1) = through (s.line cs) e := by
  suffices ∀ n : ℕ, s.tape cs n = through (s.line cs) (n - 1) by simpa using this (e + 1)
  intro n
  induction n with
  | zero =>
    funext j
    unfold through line
    rw [show (_ : ℤ).toNat = 0 by omega, tape]
    rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_sub_cancel_right]
    funext j
    cases j with
    | zero => simp [through, line]
    | succ j =>
      rw [tape]
      change s.tape cs n j = _
      rw [ih]
      exact congrArg (s.line cs) (by omega)

public lemma ctrl (e a i : ℕ) : (s.rows cs (e - (a : ℤ))).2 a i = cs (stamp e i) a := by
  simp only [rows, slots, sub_add_cancel, line, ← Nat.cast_succ, Int.toNat_natCast, tape]
  rfl

variable {s} {r δ η : ℝ} {L : ℕ}

lemma Bounds.tick (b : s.Bounds r δ η L) (ca : s.Causal)
    {h} (ok : s.Safe r δ h) (c) : s.Safe r δ (s.tick h c) ∧ s.Solved (s.tick h c) := by
  obtain ⟨x, hx, solve⟩ := b.extend ca ok c
  have hy := Classical.epsilon_spec (show ∃ y, s.Solved (push h c y) from ⟨x, solve⟩)
  have eq : (Classical.epsilon fun y => s.Solved (push h c y)) = x :=
    s.bus.unique (ca.dag h c) hy solve
  rw [RawSlot.tick, eq]
  exact ⟨hx, solve⟩

public lemma Bounds.script (b : s.Bounds r δ η L) (ca : s.Causal) (cs) : s.Script cs r := by
  have safe (e) : s.Safe r δ (s.tape cs e) := by
    induction e with
    | zero => rw [tape]; exact b.pad
    | succ e ih => rw [tape]; exact (b.tick ca ih _).1
  refine ⟨fun _ => b.tight _ (safe _).valid, fun e => ?_⟩
  rw [tape]
  exact (b.tick ca (safe e) _).2

lemma launch_agree (a : ℕ) :
    s.Agree a issueAt (s.rows cs (-(a : ℤ))) s.padded := by
  have old {q t} (lt : moment q t < moment a issueAt) :
      s.line cs (-a + q) = s.padded := by
    rcases Prod.lex_def.mp lt with h | ⟨_, lt⟩
    · change q < a at h
      rw [line, show (_ : ℤ).toNat = 0 by omega, tape]
      rfl
    · exact (not_lt_bot lt).elim
  constructor
  · intro l lt
    rw [rows, slots_msg, old lt]
  · intro q i lt
    simp only [rows, slots, old lt]
    rfl

variable {cs}
namespace Script

variable (g : s.Script cs r)
include g

public lemma norm (b) : ‖(s.rows cs b).1‖ ≤ r / 100 :=
  norm_slots _ _ fun _ _ => g.cost _

variable (ca : s.Causal)
include ca

lemma sent (e : ℕ) :
    (s.line cs e).1 =
      ZPort.give (fun a => s.supply (s.rows cs (e - (a.val : ℤ)))) := by
  have h := g.solve e
  rw [line_tape, Solved, due _ ca] at h
  simpa only [rows, through, Nat.cast_zero, sub_zero] using h

public lemma k (e : ℕ) (a : Fin (w + 1)) :
    (s.rows cs ((e : ℤ) - a.val)).1.k a =
      (s.supply (s.rows cs ((e : ℤ) - (a.val + 1 : ℕ)))).k a := by
  rw [rows, slots_k, g.sent ca]
  rfl

public lemma j (e : ℕ) (a : Fin (w + 1)) :
    (s.rows cs ((e : ℤ) - (a.val + 1 : ℕ))).1.j a =
      (s.supply (s.rows cs ((e : ℤ) - a.val))).j a := by
  rw [rows, slots_j, g.sent ca]
  rfl

public lemma b (e : ℕ) :
    (s.rows cs e).1.b = (s.supply (s.rows cs ((e : ℤ) - 1))).b := by
  change (s.line cs e).1.b = _
  rw [g.sent ca]
  rfl

public lemma first : (s.rows cs 0).1.b = (s.supply s.padded).b :=
  (g.b ca 0).trans (ca .packet _ _ (launch_agree cs 1))

/-- Readiness of the rows in the window. -/
public lemma causal {ts} (g' : s.Script ts r) (e) (i : Fin (m + 1))
    (h : ∀ j < stamp e i.val, cs j = ts j) (a : Fin (w + 1 + 1)) :
    s.Agree a (ctrlAt i.val)
      (s.rows cs ((e : ℤ) - a.val)) (s.rows ts ((e : ℤ) - a.val)) := by
  have tape_eq n (hn : n ≤ e) : s.tape cs n = s.tape ts n := by
    induction n with
    | zero => rw [tape, tape]
    | succ n ih =>
      rw [tape, tape, ih (by omega)]
      exact congrArg _ (funext fun j => h _ (Prod.Lex.left _ _ hn))
  have same := ca.ready (g.solve e) (g'.solve e)
    (fun j => by rw [tape, tape]; exact congrFun (tape_eq e le_rfl) j) a i
    (fun j hj => by rw [tape, tape]; exact h _ (Prod.Lex.right _ hj))
  rw [line_tape, line_tape] at same
  have c := agree (s.line cs) e a (ctrlAt i.val)
  have t := agree (s.line ts) e a (ctrlAt i.val)
  exact ⟨fun l h => (c.msg l h).symm.trans ((same.msg l h).trans (t.msg l h)),
    fun b j h => (c.ctrl b j h).symm.trans ((same.ctrl b j h).trans (t.ctrl b j h))⟩

end Script

/-- This generic slot forecast works for every legal display. -/
public theorem Bounds.strategy (b : s.Bounds r δ η L) (ca : s.Causal)
    {p d} (law : s.Legal p r d) : Wins p (s.forecast d) := by
  have g := b.script ca
  have small cs a := ((g cs).norm a).trans (div_le_self b.radius_pos.le (by norm_num))
  have width : p.W = w + 1 := congrArg Nat.succ law.width
  constructor
  · intro cs e
    constructor
    · intro a ha
      rw [width] at ha
      have h := law.year _ (small cs (e - (a : ℤ))) _ ha
      simp_rw [funext (s.ctrl cs e a)] at h
      exact h
    · intro i hi a ha
      rw [width] at ha
      rw [law.mesh] at hi
      let x := s.rows cs ((e : ℤ) - (a + 1 : ℕ))
      let y := s.rows cs ((e : ℤ) - a)
      let j : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
      exact law.adjacent x y (small cs _) (small cs _) ⟨a, ha⟩ j
        (congrFun ((g cs).k ca e ⟨a, ha⟩) j)
        (congrFun ((g cs).j ca e ⟨a, ha⟩) j)
  · intro cs a ha
    rw [width] at ha
    simp only [forecast, Nat.cast_zero, zero_sub]
    refine law.preload _ (small cs _) a ha ?_
    unfold Launch
    split
    · subst a; simpa using (g cs).first ca
    · exact launch_agree cs a
  · intro cs e
    rw [law.mesh]
    constructor
    · simp only [forecast, Nat.cast_zero, sub_zero]
      exact law.issues _ _ (small cs _) (small cs _) (by simpa using (g cs).b ca (e + 1))
    · intro a ha
      rw [width] at ha
      simp only [forecast, Nat.cast_add, add_sub_add_right_eq_sub]
      exact law.survives _ (small cs _) _ ha
  · intro cs ts e i hi h a ha
    rw [law.mesh] at hi
    rw [width] at ha
    exact law.causal _ _ a ha i hi ((g cs).causal ca (g ts) e ⟨i, Nat.lt_succ_of_le hi⟩ h
      ⟨a, Nat.lt_succ_of_le ha⟩)

end RawSlot

/-- The local slot criterion gives a board strategy. -/
public theorem SoloSlot.toBoard {N : ℕ → ℕ} (h : SoloSlot N) :
    ∃ p : GeoBudget, p.P ^ N p.k ≤ p.J ∧ Board.Builds p := by
  obtain ⟨_, w, K, J, B, _, _, _, _, F, seen, S, r, cal, legal⟩ := h
  obtain ⟨i, ⟨_, b⟩, ca, p, large, d, law⟩ := (cal.certified.and legal).exists
  exact ⟨p, large, _, (F.slot i).blank, _, b.strategy ca law⟩

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
