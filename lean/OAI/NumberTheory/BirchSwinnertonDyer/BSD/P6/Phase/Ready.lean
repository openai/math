module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ForestMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Crossings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox

/-!
# Short seam phases: admissibility

`Ready` requires suitable phase parameters and a fee covering a seam
envelope of thickness H and span at most 1/2. For a sawtooth phase of
depth j, `Fund` reserves an extra H·j in each row.

-/

@[expose] public noncomputable section
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 Time BSD.Bound
open scoped Cut

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I J : Type} {u : I → ℝ} {v : J → ℝ} {P : Rail u}

variable {W V : WX C}

/-- At the receiver charge this archimedean pole for the phase. -/
def feeCap (W : WX C) (f : W.Depth) : W.Cap :=
  (Places.const W.b.u (.infinite ())).single f

def charge (e : Crossing W) (f : W.Depth) : W.T :=
  W.pole e.y (feeCap W f)

lemma charge_mono (e : Crossing W) {f g : W.Depth} (h : f ≤ g) :
    charge e f ≤ charge e g :=
  (W.pole_le ..).mpr ((Places.single_le_single ..).mpr h)

lemma arch_nonneg {f : W.Depth} (h : 0 ≤ f) : 0 ≤ feeCap W f := by
  simpa [feeCap] using
    (Places.single_le_single (Places.const W.b.u (.infinite ())) 0 f).mpr h

lemma charge_nonneg (e : Crossing W) {f : W.Depth} (h : 0 ≤ f) :
    0 ≤ charge e f :=
  map_nonneg _ (arch_nonneg h)

/-- Reindex fee along a step. -/
abbrev feeStep (k : W.Step V) (f : W.Depth) : V.Depth :=
  Ctrl.reindex k.r k.linLe.lin f

lemma step_charge (k : W.Step V) (e : Crossing W) (f : W.Depth) :
    k.tm.lin (charge e f) = charge (e.step k) (feeStep k f) :=
  k.tm_pole ..

/-- Unit mesh stripes for origin o. -/
def grid (o : ℝ) : Ticks where
  o := o
  h := 1
  pos := zero_lt_one

/-- All times lie in the unit interval starting at o. -/
def Range (e : Crossing W) (o : W.α → ℝ) : Prop :=
  ∀ i, (e.p i).times ⊆ Set.Ico (o i) (o i + 1)

/-- Short seam, physical envelope of thickness H and span ≤1/2. -/
def Thin (e : Crossing W) (H : W.α → ℝ) : Prop :=
  ∀ i, Envelope (e.p i) (H i) (1/2)

/-- Prescriptions for phases. -/
inductive Flavor (I : Type)
  /-- exp(−z (t + b)). -/
  | exp (b : I → ℝ)
  /-- exp(−z frac(2^j (t − o))). -/
  | saw (o : I → ℝ) (j : I → ℕ)
  /-- 1 if floor(t − o) odd, 0 otherwise. -/
  | stripe (o : I → ℝ)

def Flavor.extra : Flavor I → I → ℕ
  | .saw _ j => j
  | _ => 0

def Flavor.reindex (F : Flavor I) (r : J → I) : Flavor J :=
  match F with
  | .exp b => .exp (b ∘ r)
  | .saw o j => .saw (o ∘ r) (j ∘ r)
  | .stripe o => .stripe (o ∘ r)

lemma Flavor.extra_reindex (F : Flavor I) (r : J → I) :
    (F.reindex r).extra = F.extra ∘ r := by cases F <;> rfl

lemma Flavor.reindex_id (F : Flavor I) : F.reindex id = F := by cases F <;> rfl

lemma Flavor.reindex_comp {K : Type} (F : Flavor I) (r : J → I) (q : K → J) :
    F.reindex (r ∘ q) = (F.reindex r).reindex q := by cases F <;> rfl

/-- Support requirement. -/
structure Fits (P : Rail u) (a : I → ℝ) : Prop where
  size : ∃ c : ℝ, 0 < c ∧ ∀ i, |a i| ≤ c * P.roof i
  pos : P.bi = false → 0 ≤ a

lemma Fits.zero (P : Rail u) : Fits P 0 :=
  ⟨⟨1, one_pos, fun i => by simp [(P.roof_pos i).le]⟩,fun _ => le_rfl⟩

lemma Fits.const (P : Rail u) (x : ℝ) (h : P.bi = false → 0 ≤ x) :
    Fits P (fun _ => x) where
  size := ⟨|x| + 1, by positivity, fun i =>
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (P.one_le_roof i))⟩
  pos b _ := h b

variable {Q : Rail v} {r : J → I}
lemma Fits.pass {a : I → ℝ} (h : Fits P a) (hr : P.Pass Q r) :
    Fits Q (a ∘ r) := by
  obtain ⟨c,hc,bc⟩ := h.size
  obtain ⟨d,hd,bd⟩ := hr.roof
  refine ⟨⟨_, mul_pos hc hd, fun j => (bc _).trans ?_⟩, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (bd j) hc.le).trans (mul_assoc ..).ge
  · intro b j
    have p : P.bi = false := Bool.eq_false_iff.mpr fun g => Bool.false_ne_true
      (b.symm.trans (hr.bi g))
    exact h.pos p _

/-- Reserve the ordinary allowance plus H times depth j. -/
def Fund (P : Rail u) (H : I → ℝ) (j : I → ℕ) (f : I → ℝ) :=
  P.Reserve H (fun i => f i - H i * j i)

lemma fund_zero (P : Rail u) (H f : I → ℝ) :
    Fund P H 0 f ↔ P.Reserve H f := by simp [Fund]

lemma fund_iff (P : Rail u) (H : I → ℝ) (j : I → ℕ) (f : I → ℝ) :
    Fund P H j f ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ i, H i * (1000000 + ε * (P.N i + 1) + j i) ≤ f i := by
  simp only [Fund,Rail.Reserve,le_sub_iff_add_le,mul_add]

namespace Fund

variable {H f : I → ℝ} {j : I → ℕ}

lemma nonneg (h : Fund P H j f) (i) (hi : 0 ≤ H i) : 0 ≤ f i :=
  (mul_nonneg hi (Nat.cast_nonneg (j i))).trans (sub_nonneg.mp (Rail.Reserve.nonneg h i hi))

lemma mono {g : I → ℝ} (h : Fund P H j f) (le : f ≤ g) :
    Fund P H j g :=
  Rail.Reserve.mono h le_rfl (fun i => sub_le_sub (le i) le_rfl)

lemma pass (h : Fund P H j f) (hH : ∀ i, 0 ≤ H i) (hr : P.Pass Q r) :
    Fund Q (H ∘ r) (j ∘ r) (f ∘ r) :=
  Rail.Reserve.pass h hH hr

end Fund

def Suitable (P : Rail u) (e : Crossing (hs.wx u)) : Flavor I → Prop
  | .exp b => Lin u b ∧ ∃ o, Range e o ∧ Fits P (o + b)
  | .saw o j => ExpLin u (fun i => (j i : ℝ)) ∧ Range e o
  | .stripe _ => True

/-- Admissible phase at the given charge. -/
structure Ready (P : Rail u) (e : Crossing (hs.wx u)) (f : (hs.wx u).Depth) (F : Flavor I)
    : Prop where
  suitable : Suitable P e F
  paid : ∃ H, Thin e H ∧ Fund P H F.extra f

variable {e : Crossing (hs.wx u)} {f : (hs.wx u).Depth} {F : Flavor I}

namespace Ready

lemma nonneg (h : Ready P e f F) : 0 ≤ f := by
  obtain ⟨_, hH,g⟩ := h.paid
  exact fun i => g.nonneg i (hH i).nonneg

lemma charge_nonneg (h : Ready P e f F) : 0 ≤ charge e f :=
  Phase.charge_nonneg e h.nonneg

lemma more (h : Ready P e f F) {g : (hs.wx u).Depth} (le : f ≤ g) :
    Ready P e g F :=
  let ⟨H, hH,k⟩ := h.paid
  ⟨h.suitable,H,hH,k.mono le⟩

variable {H o b : I → ℝ}

lemma exp (thin : Thin e H) (pay : P.Reserve H f)
    (hb : Lin u b) (ho : Range e o) (ok : Fits P (o + b)) :
    Ready P e f (.exp b) :=
  ⟨⟨hb, o, ho, ok⟩,H,thin,(fund_zero ..).mpr pay⟩

lemma ordinary (thin : Thin e H) (pay : P.Reserve H f)
    (ho : Range e o) (ok : Fits P o) :
    Ready P e f (.exp 0) :=
  .exp thin pay (Lin.const _ _) ho (by simpa)

lemma saw {j : I → ℕ} (thin : Thin e H) (pay : Fund P H j f)
    (hj : ExpLin u (fun i => (j i : ℝ))) (ho : Range e o) :
    Ready P e f (.saw o j) :=
  ⟨⟨hj,ho⟩,H,thin,pay⟩

lemma stripe (thin : Thin e H) (pay : P.Reserve H f) (o : I → ℝ) :
    Ready P e f (.stripe o) :=
  ⟨trivial,H,thin,(fund_zero ..).mpr pay⟩

end Ready

/-! ### Steps -/

lemma Range.step {e : Crossing W} {o} (h : Range e o) (k : W.Step V) :
    Range (e.step k) (o ∘ k.r) :=
  fun _ => h _

lemma Thin.step {e : Crossing W} {H} (h : Thin e H) (k : W.Step V) :
    Thin (e.step k) (H ∘ k.r) :=
  fun _ => h _

variable {t : Finset ℝ} {ht : C.Zone t}

lemma Suitable.step (h : Suitable P e F) (k : (hs.wx u).Step (ht.wx v)) (hr : P.Pass Q k.r) :
    Suitable Q (e.step k) (F.reindex k.r) := by
  cases F with
  | exp b =>
    obtain ⟨hb,o,ho,g⟩ := h
    exact ⟨(hb.comp k.r).mono hr.param, o ∘ k.r, ho.step k, g.pass hr⟩
  | saw o j =>
    obtain ⟨hj,ho⟩ := h
    exact ⟨(hj.comp k.r).mono hr.param,ho.step k⟩
  | stripe _ => exact True.intro

lemma Ready.step (h : Ready P e f F) (k : (hs.wx u).Step (ht.wx v)) (hr : P.Pass Q k.r) :
    Ready Q (e.step k) (feeStep k f) (F.reindex k.r) := by
  obtain ⟨H,thin,g⟩ := h.paid
  refine ⟨h.suitable.step k hr, H ∘ k.r, thin.step k, ?_⟩
  rw [Flavor.extra_reindex]
  exact g.pass (fun i => (thin i).nonneg) hr

lemma Ready.pass (h : Ready P e f F) (hr : P.Pass Q r) :
    Ready Q (e.step (hs.step r hr.param)) (feeStep (hs.step r hr.param) f) (F.reindex r) :=
  h.step (hs.step r hr.param) hr

/-! ### Slots -/

/-- Forest of (not necessarily paid) short edges, with no marks. -/
abbrev Free (W : WX C) : List (Cut W.T) → Prop :=
  P2.Forest ⊥ (LegTwist.Edge fun q => Seam.Short W.b.u q.val)

lemma free_edge (e : Crossing W) : Free W [e.cut] :=
  Forest.edge e.ne (.seam _ e.short)

/-- Slot lives on this seam, integrally. -/
abbrev Forced (e : Crossing W) (w : W.α → Wrd W.I) (ps : List (Cut W.T)) : Prop :=
  QSlot.Restr (W.XG (.clear _) w) [e.cut] ps

lemma forced_single (e : Crossing W) (w : W.α → Wrd W.I)
    {ps : List (Cut W.T)} (eq : ps = [e.cut]) :
    Forced e w ps := by
  subst ps
  exact QSlot.killed_of_subset _ (List.Subset.refl _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase
