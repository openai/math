module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Fare
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Local
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising

/-!
# Packing the raw ports

* slot shape on knot messages (IV.GP)
* packing from raw to asymptotic ports (valuation isometry)
* `fine_pack`: any dispatched freight can be represented thus
* inputs: `envelope`, with centered clipping; `recv` stitches the years.
  We prove causal timing through the slot cutoffs.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Mesh

/-- Additive isometry. (`LinearIsometry` over ℤ is a way to spell this.) -/
abbrev Emb (E F : Type*) [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] := E →ₗᵢ[ℤ] F

def Emb.of {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (f : E → F) (h : ∀ x y, f (x + y) = f x + f y) (n : ∀ x, ‖f x‖ = ‖x‖) : Emb E F :=
  ⟨(AddMonoidHom.mk' f h).toIntLinearMap, n⟩

/-!
## Slice alphabets

Epoch messages are stored at positive knots. No message is encoded
at the year-end knot, nor before a zero-time jump. This matters
for chronological claims, but also for isometry on encoding.
-/

section

open Analysis.AsymptoticField Calendar Age Set

/-!
Re-interpretation of a finite indicator array with arbitrary values;
in particular no continuity of the value assignment is needed.
-/

private theorem staircase {α E : Type*} [Finite α] [TopologicalSpace E]
    (x y : α → ℝ) (f : Set α → E) :
    IsCad (fun t => f {a | t ∈ Ico (x a) (y a)}) := by
  -- Work with a discrete topology on propositions.
  let : TopologicalSpace Prop := ⊥
  have : DiscreteTopology Prop := ⟨rfl⟩
  have cad : IsCad (fun t a => t ∈ Ico (x a) (y a)) := by
    refine IsCad.pi fun a => ?_
    convert IsCad.splice (.const False) (.splice (.const True) (.const False) (y a)) (x a) using 1
    simp [mem_Ico]
  exact cad.map (g := fun s => f {a | s a}) continuous_of_discreteTopology

variable [Scale] [Params] [Calendar] {i n : ℕ} {t : ℝ}

abbrev Knot (i : ℕ) := Fin (K i + 1)

def knot {j} (hj : Positive i j) : Knot i := ⟨j, Nat.lt_succ_of_lt hj.lt⟩

theorem slice_before {a j b k} (ht : t ∈ slice i b k) (lt : t < time i a j) :
    Before b k a j := by
  rcases lt_trichotomy b a with h | rfl | h
  · exact .inl h
  · exact .inr ⟨rfl, not_le.mp ((slice_le_iff ht).not.mp lt.not_ge)⟩
  · exact (lt.not_ge ((time_compare h).trans ht.1)).elim

section Stair
variable {E : Type*} [Zero E] (f : Fin n → Knot i → E)

open Classical in
def stair (t : ℝ) : E :=
  let read : Set (Fin n × Knot i) → E :=
    fun s => if h : s.Nonempty then f h.choose.1 h.choose.2 else 0
  read {p | t ∈ slice i p.1 p.2}

theorem stair_eq {a : Fin n} {j : Knot i} (ht : t ∈ slice i a j) :
    stair f t = f a j := by
  have h : {p : Fin n × Knot i | t ∈ slice i p.1 p.2}.Nonempty := ⟨(a, j), ht⟩
  dsimp only [stair]
  rw [dite_eq_left h]
  obtain ⟨ak, bk⟩ := slice_unique h.choose_spec ht
  rw [Fin.ext ak, Fin.ext bk]

theorem stair_zero (ht : t ∉ Ico 0 (R.start i n)) : stair f t = 0 := by
  dsimp only [stair]
  rw [dite_eq_right]
  rintro ⟨⟨a, j⟩, hj⟩
  obtain ⟨lo, hi⟩ := slice_window hj
  exact ht ⟨((R.good i).start_nonneg _).trans lo,
    hi.trans_le ((R.good i).start_strict.monotone a.isLt)⟩

theorem stair_stepwise : MapsCad (stair f) := by
  classical
  intro Y _ g
  exact staircase
    (fun p : Fin n × Knot i => time i p.1 p.2)
    (fun p => time i p.1 (p.2.val + 1))
    (fun s => g (if h : s.Nonempty then f h.choose.1 h.choose.2 else 0))

theorem time_cases (i n) (t) :
    (∃ (a : Fin n) (j : Knot i), t ∈ slice i a j) ∨ t ∉ Ico 0 (R.start i n) := by
  by_cases ht : t ∈ Ico 0 (R.start i n)
  · obtain ⟨a, ha, j, hj⟩ := exists_year_slice ht
    exact .inl ⟨⟨a, ha⟩, knot (slice_positive hj), hj⟩
  · exact .inr ht

theorem year_cases (i) (t) :
    (∃ j : Knot i, t ∈ slice i 0 j) ∨ t ∉ Ico 0 1 := by
  simpa [R.start, IV.Age.Clock.start_one] using time_cases i 1 t

end Stair

section Hold

variable {E : Type*} [Zero E] (f : Knot i → E)

def hold : ℝ → E := stair (fun _ : Fin 1 => f)

theorem hold_eq {j : Knot i} (ht : t ∈ slice i 0 j) : hold f t = f j :=
  stair_eq (a := (0 : Fin 1)) _ ht

theorem hold_zero (ht : t ∉ Ico 0 1) : hold f t = 0 :=
  stair_zero _ (by simpa [R.start, IV.Age.Clock.start_one] using ht)

/-- Also useful for strongly càdlàg ingredients (no continuity of
the re-interpretation needed). -/
theorem hold_map : MapsCad (hold f) :=
  stair_stepwise (fun _ : Fin 1 => f)

end Hold

section Letters

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A message letter; forced zero at any non-positive knot. -/
def symbol (j : Knot i) : Submodule ℝ E where
  carrier := {x | ¬ Positive i j → x = 0}
  zero_mem' _ := rfl
  add_mem' hx hy h := by rw [hx h, hy h, add_zero]
  smul_mem' c _ hx h := by rw [hx h, smul_zero]

def Letter (j : Knot i) : Type _ := symbol E j
  deriving SeminormedAddCommGroup, NormedSpace ℝ

abbrev Line (i : ℕ) := ∀ j : Knot i, Letter E j

variable {E}

namespace Letter

variable {j : Knot i}

def val (x : Letter E j) : E := x.1

theorem vanishes (x : Letter E j) (hj : ¬ Positive i j) : x.val = 0 := x.2 hj

end Letter

open Classical in
def press (j : Knot i) (x : E) : Letter E j :=
  if h : Positive i j then ⟨x, fun h' => (h' h).elim⟩ else 0

theorem val_press {j : Knot i} (hj : Positive i j) (x : E) :
    (press j x).val = x := by erw [press, dite_eq_left hj]; rfl

theorem press_eq {j : Knot i} {x y : E} (h : Positive i j → x = y) :
    press j x = press j y := by
  by_cases hj : Positive i j
  · exact congrArg _ (h hj)
  · simp [press, hj]

/-- Encoding as an epoch history. -/
def expand : Emb (Line E i) (Cad E) := by
  refine Emb.of (fun f => Cad.mk _ (hold_map (fun j => (f j).val) id)) (fun x y => ?_) (fun x => ?_)
  · refine Cad.ext fun t => ?_
    dsimp only [id, Cad.mk_apply, Cad.add_apply]
    rcases year_cases i t with ⟨j, hj⟩ | ht
    · rw [hold_eq _ hj, hold_eq _ hj, hold_eq _ hj]
      rfl
    · rw [hold_zero _ ht, hold_zero _ ht, hold_zero _ ht, add_zero]
  · refine le_antisymm (Cad.norm_le fun t => ?_)
      ((pi_norm_le_iff_of_nonempty _).mpr fun j => ?_)
    · change ‖hold (fun j => (x j).val) _‖ ≤ _
      rcases year_cases i t with ⟨j, hj⟩ | ht
      · rw [hold_eq _ hj]
        exact norm_le_pi_norm x j
      · rw [hold_zero _ ht, norm_zero]
        exact norm_nonneg _
    · change ‖(x j).val‖ ≤ _
      by_cases hj : Positive i j
      · refine le_trans ?_ (Cad.norm_apply_le _ (time i 0 j))
        change _ ≤ ‖hold (fun j => (x j).val) _‖
        rw [hold_eq _ (slice_left hj)]
      · rw [(x j).vanishes hj, norm_zero]
        exact norm_nonneg _

theorem expand_eq (f : Line E i) {j : Knot i} (ht : t ∈ slice i 0 j) :
    expand f t = (f j).val := hold_eq (fun j => (f j).val) ht

theorem expand_zero (f : Line E i) (ht : t ∉ Ico 0 1) :
    expand f t = 0 := hold_zero (fun j => (f j).val) ht

/-- Reading off a history (including just a slice-tagged array). -/
def readLine (f : Knot i → E) : Line E i := fun j => press j (f j)

theorem expand_readLine (f : Knot i → E) {j : Knot i} (ht : t ∈ slice i 0 j) :
    expand (readLine f) t = f j := (expand_eq _ ht).trans (val_press (slice_positive ht) _)

end Letters

end

section

/-! ## The control staircase -/

open Analysis.AsymptoticField Calendar PhysicalCascade

variable [SlotSession] [Scale] [Params] [Calendar] [Almanac]
  (c : ∀ i, Session i → ℕ → ℕ → Ctrl)

def vents {i} (s : Session i) (a : Fin (maxAge + 1)) (j : Knot i) : Flow :=
  vent i a j (c i s a j)

abbrev command : Command where
  ctrl := c _
  gust s := stair (vents c s)

theorem cabled (h : ∀ {i} {s s' : Session i} {a j}, Past s s' a j → ∀ {b k},
    Before b k a j → c i s b k = c i s' b k) : letI := command c; Cabled := by
  let := command c
  refine ⟨fun s => stair_stepwise (vents c s), ?_, ?_, h, ?_, ?_⟩
  · intro i s a j t ha ht
    exact stair_eq (vents c s) (a := ⟨a, Nat.lt_succ_of_le ha⟩)
      (j := knot (slice_positive ht)) ht
  · intro i s t
    rcases time_cases i (maxAge + 1) t with ⟨a, j, ht⟩ | ht
    · exact .inr ⟨_, Nat.le_of_lt_succ a.isLt, _, slice_positive ht, ht⟩
    · exact .inl (stair_zero (vents c s) ht)
  · intro i s s' a j past t lt
    change stair (vents c s) t = stair (vents c s') t
    rcases time_cases i (maxAge + 1) t with ⟨b, k, ht⟩ | ht
    · rw [stair_eq _ ht, stair_eq _ ht]
      exact congrArg _ (h past (slice_before ht lt))
    · rw [stair_zero _ ht, stair_zero _ ht]
  · intro i s blank t
    rcases time_cases i (maxAge + 1) t with ⟨a, j, ht⟩ | ht
    · refine (stair_eq (vents c s) ht).trans ?_
      change vent _ _ _ (ctrl _ _ _) = _
      simp [blank _ _, vent]
    · exact stair_zero (vents c s) ht

end

/-! ## Raw packing by componentwise additive isometries -/

section

variable {E F G H : Type*}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  [SeminormedAddCommGroup G] [SeminormedAddCommGroup H]

namespace Emb

def pair (f : Emb E F) (g : Emb G H) : Emb (E × G) (F × H) :=
  Emb.of (fun x => (f x.1, g x.2))
    (fun _ _ => Prod.ext (map_add ..) (map_add ..))
    (by simp [Prod.norm_def])

variable {α : Type*} [Fintype α] [Nonempty α]

def array (f : Emb E F) : Emb (α → E) (α → F) :=
  Emb.of (fun x a => f (x a))
    (fun _ _ => funext fun _ => map_add ..)
    (fun _ => eq_of_forall_ge_iff fun _ => by simp [pi_norm_le_iff_of_nonempty])

def split {E F : α → Type*}
    [∀ a, SeminormedAddCommGroup (E a)] [∀ a, SeminormedAddCommGroup (F a)] :
    Emb (∀ a, E a × F a) ((∀ a, E a) × (∀ a, F a)) :=
  Emb.of (fun x => (fun a => (x a).1, fun a => (x a).2))
    (fun _ _ => rfl) (fun _ => eq_of_forall_ge_iff fun _ => by
      simp [Prod.norm_def, pi_norm_le_iff_of_nonempty, forall_and])

end Emb
end

section

open Analysis.AsymptoticField RegularStages Budget ControllerOperation CascadeTransport Calendar
open scoped FastCol

variable [Scale]

namespace Emb

variable {E F : ℕ → Type} [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {X : Type} [Model X F] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X F]

def Packs (p : ∀ i, Emb (E i) (F i)) (x : ∀ i, E i) (a : X) : Prop :=
  Represents (fun i => p i (x i)) a

namespace Packs

variable {p : ∀ i, Emb (E i) (F i)} {x y : ∀ i, E i} {a b : X}

theorem congr (h : Packs p x a) (he : Ev i, x i = y i) : Packs p y a :=
  Represents.congr h (he.mono fun _ => congrArg _)

theorem add (h : Packs p x a) (h' : Packs p y b) :
    Packs p (fun i => x i + y i) (a + b) :=
  (Represents.add h h').congr (holds_of_all fun i => (map_add (p i) _ _).symm)

theorem sub (h : Packs p x a) (h' : Packs p y b) :
    Packs p (fun i => x i - y i) (a - b) :=
  (Represents.sub h h').congr (holds_of_all fun i => (map_sub (p i) _ _).symm)

theorem norm_le (h : Packs p x a) {r} :
    ‖a‖ ≤ Real.exp r ↔ x ≼ scalePower r := by
  rw [Represents.norm_le_exp_iff h]
  exact ⟨fun h => h.mono (holds_of_all fun i => ((p i).norm_map _).ge),
    fun h => h.mono (holds_of_all fun i => ((p i).norm_map _).le)⟩

end Packs

variable (p : ∀ i, Emb (E i) (F i))

theorem packs_zero : Packs p (fun _ => 0) (0 : X) :=
  Represents.zero.congr (holds_of_all fun i => (map_zero (p i)).symm)

theorem packs_ball {x : ∀ i, E i} {r}
    (hx : Ev i, ‖x i‖ ≤ scalePower r i) : ∃ a : X, Packs p x a ∧ ‖a‖ ≤ Real.exp r := by
  have h : (fun i => p i (x i)) ≼ scalePower r :=
    Growth.of_le_scalePower (hx.mono fun i hi => ((p i).norm_map _).trans_le hi)
  obtain ⟨a, ha⟩ := (poly_iff_represents (X := X)).mp h.polyGrowth
  exact ⟨a, ha, ha.norm_le_exp_iff.mpr h⟩

end Emb

/-! ## Port alphabets -/

open scoped Arrow.RawVS

variable [Params] [Width]

abbrev Packet (i : ℕ) := (SideQ .issue).raw i

/-- Raw model freight; the target of packing. -/
abbrev RawFreight (i : ℕ) :=
  ZPort width (KPort.raw i) (JPort.raw i) (Packet i)

variable [Calendar]

open FrameRegistration (HighJet)

abbrev Regular (i : ℕ) := Line HighJet i

abbrev Singular (i : ℕ) :=
  ∀ j : Knot i, Letter HighJet j × Letter ℝ j × Letter ℝ j

/-- The raw port, for slot supplies and deliveries. -/
abbrev Port (i : ℕ) := ZPort width (Regular i) (Singular i) (Packet i)

abbrev Row (i : ℕ) := Port i × (ℕ → ℕ → PhysicalCascade.Ctrl)

namespace Fast

-- Cache some expensive instance searches for the payloads.
variable {i : ℕ} {k : Crew}

fast_instances ((CapsuleExposure.Batch .issue k).raw i) [SeminormedAddCommGroup, NormedSpace ℝ]
fast_instances (Packet i) [SeminormedAddCommGroup, Norm, NormedSpace ℝ]
fast_instances (Regular i) [SeminormedAddCommGroup]
fast_instances (Singular i) [SeminormedAddCommGroup]
fast_instances (Port i) [SeminormedAddCommGroup, Norm]
fast_instances (RawFreight i) [SeminormedAddCommGroup, NormedSpace ℝ]
fast_instances Freight [NormedAddCommGroup, SeminormedAddCommGroup, Norm, NormedSpace 𝓡]

scoped instance (priority := high) : ModelNorm Freight RawFreight := inferInstance

end Fast

open scoped Fast

abbrev shape (i : ℕ) : SlotShape width (K i) PhysicalCascade.Ctrl where
  L := Letter HighJet
  O := Letter HighJet
  D j := Letter ℝ j × Letter ℝ j
  B := Packet i
  blank := 0

def packJ (i : ℕ) : Emb (Singular i) (JPort.raw i) :=
  let k := expand (E := HighJet) (i := i)
  let r := expand (E := ℝ) (i := i)
  let rates := (r.pair r).comp Emb.split
  (k.pair rates).comp Emb.split

def pack (i : ℕ) : Emb (Port i) (RawFreight i) :=
  let k := (expand (E := HighJet) (i := i)).array (α := edge)
  let j := (packJ i).array (α := edge)
  k.pair (j.pair (LinearIsometry.id : Emb (Packet i) (Packet i)))

/-- Raw ports encoding (via expansion) to a model freight. -/
abbrev Packs (p : ∀ i, Port i) (x : Freight) : Prop := Emb.Packs pack p x

/-! ## Port operations -/

def outer (i : ℕ) := scalePower (-radiusLog) i

section
omit [Scale] [Params] [Width] [Calendar]
variable {E : Type*} [SeminormedAddCommGroup E]

/-- No continuity needed to clip the inputs. -/
def clip (r : ℝ) (x : E) := if ‖x‖ ≤ r then x else 0

theorem norm_clip {r} (h : 0 ≤ r) (x : E) : ‖clip r x‖ ≤ r := by
  unfold clip
  split
  · assumption
  · simpa

theorem clip_eq {r} {x : E} (hx : ‖x‖ ≤ r) : clip r x = x := ite_eq_left hx

end

namespace Port
variable {i : ℕ}

/-- Make an absolute port from message values and a packet. -/
def post (K J : edge → Knot i → HighJet) (D W : edge → Knot i → ℝ)
    (B : Packet i) : Port i :=
  (fun a => readLine (K a),
   fun a l => (press l (J a l), press l (D a l), press l (W a l)), B)

abbrev Ks (z : Port i) (a : edge) : Line HighJet i := z.k a
abbrev Js (z : Port i) (a : edge) : Line HighJet i := fun l => (z.j a l).1
abbrev Ds (z : Port i) (a : edge) : Line ℝ i := fun l => (z.j a l).2.1
abbrev Ws (z : Port i) (a : edge) : Line ℝ i := fun l => (z.j a l).2.2

/-- Clip each letter to the stability disk for fully unrestricted play. -/
def trim (z : Port i) : Port i :=
  (fun a l => clip (outer i) (z.k a l),
   fun a l => (clip (outer i) (z.j a l).1, clip (outer i) (z.j a l).2),
   clip (outer i) z.b)

theorem norm_iff (z : Port i) {r} :
    ‖z‖ ≤ r ↔
      (∀ a l, ‖z.k a l‖ ≤ r) ∧
      (∀ a l, ‖(z.j a l).1‖ ≤ r ∧ ‖(z.j a l).2‖ ≤ r) ∧
      ‖z.b‖ ≤ r := by
  rw [ZPort.norm_le]
  simp only [pi_norm_le_iff_of_nonempty, Prod.norm_def, max_le_iff]

theorem norm_trim (z : Port i) : ‖z.trim‖ ≤ outer i := by
  have h : 0 ≤ outer i := (scalePower_pos ..).le
  refine (norm_iff _).mpr ⟨fun _ _ => ?_, fun _ _ => ⟨?_, ?_⟩, ?_⟩ <;> exact norm_clip h _

theorem trim_eq {z : Port i} (h : ‖z‖ ≤ outer i) : z.trim = z := by
  obtain ⟨hk, hj, hb⟩ := (norm_iff _).mp h
  refine ZPort.ext (fun a => funext fun l => clip_eq (hk a l)) ?_ (clip_eq hb)
  exact fun a => funext fun l => Prod.ext (clip_eq (hj a l).1) (clip_eq (hj a l).2)

end Port

end

open Analysis.AsymptoticField RegularStages Budget Calendar Age Set ControllerOperation
open CascadeTransport
open scoped FastCol Fast Arrow.RawVS

variable [Scale] [Params]

/-! ## Packing a model supply -/

/-- For an epoch supply at the model level, raw letters packing to
**precisely** its clipped yearly epochs. -/
private theorem fine_letters {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : CCad E) :
    ∀ᶠ _c : Calendar in fine, ∃ v : ∀ i, edge → Knot i → E,
      ∀ a : edge, Represents (fun i => expand (readLine (v i a))) (Age.split a x) := by
  obtain ⟨f, hf⟩ := exists_represents x
  have pos i : 0 < PhysicalCascade.chilly 1 i := Real.exp_pos _
  filter_upwards [fine_osc (fun i => (f i).isCad) pos] with c h
  refine ⟨fun i a l => f i (time i a l), fun a => (Age.represents_split hf a).congr_rapid ?_⟩
  refine PhysicalCascade.rapid_of_chilly one_pos (holds_of_all fun i => Cad.norm_le fun t => ?_)
  rw [Pi.sub_apply, Cad.sub_apply, R.split_apply]
  split
  · rename_i ht
    obtain ⟨l, hl⟩ := (year_cases i t).resolve_right (not_not.mpr ht)
    rw [expand_readLine _ hl, norm_sub_rev, ← dist_eq_norm]
    exact (h i a a.isLt.le l _ (dnN_slice.mpr hl)).le
  · rw [expand_zero _ ‹_›, sub_zero, norm_zero]
    exact (pos i).le

variable [Width] [Width.Poly]

theorem fine_pack (x : Wagon) :
    ∀ᶠ _c : Calendar in fine, ∃ p, Packs p (Ball.dispatch _ x) := by
  filter_upwards [fine_letters x.1, fine_letters x.2.1.1,
    fine_letters x.2.1.2.1, fine_letters x.2.1.2.2] with c hk hj hd hw
  obtain ⟨k, hk⟩ := hk
  obtain ⟨j, hj⟩ := hj
  obtain ⟨d, hd⟩ := hd
  obtain ⟨w, hw⟩ := hw
  obtain ⟨b, hb⟩ := exists_represents x.2.2
  refine ⟨fun i => Port.post (k i) (j i) (d i) (w i) (b i), ?_⟩
  rw [Ball.dispatch_apply]
  exact ⟨hk, fun a => ⟨hj a, hd a, hw a⟩, hb⟩

/-! ## Intake histories -/

variable [Calendar] {i : ℕ}

section
omit [Width] [Width.Poly]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def recv (f : edge → Line E i) := R.join i fun a => expand (f a)

theorem recv_eq (f : edge → Line E i) {a : edge} {l : Knot i} {t} (ht : t ∈ slice i a l) :
    recv f t = (f a l).val := by
  rw [recv, R.join_apply _ _ a (slice_window ht)]
  exact expand_eq _ (upN_slice.mpr ht)

theorem recv_time (f : edge → Line E i) (a : edge) (l : Knot i) (hl : Positive i l) :
    recv f (time i a l) = (f a l).val :=
  recv_eq f (slice_left hl)

theorem recv_held (f : edge → Line E i) : EdgeHeld i (recv f) where
  support _ ht := R.join_zero _ _ ht
  held a ha _ _ ht :=
    (recv_eq f (a := ⟨a, Nat.lt_succ_of_le ha⟩) (l := knot (slice_positive ht)) ht).trans
    (recv_time _ _ (knot (slice_positive ht)) (slice_positive ht)).symm

theorem recv_agree {f g : edge → Line E i} {t}
    (h : ∀ (a : edge) (l : Knot i), t ∈ slice i a l → f a l = g a l) :
    recv f t = recv g t := by
  rcases time_cases i (width + 1) t with ⟨a, l, ht⟩ | ht
  · rw [recv_eq _ ht, recv_eq _ ht, h _ _ ht]
  · rw [(recv_held f).support _ ht, (recv_held g).support _ ht]

end

theorem Packs.gather {z : ∀ i, Port i} {x : Freight} (h : Packs z x) :
    Represents (fun i => (recv (z i).Ks,
      (recv (z i).Js, recv (z i).Ds, recv (z i).Ws), (z i).b)) (Ball.gather _ x) := by
  rw [Ball.gather_apply]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, h.2.2⟩ <;>
    apply Age.represents_join
  · exact h.1
  · exact fun a => (h.2.1 a).1
  · exact fun a => (h.2.1 a).2.1
  · exact fun a => (h.2.1 a).2.2

/-! ## Timing -/

open SlotShape

/-- Start of a node's sweep. At node zero of age zero, strictly
after packet arrival. Node zero in other ages: the very first stamp
(in particular serves for the issuance at age one). -/
abbrev baseAt (a j : ℕ) := mark j 0 (if a = 0 then 1 else 0)

section
omit [Scale] [Params] [Width] [Width.Poly] [Calendar]
variable {a j b k c l : ℕ}

theorem base_packet : moment 0 issueAt < moment a (baseAt a j) := by
  simp only [moment, issueAt, baseAt, mark, Prod.Lex.toLex_lt_toLex, true_and]
  split <;> omega

theorem phase {p r q s : ℕ} (lt : p < q) : moment a (mark j p r) ≤ moment a (mark j q s) :=
  le_of_lt (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ lt)))

namespace Before

theorem trans (h : Before c l b k) (h' : Before b k a j) : Before c l a j := by
  unfold Before at *
  omega

theorem stamp (h : Before b k a j) {p r q s : ℕ} :
    moment b (mark k p r) < moment a (mark j q s) := by
  rcases h with h | ⟨rfl, h⟩
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ h)

theorem through (h : Before b k a (j + 1)) {p r s : ℕ} (lt : b = a → r < s) :
    moment b (mark k p r) < moment a (mark j p s) := by
  unfold Before at h
  simp only [moment, mark, Prod.Lex.toLex_lt_toLex, true_and]
  omega

end Before
end

section
omit [Width.Poly]
variable {x y : Row i} {a j : ℕ}

/-- Absolute inputs after centering the clipped deviations. -/
def envelope (p : Port i) (x : Row i) : Port i := p + x.1.trim

namespace Envelope
variable (p : Port i)

theorem packet (h : (shape i).Agree a (baseAt a j) x y) :
    (envelope p x).b = (envelope p y).b :=
  congrArg (fun z => p.b + clip (outer i) z) (h.msg .packet base_packet)

private theorem inward
    (h : ∀ (b : edge) (l : Knot i), Before b l a j → x.1.k b l = y.1.k b l) :
    ∀ t < time i a j, recv (envelope p x).Ks t = recv (envelope p y).Ks t :=
  fun _ lt => recv_agree fun b l hl =>
    congrArg (fun z => p.k b l + clip (outer i) z) (h b l (slice_before hl lt))

private theorem outward
    (h : ∀ (b : edge) (l : Knot i), Before (b + 1) l a j → (x.1.j b l).1 = (y.1.j b l).1)
    (t) (lt : R.dn i t < time i a j) :
    recv (envelope p x).Js t = recv (envelope p y).Js t :=
  recv_agree fun b l hl =>
    congrArg (fun z => (p.j b l).1 + clip (outer i) z)
      (h b l (slice_before (dn_slice.mpr hl) lt))

private theorem ratePair
    (h : ∀ (b : edge) (l : Knot i), Before (b + 1) l a j → (x.1.j b l).2 = (y.1.j b l).2)
    (t) (lt : R.dn i t < time i a j) :
    recv (envelope p x).Ds t = recv (envelope p y).Ds t ∧
      recv (envelope p x).Ws t = recv (envelope p y).Ws t :=
  have eq (b : edge) (l : Knot i) (hl : t ∈ slice i b l) :
      ((envelope p x).j b l).2 = ((envelope p y).j b l).2 :=
    congrArg (fun z => (p.j b l).2 + clip (outer i) z)
      (h b l (slice_before (dn_slice.mpr hl) lt))
  ⟨recv_agree (fun b l hl => congrArg Prod.fst (eq b l hl)),
   recv_agree (fun b l hl => congrArg Prod.snd (eq b l hl))⟩

theorem regular (h : (shape i).Agree a (baseAt a j) x y) :
    ∀ t < time i a j, recv (envelope p x).Ks t = recv (envelope p y).Ks t :=
  inward p fun b l e => h.msg (.reg b l) e.stamp

theorem child (h : (shape i).Agree a (baseAt a j) x y) (t) (lt : R.dn i t < time i a j) :
    recv (envelope p x).Js t = recv (envelope p y).Js t ∧
      recv (envelope p x).Ds t = recv (envelope p y).Ds t ∧
      recv (envelope p x).Ws t = recv (envelope p y).Ws t :=
  ⟨outward p (fun b l e => h.msg (.sing b l) e.stamp) _ lt,
   ratePair p (fun b l e => h.msg (.rate b l) e.stamp) _ lt⟩

theorem reg (h : (shape i).Agree a (regAt width a j) x y) :
    ∀ t < time i a (j + 1), recv (envelope p x).Ks t = recv (envelope p y).Ks t :=
  inward p fun b l e => h.msg (.reg b l) (e.through (by omega))

theorem rate (h : (shape i).Agree a (rateAt a j) x y) (t) (lt : R.dn i t < time i a (j + 1)) :
    recv (envelope p x).Ds t = recv (envelope p y).Ds t ∧
      recv (envelope p x).Ws t = recv (envelope p y).Ws t :=
  ratePair p (fun b l e => h.msg (.rate b l) (e.through (by omega))) _ lt

theorem now (h : (shape i).Agree a (singAt a j) x y) (t) (lt : R.dn i t < time i a (j + 1)) :
    recv (envelope p x).Js t = recv (envelope p y).Js t :=
  outward p (fun b l e => h.msg (.sing b l) (e.through (by omega))) _ lt

end Envelope
end

end StableCascade.Mesh

end

end OAI.MathematicalPhysics.NavierStokes
