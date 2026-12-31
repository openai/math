module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Prefix
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List


open OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Quiet
open Set Metric Filter IsUltrametricDist
open Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Topology Matrix Matrix.Norms.Elementwise

section
/-!
## Words with durations

Internal syntax used by quiet-pulse recursion. Time dilations are
positive and pure syntactic operations. Prefix reduced-length bound
`Low` for the deck. `Blocks` will certify refinement across arbitrarily
many synthesis steps.
-/

open scoped Hyper Classical

/-! ### Ordinary words -/

/-- Duration; also used for dilation factors. -/
structure Beat where
  len : ℝ
  pos : 0 < len

instance : One Beat := ⟨⟨1, zero_lt_one⟩⟩
instance : Mul Beat := ⟨fun a b => ⟨a.len * b.len, mul_pos a.pos b.pos⟩⟩
instance : Inhabited Beat := ⟨1⟩

@[ext]
lemma Beat.ext {a b : Beat} (h : a.len = b.len) : a = b := by cases a; cases b; congr

abbrev Note := Letter × Beat
abbrev Score := List Note

namespace Score

def walk (s : Score) : Mid := (s.map (fun z => step z.1)).prod

def shape (s : Score) := s.map Prod.snd

def span (s : Score) := (s.map (fun z => z.2.len)).sum

def stretch (δ : Beat) (s : Score) := s.map (fun z => (z.1, δ * z.2))

/-- Bound reduced length of every prefix. -/
def Low (d : ℕ) (s : Score) : Prop := ∀ i, (walk (s.take i)).norm ≤ d

variable {s t : Score} {d e : ℕ}

lemma stretch_one (s) : stretch 1 s = s := by
  unfold stretch
  trans s.map id
  · exact List.map_congr_left fun z _ => Prod.ext rfl (Beat.ext (one_mul z.2.len))
  · simp

lemma stretch_mul (δ η s) : stretch (δ * η) s = stretch δ (stretch η s) := by
  unfold stretch
  rw [List.map_map]
  exact List.map_congr_left fun _ _ => Prod.ext rfl (Beat.ext (mul_assoc ..))

lemma span_stretch (δ s) : span (stretch δ s) = δ.len * span s := by
  rw [span, span, stretch, List.map_map]
  exact List.sum_map_mul_left s (fun z => z.2.len) _

lemma walk_append (s t) : walk (s ++ t) = walk s * walk t := by simp [walk]

lemma walk_stretch (δ s) : walk (stretch δ s) = walk s := by
  rw [walk, stretch, List.map_map]; rfl

lemma Low.stretch (h : Low d s) (δ) : Low d (stretch δ s) := by
  intro i
  rw [Score.stretch, ← List.map_take, ← Score.stretch, walk_stretch]
  exact h i

lemma Low.append (hs : Low d s) (ht : Low e t) (h : (walk s).norm + e ≤ d) :
    Low d (s ++ t) := by
  intro i
  rw [List.take_append]
  rcases le_total i s.length with z | z
  · rw [Nat.sub_eq_zero_of_le z, List.take_zero, List.append_nil]
    exact hs i
  rw [List.take_of_length_le z, walk_append]
  exact (FreeGroup.norm_mul_le ..).trans ((add_le_add le_rfl (ht _)).trans h)

def chain (m : ℕ) (f : ℕ → Score) : Score := (List.range m).flatMap f

variable {m : ℕ} {f g : ℕ → Score}

lemma chain_step (m f) : chain (m + 1) f = chain m f ++ f m := by
  simp [chain, List.range_succ]

lemma chain_induction {P : Score → Prop} (nil : P [])
    (step : ∀ i < m, ∀ {s}, P s → P (f i ++ s)) :
    P (chain m f) := by
  suffices ∀ l : List ℕ, (∀ i ∈ l, i < m) → P (l.flatMap f) from this _ (by simp)
  intro l h
  induction l with
  | nil => exact nil
  | cons i l ih =>
    obtain ⟨hi, h⟩ := List.forall_mem_cons.mp h
    exact step i hi (ih h)

lemma walk_chain (h : ∀ i < m, walk (f i) = 1) : walk (chain m f) = 1 := by
  refine chain_induction (P := fun s => walk s = 1) rfl (fun i hi _ ih => ?_)
  rw [walk_append, h i hi, one_mul, ih]

lemma low_chain (h : ∀ i < m, Low d (f i)) (h' : ∀ i < m, walk (f i) = 1) :
    Low d (chain m f) := by
  refine chain_induction ?_ (fun i hi _ ih => (h i hi).append ih ?_)
  · intro i
    rw [List.take_nil, show walk [] = 1 from rfl, FreeGroup.norm_one]
    exact Nat.zero_le _
  · rw [h' i hi, FreeGroup.norm_one, zero_add]

/-- A concatenation of blocks, each an arbitrary member of the family
with any positive time scale. -/
def Blocks (B : Letter → Score) (s : Score) : Prop :=
  ∃ l : List Note, s = l.flatMap (fun z => stretch z.2 (B z.1))

namespace Blocks
variable {B C : Letter → Score}

lemma nil : Blocks B [] := ⟨[], rfl⟩

lemma single (B a) : Blocks B (B a) :=
  ⟨[(a, 1)], by simp [Score.stretch_one]⟩

lemma append (h : Blocks B s) (k : Blocks B t) : Blocks B (s ++ t) := by
  obtain ⟨l, rfl⟩ := h
  obtain ⟨l', rfl⟩ := k
  exact ⟨l ++ l', by simp⟩

lemma stretch (h : Blocks B s) (δ) : Blocks B (Score.stretch δ s) := by
  obtain ⟨l, rfl⟩ := h
  refine ⟨Score.stretch δ l, ?_⟩
  unfold Score.stretch
  rw [List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun z _ => (stretch_mul δ z.2 (B z.1)).symm

lemma trans (h : Blocks B s) (k : ∀ a, Blocks C (B a)) : Blocks C s := by
  obtain ⟨l, rfl⟩ := h
  induction l with
  | nil => exact nil
  | cons z l ih => exact ((k z.1).stretch z.2).append ih

lemma chain (h : ∀ i < m, Blocks B (f i)) : Blocks B (Score.chain m f) :=
  chain_induction nil (fun i hi => (h i hi).append)

lemma pieces (h : Blocks B s) :
    ∃ m, ∃ δ : ℕ → Beat, ∃ a : ℕ → Letter,
      s = Score.chain m (fun i => Score.stretch (δ i) (B (a i))) := by
  obtain ⟨l, rfl⟩ := h
  let f i := l.getD i default
  have e : (List.range l.length).map f = l := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp [f, List.getD, hi']
  refine ⟨l.length, Prod.snd ∘ f, Prod.fst ∘ f, ?_⟩
  conv_lhs => rw [← e, List.flatMap_map]
  rfl

end Blocks

lemma shape_stretch (h : shape s = shape t) (δ) :
    shape (stretch δ s) = shape (stretch δ t) := by
  apply_fun List.map (δ * ·) at h
  simp only [shape, stretch, List.map_map] at *
  exact h

lemma shape_chain (h : ∀ i < m, shape (f i) = shape (g i)) :
    shape (chain m f) = shape (chain m g) := by
  simp only [shape, chain, List.map_flatMap]
  exact List.flatMap_congr fun i hi => h i (List.mem_range.mp hi)

lemma length_chain (h : ∀ i < m, 0 < (f i).length) : m ≤ (chain m f).length := by
  rw [chain, List.length_flatMap]
  simpa using List.length_nsmul_le_sum ((List.range m).map (fun i => (f i).length))
    1 (by simpa using! h)

lemma part {j} (h : j ≤ m) (f) : ∃ t, chain m f = chain j f ++ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [chain, List.range_add, List.flatMap_append]
  exact ⟨_, rfl⟩

end Score

/-! ### Internal words -/

/-- Internal list of calls to signed letters, with raw positive durations. -/
abbrev Word := Hyper Score
/-- Family of words indexed by symbols (signed letters). -/
abbrev Batch := Hyper (Letter → Score)
abbrev Call := Hyper Note
abbrev Tempo := Hyper Beat
abbrev BatchN := Hyper (ℕ → Score)

/-- Which letter gets played. -/
def tone (z : Call) := ⌜(↧z).1⌝
def tempo (z : Call) := ⌜(↧z).2⌝
def len (δ : Tempo) := ⌜(↧δ).len⌝

/-- Endpoint in the free group, multiplying left to right. -/
def walk (w : Word) := ⌜Score.walk (↧w)⌝
/-- Durations only. -/
def shape (w : Word) := ⌜Score.shape (↧w)⌝
/-- Total raw time (hyperreal). -/
def span (w : Word) := ⌜Score.span (↧w)⌝
def stretch (δ : Tempo) (w : Word) := ⌜Score.stretch (↧δ) (↧w)⌝
def strike (a : Symbol) : Word := ⌜[(↧a, 1)]⌝
/-- Concatenation over `i < m`. -/
def chain (m : Hyper ℕ) (f : BatchN) := m.irange.bind f

/-- All prefixes have reduced length ≤ `d`. -/
def Low (d : Hyper ℕ) (w : Word) : Prop := ⌜Score.Low (↧d) (↧w)⌝.truth

/-- `w` factors through `B`: a concatenation of words from `B`,
with arbitrary time dilation per word. -/
def Blocks (B : Batch) (w : Word) : Prop := ⌜Score.Blocks (↧B) (↧w)⌝.truth

lemma len_pos (δ) : 0 < len δ := by transfer i; exact Beat.pos _

lemma len_one : len 1 = 1 := by transfer i; rfl

lemma walk_append (u v) : walk (u ++ v) = walk u * walk v := by
  transfer i; exact Score.walk_append ..

lemma span_nonneg (w) : 0 ≤ span w := by
  transfer i
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
  exact z.2.pos.le

lemma span_append (u v) : span (u ++ v) = span u + span v := by transfer i; simp [Score.span]

lemma shape_append (u v) : shape (u ++ v) = shape u ++ shape v := by
  transfer i; exact List.map_append

lemma span_stretch (δ w) : span (stretch δ w) = len δ * span w := by
  transfer i; exact Score.span_stretch ..

lemma walk_stretch (δ w) : walk (stretch δ w) = walk w := by
  transfer i; exact Score.walk_stretch ..

lemma length_stretch (δ w) : (stretch δ w).length = w.length := by
  transfer i; simp [Score.stretch]

lemma stretch_one (w) : stretch 1 w = w := by transfer i; exact Score.stretch_one _

variable {u v w : Word} {d e m : Hyper ℕ} {f g : BatchN}

lemma shape_stretch (h : shape u = shape v) (δ) : shape (stretch δ u) = shape (stretch δ v) := by
  transfer i [h]; exact Score.shape_stretch h _

lemma Low.take (h : Low d w) (j) : rank (walk (w.take j)) ≤ d := by transfer i [h]; exact h _

lemma Low.endpt (h : Low d w) : rank (walk w) ≤ d := by simpa using h.take w.length

lemma Low.mono (h : Low d w) (hle : d ≤ e) : Low e w := by
  transfer i [h, hle]; exact fun _ => (h _).trans hle

lemma chain_zero (f) : chain 0 f = .nil := by transfer i; rfl

lemma chain_step (m f) : chain (m + 1) f =
    chain m f ++ f m := by transfer i; exact Score.chain_step ..

lemma chain_one (f) : chain 1 f = f 0 := by simpa [chain_zero] using chain_step 0 f

lemma chain_two (f) : chain 2 f = f 0 ++ f 1 := by
  rw [show (2 : Hyper ℕ) = 1 + 1 by transfer i; rfl, chain_step, chain_one]

lemma chain_part {j} (hj : j ≤ m) (f) : ∃ v, chain m f = chain j f ++ v := by
  transfer i [hj]; exact Score.part hj _

lemma walk_chain (h : ∀ i < m, walk (f i) = 1) : walk (chain m f) = 1 := by
  transfer i [h]; exact Score.walk_chain h

lemma shape_chain (h : ∀ i < m, shape (f i) = shape (g i)) :
    shape (chain m f) = shape (chain m g) := by transfer i [h]; exact Score.shape_chain h

lemma length_chain (h : ∀ i < m, 0 < (f i).length) :
    m ≤ (chain m f).length := by transfer i [h]; exact Score.length_chain h

lemma tick_rev (a) : tick (rev a) = (tick a)⁻¹ := by transfer i; exact step_opposite _

lemma walk_strike (a) : walk (strike a) = tick a := by transfer i; simp [Score.walk]

lemma shape_strike (a b) : shape (strike a) = shape (strike b) := by transfer i; rfl

namespace Blocks
variable {B C : Batch}

lemma single (B a) : Blocks B (B a) := by transfer i; exact Score.Blocks.single ..

lemma append (h : Blocks B u) (k : Blocks B v) : Blocks B (u ++ v) := by
  transfer i [h, k]; exact h.append k

lemma stretch (h : Blocks B w) (δ) : Blocks B (stretch δ w) := by
  transfer i [h]; exact h.stretch _

lemma trans (h : Blocks B w) (k : ∀ a, Blocks C (B a)) : Blocks C w := by
  transfer i [h, k]; exact h.trans k

lemma chain (h : ∀ i < m, Blocks B (f i)) : Blocks B (chain m f) := by
  transfer i [h]; exact Score.Blocks.chain h

lemma pieces (h : Blocks B w) :
    ∃ m f, w = Quiet.chain m f ∧ ∀ i, ∃ a δ, f i = Quiet.stretch δ (B a) := by
  transfer i [h]
  obtain ⟨m, δ, a, hw⟩ := h.pieces
  exact ⟨_, _, hw, fun i => ⟨a i, δ i, rfl⟩⟩

end Blocks

end

section
/-!
## Valuation cost of a word

Track the free-group cost separately (`Low`). Control number of calls
and each duration by a common `p≥1`. In particular total time is
bounded by `p²`, and a unit call can play in its normalized slot with
speed ≤`p³`. This allows a simple recursive allocation.
-/

variable [Scale]
open scoped Hyper

structure Cost (p : ℝ) (x : Hyper ℝ) : Prop where
  mod : x.Moderate
  le : ‖x.col‖ ≤ p

/-- Duration has a shadow, positive with controlled norm and inverse norm. -/
@[mk_iff]
structure Speed (p : ℝ) (δ : Tempo) : Prop where
  val : Cost p (len δ)
  inv : Cost p (len δ)⁻¹

/-- Reduced-length budget `d` and valuation budget `p`. -/
@[mk_iff]
structure Price (d : Hyper ℕ) (p : ℝ) (w : Word) : Prop where
  low : Low d w
  pos : 0 < w.length
  count : Cost p w.length.up
  call ⦃z⦄ : z ∈ w → Speed p (tempo z)

variable {p q : ℝ} {x y : Hyper ℝ} {δ η : Tempo} {d e m : Hyper ℕ} {u v w : Word}

namespace Cost

lemma mono (h : Cost p x) (hle : p ≤ q) : Cost q x := ⟨h.mod, h.le.trans hle⟩

lemma one : Cost 1 1 := ⟨Hyper.slow_one.moderate, Hyper.slow_one.norm_col⟩

lemma nonneg (h : Cost p x) : 0 ≤ p := (norm_nonneg _).trans h.le

lemma of_le (h : Cost p y) (hx : 0 ≤ x) (hle : x ≤ y) : Cost p x := by
  have hm := h.mod.of_le hx hle
  exact ⟨hm, (norm_mono (hm.col_nonneg hx) (hm.col_le h.mod hle)).trans h.le⟩

lemma add (h : Cost p x) (k : Cost p y) : Cost p (x + y) := by
  refine ⟨h.mod.add k.mod, ?_⟩
  rw [h.mod.col_add k.mod]
  exact (norm_add_le_max ..).trans (max_le h.le k.le)

lemma mul (h : Cost p x) (k : Cost q y) : Cost (p * q) (x * y) := by
  refine ⟨h.mod.mul k.mod, ?_⟩
  rw [h.mod.col_mul k.mod, norm_mul]
  exact mul_le_mul h.le k.le (norm_nonneg _) h.nonneg

lemma big (h : Cost p m.up) (hm : 0 < m) : 1 ≤ p :=
  (Hyper.Poly.one_le_norm_colNat h.mod hm).trans h.le

/-- Cost of a (nonnegative) hyper-list sum. -/
lemma tally {A : Type} {l : Hyper (List A)} (f : Hyper (A → ℝ))
    (hp : 0 < l.length) (hc : Cost q l.length.up) (h : ∀ a ∈ l, Cost p (f a))
    (hx : 0 ≤ x) (e : x = ⌜((↧l).map ↧f).sum⌝) :
    Cost (p * q) x := by
  obtain ⟨a, ha, hm⟩ := Hyper.exists_list_max (L := l)
    (fun h => hp.ne (by rw [h, Hyper.length_nil])) f
  rw [mul_comm]
  apply (hc.mul (h a ha)).of_le hx
  rw [e]
  transfer i [hm]
  simpa using List.sum_le_length_nsmul ((l.seq i).map (f.seq i)) ((f.seq i) (a.seq i)) (by simpa)

/-- Criterion for saturation. -/
lemma iff_slow (hp : 0 < p) :
    ∃ c : Hyper ℝ, ∀ z, Cost p z ↔ (z * c).Slow := by
  let a := cpowN (Real.log p)
  have ha : ‖a‖ = p := (norm_cpowN _).trans (Real.exp_log hp)
  obtain ⟨c, hc⟩ := Hyper.exists_projectsTo a
  have r := hc.inv (norm_pos_iff.mp (ha.symm ▸ hp))
  have hne : c ≠ 0 := by
    intro e
    rw [← hc.col, e, Hyper.col_zero, norm_zero] at ha
    exact hp.ne ha
  refine ⟨c⁻¹, fun z => ⟨fun h => (h.mod.represents.mul r).slow_iff.mpr ?_, fun h => ?_⟩⟩
  · rw [norm_mul, norm_inv, ha, ← div_eq_mul_inv]
    exact (div_le_one hp).mpr h.le
  have hz := h.moderate.represents.mul hc
  rw [inv_mul_cancel_right₀ hne] at hz
  refine ⟨hz.moderate, ?_⟩
  rw [hz.col, norm_mul, ha]
  exact mul_le_of_le_one_left hp.le h.norm_col

end Cost

/-- Duration in the colony. -/
def dur (δ) := (len δ).col

lemma dur_one : dur 1 = 1 := by rw [dur, len_one, Hyper.col_one]

namespace Speed

lemma mono (h : Speed p δ) (hle : p ≤ q) : Speed q δ := ⟨h.val.mono hle, h.inv.mono hle⟩

lemma one : Speed 1 1 := by constructor <;> simp [len_one, Cost.one]

lemma mul (h : Speed p δ) (k : Speed q η) : Speed (p * q) (δ * η) := by
  have e : len (δ * η) = len δ * len η := by transfer i; rfl
  exact ⟨e.symm ▸ h.val.mul k.val, by rw [e, mul_inv]; exact h.inv.mul k.inv⟩

lemma pos (h : Speed p δ) : 0 < dur δ := by
  apply lt_of_le_of_ne (h.val.mod.col_nonneg (len_pos _).le)
  intro e
  have z := h.val.mod.col_mul h.inv.mod
  rw [← e, zero_mul, mul_inv_cancel₀ (len_pos _).ne', Hyper.col_one] at z
  exact one_ne_zero z

lemma bound (h : Speed p δ) : ‖(dur δ)⁻¹‖ ≤ p := by
  have z := h.inv.le
  rwa [h.val.mod.col_inv h.pos.ne'] at z

lemma big (h : Speed p δ) : 1 ≤ p := by
  have z := h.val.mul h.inv
  rw [mul_inv_cancel₀ (len_pos _).ne'] at z
  have a := z.le
  rw [Hyper.col_one, norm_one] at a
  exact le_of_not_gt fun k =>
    a.not_gt ((mul_le_of_le_one_right h.val.nonneg k.le).trans_lt k)

end Speed

namespace Price

lemma big (h : Price d p w) : 1 ≤ p := h.count.big h.pos

lemma mono (h : Price d p w) (hd : d ≤ e) (hp : p ≤ q) : Price e q w :=
  ⟨h.low.mono hd, h.pos, h.count.mono hp, fun _ hz => (h.call hz).mono hp⟩

lemma poly (h : Price d p w) : w.length.Poly := h.count.mod

lemma strike (a) : Price 1 1 (strike a) := by
  have e : (Quiet.strike a).length = 1 := by transfer i; rfl
  refine ⟨?_, by rw [e]; exact zero_lt_one, by rw [e, Hyper.up_one]; exact Cost.one, ?_⟩
  · transfer i
    intro n
    cases n <;> simp [Score.walk, FreeGroup.norm, step]
  intro z hz
  have : tempo z = 1 := by
    transfer i [hz]
    rw [List.mem_singleton] at hz
    rw [hz]
  rw [this]; exact Speed.one

lemma stretch (h : Price d p w) (k : Speed q δ) : Price d (p * q) (stretch δ w) := by
  refine ⟨?_, by simpa [length_stretch] using h.pos, ?_, ?_⟩
  · have hl := h.low
    transfer i [hl]
    exact hl.stretch _
  · rw [length_stretch]
    exact h.count.mono (le_mul_of_one_le_right h.count.nonneg k.big)
  intro z hz
  obtain ⟨y, hy, e⟩ : ∃ y ∈ w, tempo z = δ * tempo y := by
    transfer i [hz]
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hz
    rw [← e]
    exact ⟨y, hy, rfl⟩
  rw [e, mul_comm p q]
  exact k.mul (h.call hy)

lemma append (hu : Price d p u) (hv : Price e p v) (h : rank (walk u) + e ≤ d) :
    Price d p (u ++ v) := by
  refine ⟨?_, by rw [Hyper.length_append]; exact add_pos hu.pos hv.pos, ?_, ?_⟩
  · have hl := hu.low
    have hl' := hv.low
    transfer i [hl, hl', h]
    exact hl.append hl' h
  · rw [Hyper.length_append, Hyper.up_add]
    exact hu.count.add hv.count
  exact fun _ hz => (Hyper.mem_append.mp hz).elim (fun h => hu.call h) (fun h => hv.call h)

lemma loop (hu : Price d p u) (hv : Price d p v) (h : walk u = 1) :
    Price d p (u ++ v) := hu.append hv (by rw [h, rank_one, zero_add])

lemma excursion (hu : Price d p u) (hv : Price d p v) (h : rank (walk u) = 1) :
    Price (d + 1) p (u ++ v) :=
  (hu.mono (le_add_of_nonneg_right zero_le_one) le_rfl).append hv (by rw [h, add_comm])

/-- Concatenating loops: no extra cost in reduced length; charge
for the number of loops. -/
lemma chain {f : BatchN} (hm : 0 < m) (k : Cost q m.up)
    (h : ∀ i < m, Price d p (f i)) (hl : ∀ i < m, walk (f i) = 1) :
    Price d (p * q) (chain m f) := by
  refine ⟨?_, hm.trans_le (length_chain fun i hi => (h i hi).pos), ?_, ?_⟩
  · have a i hi := (h i hi).low
    transfer i [a, hl]
    exact Score.low_chain a hl
  · refine Cost.tally (l := m.irange) ⌜fun i => ((↧f) i).length⌝
      (by simpa using hm) (by simpa using k) ?_ (Hyper.up_nonneg _) ?_
    · intro i hi
      convert (h i (Hyper.mem_irange.mp hi)).count using 1
      transfer j; rfl
    transfer i
    rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]; rfl
  intro z hz
  obtain ⟨i, hi, hz⟩ := Hyper.mem_bind.mp hz
  rw [Hyper.mem_irange] at hi
  exact ((h i hi).call hz).mono (le_mul_of_one_le_right (h i hi).count.nonneg (k.big hm))

lemma span_cost (h : Price d p w) : Cost (p * p) (span w) := by
  refine Cost.tally (.std fun z : Note => z.2.len)
    h.pos h.count ?_ (span_nonneg _) (by transfer i; rfl)
  intro z hz
  convert (h.call hz).val using 1
  transfer i; rfl

end Price

/-! ### Projected arithmetic with constituent words -/

/-- Raw length in the colony. -/
def elapsed (w : Word) := (span w).col

lemma elapsed_nil : elapsed .nil = 0 := by
  rw [elapsed, show span Hyper.nil = 0 by transfer i; rfl, Hyper.col_zero]

lemma elapsed_call (z : Call) : elapsed z.pureList = dur (tempo z) := by
  rw [elapsed, show span z.pureList = len (tempo z) by transfer i; simp [Score.span]]
  rfl

/-- Properties inherited by all subwords. -/
structure Timed (w : Word) : Prop where
  moderate : (span w).Moderate
  entry ⦃z⦄ : z ∈ w → 0 < dur (tempo z)

lemma Price.timed (h : Price d p w) : Timed w :=
  ⟨h.span_cost.mod, fun _ hz => (h.call hz).pos⟩

namespace Timed

lemma left (h : Timed (u ++ v)) : Timed u :=
  ⟨h.moderate.of_le (span_nonneg _)
    (by rw [span_append]; exact le_add_of_nonneg_right (span_nonneg _)),
    fun _ hz => h.entry (Hyper.mem_append.mpr (.inl hz))⟩

lemma right (h : Timed (u ++ v)) : Timed v :=
  ⟨h.moderate.of_le (span_nonneg _)
    (by rw [span_append]; exact le_add_of_nonneg_left (span_nonneg _)),
    fun _ hz => h.entry (Hyper.mem_append.mpr (.inr hz))⟩

lemma take (h : Timed w) (i) : Timed (w.take i) :=
  left (v := w.drop i) (by rwa [Hyper.take_append_drop])

lemma nonneg (h : Timed w) : 0 ≤ elapsed w := h.moderate.col_nonneg (span_nonneg _)

lemma add (h : Timed (u ++ v)) : elapsed (u ++ v) = elapsed u + elapsed v := by
  rw [elapsed, span_append]; exact h.left.moderate.col_add h.right.moderate

lemma stretch (h : Timed w) (hm : (len δ).Moderate) :
    elapsed (stretch δ w) = dur δ * elapsed w := by
  rw [elapsed, span_stretch]; exact hm.col_mul h.moderate

lemma pos (h : Timed w) (hp : 0 < w.length) : 0 < elapsed w := by
  obtain ⟨z, v, e⟩ : ∃ z : Call, ∃ v, w = z.pureList ++ v := by
    transfer i [hp]
    cases he : w.seq i with
    | nil => simp [he] at hp
    | cons z v => exact ⟨z, v, rfl⟩
  rw [e] at h ⊢
  rw [h.add, elapsed_call]
  exact add_pos_of_pos_of_nonneg (h.entry (by simp)) h.right.nonneg

lemma tempo_mod (h : Timed (Quiet.stretch δ w)) (g : Price d p w) :
    (len δ).Moderate := by
  have hi := g.timed.pos g.pos
  have hn : span w ≠ 0 := fun e => hi.ne (by rw [elapsed, e, Hyper.col_zero])
  have k := h.moderate.mul (g.timed.moderate.inv hi.ne')
  rwa [span_stretch, mul_inv_cancel_right₀ hn] at k

end Timed

lemma Price.elapsed_pos (h : Price d p w) : 0 < elapsed w := h.timed.pos h.pos

/-! ### Budget -/

variable {b : Room}

def Deck.slack (D : Deck b) := Real.log (D.early / b.T) / 3
def Deck.cap (D : Deck b) := Real.exp D.slack

lemma Deck.slack_pos (D : Deck b) : 0 < D.slack :=
  div_pos (Real.log_pos ((one_lt_div D.pos).mpr D.margin)) (by norm_num)

lemma Deck.cap_large (D : Deck b) : 1 < D.cap := Real.one_lt_exp_iff.mpr D.slack_pos

lemma Deck.cap_eq (D : Deck b) : D.cap * D.cap * D.cap * b.T = D.early := by
  unfold cap slack
  rw [← Real.exp_add, ← Real.exp_add,
    show ∀ s : ℝ, s / 3 + s / 3 + s / 3 = s from fun _ => by ring,
    Real.exp_log (div_pos (D.pos.trans D.margin) D.pos),
    div_mul_cancel₀ _ D.pos.ne']

/-- Word playable in this deck. -/
abbrev Admits (D : Deck b) := Price D.roof D.cap

/-- If the word is played in unit time, time collar fits that of
each letter at slot speed. -/
lemma Admits.speed {D : Deck b} (h : Admits D w) {z} (hz : z ∈ w) :
    ‖(dur (tempo z) / elapsed w)⁻¹‖ * b.T ≤ D.early := by
  rw [inv_div, div_eq_mul_inv, norm_mul, ← D.cap_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h.span_cost.le (h.call hz).bound (norm_nonneg _) h.span_cost.nonneg)
    D.pos.le

end

end PressureFeedback.Quiet

end

end OAI.MathematicalPhysics.NavierStokes
