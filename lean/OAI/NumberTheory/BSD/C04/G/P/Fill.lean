module
public import OAI.NumberTheory.BSD.C04.G.P.Plan
import OAI.NumberTheory.BSD.C04.G.P.Engine
import OAI.NumberTheory.BSD.C04.G.P.Debt
import OAI.NumberTheory.HeckeWeil.M.Walk

/-!
# Adaptive Gaussian search
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Hunt

/-!
## Target score and ruler statistic
-/

section Signal
open Round MeasureTheory HeckeWeil.M HeckeWeil.M.Gauss

variable {b : GRW} {r : Round b} (j : r.J)

/-- We only need to mask axis zero. -/
def footprint (bin : Fin r.n) (g : r.Grid) : Mask r :=
  Finset.univ.filter fun m : r.Cells ↦ m 0 ∈ r.band j bin g 0

lemma mem_footprint {bin g m} :
    m ∈ footprint j bin g ↔ m 0 ∈ r.band j bin g 0 := by simp [footprint]

lemma info_footprint (mom : r.Moments j) (bin g bin' g') :
    2 * r.info j (footprint j bin g ∩ footprint j bin' g') =
      (r.T:ℝ)^2 * (1 - |r.offset bin g - r.offset bin' g'|) := by
  have eq : (∑ m ∈ footprint j bin g ∩ footprint j bin' g', (r.raw j m)^2 * r.vol m) =
      ∑ m, r.score j bin g m * r.score j bin' g' m * r.vol m := by
    rw [← Finset.univ_inter (_ ∩ _), ← Finset.sum_ite_mem]
    simp only [score, ite_mul, zero_mul, Finset.mem_inter, mem_footprint]
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, ← ite_and, sq]
  rw [info, eq, sum_score_mul]
  have := mom.sd_pos
  field_simp

def signal (bin : Fin r.n) (g : r.Grid) : RV r.Atom :=
  (r.T:ℝ)⁻¹ • total j (footprint j bin g) none

lemma signal_cov (mom : r.Moments j) (bin g bin' g') :
    (model r).c (signal j bin g) (signal j bin' g') =
      1 - |r.offset bin g - r.offset bin' g'| := by
  rw [signal, signal, Model.c_smul_left, Model.c_smul_right, cov_total, ite_eq_left rfl,
    info_footprint j mom]
  have : (r.T:ℝ) ≠ 0 := by money
  field_simp

lemma signal_scan (mom : r.Moments j) (bin z) :
    (model r).P.real (scan (signal j bin) (r.thresh z)) = r.pz z :=
  (r.pz_eq bin _ _ (fun g g' ↦ signal_cov j mom bin g bin g') z).symm

lemma signal_eval (mom : r.Moments j) (bin g ω) :
    r.sd j * signal j bin g ω = ∑ f, ∑ m, r.score j bin g m * ω (f,none,m) := by
  rw [signal, RV.smul_eval, total_eval]
  simp only [pulse_eval, weight, footprint, Finset.sum_filter, score, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have : (r.T:ℝ) ≠ 0 := by money
  have := mom.sd_pos
  split
  · field_simp
  · simp

lemma signal_congr (bin g) {ω ω' : Ω r}
    (h : ∀ f m, ω (f,none,m) = ω' (f,none,m)) :
    signal j bin g ω = signal j bin g ω' := by
  rw [signal, RV.smul_eval, RV.smul_eval, total_congr j _ (fun f m _ ↦ h f m)]

lemma signal_meas {m : MeasurableSpace (Ω r)}
    (hm : ∀ A, Measurable[m] (total j A none)) (bin g) :
    Measurable[m] (signal j bin g) :=
  measurable_const.mul (hm _)

/-! ### Ruler mask -/

def strip (l u : ℝ) : Finset r.Cells :=
  {m | m 0 ∈ r.rect 0 l u (r.eps * r.H j 0)}

def ruler : Mask r := strip j (-r.ell j) 0

lemma mem_strip {m l u} :
    m ∈ strip j l u ↔ m 0 ∈ r.rect 0 l u (r.eps * r.H j 0) := by simp [strip]

lemma initial_of_ruler {m} (h : m ∈ ruler j) : m 0 ∈ r.initial j 0 :=
  r.rect_mono 0 (by simp [fullLo]) (by simp only [fullHi, ↓reduceIte]; money) le_rfl
    ((mem_strip j).mp h)

private lemma strip_proportional :
    ∃ c, ∀ {l u}, (r.col 0).mark l → (r.col 0).mark u → l ≤ u →
      r.info j (strip j l u) = (u-l) * c := by
  let f (m : r.Cells) := if (r.age 0).hi (m 0).age ≤ r.eps * r.H j 0 then
    (r.raw j m)^2 else 0
  refine ⟨(r.T:ℝ)^2 / (2 * r.sd j ^ 2) *
    ((2*r.radius)⁻¹ * ∑ m, f m * r.vol m), ?_⟩
  intro l u hl hu hle
  rw [info, mul_left_comm (u-l), ← mul_assoc (u-l), ← div_eq_mul_inv,
    ← r.sum_column f _ hl hu hle, strip, Finset.sum_filter]
  · simp only [f, ite_mul, zero_mul, ← ite_and, mem_rect]
  · intros
    simp only [f, fill_self, raw_fill]

lemma ruler_inter (bin g) :
    r.info j (ruler j ∩ footprint j bin g) = -r.offset bin g * r.info j (ruler j) := by
  obtain ⟨c,h⟩ := strip_proportional j
  let L := r.bandLo j bin g 0
  have l : -r.ell j ≤ L ∧ L ≤ 0 := by simp only [L, bandLo, ↓reduceIte]; money
  have u : 0 ≤ r.bandHi j bin g 0 := by simp only [bandHi, ↓reduceIte]; money
  have eq : ruler j ∩ footprint j bin g = strip j L 0 := by
    ext m
    simp only [ruler, Finset.mem_inter, mem_strip, mem_footprint, band, mem_rect, Partition.mem_cells]
    exact ⟨fun ⟨⟨⟨_,b⟩,t⟩,⟨⟨a,_⟩,_⟩⟩ ↦ ⟨⟨a,b⟩,t⟩,
      fun ⟨⟨a,b⟩,t⟩ ↦ ⟨⟨⟨l.1.trans a,b⟩,t⟩, ⟨⟨a,b.trans u⟩, t.trans (by money)⟩⟩⟩
  rw [eq, h (r.bandLo_mark ..) r.col_spec.zero l.2,
    ruler, h (r.col_spec.neg _) r.col_spec.zero (by money)]
  simp only [bandLo, ↓reduceIte]
  ring

/-! ### Plan masks -/

variable {j} (P : r.Plan j)

lemma mask_footprint (bin i p g) :
    P.mask bin i p ⊆ footprint j bin g :=
  fun _ hm ↦ (mem_footprint j).mpr (P.band hm g)

lemma mask_info_le (mom : r.Moments j) (bin i p) :
    r.info j (P.mask bin i p) ≤ (r.T:ℝ)^2 := by
  apply (info_mono j (mask_footprint P bin i p 0)).trans
  have h := info_footprint j mom bin 0 bin 0
  rw [Finset.inter_self, sub_self, abs_zero, sub_zero, mul_one] at h
  money only [h]

lemma mask_zero_info (bin p) :
    r.info j (P.mask bin 0 p) ≤ r.info j (ruler j) := by
  have sub : P.mask bin 0 p ⊆ strip j (r.bandLo j bin 0 0) (r.bandHi j bin 0 0) := by
    intro m hm
    rw [mem_strip, mem_rect]
    exact ⟨((r.mem_rect _).mp (P.band hm 0)).1, ((r.mem_rect _).mp (P.initial hm)).2⟩
  obtain ⟨c,h⟩ := strip_proportional j
  apply (info_mono j sub).trans
  rw [h (r.bandLo_mark ..) (r.bandHi_mark ..) (r.bandLo_le_bandHi ..), band_length,
      ruler, h (r.col_spec.neg _) r.col_spec.zero (by money), zero_sub, neg_neg]

variable {P} (c : P.Choice)

abbrev selected (i : Fin b.D) : Mask r := P.mask c.bin i (c.pos i)

lemma selected_info (i) :
    r.N ≤ r.info j (selected c i) :=
  (P.limit ((Nat.zero_le _).trans_lt (c.who_lt i))).1

lemma selected_disjoint {i i' : Fin b.D} (h : i ≠ i') :
    Disjoint (selected c i) (selected c i') := by
  refine Finset.disjoint_left.mpr fun _ hm hm' ↦ ?_
  rcases lt_or_gt_of_ne h with l|l
  · exact P.earlier hm' l (P.initial hm)
  · exact P.earlier hm l (P.initial hm')

lemma ruler_info (c : P.Choice) :
    r.N ≤ r.info j (ruler j) :=
  (selected_info c 0).trans (mask_zero_info P ..)

end Signal

/-!
## Leaf decision rules and success event
-/

section Decision
open Round MeasureTheory HeckeWeil.M HeckeWeil.M.Gauss

variable {b : GRW} {r : Round b} (j : r.J)

/-- Does the ruler read in the given bin? -/
def Reads (bin : Fin r.n) (x : ℝ) : Prop :=
  ∃ g, |x - 2 * (-r.offset bin g) * r.info j (ruler j)| <
    2 * r.eps^2 * r.info j (ruler j)

lemma reads_unique {bin bin' x} (h : Reads j bin x) (h' : Reads j bin' x) :
    bin = bin' := by
  obtain ⟨g,h⟩ := h
  obtain ⟨g',h'⟩ := h'
  rw [abs_lt] at h h'
  have i := info_nonneg j (ruler j)
  rcases lt_trichotomy bin bin' with l | e | l
  · exfalso
    linarith only [h.1, h'.2, mul_le_mul_of_nonneg_right (r.offset_sep l g g') i]
  · exact e
  · exfalso
    linarith only [h'.1, h.2, mul_le_mul_of_nonneg_right (r.offset_sep l g' g) i]

lemma reads_meas {m : MeasurableSpace (Ω r)} {X : Ω r → ℝ}
    (hm : Measurable[m] X) (bin) :
    MeasurableSet[m] {ω | Reads j bin (X ω)} :=
  mEx fun _ ↦ measurableSet_lt ((hm.sub measurable_const).norm) measurable_const

/-- First hit test. -/
def First (bin : Fin r.n) (z : ℝ) (ω : Ω r) (g : r.Grid) : Prop :=
  r.thresh z ≤ signal j bin g ω ∧ ∀ g' < g, signal j bin g' ω < r.thresh z

lemma first_meas {m : MeasurableSpace (Ω r)}
    (hm : ∀ A, Measurable[m] (total j A none)) (bin z g) :
    MeasurableSet[m] {ω | First j bin z ω g} :=
  mAnd (measurableSet_le measurable_const (signal_meas j hm ..))
    (mAll fun _ ↦ mAll fun _ ↦ measurableSet_lt (signal_meas j hm ..) measurable_const)

lemma first_exists {bin z ω} (h : ω ∈ scan (signal j bin) (r.thresh z)) :
    ∃ g, First j bin z ω g := by
  obtain ⟨g,hg⟩ := Set.mem_iUnion.mp h
  let s : Finset r.Grid := {a | r.thresh z ≤ signal j bin a ω}
  have mem {a} : a ∈ s ↔ r.thresh z ≤ signal j bin a ω := by simp [s]
  have hs : s.Nonempty := ⟨g,mem.mpr hg⟩
  exact ⟨s.min' hs,mem.mp (s.min'_mem hs),
    fun _ lt ↦ lt_of_not_ge fun ge ↦ lt.not_ge (s.min'_le _ (mem.mpr ge))⟩

lemma first_unique {bin z ω g ω' g'} (h : First j bin z ω g) (h' : First j bin z ω' g')
    (eq : ∀ f m, ω (f,none,m) = ω' (f,none,m)) : g = g' := by
  simp only [First, signal_congr j bin _ eq] at h
  rcases lt_trichotomy g g' with l | e | l
  · exact ((h'.2 g l).not_ge h.1).elim
  · exact e
  · exact ((h.2 g' l).not_ge h'.1).elim

def beta (r : Round b) := 1 - r.eps/2

attribute [scoped money_unfold] beta

/-- Per-factor debt increment. -/
def step (A : Mask r) (s : Tag r) (ω : Ω r) (f : Tick r) : ℝ :=
  beta r * r.info j A / r.copies - pulse j A s f ω

variable {j} {P : r.Plan j} (l : P.Leaf)

def tag (i : Fin b.D) (p : r.Pos) (f : Tick r) : Tag r :=
  if l.win i p f then none else some (i,p)

def query (i : Fin b.D) (p : r.Pos) (ω : Ω r) (f : Tick r) : ℝ :=
  step j (P.mask l.choice.bin i p) (tag l i p f) ω f

/-- Token required by the walk rule. -/
def decideTok (i : Fin b.D) (p : r.Pos) (ω : Ω r) (k : ℕ) : ℕ :=
  token r.eps (P.cap l.choice.bin i p) (query l i p ω) k

/-- Final read-out at end of slot. -/
def closing (c : P.Choice) (i : Fin b.D) (p : r.Pos) : ℕ :=
  if p = c.pos i then c.who i else P.cap c.bin i p

lemma closing_lt (c : P.Choice) (i : Fin b.D) (p : r.Pos) :
    closing c i p < P.cap c.bin i p ↔ p = c.pos i := by
  unfold closing
  split
  next h => subst p; exact iff_of_true (c.who_lt i) rfl
  next h => exact iff_of_false (lt_irrefl _) h

lemma decideTok_meas {i p} (hp : p ≤ l.choice.pos i) (k v) :
    MeasurableSet[fields l.active] {ω | decideTok l i p ω k = v} :=
  token_meas (X := query l i p) (fun f ↦ measurable_const.sub
    (pulse_meas j _ fun _ hm ↦ l.tap_active hp hm f)) r.eps_pos.le _ k v

lemma decideTok_congr (l' : P.Leaf) {i p}
    (hm : P.mask l.choice.bin i p = P.mask l'.choice.bin i p)
    (hc : P.cap l.choice.bin i p = P.cap l'.choice.bin i p) {ω ω' : Ω r} {k}
    (h : ∀ (f : Tick r), f.val < k → ∀ m ∈ P.mask l.choice.bin i p,
      ω (l.tap i p f m) = ω' (l'.tap i p f m)) :
    decideTok l i p ω k = decideTok l' i p ω' k := by
  rw [decideTok, decideTok, hc]
  refine token_congr _ _ fun f hf ↦ ?_
  rw [query, query, ← hm, step, step]
  exact congrArg (_ - ·) (pulse_congr j _ (h f hf))

/-- Successful event. -/
def event (z : ℝ) (l : P.Leaf) : Set (Ω r) :=
  {ω |
    Reads j l.choice.bin (total j (ruler j) none ω) ∧
    First j l.choice.bin z ω l.hit ∧
    ∀ i p, p ≤ l.choice.pos i →
      (∀ f : Tick r, decideTok l i p ω f.val = l.tok i p f) ∧
      decideTok l i p ω r.copies = closing l.choice i p}

lemma event_meas (z) : MeasurableSet[fields l.active] (event z l) := by
  have hm (A) : Measurable[fields l.active] (total j A none) :=
    total_meas j A (by intros; trivial)
  refine mAnd (reads_meas j (hm _) _) (mAnd (first_meas j hm ..) ?_)
  exact mAll fun _ ↦ mAll fun _ ↦ mAll fun hp ↦ mAnd
    (mAll fun _ ↦ decideTok_meas l hp ..) (decideTok_meas l hp ..)

lemma event_hit (mom : r.Moments j) {z ω} (h : ω ∈ event z l) :
    r.sd j * r.thresh z ≤ ∑ f, ∑ m, r.score j l.choice.bin l.hit m * ω (f,none,m) := by
  rw [← signal_eval j mom]
  exact mul_le_mul_of_nonneg_left h.2.1.1 mom.sd_pos.le

end Decision

/-!
## Causal separation

On any set of leaves, consider observations common in keys on that
set. If these don't certify a nontrivial split, any decision determined
on success by common observations must be constant. We show inductively
that all decisions will then agree.
-/

section Separate
open Round

variable {b : GRW} {r : Round b} {j : r.J} {P : r.Plan j} {K : Type}
  (z : ℝ) (key : P.Leaf → r.Atom → K) (s : Set P.Leaf)

def SameObs (l l' : P.Leaf) (ω ω' : Ω r) : Prop :=
  ∀ q : P.Leaf → r.Atom, (∀ x ∈ s, q x ∈ x.active) →
    (∀ x ∈ s, ∀ y ∈ s, key x (q x) = key y (q y)) →
    ω (q l) = ω' (q l')

def Splits : Prop :=
  ∃ B : Set P.Leaf, (s ∩ B).Nonempty ∧ (s \ B).Nonempty ∧
    ∀ l ∈ s ∩ B, ∀ l' ∈ s \ B, ∀ ω ∈ event z l, ∀ ω' ∈ event z l',
    ∃ q : P.Leaf → r.Atom, (∀ x ∈ s, q x ∈ x.active) ∧
      (∀ x ∈ s, ∀ y ∈ s, key x (q x) = key y (q y)) ∧ ω (q l) ≠ ω' (q l')

abbrev Stable {α : Type} (d : P.Leaf → α) : Prop := ∀ l ∈ s, ∀ l' ∈ s, d l = d l'

variable {z key s}

lemma stable (no : ¬ Splits z key s) {α : Type} {d : P.Leaf → α}
    (h : ∀ l ∈ s, ∀ l' ∈ s, ∀ ω ∈ event z l, ∀ ω' ∈ event z l',
      SameObs key s l l' ω ω' → d l = d l') :
    Stable s d := by
  intro x hx y hy
  by_contra ne
  apply no
  refine ⟨{l | d l = d x}, ⟨x,hx,rfl⟩,⟨y,hy,Ne.symm ne⟩, ?_⟩
  rintro l ⟨hl,he⟩ l' ⟨hl',hne⟩ ω hω ω' hω'
  by_contra! same
  exact hne ((h l hl l' hl' ω hω ω' hω' same).symm.trans he)

def BinMatches (s : Set P.Leaf) := Stable s (fun l ↦ l.choice.bin)

def Matches (s : Set P.Leaf) (i) := ∀ x ∈ s, ∀ y ∈ s, x.Match y i

lemma stable_bin (ca : P.Causal key) (no : ¬ Splits z key s)
    (match0 : Matches s 0) : BinMatches s := by
  apply stable no
  intro l _ l' _ ω hω ω' hω' same
  have eq : total j (ruler j) none ω = total j (ruler j) none ω' := by
    refine total_congr j _ fun f m hm ↦ ?_
    exact same (fun _ ↦ (f,none,m)) (by intros; trivial) fun x hx y hy ↦
      ca.ruler x y (match0 x hx y hy) f m (initial_of_ruler j hm)
  exact reads_unique j (eq ▸ hω.1) hω'.1

lemma stable_mask_cap {i} (hb : i ≠ 0 → BinMatches s) (p) :
    Stable s (fun l ↦ P.mask l.choice.bin i p) ∧
    Stable s (fun l ↦ P.cap l.choice.bin i p) := by
  by_cases hi : i = 0
  · subst i
    exact ⟨fun _ _ _ _ ↦ congrFun (P.mask_zero ..) p, fun _ _ _ _ ↦ congrFun (P.cap_zero ..) p⟩
  · dsimp only [BinMatches, Stable] at hb ⊢
    constructor <;> intro l hl l' hl' <;> rw [hb hi l hl l' hl']

lemma stable_slot (ca : P.Causal key) (no : ¬ Splits z key s)
    (i : Fin b.D) (earlier : ∀ a < i, Matches s a) (hb : i ≠ 0 → BinMatches s)
    (p : r.Pos) (hp : ∀ l ∈ s, p ≤ l.choice.pos i) :
    Stable s (fun l ↦ l.tok i p) ∧ Stable s (fun l ↦ closing l.choice i p) := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    have slots q (hq : q < p) := (ih q hq (fun l hl ↦ hq.le.trans (hp l hl))).1
    obtain ⟨mask,cap⟩ := stable_mask_cap hb p
    dsimp only [Stable] at mask cap
    -- Same common observations ⇒ same decision, provided preceding tokens agreed.
    have decide (k : ℕ)
        (prev : ∀ f : Tick r, f.val < k → Stable s (fun l ↦ l.tok i p f))
        {l l' : P.Leaf} (hl : l ∈ s) (hl' : l' ∈ s)
        {ω ω'} (same : SameObs key s l l' ω ω') :
        decideTok l i p ω k = decideTok l' i p ω' k := by
      refine decideTok_congr l l' (mask l hl l' hl') (cap l hl l' hl') ?_

      intro f hf m hm
      have mem x (hx : x ∈ s) : m ∈ P.mask x.choice.bin i p := by rw [mask x hx l hl]; exact hm
      exact same (fun x ↦ x.tap i p f m) (fun x hx ↦ x.tap_active (hp x hx) (mem x hx) f)
        fun x hx y hy ↦ ca.tap x y i p f (hp x hx) (hp y hy) (fun hi ↦ hb hi x hx y hy)
          (fun a h ↦ earlier a h x hx y hy) (fun q h ↦ slots q h x hx y hy)
          (fun t h ↦ prev t ((Fin.le_def.mp h).trans_lt hf) x hx y hy) m (mem x hx)
    have toks (f : Tick r) : Stable s (fun l ↦ l.tok i p f) := by
      induction f using WellFoundedLT.induction with
      | ind f ihf =>
        apply stable no
        intro l hl l' hl' ω hω ω' hω' same
        exact ((hω.2.2 i p (hp l hl)).1 f).symm.trans
          ((decide f.val ihf hl hl' same).trans ((hω'.2.2 i p (hp l' hl')).1 f))
    refine ⟨fun l hl l' hl' ↦ funext fun f ↦ toks f l hl l' hl', stable no ?_⟩
    intro l hl l' hl' ω hω ω' hω' same
    exact (hω.2.2 i p (hp l hl)).2.symm.trans
      ((decide _ (fun f _ ↦ toks f) hl hl' same).trans (hω'.2.2 i p (hp l' hl')).2)

lemma stable_axis (ca : P.Causal key) (no : ¬ Splits z key s)
    (hs : s.Nonempty) (i : Fin b.D) : Matches s i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hb (hi : i ≠ 0) : BinMatches s :=
      stable_bin ca no (ih 0 (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)))
    -- Smallest selected slot among all leaves: it's visited on each.
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image (fun l ↦ l.choice.pos i) s.toFinite hs
    let p := x.choice.pos i
    have close := (stable_slot ca no i ih hb p hmin).2
    have cap (q) := (stable_mask_cap hb q).2
    dsimp only [Stable] at close cap
    have pos l (hl : l ∈ s) : p = l.choice.pos i := by
      rw [← closing_lt, close l hl x hx, cap p l hl x hx, closing_lt]
    have endval l (hl : l ∈ s) : closing l.choice i p = l.choice.who i := ite_eq_left (pos l hl)
    intro l hl l' hl'
    refine ⟨(pos l hl).symm.trans (pos l' hl'), ?_, ?_⟩
    · rw [← endval l hl, close l hl l' hl', endval l' hl']
    · funext q
      rcases le_or_gt q p with h | h
      · exact (stable_slot ca no i ih hb q (fun _ hy ↦ h.trans (hmin _ hy))).1 l hl l' hl'
      · funext f
        rw [l.tok_after ((pos l hl).symm.trans_lt h), l'.tok_after ((pos l' hl').symm.trans_lt h)]
        exact cap q l hl l' hl'

lemma separates (z) (ca : P.Causal key) (hs : s.Nontrivial) : Splits z key s := by
  by_contra no
  have axes := stable_axis ca no hs.nonempty
  have bin := stable_bin ca no (axes 0)
  dsimp only [BinMatches, Stable] at bin
  have choice : Stable s Plan.Leaf.choice :=
    fun x hx y hy ↦ Plan.Choice.ext (bin x hx y hy) (funext fun i ↦ (axes i x hx y hy).pos)
      (funext fun i ↦ (axes i x hx y hy).who)
  have tok : Stable s Plan.Leaf.tok :=
    fun x hx y hy ↦ funext fun i ↦ (axes i x hx y hy).tok
  have hit : Stable s Plan.Leaf.hit := by
    apply stable no
    intro l hl l' hl' ω hω ω' hω' same
    refine first_unique (ω' := ω') j hω.2.1 ?_ ?_
    · rw [bin l hl l' hl']; exact hω'.2.1
    · exact fun f m ↦ same (fun _ ↦ (f,none,m)) (by intros; trivial) fun x hx y hy ↦
        ca.target x y (choice x hx y hy) (tok x hx y hy) f m
  obtain ⟨x,hx,y,hy,hne⟩ := hs
  exact hne (Plan.Leaf.ext (choice x hx y hy) (hit x hx y hy) (tok x hx y hy))

end Separate

/-!
## Successful events via null/target conditions
-/

section Glue
open Round MeasureTheory HeckeWeil.M HeckeWeil.M.Gauss

variable {b : GRW} {r : Round b} {j : r.J} {P : r.Plan j} (c : P.Choice) (z : ℝ)

def nullStep (i : Fin b.D) (p : r.Pos) : Ω r → Tick r → ℝ :=
  step j (P.mask c.bin i p) (some (i,p))

def targetStep (i : Fin b.D) : Ω r → Tick r → ℝ :=
  step j (selected c i) none

def regular : Set (Ω r) :=
  {ω |
    Reads j c.bin (total j (ruler j) none ω) ∧
    (∀ i, (2 - r.eps/2) * r.info j (selected c i) ≤ total j (selected c i) none ω) ∧
    ∀ i p, GoodNull r.eps (P.cap c.bin i p) (nullStep c i p ω)}

def base : Set (Ω r) := scan (signal j c.bin) (r.thresh z) ∩ regular c

variable (k : Fin b.D → Tick r)

def starts : Set (Ω r) :=
  {ω | ∀ i, Start r.eps (nullStep c i (c.pos i) ω) (c.who i) (k i).val}

def passes (i : Fin b.D) : Set (Ω r) :=
  {ω | Pass r.eps (targetStep c i ω) (k i).val}

def stage (s : Finset (Fin b.D)) : Set (Ω r) :=
  {ω | ω ∈ base c z ∧ ω ∈ starts c k ∧ ∀ i ∈ s, ω ∈ passes c k i}

lemma nullStep_meas (A i p f) :
    Measurable[sees (readers j A)] (fun ω ↦ nullStep c i p ω f) :=
  measurable_const.sub (sees_pulse j A _ _ (by simp) f)

lemma regular_meas (A) : MeasurableSet[sees (readers j A)] (regular c) :=
  mAnd (reads_meas j (sees_total j A _ _) _)
    (mAnd (mAll fun _ ↦ measurableSet_le measurable_const (sees_total j A _ _))
      (mAll fun i ↦ mAll fun p ↦ goodNull_meas (nullStep_meas c A i p) ..))

lemma stage_read {s} (A) (h : ∀ i ∈ s, Disjoint A (selected c i)) :
    MeasurableSet[sees (readers j A)] (stage c z k s) := by
  refine mAnd ?_ (mAnd ?_ (mAll fun i ↦ mAll fun hi ↦ ?_))
  · exact (meas_scan (signal_meas j (fun A' ↦ sees_total j A A' _) c.bin)).inter (regular_meas c A)
  · exact mAll fun i ↦ start_meas (nullStep_meas c A i _) ..
  · have hm f : Measurable[sees (readers j A)] (fun ω ↦ targetStep c i ω f) :=
      measurable_const.sub (sees_pulse j A _ _ (fun _ ↦ h i hi) f)
    exact pass_meas hm ..

lemma stage_meas (s) : MeasurableSet (stage c z k s) :=
  sees_le_full _ _ (stage_read c z k ∅ (by simp))

lemma stage_insert (s i) :
    stage c z k (insert i s) = passes c k i ∩ stage c z k s := by
  ext ω
  simp only [stage, Set.mem_ofPred_eq, Finset.forall_mem_insert, Set.mem_inter_iff]
  exact ⟨fun ⟨a,b,c,d⟩ ↦ ⟨c,a,b,d⟩, fun ⟨c,a,b,d⟩ ↦ ⟨a,b,c,d⟩⟩

lemma stage_disjoint (s) : Pairwise fun k k' ↦ Disjoint (stage c z k s) (stage c z k' s) := by
  intro k k' ne
  exact Set.disjoint_left.mpr fun _ h h' ↦
    ne (funext fun i ↦ Fin.ext (Start.unique (h.2.1 i) (h'.2.1 i)))

lemma stage_empty : (⋃ k, stage c z k ∅) = base c z := by
  ext ω
  rw [Set.mem_iUnion]
  constructor
  · exact fun ⟨_,h⟩ ↦ h.1
  · intro h
    have ex i := GoodNull.exists_start (h.2.2.2 i (c.pos i)) r.eps_pos (by money) (c.who_lt i)
    choose k hk using ex
    exact ⟨k,h,hk,by simp⟩

lemma stage_success {ω} (h : ω ∈ stage c z k Finset.univ) :
    ∃ l, l.choice = c ∧ ω ∈ event z l := by
  obtain ⟨g,hg⟩ := first_exists j h.1.1
  -- Desired increments and tokens. Splice at certified start in the selected slot.
  let X (i : Fin b.D) (p : r.Pos) :=
    if p = c.pos i then splice (nullStep c i p ω) (targetStep c i ω) (k i)
    else nullStep c i p ω
  let d (i : Fin b.D) (p : r.Pos) :=
    token r.eps (P.cap c.bin i p) (X i p)
  let l : P.Leaf :=
    { choice := c
      hit := g
      tok := fun i p f ↦ if p ≤ c.pos i then d i p f.val else P.cap c.bin i p
      tok_le := by
        intros
        split
        · exact token_le ..
        · exact le_rfl
      tok_after := fun hp _ ↦ ite_eq_right hp.not_ge }
  refine ⟨l,rfl,h.1.2.1,hg,?_⟩
  intro i p hp
  have tok (f) : l.tok i p f = d i p f.val := ite_eq_left hp
  have ok := h.1.2.2.2 i p
  suffices u : query l i p ω = X i p ∧ d i p r.copies = closing c i p by
    unfold decideTok
    rw [u.1]
    exact ⟨fun f ↦ (tok f).symm,u.2⟩
  by_cases e : p = c.pos i
  · subst p
    have hx : X i (c.pos i) = splice (nullStep c i (c.pos i) ω) (targetStep c i ω) (k i) :=
      ite_eq_left rfl
    have key t (ht : t ≤ r.copies) : d i (c.pos i) t = c.who i ↔ (k i).val ≤ t := by
      unfold d
      rw [hx]
      exact token_splice r.eps_pos (by money) ok (c.who_lt i) (h.2.1 i)
        (h.2.2 i (Finset.mem_univ _)) ht
    rw [closing, ite_eq_left rfl]
    refine ⟨?_,(key _ le_rfl).mpr (k i).isLt.le⟩
    funext f
    have hw : l.win i (c.pos i) f ↔ k i ≤ f := by
      rw [Plan.Leaf.win, and_iff_right (by rfl : c.pos i = l.choice.pos i), tok]
      exact key f.val f.isLt.le
    rw [query, tag, hx, splice]
    simp only [hw]
    split <;> rfl
  · have hx : X i p = nullStep c i p ω := ite_eq_right e
    constructor
    · funext f
      have hw : ¬ l.win i p f := fun w ↦ e w.1
      rw [query, tag, ite_eq_right hw, hx]
      rfl
    · unfold d
      rw [closing, ite_eq_right e, hx]
      exact ok.token_end r.eps_pos.le

end Glue

/-!
## Probability of the base event

We want all walks good (nulls) and high final totals (selected targets),
and ruler correct, on the scan. A common high-probability condition
ensures this after shifting along *any* scan band. Thus exceptional
events during scan are negligible even on the scale of the scan itself.
-/

section Good
open Round MeasureTheory HeckeWeil.M HeckeWeil.M.Gauss Real

variable {b : GRW} {r : Round b} {j : r.J} {P : r.Plan j} (c : P.Choice)

def spread (r : Round b) (v : ℝ) :=
  (r.n:ℝ)^2 * √(v + ((r.T:ℝ)^6)⁻¹)

lemma spread_big {v : ℝ} (hv : r.N ≤ v) :
    spread r (2*v) < r.eps^2 * v := by unfold spread; money

abbrev Test (r : Round b) :=
  Option (Fin b.D) ⊕ (Fin b.D × r.Pos × Option (Tick r))

lemma test_card (r : Round b) :
    (Fintype.card (Test r):ℝ) ≤ r.U^10 := by
  have : Fintype.card r.Pos = r.k * r.N^6 := by
    rw [Fintype.card_congr (ofLex : r.Pos ≃ _)]
    simp
  simp only [Test, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Tick,
    Fintype.card_fin, this]
  money

def test : Test r → RV r.Atom
  | .inl none => total j (ruler j) none
  | .inl (some i) => total j (selected c i) none
  | .inr (i,p,none) => total j (P.mask c.bin i p) (some (i,p))
  | .inr (i,p,some f) => pulse j (P.mask c.bin i p) (some (i,p)) f

def calm : Set (Ω r) :=
  {ω | ∀ t, |test c t ω| ≤ spread r ((model r).c (test c t) (test c t))}

lemma union_bound {α : Type} [Fintype α] (f : α → Set (Ω r)) (x : ℝ)
    (h : ∀ i, (model r).P.real (f i) ≤ x) :
    (model r).P.real (⋃ i, f i) ≤ Fintype.card α * x := by
  apply (measureReal_iUnion_fintype_le _).trans
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ h i

lemma calm_prob : (model r).P.real (calm c)ᶜ ≤ (r.U^100)⁻¹ := by
  rw [calm, Set.compl_ofPred]
  simp only [not_forall, not_le, Set.ofPred_exists]
  refine (union_bound _ ((r.U^200)⁻¹) ?_).trans (by money [test_card r])
  intro t
  let X := test c t
  let v := (model r).c X X
  have : 0 ≤ v := (model r).psd _
  have hv : 0 < v + ((r.T:ℝ)^6)⁻¹ := by money
  refine ((model r).chernoff_abs X (show 0 ≤ spread r v from mul_nonneg
    (sq_nonneg _) (sqrt_nonneg _)) hv (le_add_of_nonneg_right (by money)) ?_).trans ?_
  · intro ω h; exact le_of_lt h
  · unfold spread
    money

def shiftVar (g : r.Grid) : RV r.Atom :=
  total j (footprint j c.bin g) none

lemma regular_shift (mom : r.Moments j) (g) {ω} (h : ω ∈ calm c) :
    (model r).shift (shiftVar c g) ω ∈ regular c := by
  unfold shiftVar
  refine ⟨⟨g,?_⟩,?_,?_⟩
  · have hr := h (.inl none)
    rw [test, var_total] at hr
    rw [Model.eval_shift, cov_total, ite_eq_left rfl, ruler_inter, ← mul_assoc,
      add_sub_cancel_right]
    exact hr.trans_lt ((spread_big (ruler_info c)).trans_le (by money [ruler_info c]))
  · intro i
    have hs := h (.inl (some i))
    rw [test, var_total] at hs
    rw [Model.eval_shift, cov_total, ite_eq_left rfl,
      Finset.inter_eq_left.mpr (mask_footprint P _ _ _ _)]
    have d := (abs_le.mp (hs.trans ((spread_big (selected_info c i)).le.trans
      (show _ ≤ r.eps/2 * r.info j (selected c i) by money [selected_info c i])))).1
    linarith only [d]
  · intro i p hp
    have lim := P.limit hp
    constructor
    · have ht := h (.inr (i,p,none))
      rw [test, var_total] at ht
      rw [debt, seg_all, nullStep]
      simp only [step, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by money : (r.copies:ℝ) ≠ 0),
        ← total_eval]
      rw [Model.eval_shift, cov_total, ite_eq_right (by simp), add_zero]
      have d := (abs_le.mp (ht.trans ((spread_big lim.1).le.trans
        (show _ ≤ r.eps/2 * r.info j (P.mask c.bin i p) by money only [lim])))).2
      unfold beta
      linarith only [d, lim.2]
    · intro f
      have hf := h (.inr (i,p,some f))
      rw [test, var_pulse, spread] at hf
      rw [nullStep, step, Model.eval_shift, cov_pulse_total, ite_eq_right (by simp), add_zero]
      have bound := mask_info_le P mom c.bin i p
      have hp' := hf.trans (show _ ≤ r.eps^2 / 2 by money only [lim.1, bound])
      money only [lim.1, hp', bound]

lemma base_prob (mom : r.Moments j) {z} (hz : exp |z| ≤ r.k) :
    (1 - r.eps) * r.pz z ≤ (model r).P.real (base c z) := by
  let H := scan (signal j c.bin) (r.thresh z)
  have m : MeasurableSet (regular c) := sees_le_full _ _ (regular_meas c ∅)
  have u : (model r).P.real (base c z) + (model r).P.real (H \ regular c) = r.pz z :=
    (measureReal_inter_add_sdiff m).trans (signal_scan j mom c.bin z)
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  refine u.ge.trans (add_le_add le_rfl ?_)
  unfold H scan
  rw [Set.iUnion_sdiff]
  refine (union_bound _ (exp (-(r.T:ℝ)^2/2 - z) * (r.U^100)⁻¹) ?_).trans ?_
  · intro g
    refine ((model r).upper (shiftVar c g) ((meas_spike ..).diff m) ?_
      (B := (calm c)ᶜ) (fun _ h hc ↦ h.2 (regular_shift c mom g hc))).trans
      (mul_le_mul_of_nonneg_left (calm_prob c) (exp_pos _).le)
    intro ω h
    have s : r.thresh z ≤ signal j c.bin g ω := h.1
    have v := info_footprint j mom c.bin g c.bin g
    rw [Finset.inter_self, sub_self, abs_zero, sub_zero, mul_one] at v
    rw [shiftVar, var_total, v]
    rw [thresh, signal, RV.smul_eval, ← div_eq_inv_mul, le_div_iff₀ (by money),
      add_mul, div_mul_cancel₀ _ (by money)] at s
    linarith only [s]
  · rw [Fintype.card_fin, sub_eq_add_neg, exp_add]
    have lo := (r.mills_bounds hz).1.trans (r.tail_le_pz z)
    unfold q at lo
    money only [lo]

end Good

/-!
## Suffix walk passes

On the base event partitioned by starting times (null crossing of
selected candidate level), impose pass conditions on targets after
starting times. Use Gaussian walk lemma from HeckeWeil: positive
linear drift from high totals.
-/

section Pass
open Round MeasureTheory HeckeWeil.M HeckeWeil.M.Gauss Real

variable {b : GRW} {r : Round b} {j : r.J} {P : r.Plan j} (c : P.Choice)
  (k : Fin b.D → Tick r) (i : Fin b.D)

def chunk (t : ℕ) : Finset (Tick r) :=
  seg r.copies (k i).val ((k i).val + t)

def walk : Walk r.Atom where
  n := r.copies - (k i).val
  pos := Nat.sub_pos_of_lt (k i).isLt
  dt := (beta r)^2 * (2 * r.info j (selected c i) / r.copies)
  dt_pos := by money [selected_info c i]
  X t := beta r • ∑ f ∈ chunk k i t, pulse j (selected c i) none f

lemma chunk_card {t} (h : t ∈ (walk c k i).ticks) : (chunk k i t).card = t := by
  have ht : t ≤ r.copies - (k i).val := ((walk c k i).mem_ticks.mp h).2
  rw [chunk, seg_card (by omega)]
  omega

lemma walk_Brownian : (walk c k i).Brownian (model r) := by
  intro t ht u _ le
  have sub : chunk k i t ⊆ chunk k i u := by
    intro f hf
    rw [chunk, mem_seg] at hf ⊢
    omega
  simp only [Walk.time, walk, Model.c_smul_left, Model.c_smul_right]
  rw [Model.c_sum_left]
  simp only [Model.c_sum_right, cov_pulse, ↓reduceIte, Finset.inter_self,
    Finset.sum_ite_eq, Finset.sum_ite_mem]
  rw [Finset.inter_eq_left.mpr sub, Finset.sum_const, chunk_card c k i ht, nsmul_eq_mul]
  ring

def coeff (r : Round b) (t : ℕ) : ℝ := beta r * t / r.copies

lemma walk_cov {t} (ht : t ∈ (walk c k i).ticks) (y : Readers j (selected c i)) :
    (model r).c ((walk c k i).X t) y.val =
      coeff r t * (model r).c (total j (selected c i) none) y.val := by
  have h := y.property
  change ∀ f, (model r).c (pulse j (selected c i) none f) y.val = _ at h
  simp only [walk, Model.c_smul_left, Model.c_sum_left, h]
  rw [Finset.sum_const, chunk_card c k i ht, nsmul_eq_mul, coeff]
  ring

def barrier (r : Round b) := beta r * (r.eps - 2*r.eps^2)

lemma walk_pass : (walk c k i).pass (barrier r) ⊆ passes c k i := by
  intro ω h u hu hu'
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hu.le
  have ht : t ∈ (walk c k i).ticks := by
    rw [Walk.mem_ticks]
    change 1 ≤ t ∧ t ≤ r.copies - (k i).val
    omega
  have hpass := h t ht
  simp only [Walk.time, walk, RV.smul_eval, RV.sum_eval, barrier] at hpass
  change ∑ f ∈ chunk k i t, targetStep c i ω f ≤ _
  rw [targetStep]
  simp only [step, Finset.sum_sub_distrib, Finset.sum_const, chunk_card c k i ht, nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (by money : 0 < beta r)
  linear_combination hpass

def rate (r : Round b) := r.eps * (1 - 10*r.eps)

lemma rate_nonneg (r : Round b) : 0 ≤ rate r := by unfold rate; money

lemma rate_le :
    rate r ≤ 1 - exp (-(barrier r - 0)) -
      (model r).P.real {ω | r.eps/2 * r.info j (selected c i) <
        total j (selected c i) none ω} := by
  rw [sub_zero]
  have inf := selected_info c i
  have small : (model r).P.real {ω | r.eps/2 * r.info j (selected c i) <
      total j (selected c i) none ω} ≤ r.eps^2 := by
    exact ((model r).chernoff_at _
      (show 0 ≤ r.eps/2 * r.info j (selected c i) by money)
      (by money) (var_total j (selected c i) none).le (fun _ h ↦ le_of_lt h)).trans (by money)
  have bnd : |exp (-barrier r) - 1 - -barrier r| ≤ r.eps^2 :=
    (abs_exp_sub_one_sub_id_le (by unfold barrier; money)).trans (by unfold barrier; money)
  have h : rate r + 2 * r.eps^2 ≤ barrier r := by
    unfold rate barrier beta
    linarith only [show 0 ≤ r.eps^2 by money, show 0 ≤ r.eps^3 by money]
  linarith only [abs_le.mp bnd, small, h]

lemma stage_more (z) {s : Finset (Fin b.D)} (hi : i ∉ s) :
    rate r * (model r).P.real (stage c z k s) ≤
      (model r).P.real (stage c z k (insert i s)) := by
  let I := r.info j (selected c i)
  have meas := stage_read c z k (s := s) (selected c i) (fun _ hj ↦
    selected_disjoint c (by rintro rfl; contradiction))
  have bound := Walk.pass_signal (h := barrier r) (ε := 0)
    (walk_Brownian c k i) _ meas
    (total j (selected c i) none) (r.eps/2 * I) ((2-r.eps/2) * I) (coeff r)
    (fun _ ht ↦ walk_cov c k i ht)
    (fun _ _ ↦ by unfold coeff; money)
    (fun _ _ ↦ by simp only [Walk.time, walk, coeff, beta, I]; exact le_of_eq (by ring))
  have empty : stage c z k s ∩ {ω | total j (selected c i) none ω < (2-r.eps/2)*I} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ (h.1.1.2.2.1 i).not_gt h.2
  rw [empty, measureReal_empty, add_zero] at bound
  rw [stage_insert]
  exact le_trans (mul_le_mul_of_nonneg_right (rate_le c i) measureReal_nonneg)
    (bound.trans (measureReal_mono (Set.inter_subset_inter_left _ (walk_pass c k i))))

lemma stage_full (z) (s) :
    (rate r)^s.card * (model r).P.real (stage c z k ∅) ≤
      (model r).P.real (stage c z k s) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (rate_nonneg r)).trans (stage_more c k i z hi)

lemma rate_pow (r : Round b) :
    r.eps^b.D * (1 - 1/r.k) ≤ (rate r)^b.D * (1 - r.eps) := by
  rw [rate, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg r.eps_pos.le _)
  calc
    _ ≤ (1 - 10*r.eps)^(b.D+1) := by
      rw [sub_eq_add_neg (1:ℝ) (10*r.eps)]
      exact le_trans (by money) (one_add_mul_le_pow (by money) _)
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by money) (pow_nonneg (by money) _)

lemma mass (mom : r.Moments j) {z} (hz : exp |z| ≤ r.k) :
    r.pz z * r.eps ^ b.D * (1 - 1 / r.k) ≤
      ∑ l : P.Leaf with l.choice = c, (model r).P.real (event z l) := by
  calc
    _ ≤ r.pz z * ((rate r)^b.D * (1 - r.eps)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (rate_pow r) (r.pz_nonneg _)
    _ ≤ (rate r)^b.D * (model r).P.real (base c z) := by
      rw [mul_left_comm, mul_comm (r.pz z)]
      exact mul_le_mul_of_nonneg_left (base_prob c mom hz) (pow_nonneg (rate_nonneg r) _)
    _ ≤ (model r).P.real (⋃ k, stage c z k Finset.univ) := by
      rw [← stage_empty,
        measureReal_iUnion_fintype (stage_disjoint ..) (fun k ↦ stage_meas c z k ∅),
        measureReal_iUnion_fintype (stage_disjoint ..) (fun k ↦ stage_meas c z k Finset.univ),
        Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ by simpa using stage_full c k z Finset.univ
    _ ≤ _ := by
      apply le_trans _ (measureReal_biUnion_finset_le ..)
      refine measureReal_mono (Set.iUnion_subset fun k ω h ↦ ?_) (measure_ne_top _ _)
      obtain ⟨l,eq,he⟩ := stage_success c z k h
      exact Set.mem_iUnion₂.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩,he⟩

end Pass

/-!
## Adaptive Gaussian search: conclusion
-/

public theorem adaptive : Round.Adaptive := by
  constructor
  intro b r j P h z hz
  exact ⟨{
    S := model r
    cov := model_cov r
    event := event z
    meas := fun l ↦ event_meas l z
    hit := fun l _ ↦ event_hit l h
    mass := fun c ↦ mass c h hz
    sep := fun _ hcausal _ hs ↦ separates z hcausal hs }⟩

end OAI.NumberTheory.BSD.C04.G.Hunt
