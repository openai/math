module
public import OAI.NumberTheory.BSD.C04.G.S.Crest
public import OAI.NumberTheory.BSD.C04.G.S.Native
public import OAI.NumberTheory.BSD.C04.G.I.Game
public import OAI.NumberTheory.BSD.C04.G.P.GridFacts
public import OAI.NumberTheory.BSD.C04.Down.Project
public import OAI.NumberTheory.BSD.C04.Down.Measure

/-!
# Matching a game with search labels

The search addresses store labels as finite indices. For realization,
assign them centers and curve points, and define the actual trials.
Also set up the column-box API used after axis zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.G.Search

open ShaFiniteness HeckeWeil.AR MeasureTheory

section

variable {ι : Type} [Fintype ι] {h : ℝ} {a : ι → ℝ} {L : Type*} [RankLat L]

lemma len_yPrefix (D : DownRep h a L) (ha : ∀ i, 0 < a i) (i : ι)
    (s : LowerSet (Age ι))
    (hs : ∀ x y : Age ι, x.1 = y.1 → (∀ j ≠ i, x.2 j = y.2 j) → x ∈ s → y ∈ s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (a i)) :
    len (D.cut s ⊓ D.cut (Age.yPrefix i t)) = t / (a i) * len (D.cut s) := by
  classical
  let p : Set ι := {j | j ≠ i}
  let e := Equiv.Set.sumCompl p
  let l := e ∘ Sum.inl
  let r := e ∘ Sum.inr
  let k : ↥(pᶜ) := ⟨i, by simp [p]⟩
  let U := ageRes l '' (s : Set (Age ι))
  have hU : ageRes l ⁻¹' U = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ..)
    rintro y ⟨x, hx, eq⟩
    exact hs x y (congrArg (fun x : Age p => x.1) eq)
      (fun j hj => congrArg (fun x : Age p => x.2 ⟨j, hj⟩) eq) hx
  let ν := fun j => axisMeasure (a (r j))
  have : ∀ j, IsProbabilityMeasure (ν j) := fun j => axisMeasure_prob (ha _)
  let v : Set (↥(pᶜ) → ℝ) := (fun f => f k) ⁻¹' Set.Iio t
  have hv : Measure.pi ν v = axisMeasure (a i) (Set.Iio t) :=
    (measurePreserving_eval ν k).measure_preimage measurableSet_Iio.nullMeasurableSet
  have split : ageMeasure h a (↑(s ⊓ Age.yPrefix i t)) =
      ageMeasure h a s * axisMeasure (a i) (Set.Iio t) := by
    change ageMeasure h a ((s : Set (Age ι)) ∩ _) = _
    rw [← hU, ageMeasure_preimage_ageRes l Subtype.val_injective (fun j _ => ha j), ← hv]
    exact ageMeasure_split e U v
  rw [← D.cut_inf, D.len_cut, D.len_cut s, Measure.real_def, split, ENNReal.toReal_mul,
    ← Measure.real_def, ← Measure.real_def, axisMeasure_real_Iio,
    min_eq_left ht.2, max_eq_left ht.1]
  ring

end

open Round RankCircuits RankCircuits.EC

variable {E : Geo} {b : GRW} {C : ℝ}

/-- Matching label indices to choices. -/
structure Match (g : Game E b C) where
  xs : Finset ℝ
  x : g.r.Label 0 → ℝ
  x_mem l : x l ∈ xs
  x_sep {l l'} : l ≠ l' → 1 ≤ |x l - x l'|
  pt : (i : Fin b.g) → g.r.Label i.succ → Pt
  pt_mem i l : pt i l ∈ g.r.torList
  pt_inj i : Function.Injective (pt i)

namespace Match
variable {g : Game E b C}

lemma exists_match {xs : Finset ℝ} (card : xs.card = g.r.count 0)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 1 ≤ |x-y|) :
    ∃ m : Match g, m.xs = xs := by
  let X : xs ≃ g.r.Label 0 := Fintype.equivFinOfCardEq (by simpa)
  let Y (i : Fin b.g) : g.r.torList ≃ g.r.Label i.succ :=
    Fintype.equivFinOfCardEq (by simpa using g.r.card_torList i)
  exact ⟨{
    xs := xs
    x := fun l => X.symm l
    x_mem := fun l => (X.symm l).2
    x_sep := fun h => sep _ (X.symm _).2 _ (X.symm _).2
      (fun e => h (X.symm.injective (Subtype.ext e)))
    pt := fun i l => (Y i).symm l
    pt_mem := fun i l => ((Y i).symm l).2
    pt_inj := fun i => Subtype.val_injective.comp (Y i).symm.injective
    }, rfl⟩

variable (m : Match g)

lemma pt_ok (i : Fin b.g) (l) : m.pt i l ∈ Defined E g.K.field :=
  g.tor_ok (g.r.mem_torList.mp (m.pt_mem i l))

lemma pt_ne (i : Fin b.g) (l) : m.pt i l ≠ g.fallback :=
  (g.fallback_ne (m.pt_mem i l)).symm

def trial (t : Tag g.r) : g.r.Trial where
  x := m.x (t.1 0)
  P i := m.pt i (t.1 i.succ)
  bin := t.2.1
  idx := t.2.2

lemma trial_ok (t : Tag g.r) : g.PointsOK (m.trial t).P := fun i => m.pt_ok i _

lemma trial_mem (t : Tag g.r) :
    m.trial t ∈ (g.r.initialFamily m.xs).trials g.r :=
  Family.mem_trials.mpr ⟨m.x_mem _, fun _ => m.pt_mem ..⟩

/-! ## Axis-zero columns -/

lemma col_bounds (r : Round b) (i : (r.col 0).Idx) :
    -r.radius ≤ (r.col 0).lo i ∧ (r.col 0).hi i ≤ r.radius :=
  ⟨r.col_spec.first ▸ (r.col 0).first_le_lo i, r.col_spec.last ▸ (r.col 0).hi_le_last i⟩

lemma age_hi_le (r : Round b) (i j) : (r.age i).hi j ≤ r.radius :=
  (r.age_spec i).last ▸ (r.age i).hi_le_last j

def box (q : g.r.Req 0) : Box where
  band :=
    { lo := m.x q.1 + (g.r.col 0).lo q.2.col
      hi := m.x q.1 + (g.r.col 0).hi q.2.col
      lt := by gcongr; exact (g.r.col 0).lo_lt_hi _
      short := by money [col_bounds g.r q.2.col] }
  h := (g.r.age 0).hi q.2.age
  pos := g.r.age_hi_pos ..

lemma box_ell (q : g.r.Req 0) : (m.box q).band.ell = (g.r.col 0).len q.2.col := by
  simp [Band.ell, box, Partition.len]

lemma box_ok (q : g.r.Req 0) : (m.box q).m ≤ b.W := by
  rw [Box.m, m.box_ell]
  change (g.r.age 0).hi q.2.age * _ ≤ _
  money [age_hi_le g.r 0 q.2.age, g.r.col_len_le 0 q.2.col, g.r.age_hi_pos 0 q.2.age]

lemma box_apart {p q : g.r.Req 0} (h : lane p ≠ lane q) :
    (m.box p).Apart (m.box q) := by
  simp only [Box.Apart, Band.Apart, box]
  by_cases hl : p.1 = q.1
  · rw [hl]
    have ne : p.2.col ≠ q.2.col := fun e => h (Prod.ext hl e)
    simpa [Partition.hi_le_lo] using lt_or_gt_of_ne ne
  rcases le_total (m.x p.1) (m.x q.1) with le | le
  · left
    money [m.x_sep hl, col_bounds g.r p.2.col, col_bounds g.r q.2.col]
  · right
    money [m.x_sep hl, col_bounds g.r p.2.col, col_bounds g.r q.2.col]

lemma box_mono {p q : g.r.Req 0} (h : lane p = lane q) (ha : p.2.age ≤ q.2.age) :
    m.box p ≤ m.box q := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact ⟨⟨by simp [box, h₁, h₂], by simp [box, h₁, h₂]⟩,
    (g.r.age 0).hi_strictMono.monotone ha⟩

lemma box_depth (q : g.r.Req 0) :
    (m.box q).m / (b.W * (g.sel.deg : ℝ)) = depth q := by
  rw [Box.m, m.box_ell, mul_comm, g.sel_deg, depth, denom, ite_eq_left rfl]
  rfl

abbrev chart (q : g.r.Req 0) (P : Fin b.g → Pt) :=
  g.probes.rep (m.box q) g.sel P

lemma chart_len (q : g.r.Req 0) {P} (hP : g.PointsOK P) :
    len ((m.chart q P).cut ⊤) = depth q :=
  (g.law.rep_len (m.box_ok q) g.sel_ok hP).trans (m.box_depth q)

lemma chart_congr (q : g.r.Req 0) {P Q} (hP : g.PointsOK P) (hQ : g.PointsOK Q)
    (s : LowerSet (Age (Fin b.g)))
    (hs : ∀ u (y y' : Fin b.g → ℝ), (∀ i, P i = Q i → y i = y' i) →
      (u, y) ∈ s → (u, y') ∈ s) :
    (m.chart q P).cut s = (m.chart q Q).cut s :=
  g.law.rep_congr (m.box_ok q) g.sel_ok hP hQ s hs

lemma fallback_ok (g : Game E b C) : g.PointsOK (fun _ => g.fallback) :=
  fun _ => g.fallback_ok

def whole (q : g.r.Req 0) := (m.chart q (fun _ => g.fallback)).cut ⊤

lemma whole_eq (q : g.r.Req 0) {P} (hP : g.PointsOK P) :
    m.whole q = (m.chart q P).cut ⊤ :=
  m.chart_congr q (fallback_ok g) hP _ (fun _ _ _ _ _ => trivial)

lemma whole_len (q : g.r.Req 0) : len (m.whole q) = depth q :=
  m.chart_len q (fallback_ok g)

lemma whole_mono (p q : g.r.Req 0) (h : lane p = lane q) (ha : p.2.age ≤ q.2.age) :
    m.whole p ≤ m.whole q :=
  g.law.rep_mono (m.box_mono h ha) (m.box_ok q)
    g.sel_ok g.sel_ok le_rfl (fallback_ok g) _

lemma whole_stock {s : g.r.Stock 0} (hs : s.Valid) :
    len (s.sup m.whole) = s.mass := by
  suffices len ((⊥ : g.A.L) ⊔ s.sup m.whole) = len (⊥ : g.A.L) + s.mass * 1 by
    simpa using this
  apply of_crest_length (g.r.age_spec 0).first _ m.whole_mono hs
  intro ι _ q inj sum
  have indep : iSupIndep (fun j => m.whole (q j)) :=
    g.law.rep_indep (fun j => m.box (q j)) (fun _ => g.sel)
      (fun _ _ => g.fallback) (fun _ => m.box_ok _) (fun _ => g.sel_ok)
      (fun _ => fallback_ok g)
      (fun _ _ h => .inl (m.box_apart (fun e => h (inj e)))) (by simpa [m.box_depth] using sum)
  rw [gap_of_ge bot_le, indep.len_iSup]
  simp [m.whole_len]

/-- First-axis prefix in column q. -/
def stem (q : g.r.Req 0) (t : ℝ) :=
  (m.chart q (fun _ => g.fallback)).cut (Age.uPrefix t)

lemma stem_eq (q : g.r.Req 0) {P} (hP : g.PointsOK P) (t : ℝ) :
    m.stem q t = (m.chart q P).cut (Age.uPrefix t) :=
  m.chart_congr q (fallback_ok g) hP _ (fun _ _ _ _ h => h)

lemma stem_le (q : g.r.Req 0) (t : ℝ) : m.stem q t ≤ m.whole q := by
  rw [stem, whole, ← inf_eq_left, ← DownRep.cut_inf, inf_top_eq]

lemma stem_len (q : g.r.Req 0) {t : ℝ}
    (ht : t ∈ Set.Icc 0 ((g.r.age 0).hi q.2.age)) :
    len (m.stem q t) = (g.r.col 0).len q.2.col * t / g.r.denom 0 := by
  have ht' : t ≤ (m.box q).h := ht.2
  rw [stem, DownRep.len_cut, Age.real_uPrefix (fun _ => by money),
    m.chart_len q (fallback_ok g), depth,
    min_eq_left ht', max_eq_left ht.1]
  have := (m.box q).pos
  change _ * (m.box q).h / _ * _ = _
  field_simp

lemma stem_full (q : g.r.Req 0) :
    m.stem q ((g.r.age 0).hi q.2.age) = m.whole q :=
  eq_of_len (m.stem_le ..) (by
    rw [m.stem_len q ⟨(g.r.age_hi_pos ..).le, le_rfl⟩, m.whole_len]; exact le_rfl)

def fringe (q : g.r.Req 0) := m.stem q ((g.r.age 0).lo q.2.age)

lemma fringe_width (q : g.r.Req 0) :
    len (m.whole q) - len (m.fringe q) = g.r.mass 0 q.2 := by
  rw [fringe, m.stem_len q ⟨g.r.age_lo_nonneg .., ((g.r.age 0).lo_lt_hi _).le⟩,
    m.whole_len, depth, mass]
  unfold Partition.len
  ring

lemma stem_prev {p q : g.r.Req 0} (hl : lane p = lane q) (ha : p.2.age ≤ q.2.age) :
    m.stem q ((g.r.age 0).hi p.2.age) = m.whole p := by
  symm
  apply eq_of_len
  · rw [← m.stem_full p]
    exact g.law.rep_mono (m.box_mono hl ha) (m.box_ok q)
      g.sel_ok g.sel_ok le_rfl (fallback_ok g) _
  · rw [m.stem_len q ⟨(g.r.age_hi_pos ..).le, (g.r.age 0).hi_strictMono.monotone ha⟩,
      m.whole_len, depth, (Prod.mk.inj hl).2]

lemma fringe_le {s : g.r.Stock 0} (q : g.r.Req 0) (hs : Stock.Valid (insert q s)) :
    m.fringe q ≤ s.sup m.whole := by
  unfold fringe
  rcases prior_cell (g.r.age_spec 0).first (l := q.1) (c := q.2) hs with h | ⟨c, hc, eq, hi⟩
  · have e : m.stem q 0 = ⊥ := by
      rw [← len_eq_zero, m.stem_len q ⟨le_rfl, (g.r.age_hi_pos ..).le⟩, mul_zero, zero_div]
    rw [h, e]; exact bot_le
  · have hl : lane (q.1, c) = lane q := Prod.ext rfl eq
    rw [← hi, m.stem_prev hl ((g.r.age 0).hi_le_lo.mp hi.le).le]
    exact Finset.le_sup hc

/-! ## Positive axes -/

abbrev TagsPos (r : Round b) := (i : Fin b.g) → Option (r.Label i.succ)

variable (q : g.r.Req 0)

def pt' (i : Fin b.g) (l : Option (g.r.Label i.succ)) :=
  l.elim g.fallback (m.pt i)

lemma pt'_ok i l : m.pt' i l ∈ Defined E g.K.field := by
  cases l
  · exact g.fallback_ok
  · exact m.pt_ok i _

lemma pt'_inj i : Function.Injective (m.pt' i) := by
  rintro (_ | l) (_ | l') e
  · rfl
  · exact (m.pt_ne i _ e.symm).elim
  · exact (m.pt_ne i _ e).elim
  · exact congrArg some (m.pt_inj i e)

def pts (z : TagsPos g.r) := fun i => m.pt' i (z i)

lemma pts_ok z : g.PointsOK (m.pts z) := fun i => m.pt'_ok i _

def line (i : Fin b.g) (l : Option (g.r.Label i.succ)) : Fin b.g → Pt :=
  fun _ => m.pt' i l

lemma line_ok i l : g.PointsOK (m.line i l) := fun _ => m.pt'_ok i l

def ray i l (t : ℝ) := (m.chart q (m.line i l)).cut (Age.yPrefix i t)

lemma ray_eq {P} (hP : g.PointsOK P) {i l} (e : m.pt' i l = P i) (t) :
    m.ray q i l t = (m.chart q P).cut (Age.yPrefix i t) := by
  apply m.chart_congr q (m.line_ok i l) hP
  intro u y y' h
  simp [h i e]

lemma ray_mono i l : Monotone (m.ray q i l) := by
  intro s t h
  unfold ray
  rw [← inf_eq_left, ← DownRep.cut_inf, inf_eq_left.mpr]
  exact fun _ hx => (Age.mem_yPrefix.mp hx).trans_le h

lemma ray_le i l t : m.ray q i l t ≤ m.whole q := by
  rw [ray, m.whole_eq q (m.line_ok i l), ← inf_eq_left, ← DownRep.cut_inf, inf_top_eq]

lemma ray_zero i l : m.ray q i l 0 = ⊥ := by
  rw [ray, ← len_eq_zero, DownRep.len_cut,
    Age.real_yPrefix (m.box q).pos (fun _ => by money),
    min_eq_left (by money), max_self, zero_div, mul_zero]

lemma ray_indep {ι : Type} [Fintype ι] (i : Fin b.g)
    (l : ι → Option (g.r.Label i.succ)) (t : ι → ℝ)
    (inj : Function.Injective l) (ht : ∀ j, 0 ≤ t j) (sum : ∑ j, t j ≤ b.R) :
    iSupIndep (fun j => m.ray q i (l j) (t j)) :=
  g.law.prefix_indep (m.box_ok q) g.sel_ok (fun j => m.line i (l j)) t i
    (fun j => m.line_ok i (l j)) ht sum ((m.pt'_inj i).comp inj)

/-- A cut generated on earlier axes (in fact ignoring just axis i suffices)
with the specified earlier labels. -/
inductive Built (z : TagsPos g.r) (i : Fin b.g) : g.A.L → Prop
| whole : Built z i (m.whole q)
| fringe : Built z i (m.fringe q)
| ray (j : Fin b.g) (ne : j ≠ i) (t : ℝ) : Built z i (m.ray q j (z j) t)
| inf {X Y} : Built z i X → Built z i Y → Built z i (X ⊓ Y)
| sup {X Y} : Built z i X → Built z i Y → Built z i (X ⊔ Y)

variable {m q} {z : TagsPos g.r} {i : Fin b.g}

lemma Built.repr {X} (h : m.Built q z i X) {P} (hP : g.PointsOK P)
    (e : ∀ j ≠ i, m.pt' j (z j) = P j) :
    ∃ s : LowerSet (Age (Fin b.g)), X = (m.chart q P).cut s ∧
      ∀ x y : Age (Fin b.g), x.1 = y.1 → (∀ j ≠ i, x.2 j = y.2 j) → x ∈ s → y ∈ s := by
  induction h with
  | whole => exact ⟨⊤, m.whole_eq q hP, fun _ _ _ _ _ => trivial⟩
  | fringe =>
    refine ⟨_, m.stem_eq q hP _, fun x y h _ => ?_⟩
    simp [h]
  | ray j ne t =>
    exact ⟨_, m.ray_eq q hP (e j ne) t, fun x y _ h => by simp [h j ne]⟩
  | inf _ _ ih ih' =>
    obtain ⟨s, rfl, hs⟩ := ih
    obtain ⟨t, rfl, ht⟩ := ih'
    rw [← DownRep.cut_inf]
    exact ⟨_, rfl, fun x y h h' => And.imp (hs x y h h') (ht x y h h')⟩
  | sup _ _ ih ih' =>
    obtain ⟨s, rfl, hs⟩ := ih
    obtain ⟨t, rfl, ht⟩ := ih'
    rw [← DownRep.cut_sup]
    exact ⟨_, rfl, fun x y h h' => Or.imp (hs x y h h') (ht x y h h')⟩

lemma Built.ray_len {X} (h : m.Built q z i X) (l) {t} (ht : t ∈ Set.Icc 0 (b.R : ℝ)) :
    len (X ⊓ m.ray q i l t) = (t / b.R) * len X := by
  have ko := m.pts_ok (Function.update z i l)
  obtain ⟨s, rfl, hs⟩ := h.repr ko (fun j ne => by simp [pts, ne])
  rw [m.ray_eq q ko (by simp [pts])]
  exact len_yPrefix _ (fun _ => by money) i s hs ht

variable {D B : g.A.L}

lemma Built.ray_gap (h : m.Built q z i D) (k : m.Built q z i B) (hb : B ≤ D)
    (l) {t} (ht : t ∈ Set.Icc 0 (b.R : ℝ)) :
    gap (D ⊓ m.ray q i l t) B = (t / b.R) * (len D - len B) := by
  rw [gap_eq, inf_comm _ B, ← inf_assoc, inf_eq_left.mpr hb, h.ray_len l ht, k.ray_len l ht, mul_sub]

/-- Rank gain from high prefix modulo (boundary ⊔ low prefix). -/
lemma Built.gain (h : m.Built q z i D) (k : m.Built q z i B) (hb : B ≤ D)
    (l) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ b.R) :
    gap (D ⊓ m.ray q i l t) (B ⊔ (D ⊓ m.ray q i l s)) =
      ((t - s) / b.R) * (len D - len B) := by
  have lo := h.ray_gap k hb l ⟨hs, hst.trans ht⟩
  have hi := h.ray_gap k hb l ⟨hs.trans hst, ht⟩
  rw [gap_eq_sup] at lo hi
  rw [sup_comm] at lo
  have le := inf_le_inf (le_refl D) (m.ray_mono q i l hst)
  rw [gap_eq_sup, ← sup_assoc, sup_eq_left.mpr (le.trans le_sup_left), sub_div]
  linarith

lemma Built.gap_many (h : m.Built q z i D) (k : m.Built q z i B) (hb : B ≤ D)
    {ι : Type} [Fintype ι] (l : ι → g.r.Label i.succ) (inj : Function.Injective l)
    (t : ι → ℝ) (ht : ∀ j, t j ∈ Set.Icc 0 (b.R : ℝ))
    (sum : ∑ j, t j / b.R ≤ 1) :
    gap (⨆ j, D ⊓ m.ray q i (some (l j)) (t j)) B =
      (∑ j, t j / b.R) * (len D - len B) := by
  let l' := Option.map l
  have hR : 0 < (b.R : ℝ) := by money
  have rem : (∑ j, t j) ≤ b.R := by
    rw [← Finset.sum_div] at sum
    simpa using (div_le_iff₀ hR).mp sum
  let t' := fun j : Option ι => j.elim ((b.R : ℝ) - ∑ j, t j) t
  have bound : ∀ j, t' j ∈ Set.Icc 0 (b.R : ℝ) := by
    rintro (_ | j)
    · exact ⟨sub_nonneg.mpr rem,
        sub_le_self _ (Finset.sum_nonneg (fun j _ => (ht j).1))⟩
    · exact ht j
  have total : ∑ j, t' j = b.R := by simp [Fintype.sum_option, t']
  have ind := m.ray_indep q i l' t' (Option.map_injective inj) (fun j => (bound j).1) total.le
  exact gap_by_filling (fun j => D ⊓ m.ray q i (l' j) (t' j))
    (fun j => t' j / b.R) hb (by rw [← Finset.sum_div, total, div_self hR.ne'])
    (ind.mono (fun _ => inf_le_right)) (fun _ => inf_le_left)
    (fun j => h.ray_len _ (bound j)) (fun j => h.ray_gap k hb _ (bound j))

lemma single_col (r : Round b) (i : Fin b.g) :
    ∀ x y : (r.col i.succ).Idx, x = y := by
  rw [r.col_unit (Fin.succ_ne_zero i)]
  exact fun x y => Subsingleton.elim (α := Fin 1) x y

set_option backward.isDefEq.respectTransparency false in
lemma col_one (r : Round b) (i : Fin b.g) :
    ∀ x, (r.col i.succ).len x = 1 := by
  rw [r.col_unit (Fin.succ_ne_zero i)]
  intro x
  simp [Partition.len, Partition.lo, Partition.hi, Partition.unit]

lemma depth_succ (r : Round b) (i : Fin b.g) (p : r.Req i.succ) :
    depth p = (r.age i.succ).hi p.2.age / b.R := by
  rw [depth, col_one, one_mul, denom, ite_eq_right (Fin.succ_ne_zero i)]

lemma mass_succ (r : Round b) (i : Fin b.g) (c : r.Cell i.succ) :
    r.mass i.succ c = (r.age i.succ).len c.age / b.R := by
  rw [mass, col_one, one_mul, denom, ite_eq_right (Fin.succ_ne_zero i)]

lemma hi_le_R (r : Round b) (i v) : (r.age i).hi v ≤ b.R :=
  (age_hi_le r i v).trans (by money)

variable (m q)

def stockPiece (i : Fin b.g) (D : g.A.L) (p : g.r.Req i.succ) :=
  D ⊓ m.ray q i (some p.1) ((g.r.age i.succ).hi p.2.age)

variable {m q}

lemma Built.front_len (h : m.Built q z i D) (k : m.Built q z i B) (hb : B ≤ D)
    {s : g.r.Stock i.succ} (hs : s.Valid) :
    len (B ⊔ s.sup (m.stockPiece q i D)) = len B + s.mass * (len D - len B) := by
  refine of_crest_length (g.r.age_spec i.succ).first _ ?_ hs ?_
  · intro p p' e ha
    rw [stockPiece, stockPiece, (Prod.mk.inj e).1]
    exact inf_le_inf le_rfl (m.ray_mono q i _ ((g.r.age i.succ).hi_strictMono.monotone ha))
  · intro ι _ p inj small
    simp only [depth_succ] at small ⊢
    exact h.gap_many k hb (fun j => (p j).1)
      (fun _ _ e => inj (Prod.ext e (single_col ..))) _
      (fun _ => ⟨(g.r.age_hi_pos ..).le, hi_le_R ..⟩) small

end Match

end OAI.NumberTheory.BSD.C04.G.Search
