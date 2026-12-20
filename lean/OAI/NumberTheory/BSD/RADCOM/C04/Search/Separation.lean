module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Plane
public import OAI.NumberTheory.HeckeWeil.M.Game

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss Set MeasureTheory

variable {K Y : Type*} [Flags Y]

/-- Grade: on yes meet with the already graded threshold cut, on no join with it. -/
def playCut (G : K → Y) : History K → Obj Y → Obj Y
  | [], U => U
  | q :: h, U =>
      let D := playCut G h (cut (G q.key) q.t)
      if q.yes then playCut G h U ⊓ D else playCut G h U ⊔ D

lemma playCut_mono (G : K → Y) (h : History K) : Monotone (playCut G h) := by
  induction h with
  | nil => intro _ _ l; simpa [playCut]
  | cons q h ih =>
    intro _ _ l
    simp only [playCut]
    split
    · exact inf_le_inf (ih l) le_rfl
    · exact sup_le_sup (ih l) le_rfl

/-- Seeking a lower bound on rank gap U mod N. -/
def hunt (G : K → Y) (U N : Obj Y) : Game K where
  budget h := gap (playCut G h U) (playCut G h N)
  nonneg h := gap_nonneg _ _
  branch h i t := by
    simp only [playCut, ↓reduceIte, Bool.false_eq_true]
    simpa using gap_sort (playCut G h U) (playCut G h (cut (G i) t))
      (playCut G h N) (playCut G h (cut (G i) t))

variable {G : K → Y}

lemma hunt_nil (G : K → Y) (U N : Obj Y) :
    (hunt G U N).budget [] = gap U N := by simp [hunt, playCut]

/-- Version on events; after `dye` differences of events become differences restricted to
the history. -/
private def dye : History K → Set (Sample K) → Set (Sample K)
  | [], s => s
  | q :: h, s =>
      let d := dye h {ω | q.t ≤ ω q.key}
      if q.yes then dye h s ∩ d else dye h s ∪ d

private lemma dye_diff (h : History K) (s t : Set (Sample K)) :
    dye h s \ dye h t = h.event ∩ (s \ t) := by
  induction h generalizing s t with
  | nil => simp [dye, History.event]
  | cons q h ih =>
    ext ω
    have H (s t : Set (Sample K)) := Set.ext_iff.mp (ih s t) ω
    have st := H s t
    have sd := H s {ω | q.t ≤ ω q.key}
    have dt := H {ω | q.t ≤ ω q.key} t
    simp only [mem_inter_iff, mem_sdiff, mem_ofPred_eq] at st sd dt
    simp only [History.event, Ask.event, dye]
    split <;> simp only [mem_inter_iff, mem_sdiff, mem_union, mem_compl_iff, mem_ofPred_eq] <;>
      clear ih H <;> grind only

private lemma dye_read {Q : Set K} (h : History K) (ok : h.uses Q) {U s}
    (r : Reads G Q U s) : Reads G Q (playCut G h U) (dye h s) := by
  induction h generalizing U s with
  | nil => simpa [playCut, dye]
  | cons q h ih =>
    have o : History.uses h Q := fun v hv => ok v (by simp [hv])
    have a := ih o r
    have b := ih o (.cut (ok q (by simp)) q.t)
    simp only [playCut, dye]
    split
    · exact .inf a b
    · exact .sup a b

/-- Rank above graded bottom = event probability restricted to history. -/
lemma playCut_mass (W : Plane G) {U s} (r : Reads G W.keys U s)
    (h : History K) (ok : h.uses W.keys) :
    len (playCut G h U) - len (playCut G h ⊥) = W.P.real (h.event ∩ s) := by
  rw [← gap_of_ge (playCut_mono G h (bot_le (a := U))),
    W.gap_mass (dye_read h ok r) (dye_read h ok .bot),
    dye_diff, sdiff_empty]

/-- Changing planes to compare signal event and obstruction cost. On shared
histories we can get V probability on `c` by reading a win on W, thus
achieve that payoff less the obstruction payoff (both via graded ranks). -/
lemma hunt_gets (W V : Plane G) {U N U' : Obj Y} {a b c}
    (sub : U' ≤ U)
    (win : Reads G W.keys U' a)
    (loss : Reads G V.keys N b)
    {Q : Set K} (hw : Q ⊆ W.keys) (hv : Q ⊆ V.keys)
    (m : MeasurableSet[fields Q] c)
    (decode : c =ᵐ[W.P] a) :
    (hunt G U N).Gets Q (fun s => V.P.real (s ∩ c) - V.P.real (s ∩ b)) := by
  intro h ok
  dsimp only
  rw [V.agree W hv hw ((History.meas ok).inter m),
    measureReal_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _) decode),
    ← playCut_mass W win h (fun q hq => hw (ok q hq)),
    ← playCut_mass V loss h (fun q hq => hv (ok q hq)),
    sub_sub_sub_cancel_right]
  exact (sub_le_gap _ _).trans (gap_mono (playCut_mono G h sub) le_rfl)

/-- On an event `d ⊆ c`, get the *positive* reward measure outside loss `b`. -/
lemma hunt_gets_win (W V : Plane G) {U N U' : Obj Y} {a b c d}
    (sub : U' ≤ U)
    (win : Reads G W.keys U' a)
    (loss : Reads G V.keys N b)
    {Q : Set K} (hw : Q ⊆ W.keys) (hv : Q ⊆ V.keys)
    (m : MeasurableSet[fields Q] c)
    (decode : c =ᵐ[W.P] a)
    (md : MeasurableSet[fields Q] d) (hd : d ⊆ c) :
    (hunt G U N).Gets Q (fun s => V.P.real ((s ∩ d) \ b)) := by
  have h := (hunt_gets W V sub win loss hw hv m decode).restrict md
    (((Charge.measure V.P).restrict c).sub ((Charge.measure V.P).restrict b))
  intro j hj
  specialize h j hj
  dsimp only at h ⊢
  rw [inter_eq_left.mpr (inter_subset_right.trans hd)] at h
  rw [← sub_eq_of_eq_add'
    (measureReal_inter_add_sdiff (s := j.event ∩ d) loss.meas).symm]
  exact h

variable {I : Type*}

lemma gets_cover {g : Game K} {Q : Set K} {a : Set (Sample K)}
    {p : Set (Sample K) → ℝ} (cp : Charge p)
    (s : Finset I) (hit : I → Set (Sample K))
    (m : ∀ i ∈ s, MeasurableSet[fields Q] (hit i))
    (get : ∀ i ∈ s, g.Gets Q (fun t => p (t ∩ hit i)))
    (ma : MeasurableSet[fields Q] a)
    (cover : ∀ ω ∈ a, ∃ i ∈ s, ω ∈ hit i) :
    g.Gets Q (fun t => p (t ∩ a)) := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have : a = ∅ := by simpa [eq_empty_iff_forall_notMem] using cover
    simp only [this, inter_empty, cp.empty]
    exact Game.gets_zero
  | @insert i s _ ih =>
    have mi := m i (Finset.mem_insert_self ..)
    have h := ih (fun j hj => m j (Finset.mem_insert_of_mem hj))
      (fun j hj => get j (Finset.mem_insert_of_mem hj)) (ma.diff mi) (by
        rintro ω ⟨h, h'⟩
        obtain ⟨j, hj, hj'⟩ := cover ω h
        rcases Finset.mem_insert.mp hj with rfl | hj
        · contradiction
        exact ⟨j, hj, hj'⟩)
    -- Paste on hit ∩ a.
    have k := Game.fork (ma.inter mi) (cp.restrict _) (cp.restrict _)
      (get i (Finset.mem_insert_self ..)) h
    convert! k using 1
    funext t
    rw [← cp.split (t ∩ a) (fields_le_full _ mi)]
    congr 2 <;> grind

/-- Splitting property of winning transcripts. In any subfamily with two
distinct transcripts, an event readable from keys common to that subfamily
permits classification into two nonempty groups. -/
def Separates (keys : I → Set K) (a : I → Set (Sample K)) : Prop :=
  ∀ s : Finset I, 1 < s.card →
    ∃ (p : I → Prop) (e : Set (Sample K)),
      (∃ i ∈ s, p i) ∧ (∃ i ∈ s, ¬p i) ∧
      MeasurableSet[fields (⋂ i ∈ s, keys i)] e ∧
      ∀ i ∈ s, ∀ ω ∈ a i, (p i ↔ ω ∈ e)

variable {keys : I → Set K} {a : I → Set (Sample K)}

lemma Separates.sum_gets (h : Separates keys a) {g : Game K}
    (p : I → Set (Sample K) → ℝ) (cp : ∀ i, Charge (p i))
    (get : ∀ i, g.Gets (keys i) (fun b => p i (b ∩ a i)))
    (s : Finset I) :
    g.Gets (⋂ i ∈ s, keys i) (fun b => ∑ i ∈ s, p i (b ∩ a i)) := by
  classical
  have c (s : Finset I) : Charge (fun b => ∑ i ∈ s, p i (b ∩ a i)) :=
    Charge.sum fun i _ => (cp i).restrict (a i)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.card.lt_trichotomy 1 with few | one | many
    · have : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp only [this, Finset.sum_empty]
      exact Game.gets_zero
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one
      simpa using get i
    obtain ⟨P, e, y, n, m, d⟩ := h s many
    have left : s.filter P ⊂ s := Finset.filter_ssubset.mpr n
    have right : s.filter (fun i => ¬P i) ⊂ s := Finset.filter_ssubset.mpr (by simpa)
    have step (t) (ht : t ⊂ s) := (ih t ht).mono
      (show (⋂ i ∈ s, keys i) ⊆ (⋂ i ∈ t, keys i) from
        fun _ hx => mem_iInter₂.mpr fun i hi => mem_iInter₂.mp hx i (ht.1 hi))
    convert! Game.fork m (c _) (c _) (step _ left) (step _ right) using 1
    funext b
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨his, hip⟩ := Finset.mem_filter.mp hi
      rw [inter_assoc, inter_eq_self_of_subset_right (show a i ⊆ e from
        fun ω hω => (d i his ω hω).mp hip)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨his, hip⟩ := Finset.mem_filter.mp hi
      rw [sdiff_eq, inter_assoc, inter_eq_self_of_subset_right (show a i ⊆ eᶜ from
        fun ω hω => (d i his ω hω).not.mp hip)]

lemma Separates.sum_le_gap (h : Separates keys a) {P N : Obj Y}
    (p : I → Set (Sample K) → ℝ) (cp : ∀ i, Charge (p i))
    (get : ∀ i, (hunt G P N).Gets (keys i) (fun b => p i (b ∩ a i)))
    (s : Finset I) :
    ∑ i ∈ s, p i (a i) ≤ gap P N := by
  have := h.sum_gets p cp get s [] (by simp [History.uses])
  simpa [hunt_nil, History.event] using this

lemma Separates.sum_mass (h : Separates keys a)
    (W : I → Plane G) (hw : ∀ i, keys i ⊆ (W i).keys)
    (meas : ∀ i, MeasurableSet[fields (keys i)] (a i)) (s : Finset I) :
    ∑ i ∈ s, (W i).P.real (a i) ≤ total (Obj Y) := by
  rw [show total (Obj Y) = gap ⊤ (⊥ : Obj Y) by simp [gap_eq]]
  refine h.sum_le_gap (G := G) (fun i => (W i).P.real)
    (fun _ => Charge.measure _) (fun i => ?_) s
  simpa using hunt_gets_win (W i) (W i) le_rfl .top .bot (hw i) (hw i)
    MeasurableSet.univ (Filter.EventuallyEq.refl _ _) (meas i) (subset_univ _)

lemma mem_of_same {Q : Set K} {e} (m : MeasurableSet[fields Q] e)
    {ω ω' : Sample K} (h : ∀ i ∈ Q, ω i = ω' i) (hw : ω ∈ e) : ω' ∈ e := by
  obtain ⟨s, _, rfl⟩ := m
  change (fun i : Q => ω' i.val) ∈ s
  rw [← show (fun i : Q => ω i.val) = (fun i : Q => ω' i.val) from
    funext fun i => h i.val i.property]
  exact hw

lemma measurable_translate (Q : Set K) (c : Sample K) :
    Measurable[fields Q, fields Q] (fun ω => ω + c) := by
  rintro _ ⟨s, m, rfl⟩
  let := fields Q
  have g : Measurable[fields Q] (fun ω (i : Q) => ω i.val + c i.val) :=
    Measurable.of_eval (fun i => (fields_eval i.property).add measurable_const)
  exact g m

lemma Separates.translate (h : Separates keys a) (c : Sample K) :
    Separates keys (fun i => (fun ω => ω + c) ⁻¹' a i) := by
  intro s hs
  obtain ⟨p, e, y, n, m, d⟩ := h s hs
  exact ⟨p, _, y, n, measurable_translate _ c m, fun i hi ω => d i hi (ω + c)⟩

lemma cov_agree (W V : Plane G) {Q : Set K}
    (hw : Q ⊆ W.keys) (hv : Q ⊆ V.keys) {x y : RV K}
    (mx : Measurable[fields Q] x) (my : Measurable[fields Q] y) :
    W.c x y = V.c x y := by
  have m : Measurable[fields Q] (fun ω => x ω * y ω) := mx.mul my
  have m' := m.mono fields_le_full le_rfl
  rw [← Model.moment_eq, ← Model.moment_eq]
  apply ProbabilityTheory.IdentDistrib.integral_eq
  refine ⟨m'.aemeasurable, m'.aemeasurable, ?_⟩
  ext e me
  rw [Measure.map_apply m' me, Measure.map_apply m' me]
  simpa using congrArg ENNReal.ofReal (W.agree V hw hv (m me))

end OAI.NumberTheory.BSD.RADCOM.Find.Search
