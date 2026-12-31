module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarRadial

/-!
# Moving around in a cabin

For the Gaussian chart in ADS qscreen.
Mapping properties, inverse chart, pricing of the readings,
at the level of a `Hall` (supporting estimates with parameters).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tram

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Set Tile StageFloor AxK Kin Kiosk Ext
open scoped Matrix

variable [Zoom]

abbrev Patch := KV 4 → KV 4

/-- Inverse of a small chart at width `w`. -/
def back (w : ℝ) (φ : Patch) (x : KV 4) : KV 4 :=
  Classical.epsilon fun y => y ∈ disc w x ∧ φ y = x

variable {X X' : Type} [Reps X X'] [AxK.Theory]

/-- Chart within a room, small displacement on the price scale.
It need not map the *closed* cabin to itself unless additionally
controlling both boundaries. -/
structure Slip (H : Hall X) (p : ℝ) (φ : X → Patch) : Prop where
  pos : 0 < p
  small : H.room.Cell (H.w+p) (fun a => φ a.1 a.2 - a.2)

namespace Slip

-- Common background for these internal estimates.

set_option linter.unusedSectionVars false

variable [KGeom] [ArcTheory] [SS.ToolsTheory]
  {H : Hall X} {p : ℝ} {φ : X → Patch} {i : X} {x y : KV 4}

theorem reg (h : Slip H p φ) (i) :
    RegularZ H.w (φ i) {x | (i, x) ∈ H.room.dom} := by
  let D := {x | (i, x) ∈ H.room.dom}
  have id : RegularZ H.w (fun x => x) D := ⟨.id, fun _ _ => .id⟩
  have g : RegularZ H.w (fun x => φ i x - x) D := H.reg h.small.toVal i
  simpa only [sub_add_cancel] using g.add id

theorem hol (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom) :
    HolAt (φ i) x :=
  ⟨_, (h.reg i).hol _ hx⟩

theorem high (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom) :
    High H.w (φ i x - x) :=
  (h.small.price hx).high (lt_add_of_pos_right _ h.pos)

theorem map (h : Slip H p φ) :
    H.room.Map H.room (fun a => (a.1, φ a.1 a.2)) := by
  simpa only [add_sub_cancel] using
    H.shift .id h.small.toVal (fun _ ha => h.high ha)

theorem mem (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom) :
    (i, φ i x) ∈ H.room.dom :=
  h.map.mem hx

theorem gain (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom) (hy : (i, y) ∈ H.room.dom)
    {q} (g : Price q (x-y)) :
    Price (q+p) ((φ i x-x) - (φ i y-y)) := by
  rcases lt_or_ge H.w q with lt|le
  · exact (Line.room_lip h.small hy (g.high lt) mem_disc_self (q := q-H.w)
      (g.mono (by linarith only))).mono (by linarith only)
  exact ((h.small.price hx).sub (h.small.price hy)).mono (by gcongr)

theorem inj (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom) (hy : (i, y) ∈ H.room.dom)
    (e : φ i x = φ i y) : x = y := by
  by_contra n
  obtain ⟨q, g⟩ := exists_exact (sub_ne_zero.mpr n)
  have k := h.gain hx hy g.price
  rw [e, sub_sub_sub_cancel_left] at k
  have k := k.sub_symm
  zprice [g, k, h.pos]

theorem back_eq (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom) (e : φ i x = y) :
    back H.w (φ i) y = x := by
  subst y
  have g : back H.w (φ i) (φ i x) ∈ disc H.w (φ i x) ∧
      φ i (back H.w (φ i) (φ i x)) = φ i x :=
    Classical.epsilon_spec (show ∃ t ∈ disc H.w (φ i x), φ i t = φ i x from
      ⟨x, (h.high hx).sub_symm, rfl⟩)
  exact h.inj (H.mem_near (h.mem hx) g.1) hx g.2

theorem onto (h : Slip H p φ) :
    Slip H p (fun i => back H.w (φ i)) ∧
      ∀ i x, (i, x) ∈ H.room.dom → φ i (back H.w (φ i) x) = x := by
  let add (U : X × KV 4 → KV 4) (a : X × KV 4) := (a.1, a.2+U a)
  let F (U : X × KV 4 → KV 4) (a : X × KV 4) := -(φ a.1 (a.2 + U a) - (a.2 + U a))
  have m {U} (g : H.room.Cell (H.w+p) U) : H.room.Map H.room (add U) :=
    H.shift .id g.toVal (fun _ ha => (g.price ha).high (lt_add_of_pos_right _ h.pos))
  obtain ⟨U, g, e⟩ := Cell.fixed (F := F)
    (fun _ gu => (h.small.comp (m gu)).neg) h.pos (by
      intro U gu V gv q k a ha
      unfold F
      rw [← neg_sub']
      apply Price.neg
      exact h.gain ((m gu).mem ha) ((m gv).mem ha)
        (by simpa only [add, add_sub_add_left_eq_sub] using k a ha))
  have eq {a} (ha : a ∈ H.room.dom) : φ a.1 (a.2+U a) = a.2 := by
    have k := e ha
    dsimp only [F] at k
    rw [neg_sub, sub_eq_iff_eq_add, add_comm (U a), add_left_inj] at k
    exact k.symm
  have b {a} (ha : a ∈ H.room.dom) :
      back H.w (φ a.1) a.2 = a.2 + U a :=
    h.back_eq ((m g).mem ha) (eq ha)
  refine ⟨⟨h.pos, g.congr ?_⟩, fun i x hx => (congrArg (φ i) (b hx)).trans (eq hx)⟩
  exact fun a ha => ((congrArg (· - a.2) (b ha)).trans (add_sub_cancel_left ..)).symm

theorem inverse (h : Slip H p φ) :
    Slip H p (fun i => back H.w (φ i)) := h.onto.1

theorem apply_back (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom) :
    φ i (back H.w (φ i) x) = x := h.onto.2 _ _ hx

/-- Fixing a shell preserves its sides, even in the halo. -/
theorem sides (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom)
    {r} (hr : r ∈ floors H.w) (eq : φ i (ride x r) = ride x r) :
    (r ≤ srad (φ i x) ↔ r ≤ srad x) ∧ (srad (φ i x) ≤ r ↔ srad x ≤ r) := by
  by_cases e : srad x = r
  · rw [← e, ride_self] at eq
    rw [eq]; exact ⟨.rfl, .rfl⟩
  obtain ⟨q, g⟩ := exists_exact (sub_ne_zero.mpr e)
  have xy : Price q (x-ride x r) := by
    have k := ride_step (H.floor_pos (a := (i, x)) hx) (r-srad x)
    rw [add_sub_cancel] at k
    rw [k]
    apply Price.sub_symm
    rw [add_sub_cancel_left]
    simpa only [add_zero] using g.price.sub_symm.smul (price_dr x)
  have d := h.gain hx (H.ride_mem hx hr) xy
  rw [eq, sub_self, sub_zero] at d
  have z : High q ((srad (φ i x)-r) - (srad x-r)) := by
    rw [sub_sub_sub_cancel_right]
    exact srad_high (d.high (lt_add_of_pos_right _ h.pos))
  suffices (0 ≤ srad (φ i x)-r ↔ 0 ≤ srad x-r) ∧
    (srad (φ i x)-r ≤ 0 ↔ srad x-r ≤ 0) by simpa using this
  constructor <;> constructor <;> intro k <;> zprice +sign [z, g, k]

theorem jac_sub (h : Slip H p φ) :
    H.room.Cell p (fun a => Cal.Jac (φ a.1) a.2 - 1) := by
  apply Cell.matrix
  intro j k
  refine (((H.deriv h.small k).apply j).mono (by linarith only)).congr ?_
  rintro ⟨i, x⟩ hx
  let D : KV 4 := Pi.single k 1
  have b : HasDifZ (φ i) x D (difZ (φ i) x D) := (h.hol hx).hasDifZ D
  have a := (b.sub HasDifZ.id).difZ
  have e : Cal.D k (fun y => φ i y j) x = difZ (φ i) x D j := (b.apply j).difZ
  change difZ (fun y => φ i y - y) x D j = Cal.D k (fun y => φ i y j) x - _
  rw [a, e, Matrix.one_apply, Pi.sub_apply, show D j = _ from Pi.single_apply ..]

theorem jac (h : Slip H p φ) :
    H.room.Cell 0 (fun a => Cal.Jac (φ a.1) a.2) :=
  ((h.jac_sub.mono h.pos.le).add (.const Price.one)).congr fun _ _ => sub_add_cancel ..

theorem det (h : Slip H p φ) (hx : (i, x) ∈ H.room.dom) :
    ExactPrice 0 (Cal.Jac (φ i) x).det := by
  have g := disc_high (disc_cell Price.one).det ((h.jac_sub.price hx).high h.pos)
  rw [Matrix.det_one] at g
  change High 0 ((Cal.Jac (φ i) x).det - 1) at g
  zprice [g]

end Slip

-- Common background for these internal estimates.

set_option linter.unusedSectionVars false

variable [KGeom] [ArcTheory]
  {H : Hall X} {p : ℝ} {G : X → Inn} {i : X} {x : KV 4}

namespace Line

variable [SS.ToolsTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem chute_slip (h : Line H p G) :
    Slip H p (fun i => chute H.w (G i)) :=
  ⟨h.pos, h.chute_cell⟩

theorem chute_face (h : Line H p G) (hx : (i, x) ∈ H.room.dom) (r : srad x = 3) :
    chute H.w (G i) x = x := by
  obtain ⟨_, _, C⟩ := h.field
  exact (C.chute_eq hx (by rw [r]; linarith only [mon_pos H.w])).trans (C.launch hx r).1

theorem chute_end (h : Line H p G) (i) (r : srad x = 4) :
    chute H.w (G i) x = x := by
  have w : 0 < H.w := h.pos.trans_le h.le
  have g : 12*mon H.w ≤ (4:K)-3 := by norm_num; zprice +sign [w]
  change x + fade H.w 12 _ • _ = _
  rw [r, fade_zero g, zero_smul, add_zero]

theorem chute_cabin (h : Line H p G) (hx : (i, x) ∈ H.room.dom) :
    chute H.w (G i) x ∈ cabin ↔ x ∈ cabin :=
  and_congr (h.chute_slip.sides hx floor_three
    (h.chute_face (H.ride_mem hx floor_three) (radius_ride _ (by norm_num)))).1
    (h.chute_slip.sides hx floor_four (h.chute_end _ (radius_ride _ (by norm_num)))).2

theorem gauze_cell (h : Line H p G) :
    H.room.Cell 0 (fun a => gauze H.w (G a.1) a.2) := by
  unfold gauze gpull
  have c := h.chute_slip
  have g : H.room.Cell 0 (fun a => G a.1 (chute H.w (G a.1) a.2)) := h.cell.comp c.map
  exact ((c.jac.transpose.matMul g).matMul c.jac).mono (by simp)

theorem gauze_det (h : Line H p G) (hx : (i, x) ∈ H.room.dom) :
    ExactPrice 0 (gauze H.w (G i) x).det := by
  unfold gauze gpull
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have d := h.chute_slip.det hx
  have s := (h.strong_at (h.chute_slip.mem hx)).det
  simpa only [zero_add] using (d.mul s).mul d

end Line

/-! ## Parallel-surface measurements of cabin fields -/

section

variable {S : Tile X}

theorem cell_tang {n : X → KS2} (hn : S.Cell 0 (fun a => (n a).1)) :
    S.Cell 0 (fun a => tang (n a)) :=
  let r := Cell.zero.ktx hn
  (Cell.const Price.one).sub ((r.vecMulVec r).mono (by simp))

theorem cell_cut {n : X → KS2} {g : X → KMat 4 4}
    (hn : S.Cell 0 (fun a => (n a).1)) (hg : S.Cell p g) :
    S.Cell p (fun a => cut (n a) (g a)) :=
  (((cell_tang hn).matMul hg).matMul (cell_tang hn)).mono (by simp)

theorem cell_span {r : X → K} (hr : S.Cell 0 r) :
    S.Cell 0 (fun a => spanM (r a)) := by
  apply Cell.matrix
  intro i j
  by_cases h : i = j
  · simp only [spanM, h, Matrix.diagonal_apply_eq]
    cases j using Fin.cases with
    | zero => exact .one
    | succ _ =>
      simp only [Fin.cons_succ, div_eq_mul_inv]
      exact (hr.mul (.const (show Price 0 (3:K)⁻¹ by zprice []))).mono (by simp)
  · simp only [spanM, Matrix.diagonal_apply_ne _ h]
    exact .zero

end

theorem cell_lining (h : H.room.Cell p (fun a => G a.1 a.2)) :
    H.room.Cell p (fun a => lining (G a.1) (a.2 0) (srad a.2) (pointer a.2)) := by
  have s := cell_span H.radius
  refine cell_cut H.direction ?_
  exact (((s.transpose.matMul h).matMul s).mono (by simp)).congr fun a _ => by
    rw [show ktx _ _ = a.2 from ride_self a.2]

theorem lifts_lining (h : H.room.Cell p (fun a => G a.1 a.2))
    (hx : (i, x) ∈ H.room.dom) :
    LiftsOn (fun r => lining (G i) (x 0) r (pointer x)) (floors H.w) :=
  (H.lifts_ride (cell_lining h).toVal hx).congr fun r hr => by
    dsimp only
    rw [pointer_ride x (floor_pos H.hw hr), radius_ride _ (floor_pos H.hw hr).le]
    rfl

theorem cell_sweep [GenericTheory] [IntegrationTheory]
    {A A' : Type} [Reps A A'] [Arcs A] [Prices A] [AddCommGroup A] [Module K A]
    [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    {F : X × KV 4 → A} (h : H.room.Cell p F) :
    H.room.Cell p (fun a => ∫ᶻ r in 3..4, F (a.1, ride a.2 r)) :=
  ((H.cell_wind floor_three h).comp
    (H.ride_frozen.comp (.pair .id (.const floor_four)))).congr fun a _ => by
      dsimp only
      simp only [wind, radius_ride _ (by norm_num : (0:K) ≤ 4),
        ride_ride _ (by norm_num : (0:K) < 4)]

def readout (w : ℝ) (g : Inn) (T : K) (j : Fin 2) (n : KS2) :=
  ∫ᶻ r in 3..4, bead w j r • lining g T r n

theorem cell_readout [ElemTheory] [GenericTheory] [IntegrationTheory] [KCartDiff]
    (h : H.room.Cell p (fun a => G a.1 a.2)) (j) :
    H.room.Cell (-2*H.w+p)
      (fun a => readout H.w (G a.1) (a.2 0) j (pointer a.2)) :=
  (cell_sweep ((rim_bead H.hw j).cell.smul (cell_lining h))).congr fun a _ => by
    dsimp only [readout]
    apply integralZ_congr'
    rw [boxZ_set_k, uIcc_of_le (by norm_num : (3:K) ≤ 4)]
    intro r hr
    have g : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    rw [pointer_ride _ g, radius_ride _ g.le]
    rfl

theorem Line.cell_os [SS.ToolsTheory] [ElemTheory] [GenericTheory]
    [IntegrationTheory] [KCartDiff] (h : Line H p G) (j) :
    H.room.Cell (-2*H.w) (fun a => os H.w (G a.1) (a.2 0) j (pointer a.2)) := by
  change H.room.Cell _ (fun a => readout H.w (gauze H.w (G a.1)) _ _ _)
  have g := cell_readout (G := fun i => gauze H.w (G i)) h.gauze_cell j
  simpa only [add_zero] using g

theorem cell_lie {V : X → Patch} {q}
    (hg : H.room.Cell p (fun a => G a.1 a.2))
    (hv : H.room.Cell q (fun a => V a.1 a.2)) :
    H.room.Cell (p+q-H.w) (fun a => EE.Spot.lieCov (V a.1) (G a.1) a.2) := by
  apply Cell.matrix
  intro i j
  unfold EE.Spot.lieCov EE.lieCov
  simp only [Matrix.of_apply]
  refine Cell.sum_all fun k => ?_
  exact ((((hv.apply k).mul (H.deriv (hg.entry i j) k)).mono (by linarith only)).add
    (((H.deriv (hv.apply k) i).mul (hg.entry k j)).mono (by linarith only))).add
      (((H.deriv (hv.apply k) j).mul (hg.entry i k)).mono (by linarith only))

theorem Line.cell_wallObs [SS.ToolsTheory] [ElemTheory]
    (h : Line H p G) (j) :
    H.room.Cell (-H.w) (fun a => wallObs (G a.1) (a.2 0) j (pointer a.2)) := by
  unfold wallObs
  refine cell_cut H.direction ?_
  split_ifs
  · exact (h.cell.comp H.trace_face).mono (neg_nonpos.mpr H.hw)
  · exact ((cell_lie (V := fun i => bore (G i)) h.cell h.bore_cell).comp H.trace_face).mono
      (by simp)

/-! ## Input conditions through the halos -/

variable [KShellTheory]

theorem through {w : ℝ} (hw : 0 ≤ w) {y : KV 4} (h : srad y ∈ floors w) :
    Seeley.Through (Seeley.inwardShell 3 4) (disc w y) cabin := by
  obtain ⟨_, hy, g⟩ := thick_iff.mpr h
  change _ ∈ disc w _ at g
  rw [disc_eq g]
  exact (Sole.cabin_rule hw).through _ hy

variable [SS.ToolsTheory]

theorem Line.of_closed (hw : 0 < H.w)
    (hg : H.room.Cell 0 (fun a => G a.1 a.2))
    (sym : ∀ a ∈ H.room.dom, a.2 ∈ cabin → (G a.1 a.2).IsSymm)
    (close : ∃ v > 0, ∀ a ∈ H.room.dom, a.2 ∈ cabin → Price v (G a.1 a.2 - schwarz 1 a.2)) :
    ∃ q, Line H q G := by
  obtain ⟨v, hv, g⟩ := close
  refine ⟨_, hg, lt_min hv hw, min_le_right _ _, ?_, ?_⟩
  · rintro ⟨i, x⟩ h
    exact (through H.hw (H.floor_mem h)).unique (H.hol hg.transpose.toVal h)
      (H.hol hg.toVal h) (fun _ hy => sym _ (H.mem_near h hy.1) hy.2) mem_disc_self
  · rintro ⟨i, x⟩ h
    have r : srad x ∈ floors H.w := H.floor_mem (a := (i, x)) h
    have b := (Background.hol (floors₀ H.hw r)).mono (disc_anti H.hw)
    exact ((through H.hw r).price_of ((H.hol hg.toVal h).sub b)
      (fun _ hy => g _ (H.mem_near h hy.1) hy.2) _ mem_disc_self).mono (min_le_left _ _)

end

open ZoomCalc Set Tile StageFloor AxK Kin Kiosk Ext
open scoped Matrix

/-! ## A window in time -/

variable [Zoom]

/-- A reel for temporal windows. We also allow analytic dependence on a
parameter. -/
def strip (T : K) {w : ℝ} (hw : 0 < w) : Reel K where
  w := w
  p _ := w
  era z := {t | t ∈ spanTime T ∧ z ∈ delta}
  legs := {p | ∃ t ∈ spanTime T, p = (id, fun _ => t)}
  sync _ _ _ _ := False
  probe _ _ _ := False
  hw := hw.le
  hp _ := hw.le
  thick h _ g := ⟨((High.price g).mono hw.le).sub_trans h.1, h.2⟩
  legs_era := by
    rintro a b ⟨t, ht, e⟩
    cases e
    exact fun _ hz => ⟨ht, hz⟩
  sync_era := False.elim
  probe_ok := False.elim

/-- Same tray through the halos in space. -/
def deck (w : ℝ) (T : K) :=
  {x : KV 4 | x 0 ∈ spanTime T ∧ srad x ∈ floors w}

abbrev kiosk (T : K) {w : ℝ} (hw : 0 < w) := (strip T hw).hall .base

variable {T : K} {w : ℝ} {x : KV 4}

theorem self_spanTime : T ∈ spanTime T := by
  change Price 0 (T-T); simp

theorem tray_subset : tray T ⊆ deck w T :=
  fun _ h => ⟨h.2, subset_kThick h.1⟩

theorem tray_face {t} (ht : t ∈ spanTime T) (n : KS2) :
    face t n ∈ tray T :=
  ⟨tx_cabin.mpr (by
    change krad _ ∈ Icc 3 4
    rw [krad_ray (by norm_num)]
    exact three_mem), ht⟩

variable [AxK.Theory]

theorem kiosk_mem {hw : 0 < w} {z} :
    (z, x) ∈ (kiosk T hw).room.dom ↔ z ∈ delta ∧ x ∈ deck w T := by
  change ((_ ∈ spanTime T ∧ z ∈ delta) ∧ krad _ ∈ floors w) ↔
    z ∈ delta ∧ _ ∈ spanTime T ∧ srad x ∈ floors w
  rw [srad_eq, ← and_assoc]
  exact and_congr_left' and_comm

theorem kiosk_at (hw : 0 < w) (hx : x ∈ deck w T) :
    (0, x) ∈ (kiosk T hw).room.dom :=
  kiosk_mem.mpr ⟨zero_mem_delta, hx⟩

variable [KGeom]

theorem halo_deck (hw : 0 < w) :
    kThick w (tray T) = deck w T := by
  ext x
  constructor
  · rintro ⟨y, hy, g⟩
    exact (kiosk_mem.mp ((kiosk T hw).mem_near (kiosk_at hw (tray_subset hy)) g)).2
  · rintro ⟨ht, hr⟩
    obtain ⟨_, hy, e, g⟩ := cabin_witness hr
    exact ⟨_, ⟨hy, e.symm ▸ ht⟩, g⟩

variable [ArcTheory] [KShellTheory] [GenericTheory] [KSeeGeometry]

section
variable {A A' : Type} [Reps A A'] [Arcs A] [Prices A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
  {f : K → KV 4 → A} {v : ℝ}

/-- To make a cell on a tray, it suffices to give pointwise information. -/
theorem kiosk_cell (hw : 0 < w)
    (reg : ∀ z ∈ delta, RegularZ w (f z) (tray T))
    (price : ∀ z ∈ delta, ∀ y ∈ tray T, Price v (f z y))
    (arc : ∀ y ∈ tray T, Arc (fun z => f z y)) :
    (kiosk T hw).room.Cell v (fun a => f a.1 a.2) := by
  have h {z y} (hy : y ∈ (strip T hw).set z) : z ∈ delta ∧ y ∈ tray T :=
    ⟨hy.2.2, hy.1, hy.2.1⟩
  suffices hf : (strip T hw).F .base v f from hf.full
  refine {
    reg := ?_
    price := fun _ _ hy => price _ (h hy).1 _ (h hy).2
    joint := (liftsOn_delta_prod arc (fun _ hz => ⟨_, price _ hz⟩)
      (fun _ hz => (reg _ hz).liftsOn)).mono (fun _ hy => h hy)
    yaw := ?_
    arc := ?_
    eq := fun _ _ _ _ => False.elim
    probe := fun _ _ _ => False.elim
  }
  · intro z
    by_cases hz : z ∈ delta
    · exact (reg z hz).mono fun _ hy => (h hy).2
    exact (RegularZ.const 0).congr (fun _ ⟨_, hy, _⟩ => (hz (h hy).1).elim)
  · intro z u hu a ha g
    rw [← ktx_ksp u] at hu ⊢
    obtain ⟨hz, hy⟩ := h hu
    apply (reg z hz).hol _ hy
      (hol_rot 0 (ha.pair (.const _)) (fun _ ht => ⟨disc_anti hw.le (g ht), trivial⟩))
    intro t ht
    change High w (rot (a t) (ktx (u 0) (ksp u)) - _)
    rw [rot_tx, ← ktx_sub, sub_self]
    exact High.ktx .zero (Shelf.spin_high hw.le
      (space_exact hw.le (subset_kThick (tx_cabin.mp hy.1))).price (g ht))
  · rintro a b ⟨t, ht, e⟩ d hd y hy
    cases e
    have hs : Price 0 ((t+d)-T) := by
      rw [add_comm, add_sub_assoc]
      exact (hd.price.mono hw.le).add ht
    exact arc _ ⟨tx_cabin.mpr (tx_cabin.mp hy), hs⟩

end

-- Common background assumptions for applying the collar estimates.

set_option linter.unusedSectionVars false

variable [SS.ToolsTheory] [ElemTheory] [IntegrationTheory] [KCartDiff]

theorem booth_price  {g} (hg : Booth w g T) (hx : x ∈ tray T) :
    Price 0 (g x) := by
  obtain ⟨_, hv, h⟩ := hg.close
  simpa only [sub_add_cancel] using ((h x hx).mono hv.le).add
    (Background.price (subset_kThick hx.1))

theorem booth_family (hw : 0 < w) {g : K → Inn}
    (hg : ∀ z ∈ delta, Booth w (g z) T)
    (ha : ∀ x ∈ tray T, Arc (fun z => g z x))
    (close : ∃ v > 0, ∀ z ∈ delta, ∀ x ∈ tray T, Price v (g z x - schwarz 1 x)) :
    ∃ q, Line (kiosk T hw) q g := by
  have m {a} (h : a ∈ (kiosk T hw).room.dom) (hx : a.2 ∈ cabin) :
      a.1 ∈ delta ∧ a.2 ∈ tray T :=
    let e := kiosk_mem.mp h
    ⟨e.1, hx, e.2.1⟩
  obtain ⟨_, hv, h⟩ := close
  exact Line.of_closed hw
    (kiosk_cell hw (fun _ hz => (hg _ hz).reg) (fun _ hz _ => booth_price (hg _ hz)) ha)
    (fun _ ha hx => (hg _ (m ha hx).1).symm _ (m ha hx).2)
    ⟨_, hv, fun _ ha hx => h _ (m ha hx).1 _ (m ha hx).2⟩

theorem booth_line (hw : 0 < w) {g} (hg : Booth w g T) :
    ∃ q, Line (kiosk T hw) q (fun _ => g) :=
  let ⟨_, hv, h⟩ := hg.close
  booth_family hw (fun _ _ => hg) (fun _ _ => .const _) ⟨_, hv, fun _ _ => h⟩

theorem arc_expand {A : Type} [Arcs A] [Prices A] [AddCommGroup A] [Module K A] [Cart A]
    {f : K → A} (h : ∀ s : ℝ, 0 < s → Arc (fun z => f (mon s * z))) : Arc f := by
  refine Cart.arc_iff.mpr fun i r hr p => ?_
  obtain ⟨s, hs, g⟩ := exists_between hr
  obtain ⟨P, hP⟩ := Cart.arc_iff.mp (h s hs) i (r-s) (sub_pos.mpr g) p
  refine ⟨P.comp (Polynomial.C (mon s)⁻¹ * Polynomial.X), fun t ht => ?_⟩
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  simpa only [mul_inv_cancel_left₀ (mon_pos s).ne'] using
    hP ((mon s)⁻¹ * t) (by zprice [ht])

theorem booth_scaled (hw : 0 < w) {g : K → Inn}
    (hg : ∀ z ∈ delta, Booth w (g z) T)
    (ha : ∀ x ∈ tray T, Arc (fun z => g z x))
    {s} (hs : 0 < s) :
    ∃ q, Line (kiosk T hw) q (fun z => g (mon s * z)) := by
  have p z (hz : z ∈ delta) : Price s (mon s * z) := by
    simpa only [add_zero] using (Price.mon s).mul (High.price hz)
  have m : MapsTo (fun z => mon s * z) delta delta := fun _ hz => (p _ hz).high hs
  obtain ⟨v, hv, h⟩ := (hg _ zero_mem_delta).close
  refine booth_family hw (fun _ hz => hg _ (m hz)) (fun _ hx => (ha _ hx).comp
    ((Arc.const _).mul .id) m)
    ⟨min v s, lt_min hv hs, fun z hz x hx => ?_⟩
  exact (((ha _ hx).price_sub (fun _ hd => booth_price (hg _ hd) hx)
    (m hz) zero_mem_delta (show Price s _ by rw [sub_zero]; exact p _ hz)).mono
      (by rw [zero_add]; exact min_le_right _ _)).sub_trans ((h x hx).mono (min_le_left _ _))

theorem pointer_face_eq (t n) : pointer (face t n) = n := by
  rw [face, pointer, ksp_ktx, toSph_ray (by norm_num)]

section
variable {A A' : Type} [Reps A A'] [Arcs A] [Prices A]
  {hw : 0 < w} {f : K → K → KS2 → A} {p : ℝ}
  (h : (kiosk T hw).room.Cell p (fun a => f a.1 (a.2 0) (pointer a.2)))

include h

theorem face_price (n) : Price p (f 0 T n) := by
  have g : Price p (f 0 T (pointer (face T n))) :=
    h.price (kiosk_at hw (tray_subset (tray_face self_spanTime n)))
  rwa [pointer_face_eq] at g

theorem face_arc (n) : Arc (fun z => f z T n) := by
  have m := kiosk_at hw (tray_subset (tray_face (T := T) self_spanTime n))
  refine (h.arc (p := fun z => (z, face T n))
    ⟨Reel.Move.leg ⟨_, self_spanTime, rfl⟩, .const m.2⟩).congr fun z _ => ?_
  exact congrArg (f z T) (pointer_face_eq T n)

theorem face_reg :
    RegularZ w (fun q : K × KS2 => f 0 q.1 q.2) (spanTime T ×ˢ univ) :=
  let tight := Shelf.face_tight (D := spanTime T ×ˢ univ)
  (((kiosk T hw).reg h.toVal 0).comp (tight.regularZ hw.le)
    (fun _ hx => kiosk_at hw (tray_subset (tray_face hx.1 _))) (tight.mapsTo hw.le)).congr
      fun q _ => congrArg (f 0 q.1) (pointer_face_eq q.1 q.2)

end

/-! ### Width conclusions -/

theorem booth_price_os (hw : 0 < w) {g} (hg : Booth w g T) (j n) :
    Price (-2*w) (os w g T j n) :=
  let ⟨_, L⟩ := booth_line hw hg
  face_price (f := fun _ t => os w g t j) (L.cell_os j) n

theorem booth_regular_os (hw : 0 < w) {g} (hg : Booth w g T) (j) :
    RegularZ w (fun q : K × KS2 => os w g q.1 j q.2) (spanTime T ×ˢ univ) :=
  let ⟨_, L⟩ := booth_line hw hg
  face_reg (f := fun _ t => os w g t j) (L.cell_os j)

theorem booth_arc_os (hw : 0 < w) {g : K → Inn}
    (hg : ∀ z ∈ delta, Booth w (g z) T)
    (ha : ∀ x ∈ tray T, Arc (fun z => g z x))
    (j n) : Arc (fun z => os w (g z) T j n) :=
  arc_expand fun s hs =>
    let ⟨_, L⟩ := booth_scaled hw hg ha hs
    face_arc (f := fun z t => os w (g (mon s*z)) t j) (L.cell_os j) n

theorem booth_arc_wall (hw : 0 < w) {g : K → Inn}
    (hg : ∀ z ∈ delta, Booth w (g z) T)
    (ha : ∀ x ∈ tray T, Arc (fun z => g z x))
    (j n) : Arc (fun z => wallObs (g z) T j n) :=
  arc_expand fun s hs =>
    let ⟨_, L⟩ := booth_scaled hw hg ha hs
    face_arc (f := fun z t => wallObs (g (mon s*z)) t j) (L.cell_wallObs j) n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tram
