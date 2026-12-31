module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanShell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarWidthTheory

/-!
# Wide fields through the boundary

We relate the field criterion (`Reel.F`) to cells on the
associated room tile. We continue equality, bounds, liftability
and analyticity from the closed cabin, prove the closure rules,
and deliver `WidthTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc Kin AxK Tile StageFloor Set

namespace Kiosk

variable [Zoom]

/-! ## Continuation from the closed annulus

For this it is enough to use holomorphy on spatial balls.
We use the shell continuation rule with time as a dummy variable.
-/

abbrev annulus := {y : KV 3 | krad y ∈ Icc 3 4}

abbrev ringHalo (w : ℝ) := {y : KV 3 | krad y ∈ floors w}

variable {w : ℝ} {x y : KV 3} {T : K}

theorem tx_cabin : ktx T y ∈ cabin ↔ y ∈ annulus := by
  change srad _ ∈ Icc 3 4 ↔ _
  rw [srad_tx]
  exact Iff.rfl

theorem sp_annulus {u} (h : u ∈ cabin) : ksp u ∈ annulus := by
  rw [← tx_cabin (T := u 0), ktx_ksp]; exact h

theorem tx_thick [KGeom] : ktx T y ∈ kThick w cabin ↔ y ∈ ringHalo w := by
  rw [thick_iff, srad_tx]
  exact Iff.rfl

def Sole {A : Type} [Arcs A] (w : ℝ) (f : KV 3 → A) : Prop :=
  ∀ x ∈ annulus, Hol f (disc w x)

namespace Sole

variable {A : Type} [Arcs A] {f : KV 3 → A}

theorem space (hf : Sole w f) (u) (hu : u ∈ cabin) :
    Hol (fun t => f (ksp t)) (disc w u) :=
  fun _ h g => hf _ (sp_annulus hu) h.ksp (fun _ hz => High.ksp (g hz))

variable [KShellTheory]

theorem cabin_rule (hw : 0 ≤ w) :
    Seeley.ThroughSet (Seeley.inwardShell 3 4) w cabin := by
  unfold cabin
  simp only [srad_eq]
  apply throughSet_shell
  · norm_num
  · norm_num
  · norm_num
    zprice [hw]
  · right; zprice [hw]

variable [KGeom]
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem unique {g : KV 3 → A} (hf : Sole w f) (hw : 0 ≤ w)
    (hg : Sole w g) (e : EqOn f g annulus) :
    EqOn f g (ringHalo w) := by
  intro y hy
  obtain ⟨_, hu, h⟩ := (tx_thick (T := 0)).mpr hy
  simpa only [ksp_ktx] using
    ((cabin_rule hw).through _ hu).unique (hf.space _ hu) (hg.space _ hu)
      (fun _ ha => e (sp_annulus ha.2)) h

theorem price {v} (hf : Sole w f) (hw : 0 ≤ w)
    (hp : ∀ x ∈ annulus, Price v (f x)) (hy : y ∈ ringHalo w) :
    Price v (f y) := by
  obtain ⟨_, hu, h⟩ := (tx_thick (T := 0)).mpr hy
  simpa only [ksp_ktx] using
    ((cabin_rule hw).through _ hu).price_of (hf.space _ hu)
      (fun _ ha => hp _ (sp_annulus ha.2)) _ h

theorem arc {f : K → KV 3 → A} (hw : 0 ≤ w)
    (hf : ∀ z ∈ delta, Sole w (f z)) (ha : ∀ x ∈ annulus, Arc (fun z => f z x))
    (hy : y ∈ ringHalo w) :
    Arc (fun z => f z y) := by
  obtain ⟨_, hu, h⟩ := (tx_thick (T := 0)).mpr hy
  simpa only [ksp_ktx] using
    ((cabin_rule hw).through _ hu).arc_of (fun _ hz => (hf _ hz).space _ hu)
      (fun _ hb => ha _ (sp_annulus hb.2)) _ h

theorem lifts [GenericTheory] [KSeeGeometry]
    {A' : Type} [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
    {X X' : Type} [Reps X X'] {D : Set X}
    {f : X × KV 3 → A} (hw : 0 ≤ w)
    (hf : ∀ a ∈ D, Sole w (fun x => f (a, x)))
    (hl : LiftsOn f (D ×ˢ annulus)) :
    LiftsOn f (D ×ˢ ringHalo w) := by
  have g : LiftsOn (fun p => f (p.1, ksp p.2)) (D ×ˢ kThick w cabin) :=
    (cabin_rule hw).liftsOn_param_of
      (hl.comp (.pair (.fst .id) (lifts_sp (.snd .id)))
        (fun _ h => ⟨h.1, sp_annulus h.2⟩))
      (fun _ ha => (hf _ ha).space)
  exact (g.comp (.pair (.fst .id) (lifts_tx (.const 0) (.snd .id)))
    (fun _ h => ⟨h.1, tx_thick.mpr h.2⟩)).congr (fun _ _ => by simp only [ksp_ktx])

end Sole

/-! ## From closed conditions to cells -/

namespace Reel

variable {X X' : Type} [Reps X X'] {R : Reel X}
variable {A A' : Type} [Reps A A'] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

variable {b : Weight} {v : ℝ} {f : X → KV 4 → A} {i : X}

namespace F

theorem sole (h : R.F b v f) (ht : T ∈ R.era i) :
    Sole R.w (fun y => f i (ktx T y)) := by
  intro x hx a ha g
  apply (h.reg _).hol _ (tx_set.mpr ⟨ht, hx⟩) ((Arc.const T).ktx ha)
  intro z hz
  change High _ (_ - _)
  rw [← ktx_sub, sub_self]
  exact High.ktx .zero (g hz)

private theorem time_hol (h : R.F b v f) (ht : T ∈ R.era i) (hy : y ∈ annulus) :
    Hol (fun t => f i (ktx t y)) (disc R.w T) := by
  intro a ha g
  apply (h.reg _).hol _ (tx_set.mpr ⟨ht, hy⟩) (ha.ktx (.const y))
  intro z hz
  change High _ (_ - _)
  rw [← ktx_sub, sub_self]
  exact High.ktx (g hz) .zero

private theorem move_closed [ArcTheory] (h : R.F b v f) (hy : y ∈ annulus)
    {a} (ha : R.Move b a) :
    ∀ d, High R.w d → Arc (fun z => f (a z).1 (ktx ((a z).2 + d) y)) := by
  induction ha with
  | const => exact fun _ _ => Arc.const _
  | leg e => exact fun _ hd => h.arc _ _ e _ hd _ (tx_cabin.mpr hy)
  | @scan i t P q t₀ hb hp ha g =>
    subst b
    intro d hd
    apply h.probe _ _ _ hp t₀ y (tx_cabin.mpr hy) (ha.add (.const d))
    intro z hz
    rw [mem_disc, add_sub_right_comm]
    exact High.add (g hz) (hd.mono ((R.probe_ok hp).2.1 _))
  | @add a c ha hc g ih =>
    intro d hd
    apply arc_diag (fun z u => f (a z).1 (ktx ((a z).2 + c u + d) y))
    · intro z hz
      apply h.time_hol (ha.era hz) hy (((Arc.const _).add hc).add (.const d))
      intro u hu
      simp only [mem_disc, add_assoc, add_sub_cancel_left]
      exact (g u hu).add hd
    · intro u hu
      simp only [add_assoc]
      exact ih _ ((g u hu).add hd)

private theorem link_closed (h : R.F b v f) (hy : y ∈ annulus)
    {a c} (e : R.Link a c) :
    ∀ d, High R.w d → f a.1 (ktx (a.2+d) y) = f c.1 (ktx (c.2+d) y) := by
  induction e with
  | refl => exact fun _ _ => rfl
  | sync e => exact fun _ hd => h.eq _ _ _ _ e _ hd _ (tx_cabin.mpr hy)
  | add _ g ih =>
    intro d hd
    simp only [add_assoc]
    exact ih _ (g.add hd)

variable [AxK.Theory] [KShellTheory] [KGeom]

private theorem yaw_halo (h : R.F b v f) {u} (hu : u ∈ R.halo i) :
    Hol (fun φ => f i (rot φ u)) (disc (R.p i) 0) := by
  nth_rw 1 [← ktx_ksp u] at hu ⊢
  obtain ⟨ht, hy⟩ := tx_halo.mp hu
  intro φ hφ g
  apply Sole.arc (f := fun z y => f i (rot (φ z) (ktx (u 0) y)))
    R.hw _ _ hy
  · intro z _ x hx a ha m
    have hq : rot (φ z) (ktx (u 0) x) ∈ R.set i := by
      rw [rot_tx, tx_set, krad_spin]
      exact ⟨ht, hx⟩
    apply (h.reg _).hol _ hq
      (hol_rot_const _ ((Arc.const _).ktx ha) (mapsTo_univ ..))
    intro t ht
    apply high_rot_sub
    rw [← ktx_sub, sub_self]
    exact High.ktx .zero (m ht)
  · intro x hx
    exact h.yaw _ _ (tx_set.mpr ⟨ht, hx⟩) hφ g

variable [AddCommGroup A'] [Module ℝ A'] [RepsCart A A'] [GenericTheory] [KSeeGeometry]

theorem full [ArcTheory] (h : R.F b v f) : R.Full b v f := by
  have lifts : LiftsOn (fun p => f p.1.1 (ktx p.1.2 p.2)) ((R.desk b).dom ×ˢ ringHalo R.w) :=
    Sole.lifts R.hw (fun _ ha => h.sole ha)
      (h.joint.comp (.pair (.fst (.fst .id)) (lifts_tx (.snd (.fst .id)) (.snd .id)))
        (fun _ hp => tx_set.mpr hp))
  apply full_of_columns h.reg _ (fun _ _ => h.yaw_halo)
  · intro y hy
    exact {
      lifts := lifts.comp (.pair .id (.const y)) (fun _ ha => ⟨ha, hy⟩)
      price := fun ha => (h.sole ha).price R.hw (fun _ hx => h.price _ _ (tx_set.mpr ⟨ha, hx⟩)) hy
      arc := fun ha => Sole.arc R.hw (fun _ hz => h.sole (Move.era ha hz))
        (fun _ hx => by simpa only [add_zero] using h.move_closed hx ha 0 .zero) hy
      eq := fun e => (h.sole (Link.era e).1).unique R.hw (h.sole (Link.era e).2)
        (fun _ hx => by simpa only [add_zero] using h.link_closed hx e 0 .zero) hy
    }
  · exact (lifts.comp
      (.pair (.pair (.fst .id) (.apply (.snd .id) 0)) (lifts_sp (.snd .id)))
      (fun _ hp => (mem_room (b := b)).mpr hp)).congr (fun _ _ => by simp only [ktx_ksp]; rfl)

end F

variable [AxK.Theory] [KGeom] {P : K} {q : K → ℝ}

namespace Full

omit [KGeom] [AddCommGroup A] [Module K A] [Cart A] in
theorem leg {a t} (h : R.Full b v f) (g : (a, t) ∈ R.legs)
    {d} (hd : High R.w d) (hy : y ∈ ringHalo R.w) :
    Arc (fun z => f (a z) (ktx (t z + d) y)) :=
  (h.column hy).arc (Move.add (.leg g) (.const d) (fun _ _ => hd))

omit [KGeom] [AddCommGroup A] [Module K A] [Cart A] in
theorem sync {a t i s} (h : R.Full b v f) (g : R.sync a t i s)
    {d} (hd : High R.w d) (hy : y ∈ ringHalo R.w) :
    f a (ktx (t+d) y) = f i (ktx (s+d) y) :=
  (h.column hy).eq (Link.add (.sync g) hd)

theorem toF (h : R.Full b v f)
    (hp : b = .packet → ∀ i P q, R.probe i P q → HollowF P q (f i)) :
    R.F b v f where
  reg := h.reg
  price _ _ hu := h.size (subset_kThick hu)
  joint := h.joint.mono fun _ hu => subset_kThick hu
  yaw _ _ hu := h.yaw (subset_kThick hu)
  arc _ _ g _ hd _ hy := h.leg g hd (subset_kThick (tx_cabin.mp hy))
  eq _ _ _ _ g _ hd _ hy := h.sync g hd (subset_kThick (tx_cabin.mp hy))
  probe i P q g := by
    cases b
    · exact fun T _ hy => h.scan g (subset_kThick (tx_cabin.mp hy)) T
    · exact hp rfl i P q g

theorem base (h : R.Full .base v f) : R.F .base v f :=
  h.toF (by intro e; cases e)

omit [AddCommGroup A] [Module K A] [Cart A] [KGeom] in
theorem per (h : R.Full b v f) (g : R.probe i P q)
    (hy : y ∈ ringHalo R.w) : PerK P (fun T => f i (ktx T y)) :=
  fun T _ hj => ((h.column hy).eq (Link.sync ((R.probe_ok g).2.2 T _ hj))).symm

omit [AddCommGroup A] [Module K A] [Cart A] [KGeom] in
theorem lifts_time (h : R.Full b v f) (g : R.probe i P q)
    (hy : y ∈ ringHalo R.w) : Lifts (fun T => f i (ktx T y)) :=
  (h.column hy).lifts.comp (.pair (.const _) .id) fun t _ => R.probe_era g t

end Full

variable [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable [GenericTheory] [IntegrationTheory] [ArcTheory] [KSeeGeometry] [KShellTheory]

namespace F

theorem hollow_halo (h : R.F .packet v f) (g : R.probe i P q)
    (hy : y ∈ ringHalo R.w) :
    Hollow P q (fun T => f i (ktx T y)) := by
  intro k hk
  let m x := ∫ᶻ T in 0..P, k T • f i (ktx T x)
  have hm : Sole R.w m := by
    intro x hx a ha ga
    apply arc_integralZ_finite
    · intro t _
      exact (Arc.const _).smul (h.sole (R.probe_era g t) _ hx ha ga)
    · intro z hz
      have hy' : a z ∈ ringHalo R.w :=
        floor_high (subset_kThick hx) (krad_high (ga hz))
      exact (hk.lifts.smul (h.full.lifts_time g hy')).restrict _
  exact hm.unique R.hw (g := fun _ => 0)
    (fun _ _ => Hol.const _) (fun _ hx => h.probe _ _ _ g _ (tx_cabin.mpr hx) _ hk) hy

/-- Proof of the full through statement. -/
theorem through_impl (h : R.F b v f) : R.Through b v f where
  price _ _ hy := h.full.size hy
  joint := h.full.joint
  yaw _ _ hy := h.full.yaw hy
  arc _ _ g _ hd _ hy := h.full.leg g hd (tx_thick.mp hy)
  eq _ _ _ _ g _ hd _ hy := h.full.sync g hd (tx_thick.mp hy)
  probe _ _ _ g _ hy := by
    cases b
    · exact h.full.scan g (tx_thick.mp hy)
    · exact h.hollow_halo g (tx_thick.mp hy)

end F
end Reel

/-! ## Hollow operations -/

namespace Shelf

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {P : K} {q : K → ℝ} {f g : K → A}

theorem hollow_zero : Hollow P q (fun _ => (0 : A)) :=
  fun _ _ => by simp only [smul_zero, integralZ_zero]

theorem hollow_add (hf : Hollow P q f) (hg : Hollow P q g) :
    Hollow P q (fun T => f T + g T) :=
  fun _ h => by simp only [smul_add, integralZ_add, hf _ h, hg _ h, add_zero]

theorem hollow_neg (hf : Hollow P q f) :
    Hollow P q (fun T => -f T) :=
  fun _ h => by simp only [smul_neg, integralZ_neg, hf _ h, neg_zero]

theorem hollow_coord :
    Hollow P q f ↔ ∀ i, Hollow P q (fun T => Cart.coord (f T) i) := by
  constructor
  · intro hf i k h
    simpa only [Cart.coord_integralZ, map_smul, Pi.smul_apply, map_zero, Pi.zero_apply] using
      congrArg (Cart.coord · i) (hf _ h)
  · intro hf k h
    apply Cart.coord.injective
    funext i
    simpa only [Cart.coord_integralZ, map_smul, Pi.smul_apply, map_zero, Pi.zero_apply] using
      hf i _ h

theorem roll_mul {a b} (ha : Roll P q a) (hb : Roll P q b) :
    Roll P q (fun T => a T * b T) where
  per T j hj := congrArg₂ (·*·) (ha.per T j hj) (hb.per T j hj)
  lifts := ha.lifts.mul hb.lifts
  hol T := (ha.hol T).mul (hb.hol T)

theorem hollow_smul {a} (ha : Roll P q a) (hf : Hollow P q f) :
    Hollow P q (fun T => a T • f T) :=
  fun _ h => by simpa only [mul_smul] using hf _ (roll_mul h ha)

theorem hollow_const_smul (a : K) (hf : Hollow P q f) :
    Hollow P q (fun T => a • f T) :=
  hollow_smul ⟨fun _ _ _ => rfl, .const a, fun _ => Hol.const a⟩ hf

theorem roll_shift {a} (ha : Roll P q a) {d : K} (g : ∀ T, High (q T) d) :
    Roll P q (fun T => a (T+d)) where
  per T j hj := by dsimp only; rw [add_right_comm, ha.per _ j hj]
  lifts := (LiftsOn.id.add (.const d)).post ha.lifts
  hol T := (ha.hol T).comp (Hol.id.add (.const d)) (by
    intro t ht
    simp only [mem_disc, add_sub_right_comm t d]
    exact High.add ht (g T))

variable {A' : Type} [Reps A A'] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable [IntegrationTheory]

theorem cycle_translate (hf : PerK P f) (hl : Lifts f) (d : K) :
    (∫ᶻ T in 0..P, f (T+d)) = ∫ᶻ T in 0..P, f T := by
  have p T : f (T+P) = f T := by simpa only [mul_one] using hf T 1 IntK.one
  have e := boxZ_translate (a := 0) (b := d) (t := P) (hl.restrict _)
  simp only [p, zero_add, add_comm d P] at e
  rw [boxZ_translate (hl.restrict _), zero_add]
  apply add_left_cancel (a := integralZ (boxZ 0 d) f)
  rw [boxZ_add_k (hl.restrict _), e, add_comm (integralZ _ _), boxZ_add_k (hl.restrict _)]

theorem hollow_shift (hf : Hollow P q f) (hl : Lifts f) (hp : PerK P f)
    {d : K} (g : ∀ T, High (q T) d) :
    Hollow P q (fun T => f (T+d)) := by
  intro k hk
  have ha := roll_shift hk (fun T => (g T).neg)
  have e := hf _ ha
  rw [← cycle_translate
    (fun T j hj => congrArg₂ (· • ·) (ha.per T j hj) (hp T j hj))
    (ha.lifts.smul hl) d] at e
  simpa only [add_neg_cancel_right] using e

theorem hollow_diff [ArcTheory] {f : K → K → A}
    (ha : ∀ T, Arc (fun z => f z T)) (hl : ∀ z ∈ delta, Lifts (f z))
    (h : ∀ z ∈ delta, Hollow P q (f z)) :
    Hollow P q (fun T => difZ (fun z => f z T) 0 1) := by
  intro k hk
  have e := (hasDifZ_integralZ_arc (f := fun z T => k T • f z T)
    (μ := boxZ 0 P) 1
    (fun T _ => (Arc.const _).smul (ha T))
    (fun z hz => Lifts.integrableZ (hk.lifts.smul (hl z hz)) _)
    zero_mem_delta).difZ
  rw [difZ_congr (g := fun _ => 0) (by
    filter_upwards [eventually_high_nhdsZ 0] with z hz
    exact h z (by simpa only [sub_zero] using! hz) k hk), difZ_const] at e
  exact (integralZ_congr fun T _ =>
    ((ha T).hasDifZ zero_mem_delta 1 |>.const_smul (k T)).difZ.symm).trans e.symm

theorem hollow_integral [GenericTheory] {X X' : Type} [Reps X X']
    {μ : MeasureZ X} [μ.Finite] {f : K → X → A}
    (hl : LiftsOn (Function.uncurry f) (univ ×ˢ μ.set))
    (h : ∀ x ∈ μ.set, Hollow P q (fun T => f T x)) :
    Hollow P q (fun T => integralZ μ (f T)) := by
  intro k hk
  simp only [← integralZ_smul]
  rw [integralZ_swap_finite]
  · exact (integralZ_congr fun x hx => h x hx k hk).trans (integralZ_zero _)
  · exact ((LiftsOn.id.fst).post hk.lifts).smul
      (hl.mono fun _ ha => ⟨mem_univ _, ha.2⟩)

end Shelf

open Shelf

/-! ## Algebra and scalar rules -/

namespace Reel.F

-- Implementation lemmas for WidthTheory with a common set of theory dependencies.

set_option linter.unusedSectionVars false

variable [KGeom] [AxK.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory]
  [KSeeGeometry] [KShellTheory]
variable {X X' : Type} [Reps X X'] {R : Reel X}
variable {A A' : Type} [Reps A A'] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable {b : Weight} {u v : ℝ} {f g : X → KV 4 → A} {a : X → KV 4 → K}

theorem congr_impl (hf : R.F b v f) (e : ∀ i x, x ∈ R.halo i → f i x = g i x) :
    R.F b v g := by
  apply Full.toF (hf.full.congr (fun _ h => e _ _ (mem_room.mp h)))
  rintro rfl i P q hp x hx
  have : (fun T => g i (ktx T x)) = (fun T => f i (ktx T x)) := funext fun _ =>
    (e _ _ (subset_kThick (tx_set.mpr ⟨R.probe_era hp _, tx_cabin.mp hx⟩))).symm
  rw [this]
  exact hf.probe _ _ _ hp _ hx

theorem zero_impl : R.F b v (fun _ _ => (0 : A)) :=
  Full.toF Cell.zero fun _ _ _ _ _ _ _ => hollow_zero

theorem const_impl {c : A} (hc : Price v c) : R.F .base v (fun _ _ => c) :=
  Full.base (Cell.const hc)

theorem add_impl (hf : R.F b v f) (hg : R.F b v g) :
    R.F b v (fun i x => f i x + g i x) := by
  apply Full.toF (hf.full.add hg.full)
  rintro rfl i P q hp x hx
  exact hollow_add (hf.probe _ _ _ hp _ hx) (hg.probe _ _ _ hp _ hx)

theorem neg_impl (hf : R.F b v f) : R.F b v (fun i x => -f i x) := by
  apply Full.toF hf.full.neg
  rintro rfl i P q hp x hx
  exact hollow_neg (hf.probe _ _ _ hp _ hx)

theorem coord_iff_impl : R.F b v f ↔ ∀ j, R.F b v (fun i x => Cart.coord (f i x) j) := by
  constructor
  · intro h j
    apply Full.toF (Cell.coord_iff.mp h.full j)
    rintro rfl i P q hp x hx
    exact hollow_coord.mp (h.probe _ _ _ hp _ hx) j
  · intro h
    apply Full.toF (Cell.coord_iff.mpr fun j => (h j).full)
    rintro rfl i P q hp x hx
    exact hollow_coord.mpr fun j => (h j).probe _ _ _ hp _ hx

theorem smul_impl (ha : R.F .base u a) (hf : R.F b v f) :
    R.F b (u+v) (fun i x => a i x • f i x) := by
  apply Full.toF ((ha.full.cast b).smul hf.full)
  rintro rfl i P q hp x hx
  have hy : x ∈ ringHalo R.w := subset_kThick (tx_cabin.mp hx)
  exact hollow_smul ⟨ha.full.per hp hy, ha.full.lifts_time hp hy, ha.full.scan hp hy⟩
    (hf.probe _ _ _ hp _ hx)

theorem smul'_impl (ha : R.F b u a) (hf : R.F .base v f) :
    R.F b (u+v) (fun i x => a i x • f i x) := by
  rw [add_comm]
  apply coord_iff_impl.mpr
  intro j
  exact congr_impl (smul_impl (coord_iff_impl.mp hf j) ha)
    (fun i x _ => by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; exact mul_comm ..)

theorem low_room (hf : R.F b v f) (hl : ∀ i x, x ∈ R.set i → Low v (f i x))
    (p : X × KV 4) (hp : p ∈ (R.room b).dom) : Low v (Function.uncurry f p) := by
  obtain ⟨x, hx, h⟩ := mem_room.mp hp
  have g := ((hf.reg p.1).hol _ hx).high_sub_disc
    (fun _ hy => hf.full.size ⟨x, hx, hy⟩) h mem_disc_self (q := R.w) h
  rw [add_sub_cancel_right] at g
  change Low v (f p.1 p.2)
  zprice [hl _ _ hx, g]

theorem inv_impl (ha : R.F .base u a) (hl : ∀ i x, x ∈ R.set i → Low u (a i x)) :
    R.F .base (-u) (fun i x => (a i x)⁻¹) :=
  Full.base (ha.full.inv (low_room ha hl))

theorem sqrt_impl [ElemTheory] (ha : R.F .base u a)
    (hl : ∀ i x, x ∈ R.set i → Low u (a i x)) :
    R.F .base (u/2) (fun i x => K.sqrt (a i x)) :=
  Full.base (ha.full.sqrt (low_room ha hl))

theorem rt_impl [ElemTheory] (ha : R.F .base u a)
    (hl : ∀ i x, x ∈ R.set i → Low u (a i x)) :
    R.F .base (u/2) (fun i x => Cal.rt (a i x)) := by
  refine congr_impl (add_impl (sqrt_impl ha hl)
    (sqrt_impl (neg_impl ha) (fun _ _ hx => (hl _ _ hx).neg))) ?_
  intro i x _
  change K.sqrt (a i x) + K.sqrt (-a i x) = K.sqrt |a i x|
  rcases le_total 0 (a i x) with h|h
  · rw [abs_of_nonneg h, K.sqrt_nonpos (neg_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos h, K.sqrt_nonpos h, zero_add]

theorem smoothTransition_impl [ElemTheory] (ha : R.F .base 0 a) :
    R.F .base 0 (fun i x => K.smoothTransition (a i x)) :=
  Full.base ha.full.smoothTransition

/-! ## Derivatives -/

variable {i : X} {P : K} {q : K → ℝ}

private theorem shift_packet (hf : R.F .packet v f) (hp : R.probe i P q)
    {x} (hx : x ∈ annulus) {d : KV 4} (hd : High R.w d) :
    Lifts (fun T => f i (ktx T x + d)) ∧ Hollow P q (fun T => f i (ktx T x + d)) := by
  have hy : x + ksp d ∈ ringHalo R.w :=
    floor_high (subset_kThick hx) (krad_high (by rw [add_sub_cancel_left]; exact hd.ksp))
  have e T : ktx T x + d = ktx (T+d 0) (x + ksp d) := by rw [ktx_add, ktx_ksp]
  simp only [e]
  exact ⟨(LiftsOn.id.add (.const _)).post (hf.full.lifts_time hp hy),
    hollow_shift (hf.hollow_halo hp hy) (hf.full.lifts_time hp hy)
      (hf.full.per hp hy) (fun T => (hd.apply _).mono ((R.probe_ok hp).2.1 T))⟩

theorem deriv_small (hf : R.F b v f) {d : KV 4} (hd : Price R.w d) :
    R.F b v (fun i x => difZ (f i) x d) := by
  apply Full.toF ((R.hall b).deriv_w hf.full hd)
  rintro rfl i P q hp x hx
  have hm := tx_cabin.mp hx
  have hs z (hz : z ∈ delta) : High R.w (z • d) := by
    simpa only [zero_add] using High.smul_price hz hd
  simpa only [difZ_line] using
    hollow_diff
      (fun T => ((hf.reg i).hol _ (tx_set.mpr ⟨R.probe_era hp T, hm⟩))
        ((Arc.const _).add (Arc.id.smul (.const d))) (mapsTo_line_disc _ hd))
      (fun z hz => (shift_packet hf hp hm (hs z hz)).1)
      (fun z hz => (shift_packet hf hp hm (hs z hz)).2)

theorem dir_impl (hf : R.F b v f) {d : KV 4} (hd : Price 0 d) :
    R.F b (v - R.w) (fun i x => difZ (f i) x d) := by
  have e := (Price.mon R.w).smul hd
  rw [add_zero] at e
  rw [sub_eq_add_neg, add_comm]
  refine congr_impl (smul_impl (const_impl (ExactPrice.mon R.w).low.inv) (deriv_small hf e)) ?_
  intro i x hx
  have g : HolAt (f i) x := ⟨_, (hf.reg i).thick.hol _ hx⟩
  simp only [g.difZ_dir_smul, inv_smul_smul₀ (mon_pos R.w).ne']

theorem deriv_impl (hf : R.F b v f) (j) :
    R.F b (v - R.w) (fun i x => kDderiv j (f i) x) := by
  apply dir_impl hf
  intro k
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

/-! ## Face -/

theorem trace_face_impl (hf : R.F b v f) :
    R.F b v (fun i x => f i (face (x 0) (pointer x))) := by
  have g := hf.full.comp (R.hall b).trace_face
  apply Full.toF
  · exact g
  rintro rfl i P q hp x _
  simp only [ktx_zero, tx_pointer]
  exact hf.probe _ _ _ hp _ (face_in ..)

theorem face_fixed_impl (hf : R.F b v f) (n) :
    R.F b v (fun i x => f i (face (x 0) n)) := by
  have hc : krad ((3 : K) • n.1) ∈ floors R.w :=
    subset_kThick (r := R.w) (tx_cabin.mp (face_in 0 n))
  apply Full.toF ((hf.full.column hc).comp (R.hall b).clock)
  rintro rfl i P q hp x _
  exact hf.probe _ _ _ hp _ (face_in ..)

theorem mean_face_impl [KAreaRender] (hf : R.F b v f) :
    R.F b v (fun i x => ∫ᶻ n, f i (face (x 0) n) ∂kArea2) := by
  have m : ((R.desk b).prod (frozen kArea2.set)).Map (R.room b)
      (fun a => (a.1.1, face a.1.2 a.2)) := by
    apply (R.hall b).in_tx .fst
    · exact (Val.const _).smul ((Val.frozen LiftsOn.id.ksph_val).comp .snd)
    · intro a ha
      obtain ⟨n, _, e⟩ := ha.2
      have e' z : (a z).2 = n := congrFun e z
      simp only [e']
      exact .const (subset_kThick (tx_cabin.mp (face_in 0 n)))
  have g := hf.full.comp m
  have e := (g.integral₀ (exactPrice_mass_kArea _).price).comp (R.hall b).clock
  apply Full.toF
  · exact e
  rintro rfl i P q hp x _
  apply hollow_integral
  · exact g.lifts.comp (.pair (.pair (.const i) (.fst .id)) (.snd .id))
      (fun _ h => ⟨R.probe_era hp _, h.2⟩)
  · exact fun _ _ => hf.probe _ _ _ hp _ (face_in ..)

end Reel.F

/-! ## The screen as a retract -/

namespace Shelf

variable {a : Dials} {b : Weight}

theorem display_face (a T n) : display a (face T n) = readK a (T, n) := by
  rw [display, ptr_face]
  rfl

theorem display_tx (a T x) : display a (ktx T x) = readK a (T, KSph.toSph x) := by
  rw [display, tx_pointer]
  rfl

theorem test_display {P q} :
    Reel.ScanTest b P q (display a) ↔ TestK b P q a := by
  cases b
  · constructor
    · intro h T n
      simpa only [← display_face] using! h T _ (face_in T n)
    · intro h T x _
      simp only [display_tx]
      exact h _ _
  · constructor
    · intro h n
      simpa only [← display_face] using! h _ (face_in 0 n)
    · intro h x _
      simp only [display_tx]
      exact h _

theorem knob_ext {a b : Knob} (e : ∀ n, Knob.point n a = Knob.point n b) : a = b :=
  Prod.ext (funext fun n => congrArg Prod.fst (e n))
    (Prod.mk.inj (e (KSph.toSph 0))).2

theorem face_tight {D : Set (K × KS2)} :
    TightZ (fun p => face p.1 p.2) D where
  lifts := lifts_tx (.fst .id) ((LiftsOn.const _).smul (LiftsOn.id.snd.ksph_val))
  hol _ h _ := h.fst.ktx ((Arc.const _).smul h.snd.ksph_val)
  mapsTo_thick := by
    intro r _ p _ q h
    rw [kBall_prod] at h
    change High _ (_ - _)
    unfold face
    rw [← ktx_sub, ← smul_sub]
    refine High.ktx h.1 ?_
    have g : High r (q.2.1-p.2.1) := h.2; zprice [g]

variable [KGeom]

theorem ptr_tight :
    TightZ (fun x => (x 0, pointer x)) cabin := by
  apply TightZ.pair
  · exact {
      lifts := .apply .id 0
      hol := fun _ h _ => h.apply 0
      mapsTo_thick := fun _ _ _ _ _ h => High.apply h 0
    }
  · exact (tightZ_toSph _).comp (f := ksp)
      { lifts := lifts_sp .id
        hol := fun _ h _ => h.ksp
        mapsTo_thick := fun _ _ _ _ _ h => High.ksp h }
      (fun _ h => space_exact le_rfl (subset_kThick (sp_annulus h)))

variable [AxK.Theory]

omit [KGeom]

theorem yaw_point {u} (hu : u ∈ cabin) (φ) :
    pointer (rot φ u) = pointer (rot φ (ktx 0 (pointer u).1)) := by
  have g := floor_pos le_rfl (subset_kThick (sp_annulus hu))
  rw [pointer, sp_rot, rot_tx, tx_pointer, pointer, Orbit.spin_toSph g]
  symm
  simpa only [one_smul] using toSph_ray zero_lt_one (KSph.toSph (spin φ (ksp u)))

theorem yaw_display (a) {u} (hu : u ∈ cabin) (φ) :
    display a (rot φ u) = readK a (u 0, pointer (rot φ (ktx 0 (pointer u).1))) := by
  rw [display, yaw_point hu]
  rfl

theorem yaw_face (a T n φ) :
    display a (rot φ (face T n)) = readK a (T, pointer (rot φ (ktx 0 n.1))) := by
  rw [yaw_display a (face_in ..), ptr_face]
  rfl

end Shelf

namespace Reel

variable {X X' : Type} [Reps X X'] {R : Reel X} {b : Weight} {v : ℝ} {a : X → Dials}
variable [AxK.Theory] [KGeom]

theorem screen_iff_impl : R.ScreenF b v a ↔ R.ScreenOK b v a := by
  constructor
  · intro h
    exact {
      reg := fun i => ((h.reg i).comp (face_tight.regularZ R.hw)
        (fun _ g => ⟨face_in .., g.1⟩) (face_tight.mapsTo R.hw)).congr
          fun _ _ => display_face ..
      price := fun i T ht n => display_face (a i) T n ▸ h.price _ _ ⟨face_in .., ht⟩
      joint := (h.joint.comp (.pair (.fst .id)
        (LiftsOn.id.snd.post (face_tight.lifts.mono (subset_kThick (s := univ)))))
        (fun _ g => ⟨face_in .., g⟩)).congr fun _ _ => display_face ..
      yaw := fun i T ht n => by
        have g := h.yaw i (face T n) ⟨face_in .., ht⟩
        simp only [yaw_face] at g
        exact g.fst
      arc := fun x T e d hd n => by
        simp only [← display_face]
        exact h.arc _ _ e _ hd _ (face_in ..)
      eq := fun x T y S e d hd => knob_ext fun n =>
        (display_face _ (T+d) n).symm.trans ((h.eq _ _ _ _ e _ hd _ (face_in ..)).trans
          (display_face ..))
      probe := fun _ _ _ hp => test_display.mp (h.probe _ _ _ hp)
    }
  · intro h
    exact {
      reg := fun i => by
        have g := ptr_tight.mono (s' := R.set i) (fun _ hu => hu.1)
        exact (h.reg i).comp (g.regularZ R.hw) (fun _ hu => ⟨hu.2, trivial⟩) (g.mapsTo R.hw)
      price := fun _ _ hu => h.price _ _ hu.2 _
      joint := h.joint.comp (.pair (.fst .id) (ptr_tight.lifts.comp (.snd .id)
        (fun _ g => subset_kThick g.1))) (fun _ g => g.2)
      yaw := fun i u hu => by
        simp only [yaw_display _ hu.1]
        exact (h.yaw _ _ hu.2 _).pair (.const (a i (u 0)).2)
      arc := fun x T e d hd _ _ => by
        simp only [display_tx]
        exact h.arc _ _ e _ hd _
      eq := fun x T y S e d hd _ _ => by
        simp only [display_tx, readK, h.eq _ _ _ _ e _ hd]
      probe := fun _ _ _ hp => test_display.mpr (h.probe _ _ _ hp)
    }

end Reel

/-! ## Differentiation of knobs -/

namespace Shelf

theorem point_dTime {a : Dials} {n : KS2} {D}
    (h : HasDifZ (fun t => Knob.point n (a t)) T 1 D) :
    Knob.point n (dTime a T) = D :=
  Prod.ext h.fst.difZ (Prod.ext h.snd.fst.difZ h.snd.snd.difZ)

theorem toSph_smul {r : K} (hr : 0 < r) (x : KV 3) :
    KSph.toSph (r • x) = KSph.toSph x := by
  by_cases e : x = 0
  · rw [e, smul_zero]
  apply Subtype.ext
  rw [KSph.val_toSph (smul_ne_zero hr.ne' e), KSph.val_toSph e, krad_smul,
      abs_of_pos hr, mul_inv_rev, mul_smul, inv_smul_smul₀ hr.ne']

theorem sp_axis (u) : ksp (axis u) =
    srad u • ksp (axis (ktx 0 (pointer u).1)) := by
  have g : srad u • (pointer u).1 = ksp u := by
    rw [srad_eq, pointer, KSph.krad_smul_toSph]
  funext i
  fin_cases i
  · change - (ksp u 1) = srad u * - ((pointer u).1 1)
    rw [mul_neg, ← g]
    rfl
  · exact (congrFun g 0).symm
  · exact (mul_zero _).symm

variable {u : KV 4}

theorem axis_line (hu : 0 < srad u) (a) (z : K) :
    display a (u + z • axis u) =
      readK a (u 0, KSph.toSph
        ((pointer u).1 + z • ksp (axis (ktx 0 (pointer u).1)))) := by
  have g : srad u • (pointer u).1 = ksp u := by
    rw [srad_eq, pointer, KSph.krad_smul_toSph]
  have e : axis u 0 = 0 := rfl
  rw [← toSph_smul hu, smul_add, g, smul_comm (srad u), ← sp_axis,
      display, pointer, ksp_add, ksp_smul, Pi.add_apply, Pi.smul_apply, e, smul_zero, add_zero]

theorem axis_pair (u) : axis u =
    axis u 1 • Pi.single 1 1 + axis u 2 • Pi.single 2 1 := by
  funext i
  fin_cases i <;> simp <;> rfl

variable [ArcTheory] {a : Dials}

theorem angular_display (hu : 0 < srad u) (h : HolAt (display a) u) :
    difZ (display a) u (axis u) = display (fun t => angular (a t)) u := by
  have g := h.hasDifZ (axis u)
  apply Prod.ext
  · rw [← g.fst.difZ, ← difZ_line]
    simp only [axis_line hu]
    exact difZ_line (f := fun x => (a (u 0)).1 (KSph.toSph x))
  · rw [← g.snd.difZ, ← difZ_line]
    simp only [axis_line hu]
    exact difZ_const (a (u 0)).2 _ _

theorem time_display (h : HolAt (display a) u) :
    kDderiv 0 (display a) u = display (dTime a) u := by
  symm
  apply point_dTime
  have e : ksp (Pi.single 0 1 : KV 4) = 0 := by
    funext i; fin_cases i <;> rfl
  have g (z : K) : display a (u + z • Pi.single 0 1) =
      Knob.point (pointer u) (a (u 0 + z • 1)) := by
    rw [display, pointer, ksp_add, ksp_smul, e, smul_zero, add_zero]
    rfl
  simpa only [HasDifZ, g] using! h.hasDifZ (Pi.single 0 1)

end Shelf

namespace Reel.F

variable [KGeom] [AxK.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory]
  [KSeeGeometry] [KShellTheory]
variable {X X' : Type} [Reps X X'] {R : Reel X} {b : Weight} {v : ℝ}
variable {a : X → Dials}

theorem time_impl (h : R.ScreenF b v a) :
    R.ScreenF b (v-R.w) (fun i => dTime (a i)) :=
  congr_impl (deriv_impl h 0) fun i _ hu => time_display ⟨_, (h.reg i).thick.hol _ hu⟩

theorem angular_impl (h : R.ScreenF b v a) :
    R.ScreenF b (v-R.w) (fun i t => angular (a i t)) := by
  have ax j : R.F .base 0 (fun _ u => axis u j) :=
    Full.base ((R.hall _).axial.apply j)
  have d j := (smul_impl (ax j) (deriv_impl h j)).mono (zero_add _).ge
  apply congr_impl (add_impl (d 1) (d 2))
  intro i u hu
  have g : HolAt (display (a i)) u := ⟨_, (h.reg i).thick.hol _ hu⟩
  have e := angular_display (floor_pos R.hw (srad_floor (halo_split.mp hu).1)) g
  rw [axis_pair, g.difZ_dir_add, g.difZ_dir_smul, g.difZ_dir_smul] at e
  exact e

end Reel.F

/-! ## Plain profiles -/

namespace Plain

variable (σ : Plain)

theorem leg_test {A : Type} [Arcs A] {f : K → K → A} :
    (∀ x T, (x, T) ∈ σ.reel.legs → ∀ d, High σ.reel.w d →
      Arc (fun z => f (x z) (T z+d))) ↔
    (∀ T, Arc (fun z => f z T)) ∧ ∀ z ∈ delta, ∀ T, Hol (f z) (disc 0 T) := by
  constructor
  · intro h
    refine ⟨fun T => ?_, fun z hz T a ha g => ?_⟩
    · simpa only [add_zero] using! h _ _ (σ.leg T) 0 .zero
    · simpa only [add_zero] using
        h (fun _ => z) a (.inr ⟨_, hz, rfl, ha, T, g⟩) 0 .zero
  · rintro ⟨h, g⟩ x T (⟨T, e⟩|⟨z, hz, e, ha, S, m⟩) d _
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact h _
    · change x = _ at e
      subst x
      exact g _ hz (S+d) (ha.add (.const d)) (fun _ hu => by
        rw [mem_disc, add_sub_add_right_eq_sub]
        exact m hu)

theorem sync_test {A : Type} {f : K → K → A} :
    (∀ z t y s, σ.reel.sync z t y s → ∀ d, High σ.reel.w d → f z (t+d) = f y (s+d)) ↔
    (∀ z ∈ delta, PerK σ.P (f z)) := by
  constructor
  · intro h z hz t j hj
    simpa only [add_zero] using (h _ t _ _ ⟨hz, rfl, j, hj, rfl⟩ 0 .zero).symm
  · rintro h z t y s ⟨hz, rfl, j, hj, rfl⟩ d _
    rw [add_right_comm t _ d, h _ hz _ j hj]

private theorem reg_void {U U' V V' : Type} [Reps U U'] [Reps V V']
    [Arcs U] [Arcs V] [KClose U] {f : U → V} {D}
    (h : ∀ x : U, x ∉ D) (a : V) : RegularZ w f D :=
  (RegularZ.const a).congr fun _ ⟨_, hx, _⟩ => (h _ hx).elim

theorem per_iff {A : Type} {f : KV 4 → A} {P} :
    PerF P f ↔ ∀ x ∈ annulus, PerK P (fun t => f (ktx t x)) := by
  constructor
  · intro h x hx t j hj
    simpa only [shiftT, ktx_zero, ksp_ktx] using h (ktx t x) (tx_cabin.mpr hx) j hj
  · intro h u hu j hj
    exact (h _ (sp_annulus hu) _ j hj).trans (congrArg f (ktx_ksp u))

variable [ArcTheory] {A A' : Type} [Reps A A'] [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable {b : Weight} {v : ℝ} {f : K → KV 4 → A} {a : K → Dials}

theorem bulk_iff_impl :
    σ.reel.F b v f ↔ PathF f ∧ ∀ z ∈ delta, σ.Bulk b v (f z) := by
  constructor
  · intro h
    have g x (hx : x ∈ annulus) :=
      (leg_test σ (f := fun z t => f z (ktx t x))).mp
        fun _ _ e _ hd => h.arc _ _ e _ hd _ (tx_cabin.mpr hx)
    refine ⟨fun u hu => ?_, fun z hz => ?_⟩
    · simpa only [ktx_ksp] using (g _ (sp_annulus hu)).1 (u 0)
    · exact {
        wide := {
          reg := (h.reg z).mono fun _ hu => ⟨hu, hz⟩
          per := per_iff.mpr fun x hx =>
            (sync_test σ (f := fun z t => f z (ktx t x))).mp
              (fun _ _ _ _ e _ hd => h.eq _ _ _ _ e _ hd _ (tx_cabin.mpr hx)) z hz
          scan := fun t _ hx => (g _ (tx_cabin.mp hx)).2 z hz t
        }
        cost := fun _ hu => h.price _ _ ⟨hu, hz⟩
        yaw := fun _ hu => h.yaw _ _ ⟨hu, hz⟩
        probe := fun _ hq => h.probe _ _ _ ⟨hz, rfl, hq⟩
      }
  · rintro ⟨p, h⟩
    exact {
      reg := fun z => by
        by_cases hz : z ∈ delta
        · exact (h z hz).wide.reg.mono fun _ hu => hu.1
        · exact reg_void (fun _ hu => hz hu.2) 0
      price := fun _ _ hu => (h _ hu.2).cost _ hu.1
      joint := (liftsOn_delta_prod p (fun _ hz => ⟨_, (h _ hz).cost⟩)
        (fun _ hz => (h _ hz).wide.reg.liftsOn)).mono (fun _ hu => ⟨hu.2, hu.1⟩)
      yaw := fun _ _ hu => (h _ hu.2).yaw _ hu.1
      arc := fun _ _ e _ hd x hx =>
        let g t := (tx_cabin (T := t)).mpr (tx_cabin.mp hx)
        (leg_test σ (f := fun z t => f z (ktx t x))).mpr
          ⟨fun _ => p _ (g _), fun _ hz t => (h _ hz).wide.scan t _ (g _)⟩ _ _ e _ hd
      eq := fun _ _ _ _ e _ hd x hx =>
        (sync_test σ (f := fun z t => f z (ktx t x))).mpr
          (fun _ hz => per_iff.mp (h _ hz).wide.per x (tx_cabin.mp hx)) _ _ _ _ e _ hd
      probe := by
        rintro _ _ _ ⟨hz, rfl, hq⟩
        exact (h _ hz).probe _ hq
    }

variable [KGeom] [AxK.Theory]

theorem dials_iff_impl :
    σ.reel.ScreenF b v a ↔ PathK a ∧ ∀ z ∈ delta, σ.DialsOK b v (a z) := by
  rw [Reel.screen_iff_impl]
  constructor
  · intro h
    have g n := (leg_test σ (f := fun z t => readK (a z) (t, n))).mp
      fun _ _ e _ hd => h.arc _ _ e _ hd n
    exact ⟨fun p => (g p.2).1 p.1, fun z hz => {
      wide := {
        reg := (h.reg z).mono fun _ _ => ⟨hz, trivial⟩
        per := σ.sync_test.mp h.eq z hz
        scan := fun t n => (g n).2 z hz t
      }
      cost := fun _ => h.price z _ hz _
      yaw := fun t => h.yaw z t hz
      probe := fun _ hq => h.probe _ _ _ ⟨hz, rfl, hq⟩
    }⟩
  · rintro ⟨p, h⟩
    exact {
      reg := fun z => by
        by_cases hz : z ∈ delta
        · exact (h z hz).wide.reg.mono (subset_univ _)
        · exact reg_void (fun _ hu => hz hu.1) 0
      price := fun _ _ hz _ => (h _ hz).cost _
      joint := (liftsOn_delta_prod (fun u _ => p u)
        (fun _ hz => ⟨_, fun _ _ => (h _ hz).cost _⟩)
        (fun _ hz => (h _ hz).wide.reg.liftsOn)).mono (fun _ hz => ⟨hz, trivial⟩)
      yaw := fun _ _ hz => (h _ hz).yaw _
      arc := fun _ _ e _ hd n =>
        (leg_test σ (f := fun z t => readK (a z) (t, n))).mpr
          ⟨fun _ => p _, fun _ hz t => (h _ hz).wide.scan t n⟩ _ _ e _ hd
      eq := σ.sync_test.mpr (fun _ hz => (h _ hz).wide.per)
      probe := by
        rintro _ _ _ ⟨hz, rfl, hq⟩
        exact (h _ hz).probe _ hq
    }

end Plain

namespace Reel.F

variable [KGeom] [AxK.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory]
  [KSeeGeometry] [KShellTheory]
variable {X X' : Type} [Reps X X'] {R : Reel X} {b : Weight} {v : ℝ}
variable {A A' : Type} [Reps A A'] [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

omit [AxK.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory] [KSeeGeometry]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A'] in
theorem path_through {f : K → X → KV 4 → A}
    (h : ∀ z ∈ delta, R.F b v (f z))
    (p : ∀ i u, u ∈ R.set i → Arc (fun z => f z i u)) :
    ∀ i u, u ∈ R.halo i → Arc (fun z => f z i u) := by
  intro i u hu
  rw [← ktx_ksp u] at hu ⊢
  obtain ⟨ht, hx⟩ := tx_halo.mp hu
  exact Sole.arc R.hw (fun _ hz => (h _ hz).sole ht)
    (fun _ hy => p _ _ (tx_set.mpr ⟨ht, hy⟩)) hx

theorem diff {f : K → X → KV 4 → A}
    (h : ∀ z ∈ delta, R.F b v (f z))
    (p : ∀ i u, u ∈ R.set i → Arc (fun z => f z i u)) :
    R.F b v (fun i u => difZ (fun z => f z i u) 0 1) := by
  apply Full.toF
  · exact Cell.diff (fun _ hu => path_through h p _ _ (mem_room.mp hu))
      (fun _ hz => (h _ hz).full)
  rintro rfl i P q hp x hx
  have hy : x ∈ ringHalo R.w := subset_kThick (tx_cabin.mp hx)
  exact hollow_diff (fun _ => p _ _ (tx_set.mpr ⟨R.probe_era hp _, tx_cabin.mp hx⟩))
    (fun _ hz => (h _ hz).full.lifts_time hp hy)
    (fun _ hz => (h _ hz).probe _ _ _ hp _ hx)

end Reel.F

namespace Plain

variable [KGeom] [AxK.Theory] [GenericTheory] [IntegrationTheory] [ArcTheory]
  [KSeeGeometry] [KShellTheory]
variable {A A' : Type} [Reps A A'] [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']
variable (σ : Plain) {b : Weight} {v : ℝ} {f : K → KV 4 → A} {a : K → Dials}

theorem diff_bulk (h : σ.reel.F b v f) : σ.reel.F b v (fun _ => varF f) :=
  let ⟨p, g⟩ := σ.bulk_iff_impl.mp h
  Reel.F.diff
    (f := fun z _ => f z)
    (fun z hz => σ.bulk_iff_impl.mpr ⟨fun _ _ => Arc.const _, fun _ _ => g z hz⟩)
    (fun _ _ hu => p _ hu.1)

theorem var_bulk_impl (h : σ.reel.F b v f) : σ.Bulk b v (varF f) :=
  (σ.bulk_iff_impl.mp (σ.diff_bulk h)).2 0 zero_mem_delta

theorem var_dials_impl (h : σ.reel.ScreenF b v a) : σ.DialsOK b v (varK a) := by
  have g : σ.reel.ScreenF b v (fun _ => varK a) :=
    Reel.F.congr_impl (σ.diff_bulk h) fun _ u _ =>
      (point_dTime (((σ.dials_iff_impl.mp h).1 (u 0, pointer u)).hasDifZ zero_mem_delta 1)).symm
  exact (σ.dials_iff_impl.mp g).2 0 zero_mem_delta

end Plain

/-! ## Automatic yaw -/

namespace Shelf

variable [AxK.Theory] [ArcTheory]

theorem spin_high (hw : 0 ≤ w) (hx : Price 0 x) {φ : K} (g : φ ∈ disc w 0) :
    High w (spin φ x - x) := by
  have h : Hol (fun θ => spin θ x) (disc 0 0) := fun _ ha => arc_spin ha (.const _)
  simpa only [zero_add, sub_zero, spin_zero] using h.high_sub_disc
    (fun _ _ => (price_rot _ (Price.zero.ktx hx)).ksp)
    (disc_anti hw g) mem_disc_self (mem_disc.mp g)

variable [KGeom]

theorem yaw_reg {A A' : Type} [Arcs A] [Reps A A'] {f : KV 4 → A}
    (h : RegularZ w f cabin) (hw : 0 ≤ w) : YawF w f := by
  intro u hu a ha g
  rw [← ktx_ksp u] at hu ⊢
  apply h.hol _ hu
    (hol_rot 0 (ha.pair (.const _)) (fun _ hz => ⟨disc_anti hw (g hz), trivial⟩))
  intro z hz
  change High w (rot (a z) (ktx (u 0) (ksp u)) - _)
  rw [rot_tx, ← ktx_sub, sub_self]
  exact High.ktx .zero (spin_high hw (space_exact hw (subset_kThick (tx_cabin.mp hu))).price (g hz))

theorem yaw_screen {P a} (h : WideK P w a) (hw : 0 ≤ w) : YawK w a := by
  have s : RegularZ w (display a) cabin :=
    h.reg.comp (ptr_tight.regularZ hw) (mapsTo_univ ..) (ptr_tight.mapsTo hw)
  intro T n
  have g := yaw_reg s hw _ (face_in T n)
  simp only [yaw_face] at g
  exact g.fst

end Shelf

/-! ## Period cells -/

namespace Shelf

variable {P : K}

theorem wind (hP : 0 < P) (T : K) :
    ∃ t ∈ Icc 0 P, ∃ j, IntK j ∧ T = t + P*j := by
  obtain ⟨j, hj, h, g⟩ := IntK.exists_floor (T/P)
  refine ⟨_, ⟨sub_nonneg.mpr ((le_div_iff₀' hP).mp h), ?_⟩, _, hj, (sub_add_cancel ..).symm⟩
  simpa only [sub_le_iff_le_add', mul_add, mul_one] using (div_le_iff₀' hP).mp g.le

variable [GenericTheory]

theorem compact_annulus : CompactZ annulus := by
  have e : (fun p : K × KS2 => p.1 • p.2.1) '' (Icc 3 4 ×ˢ univ) = annulus := by
    apply Subset.antisymm
    · rintro _ ⟨⟨r, n⟩, ⟨hr, _⟩, rfl⟩
      change krad (r • n.1) ∈ Icc 3 4
      rw [krad_ray (le_trans (by norm_num) hr.1)]
      exact hr
    · exact fun _ h => ⟨(_, _), ⟨h, trivial⟩, KSph.krad_smul_toSph _⟩
  rw [← e]
  exact ((KModel.compactZ_Icc ..).prod (compactZ_ksph _)).image
    ((LiftsOn.id.fst).smul LiftsOn.id.snd.ksph_val)

theorem cost_screen {a} (h : NeatK P a) (hP : 0 < P) : ∃ v, CostK v a := by
  obtain ⟨v, g⟩ := ((KModel.compactZ_Icc 0 P).prod (compactZ_ksph _)).exists_price_image
    (h.smooth.liftsOn.mono (subset_univ _))
  refine ⟨v, ?_⟩
  rintro ⟨T, n⟩
  obtain ⟨t, ht, j, hj, rfl⟩ := wind hP T
  simp only [readK, h.per _ j hj]
  exact g (t, n) ⟨ht, trivial⟩

variable {A A' : Type} [Reps A A'] [AddCommGroup A] [Module K A]
  [Prices A] [Arcs A] [Cart A] [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

theorem cost_room {f : KV 4 → A} (h : NeatF P f) (hP : 0 < P) : ∃ v, CostF v f := by
  obtain ⟨v, g⟩ := ((KModel.compactZ_Icc 0 P).prod compact_annulus).exists_price_image
    (h.smooth.liftsOn.comp (lifts_tx (.fst .id) (.snd .id))
      (fun _ h => tx_cabin.mpr h.2))
  refine ⟨v, fun u hu => ?_⟩
  obtain ⟨t, ht, j, hj, e⟩ := wind hP (u 0)
  have hx := sp_annulus hu
  have s := Plain.per_iff.mp h.per _ hx t j hj
  rw [← ktx_ksp u, e]
  dsimp only at s
  exact s.symm ▸ g (t, ksp u) ⟨ht, hx⟩

end Shelf
end Kiosk

open Kiosk Kiosk.Reel.F

theorem makeWidthTheory [KmanTheory] [AxK.Theory] [GenericTheory]
    [IntegrationTheory] [ArcTheory] [ElemTheory] [KBridgeTheory] [KShellTheory] :
    WidthTheory where
  coord_iff := coord_iff_impl
  congr := congr_impl
  through := through_impl
  zero := zero_impl
  const := const_impl
  add := add_impl
  neg := neg_impl
  smul := smul_impl
  smul' := smul'_impl
  inv := inv_impl
  sqrt := sqrt_impl
  rt := rt_impl
  smoothTransition := smoothTransition_impl
  deriv := deriv_impl
  trace_face := trace_face_impl
  face_fixed := face_fixed_impl
  mean_face := mean_face_impl
  space_part := Reel.Full.base (Hall.space _)
  radius := Reel.Full.base (Hall.radius _)
  direction := Reel.Full.base (Hall.direction _)
  radial_form := Reel.Full.base (Hall.radial _)
  axial := Reel.Full.base (Hall.axial _)
  time_knob := time_impl
  angular_knob := angular_impl
  screen_iff := Reel.screen_iff_impl
  bulk_iff σ := σ.bulk_iff_impl
  dials_iff σ := σ.dials_iff_impl
  var_bulk σ := σ.var_bulk_impl
  var_dials := Plain.var_dials_impl
  yaw_bulk := fun h => Shelf.yaw_reg h.reg
  yaw_dials := Shelf.yaw_screen
  cost_bulk := Shelf.cost_room
  cost_dials := Shelf.cost_screen
  halo_iff := Reel.halo_split
  face_mem := face_in
  pointer_face := ptr_face

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.makeWidthTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
