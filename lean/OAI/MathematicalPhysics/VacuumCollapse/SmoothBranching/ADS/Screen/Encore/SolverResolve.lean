module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore.SolverStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.SolverPress

/-!
# The nonlinear solve and linear servo

ADS qscreen and qpre. Both using the `Strides` property.

* Dense: closure under limits (with a fixed heat).
* Resolve: nonlinear iteration.
* Variation: arc families; use also to override a nonlinear solve
  with its initial guess where this already solves exactly.
* Voice: linear iteration, given a linear step lemma.
* Servo: linearize the nonlinear step and obtain the forced solution.

# Closure for linear conditions and field families

Limit lemmas for the Newton iteration and its linear version.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo Kin Hear Band
open scoped Matrix
variable [Request] [Design] [Block] [Loom]

/- Internal file of the solver; use uniform contract contexts. -/

set_option linter.unusedSectionVars false

open scoped ZoomCalc.KGrow

open Kiosk

variable {X Rx : Type} [Reps X Rx]

-- For arithmetic on scores (nested products)

set_option synthInstance.maxSize 256

section Dense

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable [WinderTheory] [BraceTheory] [LinearTheory] [WidthTheory]
  [BellTheory] [ArcTheory] [KmanTheory] [Neck.ExpansionTheory]
variable [PaletteTheory] [Cal.ZoomTheory] [Collar.Theory]
variable [Feedback] [RelayTheory] [CollarTheory]

namespace Room

variable {R : Room X} {j j' v w : ℝ} {a b : Songbook X} {p : X → WallTen} {x : X}

/-! ## Through prices -/

def Through (R : Room X) (v : ℝ) (g : X → LabTen) : Prop :=
  ∀ x ∈ R.F.dom, ∀ θ, ∀ y ∈ R.thru ftn, Price v (g x θ y)

variable {g h : X → LabTen}

theorem Through.all (ht : R.Through v g) : R.All v g :=
  fun x hx θ y hy => ht x hx θ y (HearWork.field_thru (R.range x) ftn hy)

theorem Through.mono (ht : R.Through v g) (hw : w ≤ v) : R.Through w g :=
  fun x hx θ y hy => (ht x hx θ y hy).mono hw

theorem through (hj : Heat j) (hg : R.Full j v g) (hc : R.All w g) : R.Through w g :=
  fun _ hx => ((hg.reprice (R.scope hj) full hc).eval (R.scope hj) full _ hx).price_thru
    (R.hall hj hx).valid full

theorem full_approx (hj : Heat j)
    (approx : ∀ w, ∃ h, R.Full j v h ∧ R.Through w (g - h)) :
    R.Full j v g :=
  Scope.FieldOK.approx (R.scope hj) full fun w =>
    let ⟨_, hh, he⟩ := approx w
    ⟨_, hh, fun _ hx θ _ hy => (he _ hx θ _ hy).sub_symm⟩

/-! ## Coefficient prices -/

theorem wall_smooth (hj : Heat j) (hg : R.Lyric ftn j 0 v g)
    (hx : x ∈ R.F.dom) : SmoothT (g x) (shell 1 1) :=
  ((R.tones hj).output hg (.inl ⟨rfl, rfl⟩) x hx).toSmoothT.mono
    (fun _ hy => ⟨le_trans (by unfold gate; kgrow []) hy.1, hy.2⟩)

theorem coeff (hj : Heat j) (hg : R.Lyric ftn j 0 v g)
    (hc : R.Out w g) (hx : x ∈ R.F.dom) (n : ℕ) :
    Price (w - 2 * n * R.k) (coef n (g x)) := by
  let T := R.tones hj
  rw [← T.coef_paint g x hx n]
  exact Plan.Bulk.coef_price ((T.paint_lyric hg (by decide)).1.bulk.bulk x hx)
    ((R.scope hj).hot.plan x hx)
    (T.paint_price (fun _ ha θ _ hy hX => hc _ ha θ _ (R.half hj ha hy.2.2 hX)) x hx) n

theorem coeff_sub (hj : Heat j) (hg : R.Lyric ftn j 0 v g) (hh : R.Lyric ftn j 0 v h)
    (hc : R.Out w (g - h)) (hx : x ∈ R.F.dom) (n : ℕ) :
    Price (w - 2 * n * R.k) (coef n (g x) - coef n (h x)) := by
  rw [← (coef_linear n).sub (wall_smooth hj hg hx) (wall_smooth hj hh hx)]
  exact coeff hj ((R.tones hj).sub_lyric hg hh) hc hx n

theorem drive_price (hj : Heat j) (hg : R.Lyric ftn j 0 v g)
    (hc : R.Out w g) (hx : x ∈ R.F.dom) :
    Price w (R.dDrive g x) := by
  have ht : Price w (coef 0 (g x)) := by simpa using coeff hj hg hc hx 0
  intro θ y
  have q := (Echo.Trim.wCo_crate ((R.ref.fast x hx).high R.rich_pos) y.2).inv.price
  change Price w ((wCo (R.σ x) y.2)⁻¹ᵀ * coef 0 (g x) θ y * (wCo (R.σ x) y.2)⁻¹)
  have hc : Price w (coef 0 (g x) θ y) := ht θ y
  zprice [q, hc]

theorem dDrive_diff (hj : Heat j) (hg : R.Lyric ftn j 0 v g) (hh : R.Lyric ftn j 0 v h)
    (hc : R.Out w (g - h)) (hx : x ∈ R.F.dom) :
    Price w (R.dDrive g x - R.dDrive h x) := by
  have t := drive_price hj ((R.tones hj).sub_lyric hg hh) hc hx
  simp only [Scope.dDrive, Pi.sub_apply, dDrive_sub] at t ⊢
  exact t

/-! ## Closed constraints -/

theorem symm_closed {n} {A : KMat n n}
    (h : ∀ v, ∃ B, B.IsSymm ∧ Price v (A - B)) : A.IsSymm := by
  apply eq_of_price
  intro v
  obtain ⟨B, e, hd⟩ := h v
  have hm : Price v (Aᵀ - Bᵀ) := fun i j => hd j i
  rw [e.eq] at hm
  exact hm.sub_trans hd.sub_symm

theorem null_closed {n} {A : KMat n n} {z : KV n}
    (h : ∀ v, ∃ B, B *ᵥ z = 0 ∧ Price v (A - B)) : A *ᵥ z = 0 := by
  obtain ⟨w, hw⟩ := exists_price z
  apply zero_of_price
  intro v
  obtain ⟨B, hB, hd⟩ := h (v - w)
  simpa only [Matrix.sub_mulVec, hB, sub_zero, sub_add_cancel] using hd.mulVec hw

theorem trace_closed {n} {A : KMat n n}
    (h : ∀ v, ∃ B, B.trace = 0 ∧ Price v (A - B)) : A.trace = 0 := by
  apply zero_of_price
  intro v
  obtain ⟨B, hB, hd⟩ := h v
  rw [← sub_zero A.trace, ← hB, ← Matrix.trace_sub]
  exact Price.sum (fun i _ => hd i i)

theorem atf_closed {p}
    (h : ∀ v, ∃ q, ATFW q ∧ Price v (p - q)) : ATFW p :=
  fun θ y =>
    ⟨symm_closed (fun v => let ⟨_, a, b⟩ := h v; ⟨_, (a θ y).1, b θ y⟩),
     null_closed (fun v => let ⟨_, a, b⟩ := h v; ⟨_, (a θ y).2.1, b θ y⟩),
     trace_closed (fun v => let ⟨_, a, b⟩ := h v; ⟨_, (a θ y).2.2, b θ y⟩)⟩

theorem odd_closed {p : WallTen}
    (h : ∀ v, ∃ q, OddW q ∧ Price v (p - q)) : OddW p := by
  intro θ t n
  apply eq_of_price
  intro v
  obtain ⟨q, hq, hd⟩ := h v
  have k : Price v (p θ (t + K.pi, n) - q θ (t + K.pi, n)) := hd θ _
  refine k.sub_trans ?_
  rw [hq, neg_sub_neg]
  exact hd θ _

/-- Closed family arithmetic for linear constraints. -/
theorem lyric_of_approx (hg : R.Full j v g)
    (approx : ∀ p, ∃ w h, R.Lyric ftn j 0 w h ∧ R.All p (g - h)) :
    R.Lyric ftn j 0 v g where
  field := by rw [pitch_zero]; exact hg
  symm x hx θ y hy :=
    symm_closed (fun p => let ⟨_, _, h, e⟩ := approx p; ⟨_, h.symm x hx θ y hy, e x hx θ y hy⟩)

  invt x hx := by
    rw [invt_iff]
    have hm : Price 0 mirDisk := by
      intro i k
      by_cases e : i = k
      · subst k
        fin_cases i
        · exact Price.one
        all_goals exact Price.one.neg
      rw [mirDisk, Matrix.diagonal_apply_ne _ e]
      exact Price.zero
    intro θ y hy
    apply eq_of_price
    intro p
    obtain ⟨_, h, hh, d⟩ := approx p
    have t : Price p (g x θ (parity y) - h x θ (parity y)) := d x hx θ _ (parity_field hy)
    refine t.sub_trans ?_
    rw [invt_iff.mp (hh.invt x hx) θ y hy, ← map_sub]
    exact wrap_price hm (d x hx θ y hy).sub_symm

theorem line_of_approx (hj : Heat j) (hg : R.Full j v g)
    (approx : ∀ p, ∃ w h, R.Line ftn j 0 w h ∧ R.All p (g - h)) :
    R.Line ftn j 0 v g := by
  have ly := lyric_of_approx hg (fun p =>
    let ⟨_, _, h, d⟩ := approx p; ⟨_, _, h.toLyric, d⟩)
  have hz {x} (hx : x ∈ R.F.dom) (p) :
      ∃ q, ATFW q ∧ OddW q ∧ Price p (R.dDrive g x - q) := by
    obtain ⟨w, h, l, d⟩ := approx p
    exact ⟨_, l.atf x hx, l.odd x hx, dDrive_diff hj
      (ly.mono (min_le_left v w)) (l.toLyric.mono (min_le_right _ _)) d.out hx⟩
  refine ⟨ly, ?_, ?_, ?_, ?_⟩

  · intro x hx θ y hy hc
    exact null_closed fun p =>
      let ⟨_, _, h, d⟩ := approx p; ⟨_, h.radial x hx θ y hy hc, d x hx θ y hy⟩
  · intro x hx
    apply zero_of_price
    intro p
    obtain ⟨w, h, l, d⟩ := approx (p + 2 * R.k)
    have k := coeff_sub hj (ly.mono (min_le_left v w))
      (l.toLyric.mono (min_le_right _ _)) d.out hx 1
    simpa only [Nat.cast_one, mul_one, add_sub_cancel_right, l.coef1 x hx, sub_zero] using k
  · exact fun _ hx => atf_closed (fun p => let ⟨_, h, _, d⟩ := hz hx p; ⟨_, h, d⟩)
  · exact fun _ hx => odd_closed (fun p => let ⟨_, _, h, d⟩ := hz hx p; ⟨_, h, d⟩)

theorem line_limit (hj : Heat j)
    (approx : ∀ p, ∃ h, R.Line ftn j 0 v h ∧ R.Through p (g - h)) :
    R.Line ftn j 0 v g :=
  line_of_approx hj
    (full_approx hj fun p => let ⟨_, h, d⟩ := approx p; ⟨_, h.field_zero, d⟩)
    (fun p => let ⟨_, h, d⟩ := approx p; ⟨_, _, h, d.all⟩)

/-! ## Clean at the limit -/

theorem snap_eq {s : Strip} {k : ℝ} {σ : Speed} {g : LabTen}
    (hs : s.OK k) (h : FitG σ gate g)
    (e : coef 2 (Echo.snap s σ g) = coef 2 g)
    (d : coef 3 (Echo.snap s σ g) = coef 3 g) :
    Echo.snap s σ g = g := by
  have c := coef_imprint hs h.radii.2.le h.toSmoothT (fix2 σ.ν g) (fix3 σ.ν g)
  have a : fix2 σ.ν g = 0 := by
    simpa using (c 2).symm.trans e
  have b : fix3 σ.ν g = 0 := by
    simpa using (c 3).symm.trans d
  rw [Echo.snap, a, b, lay_zero, lay_zero, add_zero, add_zero]

theorem clean_limit (ha : R.Outfit j a) (hj : j < 15)
    (approx : ∀ p, ∃ b, R.State j b ∧ R.All p (bookG a - bookG b)) :
    R.OnTune (bookG a) := by
  let f := R.snap (bookG a)
  obtain ⟨l, c, _⟩ := ha.tones.snap ha.song R.toll_le
  have ly : R.Lyric ftn j 0 0 f := ha.tones.song_lyric l
  have diff := (ha.tones.sub_lyric ly ha.lyric).field_zero
  have d (p) : R.All p (f - bookG a) := by
    obtain ⟨b, hb, k⟩ := approx (p + R.bend)
    intro x hx
    refine ((ha.seat hx).test_hot (diff.eval ha.scope full x hx)
      R.valid.heat hj ?_ ?_).price
    · intro θ y hy hX
      have hk := (R.tones R.valid.heat).snap_lip
        (ha.reheat R.valid.heat hj.le).tollSong (hb.reheat R.valid.heat hj.le).tollSong k.out.half
      have hg := hk.1 x hx θ y ((R.seat hx).out hy) hX
      have hs : R.snap (bookG b) x = bookG b x := snap_clean _ _ (hb.tuned x hx)
      rw [Pi.sub_apply, hs, Pi.sub_apply, Pi.sub_apply, add_sub_cancel_right] at hg
      exact hg.sub_trans ((k.out x hx θ y hy).mono (by price [R.dollars])).sub_symm
    · intro y hy
      apply ((R.seat hx).lab_price hy).mp
      dsimp only [f]
      rw [Pi.sub_apply, fromLab_sub, Pi.sub_apply, inner_snap hx hy, sub_self]
      exact .zero

  intro x hx
  have hcoef (n : ℕ) : coef n (f x) = coef n (bookG a x) :=
    eq_of_price fun p =>
      (coeff_sub ha.heat ly ha.lyric (d (p + 2 * n * R.k)).out hx n).mono (by price [])
  have e : f x = bookG a x := snap_eq (R.valid.family.plan x hx).strip
    (ha.fit hx) (hcoef _) (hcoef _)
  rw [← e]
  exact c x hx

/-! ## Bells and dials -/

theorem even_limit {f}
    (approx : ∀ p, ∃ g, EvenK g ∧ Price p (f - g)) : EvenK f := by
  intro t n
  apply eq_of_price
  intro p
  obtain ⟨g, hg, d⟩ := approx p
  have k : Price p ((f t).1 (-n) - (g t).1 (-n)) := (d t).fst (-n)
  refine k.sub_trans ?_
  rw [hg t n]
  exact Price.sub_symm ((d t).fst n)

variable {α : X → K → KV 2}

theorem bell_limit
    (approx : ∀ p, ∃ g, R.Bell v g ∧ ∀ x ∈ R.F.dom, Price p (α x - g x)) :
    R.Bell v α where
  rings := Rings.limit R.valid.family fun p =>
    let ⟨_, h, d⟩ := approx p; ⟨_, h.rings, fun x hx t => (d x hx t).sub_symm⟩
  agree e := eq_of_price fun p =>
    let ⟨_, h, d⟩ := approx p
    (d _ (R.valid.sync e).left).sub_trans (by
      rw [h.agree e]
      exact (d _ (R.valid.sync e).right).sub_symm)

theorem cross_diff {x y} (h : Price w (x - y)) : Price w (cross x - cross y) := by
  intro i
  fin_cases i
  · change Price _ (-x 1 - -y 1)
    rw [neg_sub_neg]
    exact (h 1).sub_symm
  exact h 0

theorem rate_diff (ha : R.Bell 0 (tilt a)) (hb : R.Bell 0 (tilt b))
    (p : ℝ) (d : ∀ x ∈ R.F.dom, Price (p + 2 * R.k) (tilt a x - tilt b x))
    (hx : x ∈ R.F.dom) :
    Price p (R.rate a x - R.rate b x) := by
  have h := ((ha.rings.sub hb.rings).reprice d).dif R.valid.family
  intro t
  rw [Pi.sub_apply, rate, rate, rate_eq, rate_eq, add_sub_add_comm, ← smul_sub]
  refine Price.add ?_ ?_
  · rw [← (bell_hol ha hx t).difZ_sub (bell_hol hb hx t) 1]
    exact ((h.bell x hx).price t).mono (by price [])
  · exact ((R.rate_price hx).smul (cross_diff (d x hx t))).mono (by price [R.dollars])

/-! ## State closure -/

/-- Similar to Osc, but estimates through the field width; same price for all. -/
structure Close (R : Room X) (v : ℝ) (a b : Songbook X) : Prop where
  field : R.Through v (bookG a - bookG b)
  tilt : ∀ x ∈ R.F.dom, Price v (tilt a x - tilt b x)
  knob : ∀ x ∈ R.F.dom, Price v (knob a x - knob b x)

theorem Close.mono (h : R.Close v a b) (hw : w ≤ v) : R.Close w a b :=
  ⟨h.field.mono hw, fun x hx => (h.tilt x hx).mono hw, fun x hx => (h.knob x hx).mono hw⟩

theorem Close.local_cost (h : R.Close v a b) (hx : x ∈ R.F.dom) :
    Cost v (R.localPair a x - R.localPair b x) :=
  cost_pair h.field.all hx (h.knob _ hx)

theorem Osc.close (h : R.Osc v a b) (ha : R.State j a) (hb : R.State j b) :
    R.Close (baseCost v) a b :=
  ⟨through ha.heat (ha.field.sub hb.field ha.scope full) h.field, h.tilt, h.knob⟩

theorem Close.osc (h : R.Close v a b) (ha : R.State j a) (hb : R.State j b) :
    R.Osc v a b where
  field := h.field.all.mono (by price [])
  out := h.field.all.out.mono (by price [R.dollars])
  tilt x hx := (h.tilt x hx).mono (by price [])
  knob x hx := (h.knob x hx).mono (by price [])
  drive x hx := by
    have k := drive_price ha.heat (ha.tones.sub_lyric ha.lyric hb.lyric) h.field.all.out hx
    simp only [Scope.drive, drive_sub, Scope.dDrive, Pi.sub_apply] at k ⊢
    exact k.mono (by price [R.dollars])

theorem bands_of_close (ha : R.Bell 0 (tilt a)) (hb : R.Outfit j b)
    (h : R.Close (3 * life) a b) (hx : x ∈ R.F.dom) :
    Bands R.q R.D (R.G x) (R.b x) (a x) := by
  have ht (t) : Price (life - lumen - margin R.D) (tilt a x t) := by
    simpa only [Pi.sub_apply, sub_add_cancel] using
      ((h.tilt x hx t).mono (by price [R.dollars])).add
        (show Price _ (tilt b x t) from (hb.bands x hx).tilt t)
  have angle : Angle (R.range x) (tilt a x) :=
    ⟨ha.rings.bell x hx, fun t => (ht t).mono (by price [R.dollars])⟩
  have hr := rate_diff ha hb.angle (life - margin R.D)
    (fun _ hy => (h.tilt _ hy).mono (by price [R.dollars])) hx
  refine ⟨(hb.bands x hx).lap, ht, ?_, ?_, ?_, ?_⟩
  · have hb' : Price (life - margin R.D) (R.rate b x) := (hb.bands x hx).rate
    have e := hr.add hb'
    rw [sub_add_cancel] at e
    exact e
  · intro t n
    let d := (t, n)
    have g : Price R.bottom (readK (knob a x) d - readK (knob b x) d) :=
      costK_iff.mpr ((h.knob x hx).mono (by price [R.dollars])) d
    have k : Price R.bottom (readK (knob b x) d - readK (R.b x).setting d) :=
      (hb.bands x hx).knob t n
    exact g.sub_trans k

  · intro y hy
    have e := (R.band hb.heat hx).model_lip (hb.angleAt hx) angle (h.tilt x hx) y hy
    exact ((h.field.all.inner_sub hx y hy).mono (by price [R.dollars])).sub_trans
      (((hb.bands x hx).inner y hy).sub_trans (e.sub_symm.mono (by price [R.dollars])))
  · exact fun θ y hy => ((h.field.all.out x hx θ y hy).mono (by price [R.dollars])).sub_trans
      ((hb.bands x hx).outer θ y hy)

theorem state_limit (hj : j < 15) (approx : ∀ p, ∃ b, R.State j b ∧ R.Close p a b) :
    R.State j a := by
  obtain ⟨_, hb, d⟩ := approx (3 * life)
  have ht : R.Bell 0 (tilt a) := bell_limit (fun t =>
    let ⟨_, h, e⟩ := approx t; ⟨_, h.angle, e.tilt⟩)
  have raw : R.Outfit j a :=
    { heat := hb.heat
      angle := ht
      bands := fun _ hx => bands_of_close ht hb.toOutfit d hx
      line := line_limit hb.heat (fun t =>
        let ⟨_, h, e⟩ := approx t; ⟨_, h.line, by rw [sub_sub_sub_cancel_right]; exact e.field⟩)
      knows := Scope.Knows.approx R.valid (fun t =>
        let ⟨_, h, e⟩ := approx t; ⟨_, h.knows, fun x hx => (e.knob x hx).sub_symm⟩)
      even := fun x hx => even_limit (fun t =>
        let ⟨_, h, e⟩ := approx t; ⟨_, h.even x hx, e.knob x hx⟩)
      beat := bell_limit (fun t =>
        let ⟨_, h, e⟩ := approx (t + 2 * R.k)
        ⟨_, h.beat, fun _ => rate_diff ht h.angle t e.tilt⟩) }

  refine ⟨raw, clean_limit raw hj (fun t =>
    let ⟨_, h, e⟩ := approx t; ⟨_, h, e.field.all⟩), ?_, ?_⟩
  · exact fun _ hx => Coda.fits_closed R.worthy.toShape Coda.cycle_pos (raw.reliable hx) (fun t =>
      let ⟨_, h, e⟩ := approx t; ⟨_, h.reliable hx, e.local_cost hx, h.fits _ hx⟩)
  · obtain ⟨_, h, e⟩ := approx postage
    exact fun _ hx => stable h raw hx (fun _ => e.local_cost hx)

/-! ## Continuity of residuals -/

theorem bare_lip (ha : R.State j a) (hb : R.State j b) (h : R.Close v a b)
    (hv : 0 ≤ v) (hx : x ∈ R.F.dom) :
    R.Audible x (v - life) (R.bare a x - R.bare b x) := by
  obtain ⟨-, d, k⟩ := (R.tones R.valid.heat).snap_lip
    (ha.reheat R.valid.heat ha.heat.2).tollSong
    (hb.reheat R.valid.heat ha.heat.2).tollSong h.field.all.out.half
  have ea : R.snap (bookG a) x = bookG a x := snap_clean _ _ (ha.tuned x hx)
  have eb : R.snap (bookG b) x = bookG b x := snap_clean _ _ (hb.tuned x hx)
  constructor
  · rw [Prod.fst_sub, Prod.fst_sub, fromLoad_sub]
    have g := (hb.wave hx).lip (ha.well hx) hv (h.field.all.inner_sub hx) (R.σ x).ν
    intro y hy
    exact (g y hy).mono (by price [R.dollars])
  · intro θ y hy
    have g := d x hx θ y hy.1 hy.2
    simp only [Pi.sub_apply, Scope.res, ea, eb] at g
    exact g.mono (by price [R.dollars])
  · exact (costK_iff.mp (Coda.brace_lip R.braceOps (ha.reliable hx) (hb.reliable hx)
      (h.local_cost hx)).screen).mono (by price [R.cash])
  · have g := k x hx
    simp only [Scope.mom, ea, eb] at g
    exact g.mono (by price [R.dollars])

theorem score_lip (hj : j < 15) (hp : R.Hymn 0 p)
    (ha : R.State j a) (hb : R.State j b)
    (d : R.Close (max v postage + 2 * life) a b) :
    R.Score j v (R.residual a p - R.residual b p) := by
  let e := max v postage + 2 * life - life
  have hw : v ≤ e - 2 * R.D := by dsimp [e]; price [R.dollars, le_max_left v postage]
  refine (((ha.score hp).sub (hb.score hp)).test hj ?_).mono hw
  intro x hx
  have hg : postage ≤ max v postage + 2 * life := by price [le_max_right v postage]
  have h : R.Audible x e (R.bare a x - R.bare b x - 0) := by
    rw [sub_zero]
    exact bare_lip ha hb d (by price [hg]) hx
  have r := audible hb ha hx (fun _ => hg) (d.local_cost hx) (by dsimp [e]; price []) h p
  rw [sub_zero] at r
  exact r

theorem solves_limit (hj : j < 15) (hp : R.Hymn 0 p)
    (approx : ∀ w, ∃ b, R.State j b ∧ R.Close w a b ∧ R.Score j w (R.residual b p)) :
    R.State j a ∧ R.Solves a p := by
  have ha := state_limit hj fun w => let ⟨_, h, c, _⟩ := approx w; ⟨_, h, c⟩
  refine ⟨ha, solves (j := j) (fun w => ?_)⟩
  obtain ⟨b, hb, d, t⟩ := approx (max w postage + 2 * life)
  simpa only [sub_add_cancel] using (score_lip hj hp ha hb d).add
    (t.mono (by price [le_max_left w postage]))

end Room

end Dense

/-!
# Solving away a full residual

Newton-style iteration: in fact here we arrange only a fixed gain
per step. Higher precision than that of the initial state is permitted
e.g. on a rerun. We pay heat at each step (two-band palette matching);
the heat increments may be arbitrarily small.
-/

section Resolve

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable [WinderTheory] [BraceTheory] [LinearTheory] [WidthTheory]
  [BellTheory] [ArcTheory] [KmanTheory] [Neck.ExpansionTheory]
variable [PaletteTheory] [Cal.ZoomTheory] [Collar.Theory]
variable [Feedback] [RelayTheory] [CollarTheory]

/-! ## Iteration helpers -/

def grow (v : ℝ) (n : ℕ) := v + n * gain

theorem gain_pos : 0 < gain := by price []

theorem grow_zero (v) : grow v 0 = v := by simp [grow]
theorem grow_succ (v n) : grow v (n + 1) = grow v n + gain := by
  simp [grow, add_mul, add_assoc]

theorem grow_mono (v) : Monotone (grow v) := by
  intro m n h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) gain_pos.le)

theorem le_grow (v n) : v ≤ grow v n :=
  (grow_zero v).symm.le.trans (grow_mono v (Nat.zero_le n))

theorem grow_past (v w) : ∃ n, w ≤ grow v n :=
  let ⟨n, h⟩ := exists_nat_ge ((w - v) / gain)
  ⟨n, sub_le_iff_le_add'.mp ((div_le_iff₀ gain_pos).mp h)⟩

def hotter (j j' : ℝ) : ℕ → ℝ
 | 0 => j
 | n + 1 => (hotter j j' n + j') / 2

variable {j j' : ℝ}

theorem hotter_lt (h : j < j') : ∀ n, hotter j j' n < j'
 | 0 => h
 | n + 1 => by rw [hotter]; linarith only [hotter_lt h n]

theorem hotter_succ (h : j < j') (n) : hotter j j' n < hotter j j' (n + 1) := by
  rw [hotter]
  linarith only [hotter_lt h n]

section
variable {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
variable {f : ℕ → A} {v r : ℝ}

/-- Canonical limit if convergent. -/
def endpoint (f : ℕ → A) : A := Classical.epsilon (Convs f)

variable (v r)
variable (inc : ∀ n, Price (grow v n - r) (f (n + 1) - f n))
include inc

theorem tail {n m} (h : n ≤ m) : Price (grow v n - r) (f m - f n) := by
  induction m, h using Nat.le_induction with
  | base => rw [sub_self]; exact .zero
  | succ _ h ih =>
    exact ((inc _).mono (sub_le_sub (grow_mono v h) le_rfl)).sub_trans ih

theorem endpoint_convs [PriceComplete A] : Convs f (endpoint f) := by
  have ht : PriceCauchy f := by
    intro p
    obtain ⟨n, hn⟩ := grow_past v (p + r)
    exact ⟨n, fun _ hi _ hj =>
      ((tail v r inc hi).sub_trans (tail v r inc hj).sub_symm).mono (by price [hn])⟩
  exact Classical.epsilon_spec ht.complete

theorem tail_limit {x} (h : Convs f x) (n) : Price (grow v n - r) (x - f n) :=
  h.sub_price ((Filter.eventually_ge_atTop n).mono fun _ => tail v r inc)

end

def last (f : ℕ → Act) : Act :=
  packet (fun θ y => endpoint (fun n => (f n).sound.1 θ y))
    (endpoint fun n => (f n).sound.2) (endpoint fun n => (f n).alpha)

structure Arrives (U : Set (KV 4)) (f : ℕ → Act) (a : Act) : Prop where
  field : ∀ θ, ∀ y ∈ U, Convs (fun n => (f n).sound.1 θ y) (a.sound.1 θ y)
  tilt : Convs (fun n => (f n).alpha) a.alpha
  knob : Convs (fun n => (f n).sound.2) a.sound.2

/-! ## Algorithm -/

namespace Booth

def iterate (B : Booth) (s : Stride) (j j' : ℝ) (a : Act) (p : WallTen) : ℕ → Act
 | 0 => a
 | n + 1 =>
   let b := iterate B s j j' a p n
   s B (hotter j j' n) (hotter j j' (n + 1)) b (-B.residual b p)

def resolve (B : Booth) (s : Stride) (j j' : ℝ) (a : Act) (p : WallTen) : Act :=
  last (B.iterate s j j' a p)

end Booth

namespace Room

/-- An approximate solution. -/
structure Take (R : Room X) (j v : ℝ) (p : X → WallTen) (a : Songbook X) : Prop where
  state : R.State j a
  hymn : R.Hymn 0 p
  tall : R.Tall v
  score : R.Score j v (R.residual a p)

/-- The resolved solution. -/
structure Resolution (R : Room X) (j v : ℝ) (p : X → WallTen) (a b : Songbook X) : Prop where
  state : R.State j b
  solves : R.Solves b p
  osc : R.Osc v b a

variable {R : Room X} {v : ℝ} {p : X → WallTen} {a : Songbook X} {s : Stride}

theorem Take.improve (h : R.Take j v p a) (hs : Strides s) (hj : j < j') (end_ : j' < 15) :
    let b := R.stride s j j' a (-R.residual a p)
    R.Take j' (v + gain) p b ∧ R.Osc v b a := by
  have q := hs.step h.state h.tall h.score.neg
    ((h.state.compatible _).neg h.score h.state) hj end_
  have d := q.accurate p h.hymn
  rw [sub_neg_eq_add, sub_add_cancel] at d
  exact ⟨⟨q.new, h.hymn, h.tall.mono (by price []), d⟩, q.osc⟩

/-- A uniformly improving iteration. -/
structure Walk (R : Room X) (j v : ℝ) (p : X → WallTen) (f : ℕ → Songbook X) : Prop where
  reserve : j < 15
  hymn : R.Hymn 0 p
  state (n) : R.State j (f n)
  score (n) : R.Score j (grow v n) (R.residual (f n) p)
  osc (n) : R.Osc (grow v n) (f (n + 1)) (f n)

namespace Walk
variable {f : ℕ → Songbook X} (h : R.Walk j v p f)
include h

theorem close (n) : R.Close (baseCost (grow v n)) (f (n + 1)) (f n) :=
  (h.osc n).close (h.state _) (h.state _)

theorem last {x} (hx : x ∈ R.F.dom) :
    Arrives (R.thru ftn) (fun n => f n x) (Encore.last (fun n => f n x)) where
  field θ y hy :=
    endpoint_convs v (3 / 2 * life) (fun n => (h.close n).field x hx θ y hy)
  tilt := endpoint_convs v (3 / 2 * life) (fun n => (h.close n).tilt x hx)
  knob := endpoint_convs v (3 / 2 * life) (fun n => (h.close n).knob x hx)

theorem tail
    (ha : ∀ x ∈ R.F.dom, Arrives (R.thru ftn) (fun n => f n x) (a x))
    (n) : R.Close (baseCost (grow v n)) a (f n) where
  field x hx θ y hy :=
    tail_limit v (3 / 2 * life) (fun m => (h.close m).field x hx θ y hy)
      ((ha x hx).field θ y hy) n
  tilt x hx := tail_limit v (3 / 2 * life) (fun m => (h.close m).tilt x hx) (ha x hx).tilt n
  knob x hx := tail_limit v (3 / 2 * life) (fun m => (h.close m).knob x hx) (ha x hx).knob n

theorem total (n) : R.Osc v (f n) (f 0) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ((h.osc n).mono (le_grow _ _)).trans ih

theorem resolution
    (ha : ∀ x ∈ R.F.dom, Arrives (R.thru ftn) (fun n => f n x) (a x)) :
    R.Resolution j v p (f 0) a := by
  obtain ⟨g, e⟩ := solves_limit (a := a) h.reserve h.hymn (fun w => by
    obtain ⟨n, hn⟩ := grow_past v (w + 3 / 2 * life)
    exact ⟨_, h.state n, (h.tail ha n).mono (by price [hn]), (h.score n).mono (by price [hn])⟩)
  obtain ⟨n, hn⟩ := grow_past v (v + 3 / 2 * life)
  exact ⟨g, e, (((h.tail ha n).osc g (h.state n)).mono (by price [hn])).trans (h.total n)⟩

end Walk

def iterate (R : Room X) (s : Stride) (j j' : ℝ) (a : Songbook X) (p : X → WallTen) (n : ℕ) :=
  fun x => (R.booth x).iterate s j j' (a x) (p x) n

def resolve (R : Room X) (s : Stride) (j j' : ℝ) (a : Songbook X) (p : X → WallTen) :=
  fun x => (R.booth x).resolve s j j' (a x) (p x)

theorem iterate_zero :
    R.iterate s j j' a p 0 = a := by
  funext x; rw [iterate, Booth.iterate]

theorem iterate_succ (n) :
    let b := R.iterate s j j' a p n
    R.iterate s j j' a p (n + 1) =
      R.stride s (hotter j j' n) (hotter j j' (n + 1)) b (-R.residual b p) := by
  funext x
  rw [iterate, Booth.iterate]
  rfl

namespace Take
variable (h : R.Take j v p a) (hs : Strides s) (hj : j < j') (end_ : j' < 15)
include h hs hj end_

theorem walk : R.Walk j' v p (R.iterate s j j' a p) := by
  have e (n) := (hotter_lt hj (n + 1)).trans end_
  have t (n) : R.Take (hotter j j' n) (grow v n) p (R.iterate s j j' a p n) := by
    induction n with
    | zero => rw [hotter, grow_zero, iterate_zero]; exact h
    | succ n ih =>
      rw [grow_succ, iterate_succ]
      exact (ih.improve hs (hotter_succ hj n) (e n)).1
  have ht : Heat j' := ⟨h.state.heat.1.trans hj.le, end_.le⟩
  refine ⟨end_, h.hymn, fun n => (t n).state.reheat ht (hotter_lt hj n).le,
                         fun n => (t n).score.reheat ht (hotter_lt hj n).le, fun n => ?_⟩
  rw [iterate_succ]
  exact ((t n).improve hs (hotter_succ hj n) (e n)).2

theorem arrives (x) (hx : x ∈ R.F.dom) :
    Arrives (R.thru ftn) ((R.booth x).iterate s j j' (a x) (p x))
      (R.resolve s j j' a p x) :=
  (h.walk hs hj end_).last hx

theorem finish {b : Songbook X}
    (hb : ∀ x ∈ R.F.dom,
      Arrives (R.thru ftn) ((R.booth x).iterate s j j' (a x) (p x)) (b x)) :
    R.Resolution j' v p a b := by
  have g := (h.walk hs hj end_).resolution hb
  rwa [iterate_zero] at g

theorem resolve : R.Resolution j' v p a (R.resolve s j j' a p) :=
  h.finish hs hj end_ (h.arrives hs hj end_)

end Take

/-! ## Already solved case

There is no motion at all in the limit on the domains on which
we use the algorithm. This allows a literally zero change, even
at unused addresses. Also used at an individual setup in an
otherwise nonconstant family.
-/

theorem Solves.score (s : R.Solves a p) (ha : R.State j a) (hp : R.Hymn 0 p) (w) :
    R.Score j w (R.residual a p) := by
  refine (ha.score hp).reprice ?_ ?_ (fun x hx => s.percussion hx ▸ Price.zero)
  · intro x hx θ y hy
    have e : strings (R.residual a p) x θ y = 0 := (s.van x hx).1 θ y (field_shell ▸ hy)
    rw [e, smul_zero]
    exact .zero
  · intro x hx
    have e : winds (R.residual a p) x = 0 := (s.van x hx).2
    rw [e]
    exact .zero

theorem tall_big (R : Room X) : R.Tall PierceCost :=
  ⟨by price [R.dollars], fun _ => by price []⟩

theorem Solves.arrives (quiet : R.Solves a p) (ha : R.State j a) (hp : R.Hymn 0 p)
    (hs : Strides s) (hj : j < j') (end_ : j' < 15) (x) (hx : x ∈ R.F.dom) :
    Arrives (R.thru ftn) ((R.booth x).iterate s j j' (a x) (p x)) (a x) := by

  have hc (n w) : R.Close w (R.iterate s j j' a p n) a := by
    have t : R.Take j (max PierceCost (w + 3 / 2 * life)) p a :=
      ⟨ha, hp, R.tall_big.mono (le_max_left ..), quiet.score ha hp _⟩
    have g := t.walk hs hj end_
    have k := (g.total n).close (g.state _) (g.state _)
    rw [iterate_zero] at k
    exact k.mono (by price [le_max_right PierceCost (w + 3 / 2 * life)])
  exact ⟨fun θ y hy w => .of_forall (fun n => (hc n w).field x hx θ y hy),
    fun w => .of_forall (fun n => (hc n w).tilt x hx),
    fun w => .of_forall (fun n => (hc n w).knob x hx)⟩

end Room

end Resolve

/-!
# Pointwise determinism and one-variable changes

We can step or iterate again with just one member of a solving
family. But we can put an extra parameter there as well and let
some arguments vary in an analytic arc. This will be used for the
linear solve.

In particular this lets us override the limit choice at requested
parameters where the initial state is already a solution.
-/

section Variation

variable [HearTheory]

namespace Curve

/-- Family for analytic variation. -/
def tray (P : Plan) (k : ℝ) : Family K where
  k := k
  plan _ := P
  dom := delta
  paths z f := z = id ∧ f = fun _ => id

def discScope (R : Range) (σ : Speed) : Scope K where
  F := tray R.P R.k
  T := R.T
  Q _ := R.Q
  w := R.w
  σ _ := σ
  sync _ _ _ := False

/-! ## Constant families -/

variable {R : Range} {P : Plan} {v k j : ℝ} {σ : Speed}

theorem path : (tray P k).paths id (fun _ => id) := ⟨rfl, rfl⟩

theorem tray_valid (h : P.Valid k) : (tray P k).Valid where
  lower := h.lower
  plan _ _ := h
  joint := h.strip.joint _
  mapsTo hp := by rw [hp.1]; exact fun _ hz => hz
  slide hp := by rw [hp.2]; exact h.strip.slide

section
variable {A B : Type} [Prices A] [Arcs A] [Reps A B]

theorem item {a : A} (h : Price v a) : (discScope R σ).Item v (fun _ => a) :=
  ⟨⟨fun _ _ => h, .const _, fun _ => .const _⟩, fun _ => rfl⟩

theorem bell {f : K → A} (h : Bell R.P v f) : (discScope R σ).Bell v (fun _ => f) where
  rings :=
    { bell := fun _ _ => h
      lifts := h.lifts.comp LiftsOn.id.snd (fun _ _ => trivial)
      arc := fun hp _ => by rw [hp.2]; exact .const _ }
  agree _ := rfl
end

theorem valid (h : R.Valid j) (hv : Price 0 σ) : (discScope R σ).Valid j :=
  let s := h.valid_single hv
  ⟨tray_valid (s.family.plan () trivial), fun _ _ => h,
   (item (s.axes.price () trivial)).item, (item hv).item, fun g => g.elim,
   s.ceiling, s.width_lo, s.width_hi, s.buffer, s.buffer_price, s.heat⟩

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem bulk {u : TField A} (h : (Family.singleton P k).Bulk v (fun _ => u)) :
    (tray P k).Bulk v (fun _ => u) := fun i =>
  { bulk := fun _ _ => (h i).bulk () trivial
    price := fun _ _ => (h i).price () trivial
    joint := (h i).joint.comp (LiftsOn.pair (.const ()) LiftsOn.id.snd)
      (fun _ hx => ⟨trivial, hx.2⟩)
    arc := fun hp θ x _ => by rw [hp.2]; exact .const _ }

theorem face {u : WField A} (h : (Family.singleton P k).Face v (fun _ => u)) :
    (tray P k).Face v (fun _ => u) := fun i =>
  { face := fun _ _ => (h i).face () trivial
    price := fun _ _ => (h i).price () trivial
    joint := (h i).joint.comp (LiftsOn.pair (.const ()) LiftsOn.id.snd)
      (fun _ hx => ⟨trivial, hx.2⟩)
    arc := fun hp θ x => by rw [hp.2]; exact .const _ }

variable {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]

theorem field {u : TField A} (h : R.Full j v u) (hr : R.Valid j) :
    (discScope R σ).Full j v (fun _ => u) :=
  let s := h.field_single hr Band.full σ
  { mantle :=
      { mantle := fun _ _ => s.mantle.mantle () trivial
        joint := s.mantle.joint.comp (LiftsOn.pair (.const ()) LiftsOn.id.snd)
          (fun _ hx => ⟨trivial, hx.2⟩)
        arc := fun hp t y _ => by rw [hp.2]; exact .const (u 0 (ktx t (R.Q *ᵥ y)))
        agree := fun e => e.elim }
    crop :=
      { bulk := bulk (P := hot R.P j) (u := Hear.crop R.P.s j u) s.crop.bulk
        deck := fun _ _ => s.crop.deck () trivial
        agree := fun e => e.elim } }

end

theorem knows {f} (h : R.Knows v f) :
    (discScope R σ).Knows v (fun _ => f) where
  knows _ _ := h
  joint := (h.knows_single σ).joint.comp (LiftsOn.pair (.const ()) LiftsOn.id.snd)
    (fun _ _ => trivial)
  arc hp _ _ := by rw [hp.2]; exact .const _
  agree _ := rfl

theorem metric {g} (h : R.P.Metric R.k σ v g) :
    (discScope R σ).F.Metric (fun _ => σ) v (fun _ => g) :=
  ⟨fun _ _ => h.ready, bulk (P := R.P) (u := g - bgT σ) h.single.bulk⟩

end Curve

namespace Room

variable (R : Room X) {x : X}

/-- Stretch an individual setting over the chord. -/
def focus (hx : x ∈ R.F.dom) : Room K where
  toScope := Curve.discScope (R.range x) (R.σ x)
  D := R.D
  G _ := R.G x
  ω _ := R.ω x
  L _ := R.L x
  N := R.N
  χ _ := R.χ x
  valid := Curve.valid (R.valid.range x hx) (R.valid.speed.price x hx)
  busy := ⟨0, zero_mem_delta⟩
  budget := R.budget
  buffer := R.buffer
  ref :=
    { fast := fun _ _ => R.ref.fast x hx
      master := ⟨Curve.metric (R.ref.master.metric.eval x hx),
        fun _ _ => R.ref.master.vac x hx, fun e => e.elim⟩
      centered := fun _ _ => R.ref.centered x hx
      lapse := Curve.item (R.ref.lapse.item.price x hx)
      center := Curve.item (R.ref.center.item.price x hx)
      var := Curve.item (R.ref.var.item.price x hx)
      conn := fun _ _ => R.ref.conn x hx
      scale := fun _ _ => R.ref.scale x hx }
  bell := Curve.bell (R.bell.rings.bell x hx)
  lap := fun _ _ => R.lap x hx
  worthy := R.worthy
  width := R.width
  consent := ⟨fun _ _ => R.consent.tone x hx, fun _ _ => R.consent.cost x hx,
    fun _ _ => R.consent.scan x hx, ⟨R.consent.motion.lifts.comp
      (LiftsOn.pair (.const x) LiftsOn.id.snd) (fun _ _ => ⟨hx, trivial⟩),
      fun _ _ => .const _⟩, fun _ => rfl⟩
  rest _ hp := hp.2

variable {R} {v w j j' : ℝ} {p : X → WallTen} {a : Songbook X}
variable (hx : x ∈ R.F.dom)

theorem hymn_const {g : WallTen} (h : (R.F.plan x).Signal R.k v g)
    (hd : DeckW g) : (R.focus hx).Hymn v (fun _ => g) :=
  ⟨⟨Curve.face h.single.face, fun _ _ => hd, fun e => e.elim⟩, fun _ _ => h.signal⟩

theorem focus_hymn (h : R.Hymn v p) :
    (R.focus hx).Hymn v (fun _ => p x) :=
  hymn_const hx ⟨h.signal x hx, h.face.face x hx, h.face.price x hx⟩ (h.deck x hx)

variable [PhasePaletteTheory] [ToneTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

theorem focus_lyric {n g} (h : R.Lyric ftn j n v g) (hj : Heat j) :
    (R.focus hx).Lyric ftn j n v (fun _ => g x) :=
  ⟨Curve.field (u := pitch n g x) (h.field.eval (R.scope hj) full x hx)
    ((R.scope hj).range x hx), fun _ _ => h.symm x hx, fun _ _ => h.invt x hx⟩

theorem focus_line {n g} (h : R.Line ftn j n v g) (hj : Heat j) :
    (R.focus hx).Line ftn j n v (fun _ => g x) :=
  ⟨focus_lyric hx h.toLyric hj,
    fun _ _ => h.radial x hx, fun _ _ => h.coef1 x hx,
    fun _ _ => h.atf x hx, fun _ _ => h.odd x hx⟩

theorem State.focus (h : R.State j a) : (R.focus hx).State j (fun _ => a x) where
  heat := h.heat
  line := focus_line hx h.line h.heat
  knows := Curve.knows (R := R.range x) (h.knows.knows x hx)
  even _ _ := h.even x hx
  angle := Curve.bell (R := R.range x) (h.angle.rings.bell x hx)
  beat := Curve.bell (R := R.range x) (h.beat.rings.bell x hx)
  bands _ _ := h.bands x hx
  tuned _ _ := h.tuned x hx
  fits _ _ := h.fits x hx
  cal _ _ := h.cal x hx

theorem Score.focus {τ} (h : R.Score j v τ) : (R.focus hx).Score j v (fun _ => τ x) where
  heat := h.heat
  field := focus_lyric hx h.field h.heat
  knows := Curve.knows (R := R.range x) (h.knows.knows x hx)
  even _ _ := h.even x hx
  hymn := focus_hymn hx h.hymn

/-! ## Determinism -/

variable [WinderTheory] [BraceTheory] [LinearTheory] [WidthTheory]
  [BellTheory] [ArcTheory] [KmanTheory] [Neck.ExpansionTheory]
variable [PaletteTheory] [Cal.ZoomTheory] [Collar.Theory]
variable [Feedback] [RelayTheory] [CollarTheory]
variable {s : Stride}

/-- Resolve with pointwise early return on request in solved cases. -/
theorem Take.override (h : R.Take j v p a)
    (hs : Strides s) (hj : j < j') (end_ : j' < 15)
    {b : Songbook X}
    (spec : ∀ x ∈ R.F.dom,
      b x = R.resolve s j j' a p x ∨
      (b x = a x ∧ SameB ftn (R.residual a p x).1 0 ∧
        Lab.mom (R.σ x) (bookG a x) = p x)) :
    R.Resolution j' v p a b := by
  apply h.finish hs hj end_
  intro x hx
  rcases spec x hx with e | ⟨e, hz, hm⟩
  · rw [e]
    exact h.arrives hs hj end_ x hx
  rw [e]
  have t : (R.focus hx).Solves (fun _ => a x) (fun _ => p x) :=
    ⟨fun _ _ => hz, fun _ _ => hm⟩
  exact t.arrives (h.state.focus hx) (focus_hymn hx h.hymn) hs hj end_ 0 zero_mem_delta

include hx in
theorem State.dead (h : R.State j a) (hs : Strides s) (hj : j < j') (end_ : j' < 15)
    {τ : Tune X} (hc : R.Compatible a τ) (hz : τ x = 0) :
    let b := R.stride s j j' a τ
    (∀ θ, ∀ y ∈ R.thru ftn, bookG b x θ y = bookG a x θ y) ∧
    tilt b x = tilt a x ∧ knob b x = knob a x := by
  let F := R.focus hx
  let a' : Songbook K := fun _ => a x
  have ok : F.State j a' := h.focus hx
  have c : F.Compatible a' (fun _ => τ x) := fun _ _ => hc x hx
  have ht : Heat j' := ⟨h.heat.1.trans hj.le, end_.le⟩
  have hi (v) : F.Close v (F.stride s j j' a' (fun _ => τ x)) a' := by
    have t : F.Tall (max PierceCost (v + 3 / 2 * life)) :=
      F.tall_big.mono (le_max_left ..)
    have g := hs.step ok t (by rw [hz]; exact Score.zero h.heat) c hj end_
    exact (g.osc.close g.new (ok.reheat ht hj.le)).mono
      (by price [le_max_right PierceCost (v + 3 / 2 * life)])
  exact ⟨fun θ y hy => sub_eq_zero.mp (zero_of_price
    (fun v => (hi v).field 0 zero_mem_delta θ y hy)),
    sub_eq_zero.mp (zero_of_price (fun v => (hi v).tilt 0 zero_mem_delta)),
    sub_eq_zero.mp (zero_of_price (fun v => (hi v).knob 0 zero_mem_delta))⟩

/-! ## Scaling compatible tasks to arcs -/

theorem Score.change {τ} (h : R.Score j v τ) {z : X → K} (hz : R.Item 0 z) :
    R.Score j v (fun x => z x • τ x) := by
  have u := R.scope h.heat
  have k : R.Bell 0 (fun x _ => z x) := ⟨.item hz.item, fun e => by rw [hz.agree e]⟩
  rw [← zero_add v]
  refine ⟨h.heat, ⟨?_, fun x hx => (h.smul (hz.item.price x hx)).field.symm x hx,
    fun x hx => (h.smul (hz.item.price x hx)).field.invt x hx⟩,
    h.knows.bell_smul k u, fun x hx => evenK_smul (h.even x hx) _,
    Encore.hymn ((Family.Face.of_item hz.item u.family).smul h.hymn.face u.family)
      (fun x hx => (h.hymn.signal x hx).smul _) ?_⟩
  · have p := Scope.FieldOK.smul (.of_item u full hz) h.field.field u full
    exact p.congr u full (fun x _ θ y _ => smul_comm (z x) (rhoDisk y ^ 2) (strings τ x θ y))
  · intro x y r e θ θ' g
    change z x • brass τ x θ = z y • brass τ y θ'
    rw [hz.agree e, h.hymn.agree e g]

theorem curve_item : (R.focus hx).Item 0 id where
  item :=
    { price := fun t ht => High.price ht
      lifts := .id
      arc := fun hp => by rw [hp.1]; exact .id }
  agree e := e.elim

theorem Compatible.change {τ} (h : R.Compatible a τ)
    (ha : R.State j a) (ht : R.Score j v τ) (z : X → K) :
    R.Compatible a (fun x => z x • τ x) :=
  fun x hx => h.smul ht ha (z x) x hx

theorem Step.replace {τ b b'}
    (g : R.Step j v a b τ) (d : ∀ v', R.Close v' b' b) (end_ : j < 15) :
    R.Step j v a b' τ := by
  have hb := state_limit end_ (fun v' => ⟨_, g.new, d v'⟩)
  refine ⟨hb, ((d v).osc hb g.new).trans g.osc, fun p hp => ?_⟩
  have s := (score_lip end_ hp hb g.new (d (max (v + gain) postage + 2 * life))).add
    (g.accurate p hp)
  rwa [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel] at s

/-- Get a step with even literal equality for zero tasks. -/
theorem State.advance (h : R.State j a) (hs : Strides s)
    (hj : j < j') (end_ : j' < 15)
    {τ : Tune X} (hv : R.Tall v) (ht : R.Score j v τ) (hc : R.Compatible a τ) :
    ∃ b, R.Step j' v a b τ ∧ (∀ x, τ x = 0 → b x = a x) := by
  classical
  have g := hs.step h hv ht hc hj end_
  let f := R.stride s j j' a τ
  let b x := if τ x = 0 then a x else f x
  refine ⟨b, g.replace (fun _ => ?_) end_, fun _ hz => ite_eq_left hz⟩
  have eq (x) (hx : x ∈ R.F.dom) :
      (∀ θ, ∀ y ∈ R.thru ftn, (f x).sound.1 θ y = (b x).sound.1 θ y) ∧
      (f x).alpha = (b x).alpha ∧ (f x).sound.2 = (b x).sound.2 := by
    dsimp only [b]
    split
    · exact h.dead hx hs hj end_ hc ‹_›
    exact ⟨fun _ _ _ => rfl, rfl, rfl⟩
  constructor
  · intro x hx θ y hy
    change Price _ ((b x).sound.1 θ y - (f x).sound.1 θ y)
    rw [(eq x hx).1 θ y hy, sub_self]
    exact .zero
  · intro x hx
    change Price _ ((b x).alpha - (f x).alpha)
    rw [(eq x hx).2.1, sub_self]
    exact .zero
  · intro x hx
    change Price _ ((b x).sound.2 - (f x).sound.2)
    rw [(eq x hx).2.2, sub_self]
    exact .zero

end Room

end Variation

/-!
# The linear solve: error-lifting and iteration

ADS qscreen, qpre. Solving with compatible forcing in both the
equation (including the screen) and wall momentum. We give the
iteration given a step of arbitrary order; the step itself will
come from linearizing the nonlinear increment.

The solve is needed for an individual setup at a quiet state.
It's convenient to keep working with families, and formulate
the step and solve as achieving the desired value at **one**
setup. This way we keep all our field and limit infrastructure
and can also apply the result to families with auxiliary parameters.
-/

section Voice

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable [WinderTheory] [BraceTheory] [LinearTheory] [WidthTheory]
  [BellTheory] [ArcTheory] [KmanTheory] [Neck.ExpansionTheory]
variable [PaletteTheory] [Cal.ZoomTheory] [Collar.Theory]
variable [Feedback] [RelayTheory] [CollarTheory]

namespace Room

variable {R : Room X} {j j' v w : ℝ} {a b : Songbook X} {p : X → WallTen} {x : X}

/-! ## Modulo closed-shell equality -/

abbrev Note := Burden × WallTen

structure Unison (t u : Note) : Prop where
  load : SameB ftn t.1 u.1
  wall : t.2 = u.2

structure Volume (v : ℝ) (t : Note) : Prop where
  load : Coda.CostB v t.1
  wall : Price v t.2

variable {t u t' u' : Note}

namespace Unison

theorem refl : Unison t t := ⟨.refl .., rfl⟩

theorem symm (h : Unison t t') : Unison t' t := ⟨h.load.symm, h.wall.symm⟩

theorem trans (h : Unison t t') (k : Unison t' u) : Unison t u :=
  ⟨h.load.trans k.load, h.wall.trans k.wall⟩

theorem add (h : Unison t t') (k : Unison u u') : Unison (t + u) (t' + u') :=
  ⟨h.load.add k.load, congrArg₂ (· + ·) h.wall k.wall⟩

theorem smul (h : Unison t t') (z : K) : Unison (z • t) (z • t') :=
  ⟨h.load.smul z, congrArg (z • ·) h.wall⟩

end Unison

theorem Unison.sub (h : Unison t t') (k : Unison u u') : Unison (t - u) (t' - u') :=
  ⟨h.load.sub k.load, congrArg₂ (· - ·) h.wall k.wall⟩

namespace Volume

theorem mono (h : Volume v t) (hw : w ≤ v) : Volume w t :=
  ⟨h.load.mono hw, h.wall.mono hw⟩

theorem congr (h : Volume v t) (e : Unison t u) : Volume v u :=
  ⟨h.load.congr e.load, e.wall ▸ h.wall⟩

theorem sub (h : Volume v t) (k : Volume v u) : Volume v (t - u) :=
  ⟨h.load.sub k.load, h.wall.sub k.wall⟩

theorem sep (h : ∀ v, Volume v (t - u)) : Unison t u :=
  ⟨Coda.sep (fun v => (h v).load), eq_of_price (fun v => (h v).wall)⟩

end Volume

theorem Score.volume {τ} (h : R.Score j v τ) (hx : x ∈ R.F.dom) :
    Volume (v - 2 * life) (τ x) :=
  ⟨h.cost hx, (h.percussion hx).mono (by price [])⟩

/-! ## Variations and the linear operator -/

structure Voice (R : Room X) (j v : ℝ) (a : Songbook X) (f : X → Burden) : Prop where
  heat : Heat j
  line : R.Line ftn j 0 v (fun x => (f x).1)
  knows : R.Knows v (fun x => (f x).2)
  tangent : ∀ x ∈ R.F.dom, Tangent R.N (R.σ x) (R.Q x) (a x).sound (f x)

def op (R : Room X) (a : Songbook X) (f : X → Burden) : Tune X :=
  fun x => (dLoad R.N (R.σ x) (R.Q x) (a x).sound (R.χ x) (f x),
    dmom (R.σ x) (bookG a x) (f x).1)

variable {f g : X → Burden}

namespace Voice

theorem sheet (h : R.Voice j v a f) : R.Sheet j v f :=
  ⟨h.line.toLyric, h.knows, fun x hx => (h.tangent x hx).neat.evenK⟩

theorem hold (h : R.Voice j v a f) : R.Hold ftn j 0 v (bookG a) (fun x => (f x).1) :=
  ⟨h.line, fun x hx => (h.tangent x hx).cleanH⟩

theorem mono (h : R.Voice j v a f) (hw : w ≤ v) : R.Voice j w a f :=
  { h with line := h.line.mono hw, knows := h.knows.mono hw }

theorem reheat (h : R.Voice j v a f) (hj : Heat j') (hle : j ≤ j') : R.Voice j' v a f :=
  { h with heat := hj, line := h.line.reheat (R.scope h.heat) full hj hle }

theorem reprice (h : R.Voice j v a f) (hc : ∀ x ∈ R.F.dom, Coda.CostB w (f x)) :
    R.Voice j w a f :=
  let k := h.sheet.reprice h.heat hc
  { h with line := { h.line with toLyric := k.lyric }, knows := k.knows }

theorem smooth (h : R.Voice j v a f) (hx : x ∈ R.F.dom) :
    SmoothT (f x).1 (shell 1 1) :=
  wall_smooth (x := x) (g := fun x => (f x).1) h.heat h.line.toLyric hx

theorem mom (h : R.Voice j v a f) (ha : R.State j a) :
    R.Hymn (v - R.bend) (brass (R.op a f)) :=
  ha.tones.dmom h.line (by decide) ha.tollSong

end Voice

namespace State

variable (ha : R.State j a)
include ha

theorem zero : R.Voice j v a 0 :=
  ⟨ha.heat, ha.tones.zero_line, .zero R.valid, fun _ hx => (ha.ledger hx).tangent_zero⟩

theorem add (h : R.Voice j v a f) (k : R.Voice j v a g) : R.Voice j v a (f + g) :=
  ⟨ha.heat, ha.tones.add_line h.line k.line, h.knows.add k.knows R.valid,
    fun x hx => (ha.ledger hx).tangent_add (h.tangent x hx) (k.tangent x hx)⟩

theorem sub (h : R.Voice j v a f) (k : R.Voice j v a g) : R.Voice j v a (f - g) :=
  ⟨ha.heat, ha.tones.sub_line h.line k.line, (h.sheet.sub k.sheet ha.heat).knows,
    fun x hx => (ha.ledger hx).tangent_sub (h.tangent x hx) (k.tangent x hx)⟩

theorem smul (h : R.Voice j v a f) {z : K} (hz : Price w z) : R.Voice j (w + v) a (z • f) :=
  ⟨ha.heat, ha.tones.smul_line h.line hz, knob_smul h.knows hz R.valid,
    fun x hx => (ha.ledger hx).tangent_smul (h.tangent x hx) z⟩

variable (hx : x ∈ R.F.dom)
include hx

theorem op_zero : Unison (R.op a 0 x) 0 :=
  ⟨(ha.audit hx).dLoad_zero, (dmom_linear _ _).zero⟩

variable (h : R.Voice j v a f)
include h

theorem op_add (k : R.Voice j w a g) : Unison (R.op a (f + g) x) (R.op a f x + R.op a g x) :=
  ⟨(ha.audit hx).dLoad_add (h.tangent x hx) (k.tangent x hx),
    (dmom_linear _ _).add (h.smooth hx) (k.smooth hx)⟩

theorem op_sub (k : R.Voice j w a g) : Unison (R.op a (f - g) x) (R.op a f x - R.op a g x) :=
  ⟨(ha.audit hx).dLoad_sub (h.tangent x hx) (k.tangent x hx),
    (dmom_linear _ _).sub (h.smooth hx) (k.smooth hx)⟩

theorem op_smul (z : K) : Unison (R.op a (z • f) x) (z • R.op a f x) :=
  ⟨(ha.audit hx).dLoad_smul (h.tangent x hx) z,
    (dmom_linear _ _).smul (h.smooth hx) z⟩

theorem op_volume : Volume (v - 3 * life) (R.op a f x) := by
  have t := (ha.coda hx).cost_dLoad (h.tangent x hx).wide (h.sheet.local_cost ha.heat hx)
  have d := (down2 (ha.tones.linRes h.hold (by decide) ha.tollSong ha.key ha.tuned
    (q := R.D) (by price [R.dollars]) (fun _ => by price [R.cash])) (R.strike ha.heat)
    ).field_zero.eval ha.scope full x hx
  have l : Coda.CostB (v - 3 * life) (linRes (R.σ x).ν (a x).sound.1 (f x).1, 0) :=
    ⟨fun θ y hy => (d.price θ y (field_shell ▸ hy)).mono (by price [R.dollars]),
      costK_iff.mpr Price.zero⟩
  refine ⟨?_, fun θ y => ((h.mom ha).face.price x hx θ y).mono (by price [R.dollars])⟩
  have hm : - (3 * life) ≤ Coda.move R.N PierceCost := le_min (by price [R.cash]) (by price [])
  simpa only [sub_add_cancel] using! (t.mono (by price [hm])).add l

end State

/-! ## Closing the variations -/

theorem State.damp (ha : R.State j a) (hj : j < 15)
    {f g : X → LabTen} (h : R.Line ftn j 0 v f) (k : R.Hold ftn j 0 v (bookG a) g)
    (d : R.All w (f - g)) :
    R.All (w - R.bend) (R.dsnap (bookG a) f - g) := by
  have u := (ha.tones.dsnap h (by decide) ha.tollSong ha.tuned).1
  have t := (ha.tones.sub_hold u (k.mono (by price [R.dollars]))).field_zero
  intro x hx
  refine ((ha.seat hx).test_hot (t.eval ha.scope full x hx) R.valid.heat hj ?_ ?_).price
  · have s := (ha.reheat R.valid.heat hj.le).tollSong
    have m : R.Out (w - v) (bookG a - bookG a) := by rw [sub_self]; exact Out.zero
    have cmp := ((R.tones R.valid.heat).dsnap_compare s s ha.tuned ha.tuned
      (h.reheat ha.scope full R.valid.heat hj.le) (by decide)
      (k.toLine.reheat ha.scope full R.valid.heat hj.le) (by decide)
      m.half (all k.field_zero ha.heat).out.half
      ((d.mono (by price [])).out.half)).1
    intro θ y hy hX
    have e : R.dsnap (bookG a) g x = g x := dsnap_clean _ _ (ha.tuned x hx) (k.clean x hx)
    have q := cmp x hx θ y ((R.seat hx).out hy) hX
    rw [Pi.sub_apply, e, add_sub_cancel] at q
    exact q

  · intro y hy
    let z := toLab ftn (R.range x).Q y
    have hz : (R.F.strip x).fringe z = 0 := by
      by_contra ne
      have q : ExactPrice 0 (kZ z) := (R.seat hx).z_exact hy
      zprice [q, (R.valid.family.plan x hx).strip.fringe_depth ne]
    have eq : R.dsnap (bookG a) f x 0 z = f x 0 z := dsnap_out hz _ _ _ _
    change Price _ (R.dsnap (bookG a) f x 0 z - g x 0 z)
    rw [eq]
    exact (d x hx 0 _ ((R.seat hx).into hy)).mono (by price [R.dollars])

structure Soft (R : Room X) (v : ℝ) (f : X → Burden) : Prop where
  field : R.Through v (fun x => (f x).1)
  knob : ∀ x ∈ R.F.dom, Price v (f x).2

theorem Soft.mono (h : R.Soft v f) (hw : w ≤ v) : R.Soft w f :=
  ⟨h.field.mono hw, fun x hx => (h.knob x hx).mono hw⟩

theorem Voice.soft (h : R.Voice j v a f) : R.Soft v f :=
  ⟨through h.heat h.sheet.field (all h.sheet.field h.heat),
    fun _ hx => costK_iff.mp (h.sheet.cost h.heat hx).screen⟩

namespace State

variable (ha : R.State j a) (hx : x ∈ R.F.dom)
include ha hx

theorem exact_of_approx {f : X → Burden} (hold : R.Hold ftn j 0 w (bookG a) (fun x => (f x).1))
    (sheet : R.Sheet j w f)
    (approx : ∀ p, ∃ g, R.Voice j v a g ∧
      (∀ y ∈ R.F.dom, Coda.CostB p (f y - g y)) ∧ Volume p (t - R.op a g x)) :
    R.Voice j v a f ∧ Unison (R.op a f x) t := by
  have hw : R.Voice j w a f := by
    refine ⟨ha.heat, hold.toLine, sheet.knows, fun y hy => ?_⟩
    refine ⟨ha.tones.fit_line hold.toLine (.inl ⟨rfl, rfl⟩) y hy, hold.clean y hy,
      sheet.neat ha.heat hy, ?_, sheet.wide ha.heat hy⟩
    apply Coda.dfits_closed R.worthy.toShape Coda.cycle_pos (ha.reliable hy)
      (sheet.wide ha.heat hy)

    intro p
    obtain ⟨_, h, c, _⟩ := approx p
    refine ⟨_, (h.tangent y hy).wide, ?_, (h.tangent y hy).fits⟩
    rw [← Coda.here_sub]
    exact Coda.cost_here (R.seating hy) (c y hy)
  have hv : R.Voice j v a f := by
    obtain ⟨_, h, c, _⟩ := approx v
    refine hw.reprice (fun y hy => ?_)
    simpa only [sub_add_cancel] using (c y hy).add (h.sheet.cost ha.heat hy)
  refine ⟨hv, Volume.sep (fun p => ?_)⟩
  obtain ⟨_, h, c, m⟩ := approx (p + 3 * life)
  have s := (ha.op_volume hx ((ha.sub hv h).reprice (fun y hy => c y hy))).congr
    (ha.op_sub hx hv h)
  rw [add_sub_cancel_right] at s
  simpa only [sub_sub_sub_cancel_right] using s.sub (m.mono (by price []))

theorem voice_limit (hj : j < 15)
    (approx : ∀ p, ∃ g, R.Voice j v a g ∧ R.Soft p (f - g) ∧ Volume p (t - R.op a g x)) :
    ∃ k, R.Voice j v a k ∧ Unison (R.op a k x) t := by
  have l : R.Line ftn j 0 v (fun y => (f y).1) := line_limit ha.heat fun p =>
    let ⟨_, h, s, _⟩ := approx p; ⟨_, h.line, s.field⟩
  have hold := (ha.tones.dsnap l (by decide) ha.tollSong ha.tuned).1
  let k := fun y => (R.dsnap (bookG a) (fun y => (f y).1) y, (f y).2)

  have hk : R.Knows v (fun y => (f y).2) := Scope.Knows.approx R.valid fun p =>
    let ⟨_, h, s, _⟩ := approx p; ⟨_, h.knows, fun y hy => (s.knob y hy).sub_symm⟩
  refine ⟨k, ha.exact_of_approx hx hold ⟨hold.toLyric, hk.mono (by price [R.dollars]),
    fun y hy => even_limit
      (fun p => let ⟨_, h, s, _⟩ := approx p; ⟨_, h.sheet.even y hy, s.knob y hy⟩)⟩ ?_⟩
  intro p
  obtain ⟨_, h, s, m⟩ := approx (p + R.bend)
  have d := ha.damp hj l h.hold s.field.all
  rw [add_sub_cancel_right] at d
  exact ⟨_, h, fun y hy => ⟨fun θ z hz => d y hy θ z (field_shell ▸ hz),
    costK_iff.mpr ((s.knob y hy).mono (by price [R.dollars]))⟩, m.mono (by price [R.dollars])⟩

end State

/-! ## The linear step and iteration -/

structure Boost (R : Room X) (a : Songbook X) (x : X) : Prop where
  step {j j' v τ} :
    R.State j a → R.Tall v → R.Score j v τ → R.Compatible a τ →
    j < j' → j' < 15 →
    ∃ f u, R.Voice j' (baseCost v) a f ∧ R.Score j' (v + gain) u ∧ R.Compatible a u ∧
      Unison (R.op a f x + u x) (τ x)

/-- A compatible representative for the error after the partial sum f. -/
structure Remainder (R : Room X) (a : Songbook X) (x : X) (t : Note) (j v e : ℝ)
    (f : X → Burden) : Prop where
  voice : R.Voice j (baseCost v) a f
  score : ∃ τ, R.Score j e τ ∧ R.Compatible a τ ∧ Unison (R.op a f x + τ x) t

variable {e : ℝ} {τ : Tune X}

namespace Remainder

theorem volume (h : R.Remainder a x t j v e f) (hx : x ∈ R.F.dom) :
    Volume (e - 2 * life) (t - R.op a f x) := by
  obtain ⟨_, s, _, m⟩ := h.score
  apply (s.volume hx).congr
  simpa only [add_sub_cancel_left] using m.sub (Unison.refl (t := R.op a f x))

variable (ha : R.State j a) (hx : x ∈ R.F.dom)
include ha hx

theorem zero (hs : R.Score j v τ) (hc : R.Compatible a τ) :
    R.Remainder a x (τ x) j v v 0 :=
  ⟨ha.zero, τ, hs, hc, by
    simpa only [zero_add] using (ha.op_zero hx).add (Unison.refl (t := τ x))⟩

theorem improve (h : R.Remainder a x t j v e f)
    (boost : R.Boost a x) (hv : R.Tall v) (hle : v ≤ e)
    (hj : j < j') (end_ : j' < 15) :
    ∃ g, R.Remainder a x t j' v (e + gain) g ∧ R.Soft (baseCost e) (g - f) := by
  obtain ⟨_, s, c, m⟩ := h.score
  obtain ⟨g, u, k, z, d, y⟩ := boost.step ha (hv.mono hle) s c hj end_
  have ha' := ha.reheat k.heat hj.le
  have l := h.voice.reheat k.heat hj.le
  refine ⟨f + g, ⟨ha'.add l (k.mono (by price [hle])), u, z, d, ?_⟩, by
    rw [add_sub_cancel_left]; exact k.soft⟩
  apply ((ha'.op_add hx l k).add Unison.refl).trans
  rw [add_assoc]
  exact (Unison.refl.add y).trans m

end Remainder

theorem chain {Y : Type} (p : ℕ → Y → Prop) (q : ℕ → Y → Y → Prop)
    {y : Y} (hy : p 0 y) (step : ∀ n z, p n z → ∃ u, p (n + 1) u ∧ q n z u) :
    ∃ r : ℕ → Y, (∀ n, p n (r n)) ∧ ∀ n, q n (r n) (r (n + 1)) := by
  let r := Nat.rec (motive := fun n => {z // p n z}) ⟨y, hy⟩
    (fun n z => ⟨(step n z.val z.property).choose, (step n z.val z.property).choose_spec.1⟩)
  exact ⟨fun n => (r n).val, fun n => (r n).property,
    fun n => (step n _ (r n).property).choose_spec.2⟩

theorem last_voice {g : ℕ → X → Burden}
    (inc : ∀ n, R.Soft (baseCost (grow v n)) (g (n + 1) - g n)) :
    ∃ f, ∀ n, R.Soft (baseCost (grow v n)) (f - g n) := by
  refine ⟨fun x => (fun θ y => endpoint (fun n => (g n x).1 θ y),
    endpoint (fun n => (g n x).2)), fun n => ⟨?_, ?_⟩⟩

  · intro x hx θ y hy
    have i (m) : Price (baseCost (grow v m)) ((g (m + 1) x).1 θ y - (g m x).1 θ y) :=
      (inc m).field x hx θ y hy
    exact tail_limit v _ i (endpoint_convs v _ i) n
  · intro x hx
    have i (m) : Price (baseCost (grow v m)) ((g (m + 1) x).2 - (g m x).2) :=
      (inc m).knob x hx
    exact tail_limit v _ i (endpoint_convs v _ i) n

namespace Boost

variable (boost : R.Boost a x) (hx : x ∈ R.F.dom) (ha : R.State j a)
  (hs : R.Score j v τ) (hc : R.Compatible a τ) (hj : j < j') (end_ : j' < 15)
include boost hx ha hs hc hj end_

theorem solve_big (hv : R.Tall v) :
    ∃ f, R.Voice j' (baseCost v) a f ∧ Unison (R.op a f x) (τ x) := by
  have heat : Heat j' := ⟨ha.heat.1.trans hj.le, end_.le⟩
  have le (n) : j ≤ hotter j j' n := by
    induction n with
    | zero => rw [hotter]
    | succ n ih => exact ih.trans (hotter_succ hj n).le
  have h (n) : Heat (hotter j j' n) :=
    ⟨ha.heat.1.trans (le n), (hotter_lt hj n).le.trans end_.le⟩
  have z : R.Remainder a x (τ x) (hotter j j' 0) v (grow v 0) 0 := by
    rw [hotter, grow_zero]
    exact .zero ha hx hs hc

  obtain ⟨g, r, inc⟩ := chain
    (fun n => R.Remainder a x (τ x) (hotter j j' n) v (grow v n))
    (fun n f g => R.Soft (baseCost (grow v n)) (g - f)) z (fun n f k => by
      rw [grow_succ]
      exact k.improve (ha.reheat (h n) (le n)) hx boost hv (le_grow v n)
        (hotter_succ hj n) ((hotter_lt hj _).trans end_))
  obtain ⟨f, d⟩ := last_voice inc
  apply (ha.reheat heat hj.le).voice_limit hx end_ (f := f)
  intro p
  obtain ⟨n, hn⟩ := grow_past v (p + 2 * life)
  exact ⟨_, (r n).voice.reheat heat (hotter_lt hj n).le,
    (d n).mono (by price [hn]), ((r n).volume hx).mono (by price [hn])⟩

theorem solve : ∃ f, R.Voice j' (baseCost v) a f ∧ Unison (R.op a f x) (τ x) := by
  let w := PierceCost - v
  have hv : R.Tall (w + v) := by
    rw [show w + v = PierceCost from sub_add_cancel ..]; exact R.tall_big
  obtain ⟨f, h, m⟩ := boost.solve_big hx ha (hs.smul (Price.mon w)) (hc.smul hs ha _) hj end_ hv
  have p : Price (-w) (mon w)⁻¹ := by zprice []
  have a' := ha.reheat h.heat hj.le
  refine ⟨_, (a'.smul h p).mono (by price []), (a'.op_smul hx h _).trans ?_⟩
  simpa only [Pi.smul_apply, inv_smul_smul₀ (show mon w ≠ 0 by zprice [])] using m.smul (mon w)⁻¹

end Boost

end Room

end Voice

/-!
# Linearizing the increment

ADS qscreen, qpre. At a quiet state, given compatible forcing,
we run a small one-parameter family of increments, obtaining a
tangent for which the linearized load is correct up to cheaper error.
Since the base state solves exactly, we know (collar work theory)
that this linearized load is compatible there too.
Hence we can iterate with that error.
-/

section Servo

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable [WinderTheory] [BraceTheory] [LinearTheory] [WidthTheory]
  [BellTheory] [ArcTheory] [KmanTheory] [Neck.ExpansionTheory]
variable [PaletteTheory] [Cal.ZoomTheory] [Collar.Theory]
variable [Feedback] [RelayTheory] [CollarTheory]

namespace Room

variable {R : Room X} {j j' v w : ℝ} {a b : Songbook X} {p : X → WallTen} {x : X}

/-! ## The radial collar -/

theorem Outfit.radial (h : R.Outfit j a) (hx : x ∈ R.F.dom)
    (θ y) (hy : y ∈ fieldSet ftn) (hc : (R.F.strip x).Collar y) :
    FG.Radial (bookG a x θ) y := by
  have e := h.line.radial x hx θ y hy hc
  have t := ((h.tones.bg_master 1).metric.ready x hx).radialCollar θ y hy.2.2 hc
  unfold FG.Radial at t ⊢
  simp only [FG.RadialVar, Pi.sub_apply, Matrix.sub_mulVec, sub_eq_zero] at *
  exact e.trans t

def collarStart (k : ℝ) := 1 - mon (k + 2)

theorem collar_mem (R : Room X) : collarStart R.k ∈ Set.Ioo gate 1 := by
  unfold collarStart gate
  constructor <;> kgrow [R.dollars.1]

theorem collar (hx : x ∈ R.F.dom) {y} (hy : y ∈ shell (collarStart R.k) 1) :
    (R.F.strip x).Collar y := by
  apply (R.valid.family.plan x hx).strip.collar_of_high
  have hr : krad (space y) ≤ 1 := hy.2
  have hl : 1 - mon (R.k + 2) ≤ krad (space y) := hy.1
  rw [kZ, KSph.factor, ← krad_sq]
  generalize krad (space y) = r at *
  have hn : 1 + r ^ 2 ≠ 0 := by positivity
  rw [show 2 / (1 + r ^ 2) - 1 = (1 - r) * (1 + r) / (1 + r ^ 2) by field_simp; ring]
  have hp : Price (R.k + 2) (1 - r) :=
    (Price.mon _).of_le (sub_nonneg.mpr hr) (by linarith only [hl])
  have hi : Price 0 (1 + r ^ 2)⁻¹ := by kgrow [sq_nonneg r]
  zprice [hp, hi, R.dollars.1]

/-! ## Differentiating error bounds -/

theorem delta_mem : delta ∈ nhdsZ 0 := mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : K → A} {b d : A}

theorem center_arc (h : Arc f) : HolAt f 0 :=
  ⟨_, delta_eq_disc ▸ h.hol⟩

theorem diff_cost (h : Arc f) (p : ∀ z ∈ delta, Price v (f z - b - z • d)) :
    Price v (d - difZ f 0 1) := by
  have t : Arc (fun z : K => z • d) := Arc.id.smul (.const _)
  have q := ((h.sub (.const _)).sub t).price_difZ p zero_mem_delta Price.one
  have c := center_arc h
  rw [add_zero, (c.sub (.const b)).difZ_sub (center_arc t) 1, c.difZ_sub (.const _),
    difZ_const, sub_zero, HolAt.id.difZ_smul (.const d), difZ_id, one_smul, zero_smul,
    add_zero] at q
  exact q.sub_symm

theorem diff_small (h : Arc f) (p : ∀ z ∈ delta, Price v (f z - b)) :
    Price v (difZ f 0 1) := by
  have q := (diff_cost h (d := 0) (b := b)
    (fun z hz => by rw [smul_zero, sub_zero]; exact p z hz)).sub_symm
  rwa [sub_zero] at q

theorem diff_weight (h : Arc f) {c : K}
    (p : ∀ z ∈ delta, Price v (c • (f z - b - z • d))) :
    Price v (c • (d - difZ f 0 1)) := by
  rw [smul_sub, ← (center_arc h).difZ_const_smul]
  exact diff_cost ((Arc.const c).smul h) (b := c • b) (fun z hz => by
    rw [smul_comm z c, ← smul_sub, ← smul_sub]; exact p z hz)

end

theorem radial_diff {f : K → KMat 4 4} (hf : Arc f) {A y}
    (h : ∀ z ∈ delta, (f z - A) *ᵥ y = 0) :
    difZ f 0 1 *ᵥ y = 0 := by
  let L : KMat 4 4 →ₗ[K] KV 4 :=
    { toFun := fun M => M *ᵥ y
      map_add' := fun _ _ => Matrix.add_mulVec ..
      map_smul' := fun _ _ => Matrix.smul_mulVec .. }
  have e : (fun z => L (f z)) =ᶠ[nhdsZ 0] (fun _ => L A) := by
    filter_upwards [delta_mem] with z hz
    rw [← sub_eq_zero, ← map_sub]
    exact h z hz
  change L _ = _
  rw [← (center_arc hf).difZ_linear, difZ_congr e, difZ_const]

theorem read_var {f} (h : PathK f) (i) :
    readK (varK f) i = difZ (fun z => readK (f z) i) 0 1 :=
  let c := center_arc (h i)
  Prod.ext (c.difZ_fst _) (Prod.ext
    ((c.snd.difZ_fst _).trans (congrArg Prod.fst (c.difZ_snd _)))
    ((c.snd.difZ_snd _).trans (congrArg Prod.snd (c.difZ_snd _))))

/-! ## Differentiating the family -/

/-- The arc property on the working domain. -/
theorem Sheet.path {f} (h : R.Sheet j v f) (hj : Heat j) {u}
    (hp : R.F.paths u (fun _ => id))
    (hq : ∀ z ∈ delta, High R.w (R.Q (u z) - R.Q (u 0))) :
    PathB ftn (fun z => f (u z)) where
  bulk θ y hy := h.field.arc (R.scope hj) full hp (fun _ => hq) θ y
    (HearWork.field_thru (R.range (u 0)) ftn (field_shell ▸ hy))
  screen := by
    rintro ⟨t, n⟩
    simpa only [id_eq, mul_div_cancel_right₀ t pm.ne'] using! h.knows.arc hp (t * ftn) n

variable {hx : x ∈ R.F.dom}

variable {f : K → Burden}

theorem Sheet.arc (h : (R.focus hx).Sheet j v f) (hj : Heat j) :
    PathB ftn f :=
  h.path hj Curve.path (fun z _ => show High _ (R.Q x - R.Q x) by rw [sub_self]; exact .zero)

theorem Sheet.focus {g} (h : R.Sheet j v g) (hj : Heat j) (hx : x ∈ R.F.dom) :
    (R.focus hx).Sheet j v (fun _ => g x) :=
  ⟨focus_lyric hx h.lyric hj, Curve.knows (R := R.range x) (h.knows.knows x hx),
    fun _ _ => h.even x hx⟩

/-- Given symmetry (here via a neat representative), can vary a sheet. -/
theorem Sheet.vary (h : (R.focus hx).Sheet j v f) (hj : Heat j) {t}
    (hn : NeatB ftn t) (he : SameB ftn (varB f) t) :
    (R.focus hx).Sheet j v (fun _ => varB f) := by
  have a := h.arc hj
  have s (z) (hz : z ∈ delta) : (R.focus hx).Sheet j v (fun _ => f z) :=
    h.focus hj (x := z) hz
  refine ⟨⟨?_, fun _ _ θ y hy => ?_, fun _ _ => ?_⟩, ?_, fun _ _ => he.2 ▸ hn.evenK⟩
  · rw [pitch_zero]
    exact Scope.FieldOK.difZ (u := fun z _ => (f z).1) ((R.focus hx).scope hj) full
      (fun z hz => (s z hz).field) (fun _ _ θ y hy => a.bulk θ y (field_shell ▸ hy))
  · rw [he.1 θ y (field_shell ▸ hy)]
    exact hn.symm _ _ (field_shell ▸ hy)
  · rw [invt_iff]
    have t' : InvtT t.1 (fieldSet ftn) := field_shell ▸ hn.invt
    intro θ y hy
    rw [he.1 θ y (field_shell ▸ hy), he.1 θ _ (field_shell ▸ parity_field hy)]
    exact invt_iff.mp t' θ y hy
  · exact Scope.Knows.dif (a := fun z _ => (f z).2) (R.focus hx).valid
      (fun z hz => (s z hz).knows) (fun _ _ t n => a.screen (t, n))

def chord (u : Songbook K) := fun z => (u z).sound

abbrev fixedSong (u : Songbook K) : Songbook K := fun _ => u 0

def sounded (R : Room X) (a : Songbook X) : Tune X :=
  fun y => ((R.residual a 0 y).1, Lab.mom (R.σ y) (bookG a y))

theorem sounded_eq : R.sounded a = R.residual a 0 := by
  funext y
  exact Prod.ext rfl (sub_zero _).symm

/-- Vary the equation in the family at the center. -/
def diffLoad (hx : x ∈ R.F.dom) (u : Songbook K) : Burden :=
  varB (fun z => ((R.focus hx).sounded u z).1)

def diffMom (hx : x ∈ R.F.dom) (u : Songbook K) : WallTen :=
  fun θ y => difZ (fun z => brass ((R.focus hx).sounded u) z θ y) 0 1

def diffTune (hx : x ∈ R.F.dom) (u : Songbook K) : Tune K :=
  fun _ => (diffLoad hx u, diffMom hx u)

def variation (u : Songbook K) : K → Burden := fun _ => varB (chord u)

namespace State

theorem sounded_score (h : R.State j a) : R.Score j (-life) (R.sounded a) := by
  rw [sounded_eq]; exact h.score hymn_zero

variable {u : Songbook K} (h : (R.focus hx).State j u)
include h

theorem frozen : (R.focus hx).State j (fixedSong u) :=
  h.focus (x := 0) zero_mem_delta

theorem trail :
    Trail R.N (R.σ x) (fun _ => R.Q x) (chord u) where
  inside _ hz := h.inside hz
  path := h.sheet.arc h.heat
  arc := .const _
  small _ _ := by rw [sub_self]; exact .zero

  collar :=
    ⟨_, R.collar_mem, fun z hz θ y hy => h.radial (x := z) hz θ y
      (by rw [field_shell]; exact ⟨R.collar_mem.1.le.trans hy.1, hy.2⟩) (collar hx hy)⟩
  width := ⟨R.w + life, fun z hz =>
    ((h.fieldAt (x := z) hz).regularZ (h.scope.range z hz)).mono (fun _ hy =>
      ⟨trivial, HearWork.field_thru _ _ (field_shell ▸ hy.2)⟩)⟩
  price := ⟨0, fun z hz =>
    let c := h.sheet.cost h.heat (x := z) hz
    ⟨c.bulk, c.screen⟩⟩

theorem trim :
    Trim R.N (R.σ x) (fun _ => R.Q x) (chord u) (varB (chord u)) :=
  CollarTheory.fixed h.trail

theorem variation_voice :
    (R.focus hx).Voice j 0 (fixedSong u) (variation u) := by
  have t := h.trim.tangent
  have w := h.sheet.vary h.heat t.neat (.refl ..)
  refine ⟨h.heat,
    ⟨w.lyric, ?_, fun _ _ => t.fit.coef1, fun _ _ => t.fit.atf, fun _ _ => t.fit.odd⟩,
    w.knows, fun _ _ => t⟩
  intro _ _ θ y hy hc
  exact radial_diff (h.trail.path.bulk θ y (field_shell ▸ hy))
    (fun z hz => h.radial (x := z) hz θ y hy hc)

theorem diff_unison (z) :
    Unison (diffTune hx u z) ((R.focus hx).op (fixedSong u) (variation u) z) := by
  refine ⟨?_, funext (fun θ => funext (h.trim.mom θ))⟩
  have p : PathTone R.N (fun _ => R.χ x) :=
    ⟨fun _ _ => R.consent.tone x hx, ⟨_, fun _ _ => R.consent.cost x hx⟩, fun _ => .const _⟩
  have s := CollarTheory.var_load h.trail p
  have e : Kiosk.variation (fun _ => R.χ x) = 0 := funext (fun _ => difZ_const ..)
  rw [e] at s
  apply s.trans
  change SameB _ (_ + _) (dLoad R.N _ _ (chord u 0) _ _)
  conv_rhs => rw [← add_zero (dLoad ..)]
  exact (SameB.refl ..).add (h.ledger (x := 0) zero_mem_delta).feed_zero

theorem diff_score :
    (R.focus hx).Score j (-life - 2 * life) (diffTune hx u) := by
  have b := h.variation_voice
  have t := b.tangent 0 zero_mem_delta
  have s := h.sounded_score.sheet.vary h.heat
    ((h.frozen.audit zero_mem_delta).dLoad_neat t) (h.diff_unison 0).load
  have e : brass (diffTune hx u) = brass ((R.focus hx).op (fixedSong u) (variation u)) :=
    funext (fun z => (h.diff_unison z).wall)
  have g : (R.focus hx).Hymn (-life - 2 * life) (brass (diffTune hx u)) :=
    e ▸ (b.mom h.frozen).mono (by price [(R.focus hx).dollars])
  exact s.score g h.heat

theorem diff_compatible {p}
    (hs : (R.focus hx).Solves (fixedSong u) p) :
    (R.focus hx).Compatible (fixedSong u) (diffTune hx u) :=
  fun z hz =>
    let t := h.variation_voice.tangent z hz
    (cabinOps hz).aligned_congr (h.frozen.inside hz).neat
      ((h.frozen.audit hz).dLoad_neat t) (h.diff_score.neat hz)
      (CollarTheory.aligned_dLoad (h.frozen.quiet hs hz) t)
      (h.diff_unison z).load.symm

end State

/-! ## Linearizing a step -/

theorem Compatible.sub {s t} (h : R.Compatible a s) (k : R.Compatible a t)
    (ha : R.State j a) (hs : R.Score j v s) (ht : R.Score j w t) :
    R.Compatible a (s - t) :=
  fun x hx => (cabinOps hx).aligned_sub (ha.inside hx).neat
    (hs.neat hx) (ht.neat hx) (h x hx) (k x hx)

namespace Step

variable {u : Songbook K} {t : Note}
variable (h : (R.focus hx).Step j v (fixedSong u) u (fun z => z • t))
include h

/-- Size of the tangent. -/
theorem voice : (R.focus hx).Voice j (baseCost v) (fixedSong u) (variation u) := by
  refine h.new.variation_voice.reprice (fun _ _ => ⟨?_, ?_⟩)
  · intro θ y hy
    exact diff_small (h.new.trail.path.bulk θ y hy) (b := bookG u 0 θ y)
      (fun z hz => h.osc.field z hz θ y (field_shell ▸ hy))
  · intro i
    change Price _ (readK (varK (knob u)) i)
    have p : PathK (knob u) := h.new.trail.path.screen
    rw [read_var p]
    exact diff_small (p i) (b := readK (knob u 0) i)
      (fun z hz => costK_iff.mpr (h.osc.knob z hz) i)

theorem sounded : (R.focus hx).Score j (v + gain)
    ((R.focus hx).sounded u - (R.focus hx).sounded (fixedSong u) - fun z => z • t) := by
  rw [sounded_eq, sounded_eq]
  exact h.accurate 0 hymn_zero

/-- Size of the new error. -/
theorem error (ht : (R.focus hx).Score j w (fun _ => t)) :
    (R.focus hx).Score j (v + gain) ((fun _ => t) - diffTune hx u) := by
  let S := (R.focus hx).sounded u
  have p := h.new.sounded_score.sheet.arc h.new.heat
  apply ((ht.mono (min_le_left ..)).sub (h.new.diff_score.mono (min_le_right ..))).reprice
  · intro _ _ θ y hy
    exact diff_weight (p.bulk θ y (field_shell ▸ hy)) (b := strings S 0 θ y)
      (fun z hz => (h.sounded.weighted hz).price θ y hy)
  · intro _ _
    apply costK_iff.mp
    intro i
    change Price _ (readK t.1.2 i - readK (varK (winds S)) i)
    have k : PathK (winds S) := p.screen
    rw [read_var k]
    exact diff_cost (k i) (b := readK (winds S 0) i)
      (fun _ hz => costK_iff.mpr (h.sounded.screen hz) i)
  · intro _ _ θ y
    have a : Arc (fun z => brass S z θ y) := by
      simpa only [Box.turnW, id_eq, sub_add_cancel] using
        h.new.sounded_score.hymn.face.arc Curve.path θ y
    exact diff_cost a (b := brass S 0 θ y) (fun _ hz => h.sounded.percussion hz θ y)

end Step

/-! ## The step property -/

variable {s : Stride}

theorem boost {u : Act} {p}
    (hs : Strides s) (he : (R.focus hx).Solves (fun _ => u) p) :
    (R.focus hx).Boost (fun _ => u) 0 where
  step {j j' v τ} ha hv ht hc hj end_ := by
    let F := R.focus hx
    let t := τ 0
    have hn : F.Score j v (fun _ => t) := ht.focus (x := 0) zero_mem_delta
    have cn : F.Compatible (fun _ => u) (fun _ => t) :=
      fun _ _ => hc 0 zero_mem_delta
    obtain ⟨b, h, e⟩ := ha.advance hs hj end_ hv (hn.change (curve_item hx)) (cn.change ha hn id)
    have eq : (fun _ => u) = fixedSong b :=
      funext (fun _ => (e 0 (zero_smul K _)).symm)
    rw [eq] at h he cn ⊢
    have tn := hn.reheat h.new.heat hj.le
    refine ⟨_, _, h.voice, h.error tn,
      cn.sub (h.new.diff_compatible he) h.new.frozen tn h.new.diff_score, ?_⟩
    apply ((h.new.diff_unison 0).symm.add Unison.refl).trans
    rw [Pi.sub_apply, add_sub_cancel]
    exact .refl

/-! ## The linear solve, individual setup -/

/-- Output on a bulk plus screen force. -/
structure Response (R : Room X) (x : X) (a : Songbook X) (v : ℝ) (f h : Burden) : Prop where
  tangent : Tangent R.N (R.σ x) (R.Q x) (a x).sound h
  mom : dmom (R.σ x) (bookG a x) h.1 = 0
  load : SameB ftn (dLoad R.N (R.σ x) (R.Q x) (a x).sound (R.χ x) h) f
  full : (R.range x).Full 15 v h.1
  knows : (R.range x).Knows v h.2
  radial (θ y) : y ∈ shell gate 1 → (R.F.strip x).Collar y → FG.RadialVar (h.1 θ) y
  face : (R.F.plan x).Face R.k (Lab.dDrive (R.σ x) h.1)

theorem State.respond (ha : R.State j a) (he : R.Solves a p) (hs : Strides s)
    (hj : j < 15) (hx : x ∈ R.F.dom) {g : Burden}
    (hn : NeatB ftn g) (hc : Kiosk.Compatible (R.σ x) (R.Q x) (a x).sound g)
    (hf : (R.range x).Full j v g.1) (hk : (R.range x).Knows v g.2) :
    ∃ h, R.Response x a (v - 10 * life) g h := by
  let F := R.focus hx
  have hz : 0 ∈ F.F.dom := zero_mem_delta
  have t : F.Solves (fun _ => a x) (fun _ => p x) :=
    ⟨fun _ _ => he.van x hx, fun _ _ => he.mom x hx⟩
  have m : F.Sheet j v (fun _ => g) :=
    sheet_of_neat (fun _ _ => hn) (Curve.field hf (ha.scope.range x hx)) (Curve.knows hk)
  obtain ⟨j', h1, h2⟩ := exists_between hj
  obtain ⟨_, k, d⟩ := (boost hs t).solve hz (ha.focus hx)
    (m.score hymn_zero ha.heat) (fun _ _ => hc) h1 h2
  have l := (k.reheat F.valid.heat h2.le).mono (show v - 10 * life ≤ _ by price [])
  have drive := (F.tones l.heat).dDrive l.line (by decide)
  exact ⟨_, l.tangent 0 hz, d.wall, d.load, l.sheet.fieldAt l.heat hz, l.knows.knows 0 hz,
    fun θ y hy => l.line.radial 0 hz θ y (field_shell ▸ hy), drive.face.face 0 hz⟩

end Room

end Servo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore
