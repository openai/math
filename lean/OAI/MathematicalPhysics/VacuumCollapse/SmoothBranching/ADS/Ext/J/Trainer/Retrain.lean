module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.TrainerPull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RG.RG
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Updating a quiet pilot

A local stationary input metric in rig coordinates, agreeing with
a trained resting metric to some high price, can be turned into a
new resting metric. For this:

* Restore Gaussian gauge. Compare against the old resting metric,
  which would need no coordinate correction: so the map differs
  from identity to (at least) that price.
* Globalize just the change by clipping the argument in the normal
  variable.
* We thus preserve the comparison price, and all plane jet
  conditions. Vacuum is needed (and obtained) only on the sleeve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Ultra Set Filter T.Glide
open scoped Matrix

local notation "Jac" => T.Glide.jac
local notation "Mat" => KMat 4 4

variable [Zoom] {w v δ : ℝ} {g h : Metric} {G : Rest}

/-! ## Extending by clipping a normal argument -/

private def squash (v : ℝ) (a : K) : K :=
  a * (1 - mon (-v) * a).smoothTransition * (1 + mon (-v) * a).smoothTransition

@[no_expose] def clip (v : ℝ) (y : K4) : K4 := ![y 0, y 1, squash v (y 2), y 3]

theorem clip_id {y} (hy : y ∈ sleeve v) : clip v y = y := by
  have r : High 0 (mon (-v) * y 2) := by zprice [show High v (y 2) from hy]
  have t : squash v (y 2) = y 2 := by
    rw [squash, K.smoothTransition.one_of_small, K.smoothTransition.one_of_small, mul_one, mul_one]
    · simpa using r.neg
    · simpa using r
  rw [clip, t]
  ext i; fin_cases i <;> rfl

private theorem squash_price (a : K) : Price v (squash v a) := by
  rw [squash]
  rcases le_or_gt (1 - mon (-v) * a) 0 with h|h
  · rw [K.smoothTransition.zero_of_nonpos h, mul_zero, zero_mul]; exact Price.zero
  rcases le_or_gt (1 + mon (-v) * a) 0 with k|k
  · rw [K.smoothTransition.zero_of_nonpos k, mul_zero]; exact Price.zero
  have b : |mon (-v) * a| ≤ |1| := by rw [abs_one, abs_le]; constructor <;> linarith
  have p := Price.one.of_abs_le b
  zprice [p, Price.smoothTransition (1 - mon (-v) * a), Price.smoothTransition (1 + mon (-v) * a)]

theorem clip_mem (hv : w < v) (y) : clip v y ∈ sleeve w := (squash_price _).high hv

theorem clip_rate [ArcTheory] [ElemTheory] (hv : 0 < v) :
    ShiftRate v univ (clip v) := by
  have i := (ShiftRate.id (U := (univ : Set K4)) (show 0 ≤ (0 : ℝ) from le_rfl))
  have r : ShiftRate v univ (fun y : K4 => mon (-v) * y 2) :=
    ((i.apply 2).const_smul (Price.mon _) hv.le).mono (zero_add _).le
  have step {f : K4 → K} (h : ShiftRate v univ f) :
      Adapted v univ (fun y => (f y).smoothTransition) :=
    ⟨h.lifts.smoothTransition,
      fun y hy => (hol_smoothTransition _).comp (h.hol y hy) (fun _ => h.diff y hy _)⟩
  have h : ShiftRate v univ (fun y : K4 => squash v (y 2)) :=
    ⟨(((i.mono hv.le).apply 2).toAdapted.mul (step ((ShiftRate.const _).sub r))).mul
       (step ((ShiftRate.const _).add r)),
     fun _ _ _ _ => ((squash_price _).high hv).sub ((squash_price _).high hv)⟩
  rw [show clip v = _ from funext (fun y => by rw [clip])]
  apply ShiftRate.pi
  intro j; fin_cases j
  · exact (i.apply _).mono hv.le
  · exact (i.apply _).mono hv.le
  · exact h
  · exact (i.apply _).mono hv.le

structure Global (v : ℝ) (g : Metric) : Prop where
  adapted : Adapted v univ g
  symm : SymF g
  still : Still g
  rev : revF g = g

theorem globalize [ArcTheory] [ElemTheory] (hw : 0 ≤ w) (l : w < v)
    (a : Adapted w (sleeve w) g) (r : Rig w g) : Global (v+w) (g ∘ clip v) where
  adapted := a.comp_shift (clip_rate (hw.trans_lt l)) (fun _ _ => clip_mem l _) hw
  symm _ := r.symm _ (clip_mem l _)
  still y b u i hi := by
    have e : clip v (y + shift4 b u i) = clip v y + shift4 b u i := by
      ext j; fin_cases j <;> simp [clip, shift4]
    rw [Function.comp_apply, e]
    exact r.shift _ (clip_mem l y) b u i hi
  rev := by
    have e (y) : clip v (rev y) = rev (clip v y) := by
      ext j; fin_cases j <;> rfl
    funext y
    rw [revF_eq_twist, Function.comp_apply, e, ← revF_eq_twist]
    exact r.rev _ (clip_mem l y)

theorem Global.mono (a : Global w g) (l : w ≤ v) : Global v g :=
  { a with adapted := a.adapted.mono l }

theorem Global.uniform (a : Global w g) : UniformZ w g :=
  ⟨a.adapted.lifts, fun _ => a.adapted.hol _ trivial⟩

theorem Global.rig (a : Global w g) (v : ℝ) : Rig v g :=
  ⟨fun _ _ => a.symm _, fun _ _ => a.still _, fun _ _ => congrFun a.rev _⟩

theorem Global.add (a : Global w g) (b : Global w h) : Global w (g+h) where
  adapted := a.adapted.add b.adapted
  symm y := (a.symm y).add (b.symm y)
  still y _ _ _ hi := congrArg₂ (· + ·) (a.still y _ _ _ hi) (b.still y _ _ _ hi)
  rev := by
    funext y
    rw [revF_eq_twist, Pi.add_apply, twist_add, ← revF_eq_twist, ← revF_eq_twist, a.rev, b.rev]
    rfl

/-! ## Stability of pilot conditions -/

structure Robust (A : Mat) : Prop where
  price : Price 0 A
  det : ExactPrice 0 A.det
  sign : A.det < 0
  transverse : ExactPrice 0 (A⁻¹ 3 3)
  pos : 0 < A⁻¹ 3 3

theorem Robust.stable [ArcTheory] {A B : Mat} (a : Robust A) (d : High 0 (B - A)) :
    Robust B := by
  have i : Rate 0 {A} (fun X => X) := Rate.id le_rfl (by simpa using a.price)
  have det : Rate 0 {A} Matrix.det := by simpa only [mul_zero] using i.det le_rfl
  have inv : Rate 0 {A} (fun X => X⁻¹ 3 3) := by
    simpa using (i.matrix_inv (s := 0) (by simpa using a.det.low) le_rfl le_rfl).entry 3 3
  have d₁ := det.high_diff rfl d le_rfl
  have d₂ := inv.high_diff rfl d le_rfl
  simp only [mul_zero, sub_zero] at d₁ d₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using d.price.add a.price
  · simpa using a.det.add d₁
  · have e := d₁.abs_lt a.det.low
    rw [abs_of_neg a.sign, abs_lt] at e
    linarith
  · simpa using a.transverse.add d₂
  · have e := d₂.abs_lt a.transverse.low
    rw [abs_of_pos a.pos, abs_lt] at e
    linarith

private theorem frame_mono {f : Frame} (a : f.Valid w) (e : w ≤ v) : f.Valid v := by
  have m {u} (h : Plane.Reg u w) : Plane.Reg u v :=
    { h with hol := fun s => (h.hol s).mono (disc_anti e) }
  have p := a.plane
  have t := a.drift
  have l := neg_le_neg e
  exact ⟨{ p with
            nonneg := p.nonneg.trans e
            A_reg := m p.A_reg
            B_reg := m p.B_reg
            C_reg := m p.C_reg
            ρ_reg := m p.ρ_reg
            ξ_reg := m p.ξ_reg },
         { t with
            ct_price := t.ct_price.mono l
            cz_price := t.cz_price.mono l
            cu_price := t.cu_price.mono l
            τ_price := t.τ_price.mono l
            dz_price := t.dz_price.mono l
            ct_inv_price := t.ct_inv_price.mono l
            cu_inv_price := t.cu_inv_price.mono l
            τ_inv_price := t.τ_inv_price.mono l },
         a.α_pos⟩

theorem vacuum_iff {y} (sym : (G.g y).IsSymm) (d : (G.g y).det ≠ 0) :
    G.Vacuum y ↔ residual G.lam G.g y = 0 := by
  rw [residual, sub_eq_zero]
  have a : EE.IsMetric (G.g y) := ⟨sym, isUnit_iff_ne_zero.mpr d⟩
  exact a.einstein_zero_iff (Fintype.card_fin _) ..

private theorem basis (i : Fin 4) : Price 0 (Pi.single i 1 : K4) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

private theorem contact_add [ArcTheory] [Cal.ZoomTheory] {p r}
    (c : PlaneJet p r g)
    (ag : Global w g) (ah : Global w h) (hp : Price δ h)
    (hw : 0 ≤ w) (d : r + 2*w ≤ δ) :
    PlaneJet p r (g+h) := by
  have val y i j : Price r (h y i j) := (hp y i j).mono (by linarith)
  have one y i j : Price r (EE.Spot.dm h y 2 i j) :=
    (((ah.adapted.entry i j).hol _ trivial).price_difZ_disc
      (fun y _ => hp y i j) mem_disc_self (basis 2)).mono (by linarith)
  have two y : Price r (EE.Spot.ddm h y 2 2 3 3) := by
    have t := (ah.adapted.entry 3 3).hol y trivial
    exact ((t.hol_difZ_const (WideZ.disc ..) _).price_difZ_disc
      (fun _ hz => t.price_difZ_disc (fun z _ => hp z 3 3) hz (basis 2))
      mem_disc_self (basis 2)).mono (by linarith)
  have gn (x) := Cal.niceM_zoom.mpr (ag.adapted.atZ (x := x) trivial)
  have hn (x) := Cal.niceM_zoom.mpr (ah.adapted.atZ (x := x) trivial)
  have dm x : EE.Spot.dm (g+h) x = _ := EE.Spot.dm_add (gn x) (hn x)
  have dd x : EE.Spot.ddm (g+h) x = _ := EE.Spot.ddm_add (gn x) (hn x)
  have comb {a b x : K} (ha : Price r (a-x)) (hb : Price r b) : Price r (a+b-x) := by
    rw [add_sub_right_comm]
    exact ha.add hb
  constructor
  · exact fun s => comb (c.yy s) (val ..)
  · exact fun s => comb (c.us s) (val ..)
  · exact fun s => (c.ys s).add (val ..)
  · intro s; rw [dm]; exact comb (c.d_ys s) (one ..)
  · exact fun s => (c.ss s).add (val ..)
  · intro s; rw [dm]; exact (c.d_ss s).add (one ..)
  · intro s; rw [dd]; exact comb (c.dd_ss s) (two _)

variable [Request] [Design] [Forecast] {s : Stage}

theorem trains_global (t : s.Trains G w) : Global w G.g :=
  ⟨⟨t.uniform.lifts, fun x _ => t.uniform.hol x⟩, t.timber.valid.sym, t.timber.valid.still,
   t.reversible⟩

theorem trains_robust (t : s.Trains G w) (y) : Robust (G.g y) :=
  ⟨t.timber.g_price y, t.timber.valid.det y, t.timber.valid.neg y,
    t.transverse.unit y, t.transverse.pos y⟩

theorem trains_row (t : s.Trains G w) (y) : G.g y 2 = RG.normalRow := by
  funext i
  rw [t.timber.gaussian, RG.normalRow, Pi.single_apply]

theorem trains_mono (t : s.Trains G w) (l : w ≤ v) : s.Trains G v :=
  { t with
    frame := frame_mono t.frame l
    uniform := ((trains_global t).mono l).uniform
    vacuum := fun y hy => t.vacuum y (sleeve_sub l hy) }

theorem trains_intro (c : s.Valid) (ax : IntK s.axial) (f : IntK s.fast⁻¹)
    (fr : s.frame.Valid w) (hw : w ≤ s.fy s.b')
    (a : Global w G.g) (lam : Price 0 G.lam)
    (r : ∀ y, Robust (G.g y)) (row : ∀ y, G.g y 2 = RG.normalRow)
    (jet : PlaneJet s.toPlane (4 * s.fy ((1 - s.β)/2)) G.g)
    (vac : ∀ y ∈ sleeve w, residual G.lam G.g y = 0) :
    s.Trains G w where
  valid := c
  axial := ax
  fast := f
  timber := {
    valid := ⟨⟨_,a.uniform⟩, a.still, a.symm, fun y => (r y).sign, fun y => (r y).det⟩
    gaussian := fun y i => by rw [row, RG.normalRow, Pi.single_apply]
    uniform := (a.mono hw).uniform
    g_price := fun y => (r y).price
    lam_price := lam
    contact := jet }
  transverse := ⟨fun y => (r y).pos, fun y => (r y).transverse⟩
  reversible := a.rev
  frame := fr
  uniform := a.uniform
  vacuum y hy := (vacuum_iff (a.symm y) (r y).det.ne_zero).mpr (vac y hy)

variable {a : ℝ} {Λ : K}

private theorem extend_train [ArcTheory] [ElemTheory] [Cal.ZoomTheory]
    (t : s.Trains G a) (ha : 0 < a) (hv : 3*a ≤ v) (bound : v ≤ s.fy s.b')
    (ad : Adapted a (sleeve a) h) (r : Rig a h)
    (row : ∀ y ∈ sleeve a, h y 2 = RG.normalRow)
    (vac : ∀ y ∈ sleeve a, residual Λ h y = 0)
    (d : s.fy (1.5 * s.cost) ≤ δ) (cl : Anchor.Close (sleeve a) δ h G.g)
    (lam : Price δ (Λ - G.lam)) :
    ∃ H, s.Trains H v ∧ H.lam = Λ ∧ G.Close H δ ∧ EqOn h H.g (sleeve v) := by
  let c := (h - G.g) ∘ clip (2*a)
  let H : Rest := ⟨Λ, G.g + c⟩
  have l : a < 2*a := by linarith
  have av : a ≤ v := by linarith
  have g0 := trains_global t
  have g1 := g0.mono av
  have ac : Global v c :=
    (globalize ha.le l (ad.sub (g0.adapted.restrict (subset_univ _)))
      (r.sub (g0.rig _))).mono (by linarith)
  have pc : Price δ c := fun y => cl _ (clip_mem l y)
  have d' : 0 < δ := by eprice [d, s.weight_pos]
  have e : EqOn h H.g (sleeve v) := by
    intro y hy
    change h y = G.g y + (h - G.g) (clip _ y)
    rw [clip_id (sleeve_sub (by linarith) hy), Pi.sub_apply]
    abel
  have ty := trains_mono t av
  refine ⟨H, trains_intro t.valid t.axial t.fast ty.frame bound (g1.add ac)
    ?_ ?_ ?_ ?_ ?_, rfl, ⟨?_, ?_⟩, e⟩
  · change Price 0 Λ
    rw [← sub_add_cancel Λ G.lam]
    exact (lam.mono d'.le).add t.timber.lam_price
  · intro y
    apply (trains_robust t y).stable
    change High 0 (G.g y + c y - _)
    rw [add_sub_cancel_left]
    exact (pc y).high d'
  · intro y
    change G.g y 2 + (h (clip _ y) 2 - G.g (clip _ y) 2) = _
    rw [trains_row t, trains_row t, row _ (clip_mem l y), sub_self, add_zero]
  · exact contact_add t.timber.contact g1 ac pc (by linarith) (by eprice [bound, d, s.weight_pos])
  · intro y hy
    have hy' := sleeve_sub av hy
    exact (residual_congr (ad.atZ hy')
      ((sleeve_eventually hy).mono fun _ hz => e hz)).symm.trans (vac _ hy')
  · change Price δ (G.g - (G.g + c))
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    exact pc.neg
  · rw [← neg_sub]
    exact lam.neg

/-! ## Re-Gaussianization with comparison -/

omit [Request] [Design] [Forecast] in
private theorem rev_rev (y : K4) : rev (rev y) = y := by
  ext i; fin_cases i <;> simp [rev]

private theorem good [ArcTheory] (t : s.Trains G w)
    (a : Adapted w (sleeve w) g) (r : Rig w g)
    (c : ∀ y ∈ sleeve w, High 0 (g y - G.g y)) :
    RG.Good w g where
  toAdapted := a
  nonneg := t.frame.plane.nonneg
  val hy := ((trains_robust t _).stable (c _ hy)).price
  det hy := ((trains_robust t _).stable (c _ hy)).det
  row hy := by rw [← trains_row t _]; exact (c _ hy).apply 2
  symm hy := r.symm _ hy
  toric hy u v := by
    have e := r.shift _ hy u v 0 IntK.zero
    rw [shift4, mul_zero] at e
    exact e
  periodic hy d := by
    obtain ⟨_,_,_,i,rfl⟩ := as_shift4 d.2.2.1 d.2.2.2
    exact r.shift _ hy _ _ _ i
  rev {y} hy i j := by
    change g (rev y) i j = _
    have e := r.rev _ (sleeve_rev hy)
    rw [revF, rev_rev] at e
    rw [← e]; rfl

/-- Mask with enhanced displacement and derivative estimates. -/
structure Feather (p : Params) (w δ : ℝ) (f : K4 → K4) : Prop extends Mask.Map p w f where
  value : ∀ v ≥ w, ∀ y ∈ sleeve v, Price (δ+v) (f y - y)
  jac : ∀ y ∈ sleeve w, Price δ (Jac f y - 1)

/-- Both directions of the Gaussian correction. -/
structure Wings (p : Params) (w δ : ℝ) (m : Mask) : Prop where
  guard : m.Guard p w
  enter : Feather p w δ m.enter
  leave : Feather p w δ m.leave

omit [Request] [Design] [Forecast] in
private theorem shiftNice {f} (n : RG.Nice w f) {y : K4} (hy : y ∈ sleeve w)
    (a u i : K) (hi : IntK i) : f (y + shift4 a u i) = f y + shift4 a u i := by
  have split (z : K4) :
      z + shift4 a u i = slide a u z + shift4 0 0 i := by
    rw [slide, add_assoc]
    congr 1
    ext j; fin_cases j <;> simp [shift4]
  have hs : slide a u y ∈ sleeve w := by
    change High _ (y 2 + 0)
    rw [add_zero]; exact hy
  have t : Turn 0 := by rw [Turn, zero_div]; exact IntK.zero
  rw [split, n.periodic hs ⟨rfl,t,rfl,turn_shift4 0 0 hi⟩, n.toric hy, ← split]

variable {p : Params} {f : K4 → K4} {m : Mask}

theorem Feather.mono (h : Feather p w δ f) (l : w ≤ v) : Feather p v δ f :=
  ⟨h.toMap.mono l, fun _ t => h.value _ (l.trans t),
   fun _ hy => h.jac _ (sleeve_sub l hy)⟩

theorem Wings.mono (h : Wings p w δ m) (l : w ≤ v) : Wings p v δ m :=
  ⟨h.guard.mono l, h.enter.mono l, h.leave.mono l⟩

variable [ArcTheory]

private theorem feather (n : RG.Nice w f) (d : p.fy (1.5*p.cost) ≤ δ) (hw : 0 ≤ w)
    (val : ∀ v ≥ w, ∀ y ∈ sleeve v, High (δ+v) (f y - y)) : Feather p w δ f where
  fixes _ := n.fixing
  into v l y hy :=
    sleeve_disc hy ((val v l y hy).mono (by eprice [d, p.weight_pos]))
  adapted := n.toAdapted
  close _ hy := (val w le_rfl _ hy).price.mono (by linarith)
  shift _ hy := shiftNice n hy
  rev _ hy := n.rev hy
  value _ e _ hy := (val _ e _ hy).price
  jac y hy := by
    rw [← jac_id y]
    intro i j
    let a := n.toAdapted.apply i
    let b : Adapted w (sleeve w) (fun z => z i) := Adapted.id.apply i
    have pc := ((a.sub b).hol y hy).price_difZ_disc
      (fun z hz => (val w le_rfl _ (sleeve_disc hy hz)).price i) mem_disc_self (basis j)
    rw [(a.atZ hy).difZ_sub (b.atZ hy)] at pc
    exact pc.mono (by linarith)

private theorem mask [RG.Theory] (t : s.Trains G w)
    (a : Adapted w (sleeve w) g) (r : Rig w g)
    (d : s.fy (1.5 * s.cost) ≤ δ)
    (c : Anchor.Close (sleeve w) δ g G.g) :
    ∃ m : Mask, Wings s.toParams w δ m ∧
      ∀ y ∈ sleeve w, T.Glide.pull g m.enter y 2 = RG.normalRow := by
  have d' : 0 < δ := by eprice [s.weight_pos, d]
  have a0 := trains_global t
  have r0 := good t (a0.adapted.restrict (subset_univ _)) (a0.rig _)
    (fun _ _ => by rw [sub_self]; exact High.zero)
  have r1 := good t a r (fun _ hy => (c _ hy).high d')
  let m : Mask := ⟨RG.Theory.φ w g, RG.Theory.ψ w g⟩
  have h := RG.Theory.outcome r1
  have val (v) (l : w ≤ v) (y) (hy : y ∈ sleeve v) :
      High (δ+v) (m.enter y-y) ∧ High (δ+v) (m.leave y-y) := by
    obtain ⟨e,f⟩ := RG.Theory.fixed r0 (fun z _ => trains_row t z) _ (sleeve_sub l hy)
    have k := RG.Theory.compare r1 r0 l l d'.le (fun _ hz => c _ (sleeve_sub l hz)) y hy
    rw [e,f] at k
    exact k
  have f := feather h.forward d r1.nonneg (fun v l y hy => (val v l y hy).1)
  have b := feather h.backward d r1.nonneg (fun v l y hy => (val v l y hy).2)
  exact ⟨m, ⟨⟨f.toMap, b.toMap, fun _ => h.left_inv, fun _ => h.right_inv⟩, f, b⟩,
    fun _ hy => h.row hy⟩

/-- The displacement pays for differentiating the field; no charge on the
exponent. -/
theorem Feather.pull_close (ff : Feather p w δ f) (d : 0 < δ) {q}
    (a : Adapted w (sleeve w) g) (pg : ∀ y ∈ sleeve w, Price q (g y))
    {y} (hy : y ∈ sleeve w) : Price (δ+q) (T.Glide.pull g f y - g y) := by
  have v := ff.value w le_rfl _ hy
  have sub := ArcTheory.price_sub_disc (a.hol _ hy) (fun _ hz => pg _ (sleeve_disc hy hz))
    (v.high (by linarith)) mem_disc_self v
  have pt := pg _ (ff.into le_rfl hy)
  let A := Jac f y
  rw [show T.Glide.pull g f y - g y =
    (A-1)ᵀ * g (f y) * A + g (f y) * (A-1) + (g (f y) - g y) by
      rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, one_mul, sub_mul, mul_sub, mul_one]
      unfold T.Glide.pull; dsimp only [A]; abel]
  have j : Price δ (A-1) := ff.jac _ hy
  zprice [j, pt, sub, d]

private theorem pull_leave (hg : m.Guard p w) (e : EqOn (T.Glide.pull g m.enter) h (sleeve w)) :
    EqOn (T.Glide.pull h m.leave) g (sleeve w) := by
  intro y hy
  have he : m.enter ∘ m.leave =ᶠ[nhdsZ y] id :=
    (sleeve_eventually hy).mono fun _ hz => hg.enter_leave hz
  have hx := hg.leave.into le_rfl hy
  calc
    _ = T.Glide.pull (T.Glide.pull g m.enter) m.leave y := by
      rw [T.Glide.pull, ← e hx]; rfl
    _ = g y := by
      rw [← pull_comp g (hg.enter.adapted.atZ hx) (hg.leave.adapted.atZ hy), T.Glide.pull,
        jac_congr he, Function.comp_apply, hg.enter_leave hy]
      rw [show Jac id y = 1 from jac_id y, Matrix.transpose_one, one_mul, mul_one]

structure Shifted (s : Stage) (G : Rest) (Λ : K) (g : Metric) (v δ : ℝ)
    (m : Mask) (H : Rest) : Prop where
  wings : Wings s.toParams v δ m
  trains : s.Trains H v
  lam : H.lam = Λ
  close : G.Close H δ
  enter : EqOn (T.Glide.pull g m.enter) H.g (sleeve v)
  leave : EqOn (T.Glide.pull H.g m.leave) g (sleeve v)

variable [RG.Theory] [ElemTheory] [Cal.ZoomTheory] [TransferTheory] [FilterTheory] [EE.Theory]

theorem shift_train (t : s.Trains G w) (hw : 0 < w)
    (hv : 6 * w ≤ v) (bound : v ≤ s.fy s.b')
    (a : Adapted w (sleeve w) g) (r : Rig w g)
    (vac : ∀ y ∈ sleeve w, residual Λ g y = 0)
    (d : s.fy (1.5 * s.cost) ≤ δ) (c : Anchor.Close (sleeve w) δ g G.g)
    (lam : Price δ (Λ - G.lam)) :
    ∃ m H, Shifted s G Λ g v δ m H := by
  obtain ⟨m,F,row⟩ := mask t a r d c
  let h := T.Glide.pull g m.enter
  have e : cargo 1 g m.enter = h := cargo_one
  have d' : 0 < δ := by eprice [s.weight_pos, d]
  have l : w ≤ w + w := by linarith
  have b := F.enter.toMap
  have into := b.into le_rfl
  have pg y (hy : y ∈ sleeve w) : Price 0 (g y) := by
    rw [← sub_add_cancel (g y) (G.g y)]
    exact ((c _ hy).mono d'.le).add (t.timber.g_price _)
  have cl : Anchor.Close (sleeve w) δ h G.g := by
    intro y hy
    rw [← sub_add_sub_cancel _ (g y)]
    exact ((F.enter.pull_close d' a pg hy).mono (by linarith)).add (c _ hy)
  have rh : Rig w h :=
    e ▸ r.cargo (fun _ hy => b.adapted.atZ hy) into b.shift b.rev
  have ad : Adapted (w+w) (sleeve w) h :=
    e ▸ cargo_adapted hw.le (sleeve_wide _) a (b.rate hw.le) into
  have vh y (hy : y ∈ sleeve w) : residual Λ h y = 0 := by
    have det : (h y).det ≠ 0 :=
      ((trains_robust t y).stable ((cl _ hy).high d')).det.ne_zero
    rw [← e] at det ⊢
    have hx := into hy
    simpa only [one_pow, one_mul] using
      (cargo_vac one_ne_zero (a.atZ hx) ((sleeve_eventually hx).mono r.symm)
        (b.adapted.atZ hy) det).mpr (vac _ hx)
  obtain ⟨H,t',eq,cl',u⟩ := extend_train (trains_mono t l) (by positivity) (by linarith) bound
    (ad.restrict (sleeve_sub l)) (rh.mono l) (fun _ hy => row _ (sleeve_sub l hy))
    (fun _ hy => vh _ (sleeve_sub l hy)) d (fun _ hy => cl _ (sleeve_sub l hy)) lam
  have F' := F.mono (show w ≤ v by linarith)
  exact ⟨m,H,F',t',eq,cl',u,pull_leave F'.guard u⟩

/-- Update a quiet pilot from a new Cartesian patch, restoring Gaussian gauge. -/
theorem retrain [AxK.Theory] {L : K} {U} {φ : K4 → K4}
    (t : s.Trains G w) (aw : w ≤ a) (ha : 0 < a)
    (hv : 12 * a ≤ v) (bound : v ≤ s.fy s.b')
    (patch : Anchor.Patch a U Λ g) (op : ∀ x ∈ U, ∀ᶠ z in nhdsZ x, z ∈ U)
    (l : L ≠ 0) (rate : ShiftRate a (sleeve a) φ) (eqv : Equivariant a φ)
    (into : MapsTo φ (sleeve a) U)
    (d : s.fy (1.5 * s.cost) ≤ δ)
    (c : Anchor.Close (sleeve a) δ (cargo L g φ) G.g)
    (lam : Price δ (L^2 * Λ - G.lam)) :
    ∃ m H, Shifted s G (L^2 * Λ) (cargo L g φ) v δ m H := by
  have d' : 0 < δ := by eprice [d, s.weight_pos]
  have world : World U g := ⟨patch.symm, patch.toric, patch.rev⟩
  have u : a ≤ a+a := by linarith
  refine shift_train (trains_mono t (aw.trans u)) (by positivity) (by linarith) bound
    ((cargo_adapted ha.le (sleeve_wide _) patch.rate.toAdapted rate into).restrict (sleeve_sub u))
    ((world.rig (fun _ hy => rate.atZ hy) eqv into).mono u)
    ?_ d (fun _ hy => c _ (sleeve_sub u hy)) lam
  intro y hy
  have hy := sleeve_sub u hy
  have hx := into hy
  have det := ((trains_robust t y).stable ((c _ hy).high d')).det.ne_zero
  exact (cargo_vac l (patch.rate.atZ hx) ((op _ hx).mono patch.symm)
    (rate.atZ hy) det).mpr (sub_eq_zero.mpr (patch.vac _ hx))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Trainer
