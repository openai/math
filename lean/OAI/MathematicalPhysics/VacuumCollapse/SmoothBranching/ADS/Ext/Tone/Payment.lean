module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Registry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone.Fiscal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRSiloWardenLowTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BWidthPrice

/-!
# Verifying the aiming contract

* Venue and the physical waveform
* The matching ledger (price bookkeeping)
* The payment (using the quake calculation), concluding with
  the proof of `InviteTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

/-!
# Physical waveform and non-resonance in a test zone

A console (the approved registry, eligible demand, ray plan) plus
a phase point. This section covers:

* fast vs slow scales,
* the zone where the tests give first-jet accuracy,
* physical waveform (including actual spacetime oscillations),
* stripping the carrier,
* producing good geometries for the circle calculation.
-/

section
open ZoomCalc Set Tuning
open OpticK (Phase)
open scoped Matrix

section
variable [Request] [Design] [Forecast]

theorem top_le (y : Year) (j : Year.Rank) : y.aim j 1000000 ≤ crude y :=
  (y.width_bounds ..).2.le.trans <| mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((Slot.lt_step _).le.trans (c_step (by decide) (by decide) (by decide))))
    y.pos.le

theorem crude_cap (y : Year) : y.x * c 160 ≤ crude y :=
  mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((Slot.lt_step _).le.trans (c_step (by decide) (by decide) (by decide))))
    y.pos.le

theorem crude_wave (y : Year) : 16 * crude y ≤ y.Bwave := by
  zprice [y.pos]

end

variable [Zoom]

omit [Zoom] in
theorem wide_disc {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X]
    {w w' : ℝ} (h : w ≤ w') (x : X) : Avg.Wide w' (disc w x) :=
  fun _ hx => (disc_anti h).trans (disc_subset hx)

section
variable {X R : Type} [Prices X] [Arcs X] [Reps X R]
  {p w : ℝ} {f : K4 → X}

theorem Budget.on_phase {z : Phase 4} {r}
    (h : Budget w p (disc r z.1) f) :
    Budget w p (disc r z) (fun q : Phase 4 => f q.1) :=
  h.comp (.fst .id) (fun _ _ => .fst .id)
    (fun _ hx => (mem_disc.mp hx).fst) (fun _ _ _ hx => (mem_disc.mp hx).fst)

end

variable [Request] [Design] [Forecast]
variable {ι ρ : Type}

structure Venue (ι ρ : Type) extends Console ι ρ where
  v : ρ → K
  z : Phase 4
  dir : KV 3
  sphere : dir ∈ sphere
  ray_eq : z.2 = D.ray (v,z.1) dir

namespace Venue
variable (V : Venue ι ρ)

abbrev place := (V.v,V.z.1)

abbrev w := room V.y V.j
abbrev patch := disc V.w V.z.1
abbrev zone := disc V.w V.z
abbrev Q := V.D.Q V.v
abbrev cone := nearCone V.w V.Q V.z
abbrev d := V.D.d / 2
abbrev c := crude V.y
abbrev b := fee V.y V.j
abbrev gain := Tone.gain V.y V.j
abbrev live := Live V.y V.j V.D V.v V.z.1

theorem w_pos : 0 < V.w := by widthprice []
theorem gain_le : V.gain ≤ V.w := by widthprice []
theorem dw_le : V.D.w ≤ V.w := by widthprice [V.ok.width.2]
theorem b_le : V.b ≤ V.D.w := by widthprice [V.ok.width.1]

abbrev play := V.y.aim V.j 600000
abbrev hard := V.y.aim V.j 400000
abbrev mesh := V.y.aim V.j 100000

theorem w_play : V.w ≤ V.play := by widthprice []
theorem play_le : V.play ≤ V.c := by widthprice [top_le V.y V.j]
theorem w_le : V.w ≤ V.c := V.w_play.trans V.play_le
theorem c_pos : 0 < V.c := V.w_pos.trans_le V.w_le

theorem wide : Avg.Wide V.c V.zone := wide_disc V.w_le _

abbrev broad := disc V.D.w V.z.1

abbrev B (x) := (V.D.g (V.v,x))⁻¹
abbrev A (x) := V.P.fabric (V.v,x)
abbrev h (q : Phase 4) : KC := form (V.A q.1) q.2 q.2

theorem halo (live : V.live) {x} (hx : x ∈ V.broad) : (V.v,x) ∈ V.D.halo :=
  let ⟨y,hy,h⟩ := live
  ⟨(V.v,y),by
    rw [disc_prod]
    exact ⟨mem_disc_self,disc_eq hx ▸ disc_anti V.dw_le hy⟩,h⟩

theorem healthy x : Healthy (V.D.g (V.v,x)) := V.ok.backdrop.healthy _

section
variable [Silo.Warden.LowTheory]

theorem Q_zero : V.Q V.z = 0 := by
  change KC.ofK (quadForm (V.D.g (V.v,V.z.1)) V.z.2) = _
  rw [V.ray_eq,Backdrop.ray,(V.healthy _).root_quad,KC.ofK_zero]

theorem z_mem : V.z ∈ V.cone := ⟨mem_disc_self,V.Q_zero⟩

theorem mom : Price 0 V.z.2 := by
  have h : ExactPrice 0 (V.dir ⬝ᵥ V.dir) :=
    (show V.dir ⬝ᵥ V.dir = 1 from V.sphere) ▸ ExactPrice.one
  have p := price_of_dot0 h.price
  have l : Low 0 V.dir := fun a => h.low ((high_dot a p).mono (zero_add _).ge)
  rw [V.ray_eq]
  exact ((V.healthy _).root_exact ⟨p,l⟩).price.neg.ktx p

theorem momentum :
    Budget V.D.w 0 (disc V.D.w V.z) Prod.snd := by
  refine ⟨⟨.snd .id,fun _ _ => .snd .id⟩,fun q hq => ?_⟩
  exact (Near.of_high (by widthprice [V.ok.width.1]) (mem_disc.mp hq).snd V.mom).left

end

theorem fabric (live : V.live) : Budget V.D.w (-V.ray) V.broad V.A :=
  V.plan.fabric.comp (.pair (.const _) .id) (fun _ _ => .pair (.const _) .id)
    (fun _ => V.halo live) (fun _ _ _ hx => by rw [disc_prod]; exact ⟨mem_disc_self,hx⟩)

theorem h_bud [Silo.Warden.LowTheory] (live : V.live) :
    Budget V.c (-V.ray) V.zone V.h :=
  (((((V.fabric live).on_phase.form V.momentum V.momentum).ofK.lower (by simp)).mono
    (disc_anti V.dw_le)).widen (V.dw_le.trans V.w_le))

section
variable [ArcTheory]

theorem inverse : Budget V.D.w 0 V.broad V.B := by
  let D := Trials.all V.broad
  have g : Hol (fun x => V.D.g (V.v,x)) V.broad := by
    refine (V.ok.backdrop.g.hol V.place).comp (.pair (.const _) .id) fun _ hx => ?_
    rw [disc_prod]
    exact ⟨mem_disc_self,disc_anti V.b_le hx⟩
  have s : Steady D 0 (fun x => V.D.g (V.v,x)) :=
    ⟨fun _ => (V.healthy _).price,fun a => g a.1 a.2,g.lifts_disc⟩
  have i := s.invMat0 (fun _ _ => (V.healthy _).det_low)
  have h : Hol V.B V.broad := fun _ a b => i.arc ⟨a,b⟩
  exact ⟨⟨i.lifts,fun _ => h.center⟩,fun _ hx => i.price hx⟩

/-- Propagate nonresonance around the test point. -/
theorem clear [Silo.Warden.LowTheory] {k : K4 → K4}
    (hk : Budget V.D.w (-V.ink) V.broad k)
    (hl : Low V.ink (form (V.B V.z.1) V.z.2 (k V.z.1))) :
    ∀ q ∈ V.zone, Low V.ink (form (V.B q.1) q.2 (k q.1)) := by
  intro q hq
  have d := (V.inverse.on_phase.form V.momentum hk.on_phase).jump
    (wide_disc le_rfl _) mem_disc_self V.dw_le hq
  simpa only [add_sub_cancel] using hl.add (d.mono (by widthprice [V.ok.width.2]))

end

/-! ## Both stages use a fast phase -/

def stage (P : Pulse) (w : ℝ) (k : K4 → K4) (r : K) : Rumble where
  toPulse := P
  w := w
  c := V.c
  d := V.d
  z := V.z
  B := V.B
  A := V.A
  k := k
  r := r

theorem stage_good [Silo.Warden.LowTheory] [ArcTheory] (live : V.live)
    {P : Pulse} {w} {k : K4 → K4} {r} (hw : V.w ≤ w) (fast : 1024 * w ≤ P.pitch) (crude : P.pitch ≤ V.c)
    (phase : Hol P.phase (disc w V.z.1))
    (scale : ExactPrice (-P.pitch) r)
    (grad : ∀ x ∈ disc w V.z.1, ∀ i, difZ P.phase x (Pi.single i 1) = r * k x i)
    (hk : Budget V.D.w (-V.ink) V.broad k)
    (hl : Low V.ink (form (V.B V.z.1) V.z.2 (k V.z.1))) :
    (V.stage P w k r).Good := by
  have lo := V.dw_le.trans hw
  have sub : disc w V.z.1 ⊆ V.broad := disc_anti lo
  have iw : V.ink ≤ w := le_trans (by widthprice []) hw
  have wp := V.w_pos.trans_le hw
  refine ⟨wp,fast,crude,
    ((V.inverse.mono sub).widen lo).lower (neg_nonpos.mpr wp.le),
    (((V.fabric live).mono sub).widen lo).lower (neg_le_neg (le_trans (by widthprice []) iw)),
    ((hk.mono sub).widen lo).lower (neg_le_neg iw),
    fun x _ => (V.healthy x).symm.inv,fun _ hx => V.plan.symmetric _ (V.halo live (sub hx)),
    phase,grad,scale,
    fun _ hq => (V.clear hk hl _ (disc_anti hw hq)).mono iw,
    V.Q_zero,V.mom⟩

/-! ## Tile phase -/

abbrev u x := V.D.u (V.v,x)
abbrev fits (P : Pulse) := PulseFits V.y V.j V.z.1 P V.u
abbrev speedy := Low V.b (V.D.speed V.place V.z.2)

abbrev tileStage (P : Pulse) (r : K) := V.stage P P.room V.u r

theorem fits_play {P} (f : V.fits P) : V.play ≤ P.room := by widthprice [f.pitch.1]

theorem tile_good [Silo.Warden.LowTheory] [ArcTheory] (live : V.live) (speed : V.speedy)
    {P} (f : V.fits P) : ∃ r, (V.tileStage P r).Good := by
  obtain ⟨r,s,g⟩ := f.grad
  refine ⟨r,V.stage_good live (V.w_play.trans (V.fits_play f))
    (by unfold Pulse.room; exact le_of_eq (by ring)) (f.pitch.2.trans (crude_cap _)) f.hol s g
    ?_ (speed.mono (by widthprice []))⟩
  have b : Budget V.D.w (-V.b) V.D.halo V.D.u :=
    ⟨⟨V.ok.u_lifts,V.ok.u_hol⟩,V.ok.u_price⟩
  exact (b.lower (show -V.ink ≤ -V.b by widthprice [])).comp
    (.pair (.const _) .id) (fun _ _ => .pair (.const _) .id) (fun _ => V.halo live)
    (fun _ _ _ hx => by rw [disc_prod]; exact ⟨mem_disc_self,hx⟩)

/-! ## Tone phase -/

abbrev scene := V.D.scene V.sc V.v
abbrev shift := V.scene.shift
abbrev backShift x := V.sc.hard • V.scene.map x
abbrev cov (k x) := V.scene.carrier x k

def tonePulse (k : K4) : Pulse where
  pitch := V.hard + V.mesh
  phase x := k ⬝ᵥ V.backShift x

abbrev toneStage (k) := V.stage (V.tonePulse k) V.w (V.cov k) (V.sc.hard / V.sc.delta)

theorem map_hol x : Hol V.scene.map (disc V.b x) := by
  refine (V.ok.backdrop.map.hol (V.v,x)).comp (.pair (.const _) .id) fun _ hx => ?_
  rw [disc_prod]
  exact ⟨mem_disc_self,hx⟩

theorem shift_back x : back (V.shift x) = V.backShift x := back_roll ..

theorem back_hol x : Hol V.backShift (disc V.b x) :=
  Hol.smul (.const _) (V.map_hol x)

section
variable [ArcTheory]

theorem tone_good [Silo.Warden.LowTheory] (live : V.live)
    {k} (hk : k ∈ V.tray.set) (glow : ∃ x ∈ V.patch, V.P.glow k (V.v,x) ≠ 0) :
    (V.toneStage k).Good := by
  have bw := V.b_le.trans V.dw_le
  have mp := (V.map_hol V.z.1).mono (disc_anti bw)
  have bp := (V.back_hol V.z.1).mono (disc_anti bw)
  have fast : 1024 * V.w ≤ V.hard + V.mesh := by widthprice []
  have crude : V.hard + V.mesh ≤ V.c := by widthprice [V.play_le]
  refine V.stage_good live le_rfl fast crude (fun _ a b => arc_dot (.const _) (bp a b))
    ?_ ?_ ?_ ?_
  · rw [tonePulse]
    change ExactPrice (-(V.hard + V.mesh)) _
    rw [show -(V.hard + V.mesh) = -V.hard - V.mesh by ring]
    exact V.scale.hard.div V.scale.delta
  · intro x hx i
    let v : K4 := Pi.single i 1
    let y := difZ V.scene.map x v
    have d : HasDifZ V.backShift x v (V.sc.hard • y) := by
      simpa only [zero_smul,zero_add] using
        (HasDifZ.const V.sc.hard).smul ((mp.at_disc hx).hasDifZ v)
    have e : HasDifZ (V.tonePulse k).phase x v (k ⬝ᵥ (V.sc.hard • y)) :=
      HasDifZ.sum (f:=fun x j => k j * V.backShift x j)
        (a:=fun j => k j * (V.sc.hard • y) j) (s:=Finset.univ) fun j _ => by
        simpa only [zero_mul,zero_add] using (HasDifZ.const (k j)).mul (d.apply j)
    change difZ (V.tonePulse k).phase x v = V.sc.hard / V.sc.delta * (V.sc.delta * (y ⬝ᵥ k))
    rw [e.difZ,dotProduct_smul,smul_eq_mul,dotProduct_comm,←mul_assoc,
      div_mul_cancel₀ _ V.scale.delta.ne_zero]
  · have hj : Hol (fun x => (V.scene.jac x)ᵀ) V.broad :=
      fun _ a b i j =>
        (((V.map_hol V.z.1).hol_difZ_const (.disc ..) (Pi.single i 1)) a
          (fun _ ht => disc_anti V.b_le (b ht))).apply j
    have bud : Budget V.D.w (-V.b) V.broad (fun x => (V.scene.jac x)ᵀ) :=
      ⟨⟨hj.lifts_disc,fun _ => hj.center⟩,
        fun x _ i j => V.ok.backdrop.jac (V.v,x) j i⟩
    exact ((Budget.const V.scale.delta.price).smul (bud.mulVec (.const (V.box_price hk)))).lower
      (by widthprice [])
  · obtain ⟨x,hx,g⟩ := glow
    have h := V.plan.clear k V.place V.dir V.sphere
      ⟨_,by rw [disc_prod]; exact ⟨mem_disc_self,disc_anti V.dw_le hx⟩,g⟩
    rw [V.ray_eq]
    exact h.mono (by widthprice [])

theorem map_near {x y} (h : y ∈ disc V.play x) :
    High (-V.b + V.play) (V.scene.map y - V.scene.map x) := by
  have hol := V.map_hol x
  refine hol.high_sub_of_difZ ?_ (disc_anti (by widthprice []) h) mem_disc_self h
  intro z hz v hv
  have a := hol.at_disc hz
  have e : v = ∑ i, v i • (Pi.single i 1 : K4) := by
    ext
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e,a.difZ_dir_sum]
  refine Price.sum fun i _ => ?_
  rw [a.difZ_dir_smul]
  have jac : Price (-V.b) (difZ V.scene.map z (Pi.single i 1)) :=
    fun j => V.ok.backdrop.jac (V.v,z) j i
  exact ((hv.apply i).smul jac).mono (zero_add _).ge

end

/-! ## Physical phase -/

theorem shift_head x : V.shift x 0 = V.sc.mask * x 0 := rfl

theorem shift_succ x i : V.shift x i.succ = V.backShift x i := roll_succ ..

theorem mask_near {x y} (h : y ∈ disc V.w x) :
    High V.ink (V.shift y 0 - V.shift x 0) := by
  rw [V.shift_head,V.shift_head,←mul_sub]
  exact (V.scale.mask.price.mul_high ((mem_disc.mp h).apply 0)).mono (by widthprice [])

theorem shift_near [ArcTheory] {x y} (h : y ∈ disc V.play x) :
    High V.ink (V.shift y - V.shift x) := by
  refine high_pi_iff.mpr (Fin.cases (V.mask_near (disc_anti V.w_play h)) fun i => ?_)
  rw [Pi.sub_apply,V.shift_succ,V.shift_succ,backShift,backShift,←Pi.sub_apply,←smul_sub]
  exact ((V.scale.hard.price.smul_high (V.map_near h)).mono (by widthprice [])).apply i

theorem hol_mask_shift : Hol (fun x => V.shift x 0) univ :=
  Hol.mul (.const _) (.apply .id 0)

theorem hol_shift x : Hol V.shift (disc V.b x) := by
  refine hol_pi_iff.mpr (Fin.cases (V.hol_mask_shift.mono (subset_univ _)) (fun i => ?_))
  simp only [V.shift_succ]
  exact (V.back_hol x).apply i

/-- Physical color. -/
def paint (σ : Bool) (t : Clock Key × K4) : KC :=
  V.color σ (t.1+V.shift t.2) (V.v,t.2)

abbrev wave (σ : Bool) : OP Key :=
  Function.uncurry (V.chord.ham V.D V.sc V.v σ)

theorem wave_eq σ t q : V.wave σ (t,q) = V.paint σ (t,q.1) * V.h q :=
  quad_smul (V.paint σ (t,q.1)) (V.A q.1) q.2

section

variable [IntegrationTheory] [GenericTheory]

theorem mean_paint σ x : Clock.mean (V.paint σ) x = 0 := by
  refine (unitZ_translate (V.shift x) (V.periodic_color σ (V.v,x)) ?_).trans (V.mean_color ..)
  exact (V.lifts_color σ).comp (f:=fun t => (t,(V.v,x))) (.pair .id (.const _)) (fun _ _ => trivial)

theorem mean_wave σ q : Clock.mean (V.wave σ) q = 0 := by
  change ∫ᶻ t, V.wave σ (t,q) ∂unitZ = 0
  simp only [V.wave_eq]
  let L := LinearMap.mulRight K (V.h q)
  refine (map_integralZ _ (fun t => V.paint σ (t,q.1)) L).symm.trans ?_
  change L (Clock.mean (V.paint σ) _) = _
  rw [mean_paint,map_zero]

variable [ArcTheory] [ElemTheory]

theorem paint_budget σ :
    Budget V.play (V.d - V.ink) (over V.patch) (V.paint σ) := by
  have bw := V.b_le.trans V.dw_le
  unfold paint
  refine ⟨⟨?_,?_⟩,fun _ _ => (V.price_color ..).mono (by widthprice [])⟩
  · have l := ((V.hol_shift V.z.1).mono (disc_anti bw)).lifts_disc
    exact (V.lifts_color σ).comp (f:=fun t : Clock Key × K4 => (t.1+V.shift t.2,(V.v,t.2)))
      (.pair (.add (.fst .id) (l.comp (.snd .id) (fun _ h => h)))
        (.pair (.const V.v) (.snd .id))) (fun _ _ => trivial)
  · intro t ht z ha hz
    have hx u hu := (mem_disc.mp (hz (x:=u) hu)).snd
    have a := V.hol_shift t.2 ha.snd (fun _ hu => (hx _ hu).mono (bw.trans V.w_play))
    refine V.hol_color σ (t.1+V.shift t.2) (V.v,t.2)
      (g:=fun t => ((z t).1 + V.shift (z t).2,(V.v,(z t).2)))
      ((ha.fst.add a).pair (.pair (.const V.v) ha.snd)) fun u hu => ⟨?_,?_⟩
    · rw [mem_disc,add_sub_add_comm]
      exact ((mem_disc.mp (hz hu)).fst.mono (by widthprice [])).add (V.shift_near (hx u hu))
    · rw [disc_prod]
      exact ⟨mem_disc_self,(hx _ hu).mono (V.dw_le.trans V.w_play)⟩

variable [Silo.Warden.LowTheory]

theorem wave_budget (live : V.live) σ : Budget V.c (V.d - V.w) (over V.zone) (V.wave σ) := by
  rw [show V.wave σ = _ from funext fun _ => V.wave_eq ..]
  have col : Budget V.c (V.d - V.ink) (over V.zone)
      (fun t : Clock Key × Phase 4 => V.paint σ (t.1,t.2.1)) := by
    refine ((V.paint_budget σ).widen V.play_le).comp (.pair (.fst .id) (.fst (.snd .id)))
      (fun _ _ => .pair (.fst .id) (.fst (.snd .id)))
      (fun _ hx => (mem_disc.mp hx).fst) (fun _ _ _ hx => ?_)
    rw [disc_prod]
    exact ⟨(mem_disc.mp hx).fst,(mem_disc.mp hx).snd.fst⟩
  exact (col.mul ((V.h_bud live).inflate)).lower (by widthprice [])

end

/-! ## Slot persistence and stripping -/

def seated (θ : Clock Key) (k : K4) := (θ + V.shift V.z.1) 0 ∈ V.badge.slot V.i k

theorem seat {θ k x} (hx : x ∈ V.patch) :
    (θ + V.shift x) 0 ∈ V.badge.slot V.i k ↔ V.seated θ k := by
  have h : High V.ink ((θ + V.shift x) 0 - (θ + V.shift V.z.1) 0) := by
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
    exact V.mask_near hx
  unfold seated
  constructor
  · intro g
    simpa only [add_sub_cancel] using V.good.wide g h.sub_symm
  · intro g
    simpa only [add_sub_cancel] using V.good.wide g h

abbrev due (θ : Clock Key) := V.bill V.place V.z.2 (θ + V.shift V.z.1)

def bright (θ) k := V.seated θ k ∧ ∃ x ∈ V.patch, V.P.glow k (V.v,x) ≠ 0

variable [IntegrationTheory]

theorem seating (θ) :
    (V.due θ = 0 ∧ ∀ σ, ∀ x ∈ V.patch, V.paint σ (θ,x) = 0) ∨ ∃ k, V.bright θ k := by
  by_cases s : ∃ k, V.seated θ k
  · obtain ⟨k,sk⟩ := s
    by_cases h : ∃ x ∈ V.patch, V.P.glow k (V.v,x) ≠ 0
    · exact .inr ⟨k,sk,h⟩
    push Not at h
    have p σ x (hx : x ∈ V.patch) : V.paint σ (θ,x) = 0 :=
      (V.on_slot _ ((V.seat hx).mpr sk) _).trans (V.dye_zero σ (h _ hx) _)
    refine .inl ⟨(KC.ofK_eq_zero _).mp ((V.bill_on V.place V.z.2 sk true).trans ?_),p⟩
    have c : V.color true (θ + V.shift V.z.1) V.place = 0 := p true _ mem_disc_self
    rw [c,zero_mul,mul_zero,zero_mul]
  · push Not at s
    exact .inl ⟨V.bill_off _ _ s,
      fun _ _ hx => V.off_slot _ (fun _ h => s _ ((V.seat hx).mp h)) _⟩

theorem strip_paint {θ k} (s : V.seated θ k) σ :
    Hol (fun x => waveZ (-signed σ k) (back (V.shift x)) * V.paint σ (θ,x)) V.patch := by
  let m x := V.mask V.i k ((θ + V.shift x) 0)
  have mh : Hol m V.patch := by
    refine (V.hol_mask V.i k ((θ + V.shift V.z.1) 0)).comp
      (f:=fun x => θ 0 + V.shift x 0)
      (.add (.const _) (V.hol_mask_shift.mono (subset_univ _))) fun x hx => ?_
    rw [Pi.add_apply,mem_disc,add_sub_add_left_eq_sub]
    exact (V.mask_near hx).mono (by widthprice [])
  have gh : Hol (fun x => V.P.glow k (V.v,x)) V.patch := by
    refine ((V.plan.width k).hol V.place).comp (.pair (.const _) .id) fun x hx => ?_
    rw [disc_prod]
    exact ⟨mem_disc_self,disc_anti V.dw_le hx⟩
  have h : Hol (fun x => waveZ (signed σ k) (back θ) *
      ((m x * V.P.glow k (V.v,x) : K) : KC)) V.patch :=
    fun _ a b => .mul (.const _) (((mh a b).mul (gh a b)).ofK)
  refine h.congr fun x hx => ?_
  dsimp only [paint]
  rw [V.on_slot _ ((V.seat hx).mpr s),Console.dye,
    show back (θ+V.shift x) = back θ + back (V.shift x) from rfl, waveZ_add_right,
    ←mul_assoc, mul_left_comm,←waveZ_add_left,neg_add_cancel,waveZ_zero_left,mul_one]

end Venue
end

/-!
# Price ledger for the crossed flux

Calculating the flux one sign-pair and one outer clock point
at a time is enough. We record the joint budget facts and
ordinary price bookkeeping, in preparation to run the quake
calculation to get the real gains.
-/

section
open ZoomCalc Set Tuning
open OpticK (Phase)

variable [Zoom]

section
variable {A : Type}

theorem integrate_left (μ : MeasureZ A) (c : KC) (f : A → KC) :
    ∫ᶻ x, c * f x ∂μ = c * integralZ μ f :=
  (map_integralZ μ f (LinearMap.mulLeft K c)).symm

theorem integrate_right (μ : MeasureZ A) (f : A → KC) (c : KC) :
    ∫ᶻ x, f x * c ∂μ = integralZ μ f * c :=
  (map_integralZ μ f (LinearMap.mulRight K c)).symm

theorem integrate_cast (μ : MeasureZ A) (f : A → K) :
    ∫ᶻ x, (f x : KC) ∂μ = KC.ofK (integralZ μ f) :=
  (map_integralZ μ f (Algebra.linearMap K KC)).symm

end

/-! ## Nested strokes -/

abbrev Nest := Clock Key × Clock Tick × Phase 4 → KC

def inner (F : Nest) : OP Key := fun p => Clock.mean (freeze F p.1) p.2

def rotate (F : Nest) : Clock Tick × Clock Key × Phase 4 → KC :=
  fun p => F (p.2.1,p.1,p.2.2)

def pairClocks (F : Nest) : Avg.Wave (Clock Key × Clock Tick) :=
  fun p => F (p.1.1,p.1.2,p.2)

def unpair (F : Avg.Wave (Clock Key × Clock Tick)) : Nest :=
  fun p => F ((p.1,p.2.1),p.2.2)

section
variable {i : Type} [Finite i]

/-- One bracket, at a physical clock point. -/
def stroke (W G : OP i) : OP i := Avg.br (Clock.osc W) G

end

/-- Total due for one sign at an outer clock point. -/
def Tremor.tab (T : Tremor) (σ : Bool) : OP Key := fun p =>
  Clock.mean (stroke (freeze (T.tileW σ) p.1) (freeze (T.tileG (!σ)) p.1)) p.2 +
    stroke (T.toneW σ) (T.toneG (!σ)) p

namespace Budget
variable {w p : ℝ} {Ω : Avg.Port} {F G : Nest}

theorem rotated (h : Budget w p (over (over Ω)) F) :
    Budget w p (over (over Ω)) (rotate F) :=
  h.comp (.pair (.fst (.snd .id)) (.pair (.fst .id) (.snd (.snd .id))))
    (fun _ _ => .pair (.fst (.snd .id)) (.pair (.fst .id) (.snd (.snd .id))))
    (fun _ hx => hx) (fun _ _ _ hx => let h := mem_disc.mp hx; h.snd.fst.pair (h.fst.pair h.snd.snd))

theorem paired (h : Budget w p (over (over Ω)) F) :
    Budget w p (over Ω) (pairClocks F) :=
  h.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
    (fun _ _ => .pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
    (fun _ hx => hx) (fun _ _ _ hx => let h := mem_disc.mp hx; h.fst.fst.pair (h.fst.snd.pair h.snd))

theorem unpaired {F} (h : Budget w p (over Ω) F) :
    Budget w p (over (over Ω)) (unpair F) :=
  h.comp (.pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id)))
    (fun _ _ => .pair (.pair (.fst .id) (.fst (.snd .id))) (.snd (.snd .id)))
    (fun _ hx => hx) (fun _ _ _ hx => let h := mem_disc.mp hx; (h.fst.pair h.snd.fst).pair h.snd.snd)

theorem insert_clock {F : OP Key} (h : Budget w p (over Ω) F) :
    Budget w p (over (over Ω)) (show Nest from fun t => F (t.1,t.2.2)) :=
  h.comp (.pair (.fst .id) (.snd (.snd .id)))
    (fun _ _ => .pair (.fst .id) (.snd (.snd .id)))
    (fun _ hx => hx) (fun _ _ _ hx => ((mem_disc.mp hx).fst).pair (mem_disc.mp hx).snd.snd)

variable [IntegrationTheory] [GenericTheory]

theorem inner_mean (h : Budget w p (over (over Ω)) F) (wide : Avg.Wide w Ω) :
    Budget w p (over Ω) (inner F) :=
  h.rotated.mean (wide_over wide)

theorem osc {i : Type} [Finite i] {W : OP i} (h : Budget w p (over Ω) W)
    (wide : Avg.Wide w Ω) :
    Budget w p (over Ω) (Clock.osc W) :=
  h.sub ((h.mean wide).inflate)

theorem inner_stroke [ArcTheory]
    (h : Budget w p (over (over Ω)) F) (g : Budget w p (over (over Ω)) G)
    (wide : Avg.Wide w Ω) :
    Budget w ((p-w)+(p-w)) (over Ω)
      (fun t => Clock.mean (stroke (freeze F t.1) (freeze G t.1)) t.2) :=
  let osc := h.sub (h.inner_mean wide).insert_clock
  (osc.paired.bracket g.paired wide).unpaired.inner_mean wide

end Budget

namespace Tremor.Regular
variable {w p : ℝ} {Ω : Avg.Port} {T : Tremor} (r : T.Regular w p Ω)
include r

theorem W (σ) : Budget w p (over (over Ω)) (T.tileW σ) :=
  (r.tileW σ).mono (fun _ h => ⟨trivial,h⟩)

theorem G (σ) : Budget w p (over (over Ω)) (T.tileG σ) :=
  (r.tileG σ).mono (fun _ h => ⟨trivial,h⟩)

variable [IntegrationTheory] [GenericTheory]

theorem tone (wide : Avg.Wide w Ω) (σ) : Budget w p (over Ω) (T.toneW σ) :=
  ((r.W σ).inner_mean wide).congr (wide_over wide) (fun _ h => (r.mean σ _ _ h).symm)

theorem tab [ArcTheory] (wide : Avg.Wide w Ω) (σ) :
    Budget w ((p-w)+(p-w)) (over Ω) (T.tab σ) :=
  ((r.W σ).inner_stroke (r.G (!σ)) wide).add
    (((r.tone wide σ).osc wide).bracket (r.toneG (!σ)) wide)

end Tremor.Regular

theorem cross_eq {i : Type} [Finite i] (W G : Bool → OP i) z :
    crossed W G z =
      2⁻¹ * ∑ σ, Clock.mean (stroke (W σ) (G (!σ))) z := by
  rw [crossed,Pi.smul_apply,Finset.sum_apply]
  rfl

theorem flux_eq (T : Tremor) z :
    T.flux z = 2⁻¹ * ∑ σ, Clock.mean (T.tab σ) z := by
  rw [Tremor.flux, Pi.add_apply,cross_eq,Clock.mean]
  simp only [Tremor.tileFlux,cross_eq,integrate_left,integralZ_sum]
  rw [←mul_add,←Finset.sum_add_distrib]
  simp only [Clock.mean,Tremor.tab,integralZ_add]

theorem Tremor.Regular.cash [ArcTheory] [IntegrationTheory] [GenericTheory]
    {w p q : ℝ} {Ω : Avg.Port} {T : Tremor} (r : T.Regular w p Ω) (wide : Avg.Wide w Ω)
    {z} (hz : z ∈ Ω) {f : Clock Key → KC} (l : Lifts f)
    (h : ∀ σ θ, Price q (T.tab σ (θ,z) - f θ)) :
    Price q (T.flux z - integralZ unitZ f) := by
  have a σ : Price q (Clock.mean (T.tab σ) z - integralZ unitZ f) := by
    rw [Clock.mean,←integralZ_sub]
    exact price_unit (((r.tab wide σ).lifts_clock hz).sub l) (h σ)
  rw [flux_eq,Fintype.sum_bool]
  have two : Price 0 ((2 : KC)⁻¹) := by
    simpa only [KC.ofK_ofNat,neg_zero] using (num_exact 2).ofK.low.inv
  convert! (two.mul ((a true).add (a false))).mono (zero_add _).ge using 1
  ring

/-! ## Reducing to the full test -/

section
variable (W G : Bool → OP Key)

def simple : Tremor where
  tileW σ t := W σ (t.1,t.2.2)
  tileG _ _ := 0
  toneW := W
  toneG := G

theorem simple_flux z : (simple W G).flux z = crossed W G z := by
  rw [flux_eq,cross_eq W G]
  have i σ θ q : Clock.mean
      (stroke (freeze ((simple W G).tileW σ) θ) (freeze ((simple W G).tileG (!σ)) θ)) q = 0 := by
    refine (integralZ_congr' fun t _ => ?_).trans (integralZ_zero _)
    change OpticK.brC _ (fun _ => 0) _ = 0
    simp only [OpticK.brC,OpticK.dp,OpticK.dx,difZ_const,mul_zero,sub_self,Finset.sum_const_zero]
  have e σ : (simple W G).tab σ = stroke (W σ) (G (!σ)) := by
    funext t
    rw [Tremor.tab,i,zero_add]
    rfl
  simp only [e]

end

variable [Request] [Design] [Forecast]
variable {ρ ι : Type}

theorem Solo.encounter {y : Year} {j} {b : Badge ι} {i c} {D : Demand ρ} {C v z W G}
    (s : Solo y j b i c D C v z W G) :
    Encounter y j b i c D C v z (simple W G) where
  regular := by
    refine ⟨fun σ => (s.wave σ).insert_clock.mono (fun _ h => h.2),
      fun _ => Budget.const .zero,s.gen,?_⟩
    exact fun _ _ _ _ => (unitZ_const _).symm
  dormant h σ θ _ := s.dormant h σ θ
  tone := s.tone
  tile h := by
    refine ⟨1,.inl ⟨fun _ _ => rfl,s.noise h⟩,?_⟩
    intro σ θ _ q hq
    simp only [Pi.one_apply, KC.ofK_one,one_mul]
    exact s.target h σ θ q hq

/-! ## The matching ledger -/

namespace Venue
variable (V : Venue ι ρ)

/-- Price for matching. -/
abbrev cutoff := V.d + V.y.Bwave

/-- Required price on the flux. -/
abbrev target := 2*V.d + V.gain

/-- Regularity of a wave as in the encounter. -/
abbrev Rated {i : Type} (W : OP i) :=
  Budget V.c (V.d - V.c) (over V.zone) W

/-- A wave tracks an ideal one through one jet. -/
structure Tracks {i : Type} (q : Phase 4) (W I : OP i) : Prop where
  actual : V.Rated W
  ideal : V.Rated I
  jet (t) : Jet V.cutoff q (freeze (W - I) t)

abbrev Meets (T : Tremor) :=
  Encounter V.y V.j V.badge V.i V.sc V.D V.chord V.v V.z T

abbrev Regular (T : Tremor) := T.Regular V.c (V.d - V.c) V.zone

theorem near {q} (hq : q ∈ V.zone) : V.zone ∈ nhdsZ q :=
  show disc V.w V.z ∈ _ from disc_eq hq ▸ disc_mem_nhdsZ V.w

namespace Tracks

variable {V} {i : Type} {q : Phase 4} {W I : OP i}

theorem change (hq : q ∈ V.zone) (h : V.Tracks q W I) {I'}
    (e : EqOn I I' (over V.zone)) :
    V.Tracks q W I' :=
  ⟨h.actual,h.ideal.congr (wide_over V.wide) e,
    fun t => (h.jet t).congr ((V.near hq).mono fun x hx =>
      congrArg (W (t,x)-·) (@e (t,x) hx))⟩

theorem quiet (a : V.Rated W) (j : ∀ t, Jet V.cutoff q (freeze W t)) :
    V.Tracks q W 0 :=
  ⟨a,Budget.const .zero,by rw [sub_zero]; exact j⟩

variable [Finite i] [IntegrationTheory] [GenericTheory] [ArcTheory]

theorem mean (hq : q ∈ V.zone) (h : V.Tracks q W I) :
    Jet V.cutoff q (Clock.mean W - Clock.mean I) := by
  have e : Clock.mean W - Clock.mean I = Clock.mean (W-I) :=
    funext fun _ => (integralZ_sub ..).symm
  rw [e]
  exact (h.actual.sub h.ideal).mean_jet V.wide hq h.jet

theorem osc (hq : q ∈ V.zone) (h : V.Tracks q W I) :
    V.Tracks q (Clock.osc W) (Clock.osc I) := by
  refine ⟨h.actual.osc V.wide,h.ideal.osc V.wide,fun t => ?_⟩
  have e : freeze (Clock.osc W - Clock.osc I) t =
      freeze (W-I) t - (Clock.mean W - Clock.mean I) :=
    funext fun _ => sub_sub_sub_comm ..
  rw [e]
  exact (h.jet t).sub (h.mean hq) (((h.actual.sub h.ideal).frozen t).holAt hq)
    (((h.actual.mean V.wide).sub (h.ideal.mean V.wide)).holAt hq)

end Tracks

variable {V} {i : Type} [Finite i] {W G I : OP i}

namespace Tracks
variable [ArcTheory]

/-- Residual of the equation with an ideal RHS. -/
theorem error {Ω : Avg.Port} {q} (hq : q ∈ V.zone)
    (h : V.Tracks q (Clock.osc W) I) (s : Solves Ω V.Q W G) (hq' : q ∈ Ω) (t) :
    Jet (V.d + 8*V.c) q (freeze (Avg.br (inert V.Q) G + I) t) := by
  have j := ((h.jet t).neg (((h.actual.sub h.ideal).frozen _).holAt hq))
  have c : V.d + 8*V.c ≤ V.cutoff := by
    unfold cutoff
    linarith only [crude_wave V.y,V.c_pos]
  refine (j.mono c).congr ((s t q hq').mono fun x e => ?_)
  change -(Clock.osc W (t,x) - I (t,x)) = Avg.br (inert V.Q) G (t,x) + I (t,x)
  rw [e,neg_sub]
  ring

/-- We can replace the wave (not the generator) in an individual
stroke. -/
theorem point (h : V.Tracks V.z (Clock.osc W) I) (g : V.Rated G) (t) :
    Price V.target (stroke W G (t,V.z) - Avg.br I G (t,V.z)) := by
  have hz : V.z ∈ V.zone := mem_disc_self
  let f := freeze (Clock.osc W) t
  let i₀ := freeze I t
  have hf : HolAt f V.z := (h.actual.frozen t).holAt hz
  have hi : HolAt i₀ V.z := (h.ideal.frozen t).holAt hz
  have hj : Jet V.cutoff V.z (fun x => f x + -i₀ x) := by
    simp only [← sub_eq_add_neg]; exact h.jet t
  change Price V.target (OpticK.brC f _ _ - OpticK.brC i₀ _ _)
  rw [sub_eq_add_neg,←OpticK.brC_neg_left hi,←OpticK.brC_add_left hf hi.neg]
  refine (hj.bracket ((g.frozen t).jet V.wide hz V.c_pos.le)).mono ?_
  unfold target cutoff
  linarith only [crude_wave V.y,V.gain_le,V.w_le,V.w_pos]

theorem free_point (h : V.Tracks V.z (Clock.osc W) 0) (g : V.Rated G) (t) :
    Price V.target (stroke W G (t,V.z)) := by
  have e : Avg.br 0 G (t,V.z) = 0 := OpticK.brC_const_left 0 _ _
  simpa only [e,sub_zero] using h.point g t

variable [IntegrationTheory] [GenericTheory]

theorem total (h : V.Tracks V.z (Clock.osc W) I) (g : V.Rated G) :
    Price V.target
      (Clock.mean (stroke W G) V.z - Clock.mean (Avg.br I G) V.z) := by
  rw [Clock.mean,Clock.mean,←integralZ_sub]
  exact price_unit
    (((h.actual.bracket g V.wide).lifts_clock mem_disc_self).sub
      ((h.ideal.bracket g V.wide).lifts_clock mem_disc_self)) (h.point g)

theorem free_total (h : V.Tracks V.z (Clock.osc W) 0) (g : V.Rated G) :
    Price V.target (Clock.mean (stroke W G) V.z) :=
  (h.actual.bracket g V.wide).mean_price mem_disc_self (h.free_point g)

end Tracks

section nest
variable [IntegrationTheory] [GenericTheory] [ArcTheory] {T : Tremor}

/-- A tile match yields a tone match. -/
theorem from_tile (r : V.Regular T) {q} (hq : q ∈ V.zone)
    {σ} {I : OP Key} {F : Clock Key → OP Tick}
    (m : ∀ θ, V.Tracks q (freeze (T.tileW σ) θ) (F θ))
    (a : V.Rated I) (e : ∀ θ, EqOn (Clock.mean (F θ)) (freeze I θ) V.zone) :
    V.Tracks q (T.toneW σ) I :=
  ⟨Tremor.Regular.tone r V.wide _,a,fun θ =>
    ((m θ).mean hq).congr ((V.near hq).mono fun _ hx =>
      congrArg₂ (· - ·) (r.mean σ θ _ hx).symm (e θ hx))⟩

theorem Tracks.osc_zero {q} (hq : q ∈ V.zone) (h : V.Tracks q W 0) :
    V.Tracks q (Clock.osc W) 0 :=
  (h.osc hq).change hq (fun _ _ => by simp [Clock.osc])

/-- Dormant case: both strokes are small. -/
theorem dormant_tab (m : V.Meets T) (h : ¬V.live) (σ θ) :
    Price V.target (T.tab σ (θ,V.z)) := by
  have r : V.Regular T := m.regular
  have hz : V.z ∈ V.zone := mem_disc_self
  have tile θ : V.Tracks V.z (freeze (T.tileW σ) θ) 0 :=
    .quiet ((m.regular.W _).frozen _) (m.dormant h σ θ)
  have tone : V.Tracks V.z (T.toneW σ) 0 :=
    from_tile r hz tile (Budget.const .zero) (fun _ _ _ => integralZ_zero _)
  exact (((tile θ).osc_zero hz).free_total ((m.regular.G (!σ)).frozen _)).add
    ((tone.osc_zero hz).free_point (m.regular.toneG (!σ)) θ)

end nest

/-! ## Corrected RHSs in the live case -/

variable (V)

abbrev Wins (T) (win) := TileOK V.y V.j V.D V.v V.z T win

def piece (win : Window) (σ : Bool) (θ : Clock Key) : OP Tick :=
  fun t => (win (t.1,t.2.1) : KC) * V.wave σ (θ,t.2)

/-- Matching for the oscillatory parts. -/
structure Running (T) (win) : Prop where
  live : V.live
  reg : V.Regular T
  win_ok : V.Wins T win
  tone_ok : ToneOK V.y V.j V.badge V.i V.sc V.D V.v V.z T.toneW T.toneG
  tile (σ θ q) : q ∈ V.cone → V.Tracks q
    (Clock.osc (freeze (T.tileW σ) θ)) (V.piece (win-1) σ θ)
  tone (σ q) : q ∈ V.cone → V.Tracks q (Clock.osc (T.toneW σ)) (V.wave σ)

variable {V} {T : Tremor} {win : Window}

theorem Wins.budget (g : V.Wins T win) :
    Budget V.c (-V.b) (over V.patch) win := by
  rcases g with ⟨eq,-⟩|⟨_,_,h,_⟩
  · exact (Budget.const (Price.one.mono (neg_nonpos.mpr (V.y.width_pos ..).le))).congr
      (wide_over (wide_disc V.w_le _)) (fun _ hx => (eq ⟨trivial,hx⟩).symm)
  · exact h.budget.mono (fun _ hx => ⟨trivial,hx⟩)

theorem Wins.mean_piece (g : V.Wins T win) (σ θ) :
    EqOn (Clock.mean (V.piece win σ θ)) (freeze (V.wave σ) θ) V.zone := by
  have w x (hx : x ∈ V.patch) : Clock.mean win x = 1 := by
    rcases g with ⟨eq,-⟩|⟨_,_,h,_⟩
    · exact (integralZ_congr' fun _ _ => eq ⟨trivial,hx⟩).trans (unitZ_const 1)
    exact h.mean x hx
  intro q hq
  simp only [Clock.mean,piece,integrate_right,integrate_cast]
  change KC.ofK (Clock.mean win q.1) * _ = _
  rw [w _ (mem_disc.mp hq).fst,KC.ofK_one,one_mul]
  rfl

theorem Wins.osc_piece (g : V.Wins T win) (σ θ) :
    EqOn (Clock.osc (V.piece win σ θ)) (V.piece (win-1) σ θ) (over V.zone) := by
  intro p hp
  change V.piece _ _ _ _ - Clock.mean (V.piece win σ θ) p.2 = _
  rw [g.mean_piece σ θ hp]
  simp [piece,freeze,sub_mul]

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory] [Silo.Warden.LowTheory]

theorem running (m : V.Meets T) (live : V.live) : ∃ win, V.Running T win := by
  obtain ⟨win,g,e⟩ := m.tile live
  change V.Wins T win at g
  have w : Budget V.c (-V.b) (over V.zone)
      (show OP Tick from fun p => (win (p.1,p.2.1) : KC)) :=
    (g.budget.ofK).comp (.pair (.fst .id) (.fst (.snd .id)))
      (fun _ _ => .pair (.fst .id) (.fst (.snd .id)))
      (fun _ hx => (mem_disc.mp hx).fst)
      (fun _ _ _ hx => (mem_disc.mp hx).fst.pair (mem_disc.mp hx).snd.fst)
  have tile σ q (hq : q ∈ V.cone) θ :
      V.Tracks q (freeze (T.tileW σ) θ) (V.piece win σ θ) := by
    refine ⟨(m.regular.W _).frozen _,?_,fun t => e σ θ t q hq⟩
    refine (w.mul (((V.wave_budget live σ).frozen θ).inflate)).lower ?_
    widthprice [V.play_le]
  refine ⟨win,live,m.regular,g,m.tone live,
    fun σ θ q hq => ((tile σ q hq θ).osc hq.1).change hq.1 (g.osc_piece σ θ),?_⟩
  intro σ q hq
  have tone : V.Tracks q (T.toneW σ) (V.wave σ) :=
    from_tile m.regular hq.1 (tile σ q hq)
      ((V.wave_budget live σ).lower (sub_le_sub_left V.w_le _)) (g.mean_piece σ)
  refine (tone.osc hq.1).change hq.1 (fun _ _ => ?_)
  simp [Clock.osc,inert,V.mean_wave]

/-- Settlement condition for a venue: pointwise price gain against
the bill in a live test. -/
def Settled (V : Venue ι ρ) : Prop :=
  ∀ {T win}, V.Running T win → ∀ σ θ, Price V.target
    (T.tab σ (θ,V.z) - (V.due θ : KC))

theorem cash (h : V.Settled) (m : V.Meets T) :
    Price (V.D.d + V.gain)
      ((quad (V.P.neutral V.place) V.z.2 : KC) + T.flux V.z - (V.D.goal (V.place,V.dir) : KC)) := by
  have p : V.D.d + V.gain = V.target := by unfold target d; ring
  by_cases live : V.live
  · obtain ⟨_,r⟩ := running m live
    obtain ⟨i,g⟩ := V.plan.aim _ _ _ V.sphere V.ray_eq r.tone_ok.speed
    have k : Price V.target (T.flux V.z - (V.P.beam V.D V.sc V.place V.z.2 : KC)) := by
      rw [←V.mean_bill _ _ i (V.shift V.z.1), ←integrate_cast]
      exact m.regular.cash V.wide mem_disc_self
        ((V.lifts_bill _ _ i (V.shift V.z.1)).ofK) (h r)
    rw [←p] at k
    convert! g.ofK.add k using 1
    rw [KC.ofK_sub,KC.ofK_add]
    ring
  · have z : V.D.η V.place = 0 := by_contra fun e => live ⟨_,mem_disc_self,e⟩
    have e : V.D.goal (V.place,V.dir) = 0 := by
      by_contra ne
      exact zero_ne_one (z.symm.trans (V.ok.needs _ _ V.sphere ne))
    have k := m.regular.cash V.wide mem_disc_self (.const (0 : KC))
      (fun σ θ => by rw [sub_zero]; exact V.dormant_tab m live σ θ)
    simpa [V.plan.support_neutral _ z,quad,p,e] using k

end Venue

theorem Console.accurate [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
    [Silo.Warden.LowTheory] (h : ∀ V : Venue ι ρ, V.Settled) (C : Console ι ρ) :
    Accurate C.y C.j C.badge C.i C.sc C.D C.chord where
  flux v z p t s e m := Venue.cash (T:=t) (V:=⟨C,v,z,p,s,e⟩) (h ⟨C,v,z,p,s,e⟩) m
  solo v z p w g s e m := by
    rw [← simple_flux]
    exact Venue.cash (T:=simple w g) (V:=⟨C,v,z,p,s,e⟩) (h ⟨C,v,z,p,s,e⟩) m.encounter

end

/-!
# Paying the bill

In the venue test we have two crossed strokes to add; we must pay
the kernel bill, up to high-price error. Using the ledger it remains
to do this pointwise at any one tone-clock position (outer clock),
once the tile clock has been averaged out.

* Tile stroke: apply the quake calculation directly. This is where
  window variance enters, with the tile kernel.
* Tone stroke: by the masking, at most one tone carrier is in play
  here. Apply the quake calculation with a dummy circle for the
  carrier, by twisting both the wave and generator.

This completes the proof of `InviteTheory`.
-/

section
open ZoomCalc Set Tuning
open OpticK (Phase)

section Proof
variable [Zoom]

/-! ## The dummy clock -/

section
variable (σ : Bool)

/-- One unit of positive or negative frequency. -/
def hum (t : Clock Tick) : KC := KC.wave (polarity σ • t 0)

theorem hum_add (t u) : hum σ (t+u) = hum σ t * hum σ u := by
  rw [hum,Pi.add_apply,smul_add,KC.wave_add]
  rfl

theorem hum_flip t : hum σ t * hum (!σ) t = 1 := by
  rw [hum,hum,←KC.wave_add]
  cases σ <;> simp [polarity]

theorem periodic_hum : PeriodicZ (hum σ) := by
  intro t z h
  have i : IntK (z 0) := h ⟨0,()⟩
  have j : IntK (polarity σ • z 0) := by
    cases σ
    · simpa [polarity]
    · simpa [polarity] using i.neg
  rw [hum_add,show hum σ z = 1 from j.wave_eq_one,mul_one]

theorem lifts_hum : Lifts (hum σ) := by
  refine .wave ?_
  cases σ <;> simp only [polarity,neg_smul,one_smul]
  · exact .apply .id 0
  · exact .neg (.apply .id 0)

theorem hol_hum [ElemTheory] t : Hol (hum σ) (disc 0 t) := by
  intro z ha hz
  have h s (hs : s ∈ delta) : Price 0 (z s 0 - z 0 0) :=
    ((mem_disc.mp (hz hs)).sub_trans (mem_disc.mp (hz zero_mem_delta)).sub_symm).price.apply 0
  cases σ <;> simp only [hum,polarity,neg_smul,one_smul]
  · exact (ha.apply 0).wave h
  · refine (ha.apply 0).neg.wave fun _ hs => ?_
    rw [neg_sub_neg]
    exact (h _ hs).sub_symm

theorem mean_hum [IntegrationTheory] : integralZ unitZ (hum σ) = 0 := by
  obtain ⟨y,e⟩ := exists_waveZ_neg_one (show (1:K) ≠ 0 from one_ne_zero)
  rw [waveZ,pairZ_k,one_mul] at e
  let s : Clock Tick := fun _ => polarity σ • y
  have n : hum σ s = -1 := by cases σ <;> simpa [hum,s,polarity]
  apply neg_eq_self.mp
  rw [←integralZ_neg]
  refine (integralZ_congr' fun t _ => ?_).trans
    (unitZ_translate s (periodic_hum σ) (lifts_hum σ))
  rw [hum_add,n,mul_neg_one]

variable {X : Type} (f : X → KC)

/-- Dummy circle extension. -/
def drum (p : Clock Tick × X) := hum σ p.1 * f p.2

theorem periodic_drum x : PeriodicZ (fun t => drum σ f (t,x)) :=
  fun _ _ h => congrArg (· * f x) (periodic_hum σ _ _ h)

theorem mean_drum [IntegrationTheory] x : Clock.mean (drum σ f) x = 0 := by
  simp only [Clock.mean,drum,integrate_right,mean_hum,zero_mul]

variable {R : Type} [Sub X] [Prices X] [Arcs X] [Reps X R]

theorem drum_budget [ElemTheory] {U w p} (b : Budget w p U f) (h : 0 ≤ w) :
    Budget w p (over U) (drum σ f) := by
  have h₁ : Budget w 0 (over U) (fun v => hum σ v.1) := by
    refine ⟨⟨(lifts_hum σ).comp (.fst .id) (fun _ _ => trivial),?_⟩,fun _ _ => .wave _⟩
    exact fun _ _ => (hol_hum σ _).comp (.fst .id) (fun _ hv => (mem_disc.mp hv).fst.mono h)
  exact (h₁.mul b.inflate).lower (zero_add _).ge

end

section
variable [ArcTheory]
open OpticK (brC)
variable {G : OH} {z : Phase 4}

theorem amp_right (c : KC) (F : OH) (g : HolAt G z) :
    brC F (fun x => c * G x) z = c * brC F G z := by
  rw [OpticK.brC_mul_right F (.const c) g, OpticK.brC_const_right, zero_mul, zero_add]

theorem amp_left (c : KC) (F : OH) (g : HolAt G z) :
    brC (fun x => c * G x) F z = c * brC G F z := by
  rw [OpticK.brC_mul_left (.const c) g F, OpticK.brC_const_left, zero_mul, zero_add]

end

variable [Request] [Design] [Forecast]
variable {ι ρ : Type}

namespace Venue
variable (V : Venue ι ρ)

/-- Physical amplitude in tone stroke, fixed θ. -/
def toneAmp (θ) (σ) := drum σ (fun x => V.paint σ (θ,x))

/-- Dummy clock extension of the generator in the test. -/
def drumGen (T : Tremor) (θ) (σ) := drum σ (freeze (T.toneG σ) θ)

theorem hum_back σ t k x :
    hum σ ((V.tonePulse k).back t x) =
      hum σ t * waveZ (-signed σ k) (back (V.shift x)) := by
  rw [V.shift_back,wave_four,neg_dotProduct, signed,smul_dotProduct]
  change KC.wave (polarity σ • (t 0 - k ⬝ᵥ V.backShift x)) = _
  rw [smul_sub,sub_eq_add_neg,KC.wave_add]
  rfl

theorem tone_wave k θ σ :
    (V.toneStage k).wave (V.toneAmp θ σ) =
      drum σ (freeze (V.wave σ) θ) := by
  funext t
  rw [drum,freeze,V.wave_eq,←mul_assoc]
  rfl

variable {V} {T : Tremor} {win : Window} {θ : Clock Key}

namespace Running

section tone

variable {k : K4}

theorem gen_budget (r : V.Running T win) (σ) :
    V.Rated (T.toneG σ) := r.reg.toneG σ

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]

theorem tone_fair (s : V.seated θ k) σ :
    (V.toneStage k).Fair (V.toneAmp θ σ) := by
  have b : Budget V.c (V.d - V.w) V.patch (fun x => V.paint σ (θ,x)) :=
    (((V.paint_budget σ).frozen θ).widen V.play_le).lower (by widthprice [])
  refine ⟨(drum_budget σ _ b V.c_pos.le).mono (fun _ h => h.2),
    fun x _ => periodic_drum σ (fun x => V.paint σ (θ,x)) x, ?_⟩
  intro t
  refine ((Hol.const (hum σ t)).mul (V.strip_paint s σ)).congr fun x _ => ?_
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (V.hum_back σ t k x).symm)

omit [GenericTheory] in
theorem tone_plays (r : V.Running T win) (s : V.seated θ k) σ :
    (V.toneStage k).Plays (V.toneAmp θ σ) (drumGen T θ σ) := by
  have b := (r.gen_budget σ).frozen θ
  refine ⟨drum_budget σ _ b V.c_pos.le,
    fun q _ => periodic_drum σ (freeze (T.toneG σ) θ) q,?_,
    fun q _ => mean_drum σ (freeze (T.toneG σ) θ) q,?_⟩
  · intro t
    have h := r.tone_ok.strip σ θ k s
    refine ((Hol.const (hum σ t)).mul h).congr fun q _ => ?_
    exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (V.hum_back σ t k q.1).symm)
  · intro t q hq
    let J := freeze (Avg.br (inert V.Q) (T.toneG σ)) θ
    let I := freeze (V.wave σ) θ
    have h := r.tone σ q hq
    have e := r.tone_ok.solves σ
    have jet : Jet (V.d + 8*V.c) q (J+I) := h.error hq.1 e hq θ
    have hol : HolAt (J+I) q := by
      have hj := (h.actual.frozen θ).holAt hq.1
      exact (hj.neg.congr (Filter.EventuallyEq.symm (e θ q hq))).add ((h.ideal.frozen θ).holAt hq.1)
    have mul := (Jet.const (show Price 0 (hum σ t) from .wave _)).mul jet (.const _) hol
    rw [V.tone_wave]
    refine (mul.mono (zero_add _).ge).congr ((V.near hq.1).mono fun x hx => ?_)
    change hum σ t * (J x + I x) =
      OpticK.brC V.Q (fun y => hum σ t * freeze (T.toneG σ) θ y) x + hum σ t * I x
    rw [amp_right _ _ (b.holAt hx),mul_add]
    rfl

end tone

end Running

variable (V)

def weight (θ : Clock Key) (σ : Bool) :=
  2 * (V.paint σ (θ,V.z.1) * V.paint (!σ) (θ,V.z.1))

abbrev response (k : K4) : KC :=
  V.P.light V.D V.place V.z.2 (V.cov k V.z.1)

abbrev noise : KC := V.D.noise V.place

abbrev tileValue : KC := V.P.light V.D V.place V.z.2 (V.u V.z.1)

def share (θ) (σ) := V.weight θ σ * V.noise * V.tileValue

variable {V}

namespace Running

variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory] [Silo.Warden.LowTheory]
  [QuakeTheory]

theorem tone_bright (r : V.Running T win) {k} (h : V.bright θ k) σ :
    Price V.target
      (stroke (T.toneW σ) (T.toneG (!σ)) (θ,V.z) - V.weight θ σ * V.response k) := by
  have a := r.tone σ _ V.z_mem
  have b := r.gen_budget (!σ)
  have diff := a.point b θ
  have g := V.tone_good r.live h.1.1 h.2
  have q := QuakeTheory.quake g (tone_fair h.1 σ) (tone_fair h.1 (!σ)) (r.tone_plays h.1 (!σ))
  rw [V.tone_wave] at q
  have pow : Clock.mean (V.toneAmp θ σ * V.toneAmp θ (!σ)) (V.toneStage k).z.1 =
      V.paint σ (θ,V.z.1) * V.paint (!σ) (θ,V.z.1) := by
    refine (integralZ_congr' fun t _ => ?_).trans (unitZ_const _)
    simp only [Pi.mul_apply,toneAmp,drum]
    rw [mul_mul_mul_comm,hum_flip,one_mul]
    rfl
  let I := freeze (V.wave σ) θ
  let G := freeze (T.toneG (!σ)) θ
  have drop : Clock.mean (Avg.br (drum σ I) (drumGen T θ (!σ))) (V.toneStage k).z =
      Avg.br (V.wave σ) (T.toneG (!σ)) (θ,V.z) := by
    have hi : HolAt I V.z := (a.ideal.frozen θ).holAt mem_disc_self
    have hg : HolAt G V.z := (b.frozen θ).holAt mem_disc_self
    refine (integralZ_congr' fun t _ => ?_).trans (unitZ_const _)
    change OpticK.brC (fun x => hum σ t * I x) (fun x => hum (!σ) t * G x) V.z =
      OpticK.brC I G V.z
    rw [amp_left _ _ hi,amp_right _ _ hg,←mul_assoc,hum_flip,one_mul]
  rw [pow,drop] at q
  exact diff.sub_trans (q.mono (add_le_add (le_refl _) V.gain_le))

theorem tone_price (r : V.Running T win) (θ σ) :
    Price V.target (stroke (T.toneW σ) (T.toneG (!σ)) (θ,V.z) -
      ((V.due θ : KC) - V.share θ σ)) := by
  rcases V.seating θ with ⟨d,off⟩|⟨k,b⟩
  · have germ : freeze (V.wave σ) θ =ᶠ[nhdsZ V.z] (fun _ => 0) := by
      refine (V.near mem_disc_self).mono fun x hx => ?_
      change V.wave σ (θ,x) = 0
      rw [V.wave_eq,off σ _ (mem_disc.mp hx).fst,zero_mul]
    have e : Avg.br (V.wave σ) (T.toneG (!σ)) (θ,V.z) = 0 :=
      (OpticK.brC_congr germ (Filter.EventuallyEq.refl _ _)).trans (OpticK.brC_const_left ..)
    have p := (r.tone σ _ V.z_mem).point (r.gen_budget (!σ)) θ
    rw [e] at p
    rw [d,KC.ofK_zero,share,weight,off σ _ mem_disc_self,zero_mul,mul_zero,zero_mul,
      zero_mul,sub_self]
    exact p
  · have e : (V.due θ : KC) = V.weight θ σ * (V.response k + V.noise * V.tileValue) := by
      refine (V.bill_on V.place V.z.2 b.1 σ).trans ?_
      rw [Console.duo, KC.ofK_add,KC.ofK_mul]
      rfl
    rw [e,mul_add,share,mul_assoc (V.weight θ σ),add_sub_cancel_right]
    exact r.tone_bright b σ

end Running

/-! ## Tile stroke -/

variable (V)

def tileAmp (win : Window) (θ : Clock Key) (σ : Bool) : Rumble.Amplitude := fun p =>
  ((win-1) p : KC) * V.paint σ (θ,p.2)

theorem tile_wave P r θ σ :
    (V.tileStage P r).wave (V.tileAmp win θ σ) = V.piece (win-1) σ θ := by
  funext t
  rw [piece,V.wave_eq,←mul_assoc]
  rfl

abbrev fitsWin P win := WindowFits V.y V.j V.z.1 P win (V.D.noise V.place)

variable {V}

theorem amp_power {P} (h : V.fitsWin P win) (θ σ) :
    2 * Clock.mean (V.tileAmp win θ σ * V.tileAmp win θ (!σ)) V.z.1 =
      V.weight θ σ * V.noise := by
  rw [weight, mul_assoc,mul_comm _ V.noise]
  refine congrArg (2 * ·) ?_
  rw [noise, ←h.noise,Clock.mean,Clock.mean,←integrate_cast,←integrate_right]
  refine integralZ_congr' fun t _ => ?_
  simp only [Pi.mul_apply,tileAmp,Pi.pow_apply,KC.ofK_pow]
  rw [mul_mul_mul_comm,sq]

namespace Running
variable [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]

theorem tile_fair {P} (fp : V.fits P) (h : V.fitsWin P win) c θ σ :
    (V.tileStage P c).Fair (V.tileAmp win θ σ) := by
  have a := (V.paint_budget σ).frozen θ
  have w := V.fits_play fp
  have b : Budget V.c (-V.b) (over V.patch) (win - 1) :=
    (h.budget.mono (fun _ hx => ⟨trivial,hx⟩)).sub
      (.const (Price.one.mono (by widthprice [])))
  constructor
  · have prod : Budget V.c (V.d - P.room) (over V.patch) (V.tileAmp win θ σ) :=
      (b.ofK.mul ((a.widen V.play_le).inflate)).lower (by widthprice [w])
    exact prod.mono (fun _ hx => disc_anti (V.w_play.trans w) hx.2)
  · intro x hx t z hz
    simp only [tileAmp,Pi.sub_apply, Pi.one_apply]
    have e : win (t+z,x) = win (t,x) := h.periodic _ hx _ _ hz
    rw [e]
  · intro t
    refine Hol.mul (f:=fun x => ((win-1) (P.back t x,x) : KC)) ?_
      ((a.hol mem_disc_self).mono (disc_anti w))
    exact fun _ g m => (((h.strip t) g m).sub (.const 1)).ofK

variable [Silo.Warden.LowTheory] [QuakeTheory]

theorem tile_price (r : V.Running T win) (θ σ) :
    Price V.target
      (Clock.mean (stroke (freeze (T.tileW σ) θ) (freeze (T.tileG (!σ)) θ)) V.z -
        V.share θ σ) := by
  have a := r.tile σ θ _ V.z_mem
  have b := (Tremor.Regular.G r.reg (!σ)).frozen θ
  rcases r.win_ok with ⟨off,n⟩|⟨P,fp,h,s⟩
  · have e : V.share θ σ = 0 := by
      change V.D.noise V.place = 0 at n
      rw [share,noise,n,KC.ofK_zero,mul_zero,zero_mul]
    rw [e,sub_zero]
    refine (a.change mem_disc_self ?_).free_total b
    intro p hp
    have w := @off (p.1,p.2.1) ⟨trivial,(mem_disc.mp hp).fst⟩
    rw [piece,Pi.sub_apply,w,sub_self,KC.ofK_zero,zero_mul,Pi.zero_apply]
  obtain ⟨c,g⟩ := V.tile_good r.live r.tone_ok.speed fp
  have room := V.w_play.trans (V.fits_play fp)
  have plays : (V.tileStage P c).Plays (V.tileAmp win θ (!σ)) (freeze (T.tileG (!σ)) θ) := by
    have t := s (!σ) θ
    refine ⟨b.mono (fun _ h => disc_anti room h),t.periodic,t.strip,t.mean,?_⟩
    intro u q hq
    rw [V.tile_wave]
    have hq' := disc_anti room hq.1
    exact (r.tile (!σ) θ q ⟨hq',hq.2⟩).error hq' t.solves hq u
  have q := QuakeTheory.quake g (tile_fair (V:=V) fp h c θ σ)
    (tile_fair (V:=V) fp h c θ (!σ)) plays
  rw [V.tile_wave,show (V.tileStage P c).z = V.z from rfl,amp_power (V:=V) h] at q
  exact (a.total b).sub_trans (q.mono (add_le_add (le_refl _) (V.gain_le.trans room)))

end Running

theorem settled [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory]
    [Silo.Warden.LowTheory] [QuakeTheory] (V : Venue ι ρ) : V.Settled := by
  intro T win r σ θ
  have p := (r.tile_price θ σ).add (r.tone_price θ σ)
  rw [sub_add_sub_comm,add_sub_cancel] at p
  exact p

end Venue

end Proof

/-- Issuing the aiming invitations. -/
public theorem provideInvite [AimTheory] [QuakeTheory] [Silo.Warden.LowTheory]
    [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] [FourierTheory] :
    InviteTheory := by
  constructor
  intro _ _ _ _ y j ι _ aperture h
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨slip⟩ := makeSlip (y.aim j 130000) (y.width_pos ..)
  let R : Registry ι := ⟨y,j,e.toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩,aperture,h,slip⟩
  refine ⟨R.badge,rfl,R.good,?_⟩
  intro ρ _ i c D hc hd
  obtain ⟨P,g⟩ := AimTheory.solve hd hc
  let C : Console ι ρ := ⟨R,i,D,hd,c,hc,P,g⟩
  exact ⟨C.chord,C.shaped,C.accurate Venue.settled⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Tone.provideInvite

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tone
