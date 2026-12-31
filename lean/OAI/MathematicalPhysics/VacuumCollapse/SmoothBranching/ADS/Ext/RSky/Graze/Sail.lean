module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze.Hull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CrystalMusic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Note

/-!
# Through the aperture

* Moving the schedule along legacy characteristics
* Using it to probe along the aperture
* Assembling the `Horizon` facts

See ADS `roptic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## The alignment

Constructing a move for gauge normalization. Cf. ADS `roptic`,
moving the exact center depth profiles. We do this near either type of
crossing, using the same static latitude for both, cutting both
coordinates to agree away from those neighborhoods. We arrange for
the alignment to be an exact diffeomorphism along legacy flow with
good wages in both directions, exploiting the shared cheap
rectangle. Probes for the fresh solve are rectangular variations
**before** moving.
-/

/-!
### Sweeping through matched latitudes

Near a crossing there are two latitude coordinates on the
throat: a static one (pre-move), and one normalized by the
depth profile (post-move). We define the two coordinates so
as to agree outside that neighborhood. Here we prove their
basic properties, and prepare short motion along the legacy
flow. The coordinates will be matched by such a motion.
-/

/-!
### Cutoff with small slope
-/

section
open scoped KSolve
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

variable [Zoom]

def cuffs (t : K) :=
  K.smoothTransition (t+2) - K.smoothTransition (t-2)
def cuff (t : K) := ∫ᶻ y in t..t+1, cuffs y

theorem cuffs_box (t : K) : cuffs t ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (K.smoothTransition.monotone (by ksolve [])),
   sub_le_self _ (K.smoothTransition.nonneg _) |>.trans (K.smoothTransition.le_one _)⟩

theorem cuffs_lifts {s} : LiftsOn cuffs s :=
  (LiftsOn.id.add (.const _)).smoothTransition.sub
    (LiftsOn.id.sub (.const _)).smoothTransition

theorem cuffs_hol [ElemTheory] (t) : Hol cuffs (disc 0 t) :=
  (hol_smoothTransition _ |>.comp (Hol.id.add (.const _))
    (show MapsTo (· + 2) _ (disc 0 (t+2)) by
      intro y e; rw [mem_disc,add_sub_add_right_eq_sub]; exact e)).sub
    (hol_smoothTransition _ |>.comp (Hol.id.sub (.const _))
      (show MapsTo (· - 2) _ (disc 0 (t-2)) by
        intro y e; rw [mem_disc,sub_sub_sub_cancel_right]; exact e))

variable [IntegrationTheory]

theorem cuff_lifts {s} : LiftsOn cuff s :=
  liftsOn_boxZ .id (.add .id (.const _))
    ((cuffs_lifts (s:=univ)).comp LiftsOn.id.snd (mapsTo_univ _ _))

private def tab (x : K) := integralZ (boxZ 0 x) cuffs

private theorem tab_d (x) : HasDifZ tab x 1 (cuffs x) :=
  hasDifZ_primitive cuffs_lifts (subset_univ _) .univ

private theorem cuff_tab (x) : cuff x = tab (x+1) - tab x :=
  (eq_sub_iff_add_eq'.mpr (boxZ_add_k cuffs_lifts))

theorem cuff_val (x) : ∃ t ∈ Ioo x (x+1), cuff x = cuffs t := by
  have l : LiftsOn tab (Icc x (x+1)) :=
    liftsOn_boxZ (.const _) .id
      ((cuffs_lifts (s:=univ)).comp LiftsOn.id.snd (mapsTo_univ _ _))
  simpa only [← cuff_tab,add_sub_cancel_left,mul_one] using
    mean_valueZ (by ksolve []) l fun x _ => tab_d x

theorem cuff_box (x) : cuff x ∈ Icc 0 1 :=
  let ⟨t,_,e⟩ := cuff_val x; e.symm ▸ cuffs_box t

open ZoomCalc.K.smoothTransition

theorem cuff_one {x} (h : |x| ≤ 1) : cuff x = 1 := by
  obtain ⟨t,⟨p,q⟩,e⟩ := cuff_val x
  rw [e,cuffs,one_of_one_le,zero_of_nonpos,sub_zero] <;> ksolve [p,q,h]

theorem cuff_zero {x} (h : 3 ≤ |x|) : cuff x = 0 := by
  obtain ⟨t,⟨p,q⟩,e⟩ := cuff_val x
  rcases le_abs.mp h with h | h
  · rw [e,cuffs,one_of_one_le,one_of_one_le,sub_self] <;> ksolve [p,q,h]
  rw [e,cuffs,zero_of_nonpos,zero_of_nonpos,sub_self] <;> ksolve [p,q,h]

theorem cuff_deriv (x) : HasDifZ cuff x 1 (cuffs (x+1) - cuffs x) := by
  rw [funext cuff_tab]
  refine HasDifZ.sub ?_ (tab_d _)
  intro p
  obtain ⟨q,h⟩ := tab_d (x+1) p
  refine ⟨q,fun t ht n => ?_⟩
  dsimp only
  rw [add_right_comm]
  exact h t ht n

variable [ElemTheory]

theorem cuff_hol (x) : Hol cuff (disc 0 x) := by
  intro y a m
  refine arc_boxZ a (a.add (.const _)) (fun _ _ => cuffs_lifts) fun s _ => ?_
  change Arc (fun t => cuffs (y t + (y t + 1 - y t)*s))
  simp only [add_sub_cancel_left,one_mul]
  refine cuffs_hol (x+s) (a.add (.const _)) fun t ht => ?_
  rw [mem_disc, add_sub_add_right_eq_sub]
  exact m ht

theorem cuff_at (x) : HolAt cuff x := ⟨_,cuff_hol x⟩

theorem cuff_slope [ArcTheory] (x v) : |difZ cuff x v| ≤ |v| := by
  nth_rw 1 [show v = v • (1:K) from (mul_one v).symm]
  rw [(cuff_at x).difZ_dir_smul,(cuff_deriv x).difZ,smul_eq_mul,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  obtain ⟨p,q⟩ := cuffs_box (x+1)
  obtain ⟨r,s⟩ := cuffs_box x
  ksolve [p,q,r,s]

end

/-!
### Matched latitudes near a crossing
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open scoped Rapid
attribute [local irreducible] HasDifZ High Low
attribute [local instance] beacon

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

section
variable (a : Wave) (b : Vane)

abbrev ripe : Prop := 19 ≤ a.y.age.val
abbrev spanY := a.p.pow (0.2*s 800)

abbrev markFactor (i : Bool) (x : Label K) :=
  factor a b i x.v (view a x)

/-- Adjustment from live latitude to frozen latitude (`false`) or
aperture coordinate (`true`). -/
def twist (i : Bool) (x : Label K) : K :=
  cond i (live a x * (markFactor a b (glance x) x - 1)) (ice a x - live a x)

def hems (x : Label K) := cuff (live a x / spanY a)

def yard (i : Bool) (x : Label K) :=
  live a x + hems a x * twist a b i x

abbrev nearY (x : Label K) := |live a x| ≤ 10*spanY a

end

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h
variable {x y : Label K}

theorem spanY_price (n : ripe a) : Calendar.Stamp (soil a) (spanY a) := by
  rw [soil_hot n,show 0.2*a.mw = a.p.dw*(0.2*s 800) by price []]
  exact h.valid.pow _

theorem nearY_eyes (g : nearY a x) : Eyes a x := by wax h [g]

theorem view_neck (hx : x ∈ wet a) (g : nearY a x) : Neck a (view a x) := by
  change |x.c-0.24| ≤ _ ∧ |live a x| ≤ _
  wax h [h.heads hx,g]

variable [IntegrationTheory]

theorem yard_far (i) (g : 3*spanY a ≤ |live a x|) :
    yard a b i x = live a x := by
  rw [yard,hems,cuff_zero,zero_mul,add_zero]
  rw [abs_div]
  wax h [g]

theorem yard_near (g : |live a x| ≤ spanY a) :
    yard a b false x = ice a x ∧
    yard a b true x = live a x * markFactor a b (glance x) x := by
  simp only [yard,hems,cuff_one (show |live a x / spanY a| ≤ 1 by rw [abs_div]; wax h [g]),
    twist,cond,one_mul]
  constructor
  · rw [add_sub_cancel]
  rw [mul_sub,mul_one,add_sub_cancel]

variable [GenericTheory] [TrackTheory]

omit [IntegrationTheory] in
theorem lift_splits {f : Label K → K} (s t : K) (lt : s < t)
    (near : LiftsOn f {x ∈ wet a | |live a x| ≤ t})
    (far : LiftsOn f {x ∈ wet a | s ≤ |live a x|}) :
    LiftsOn f (wet a) :=
  LiftsOn.glue₂ (DetectOn.lt h.live_lifts.abs (.const t))
    (DetectOn.lt (.const s) h.live_lifts.abs)
    (fun _ _ => or_iff_not_imp_left.mpr fun k => lt.trans_le (not_lt.mp k))
    (near.mono fun _ g => ⟨g.1,g.2.le⟩) (far.mono fun _ g => ⟨g.1,g.2.le⟩)

theorem hems_lifts : LiftsOn (hems a) (wet a) := by
  unfold hems
  simp only [div_eq_mul_inv]
  exact cuff_lifts.comp (h.live_lifts.mul (.const _)) (mapsTo_univ _ _)

variable [ElemTheory]

omit [IntegrationTheory] [ElemTheory] in
theorem lift_glances {s : Set (Label K)} (m : ∀ x ∈ s, x ∈ wet a ∧ Eyes a x)
    {f : Label K → K}
    (p : ∀ i, LiftsOn f {x ∈ s | glance x = i}) :
    LiftsOn f s := by
  have c : LiftsOn (fun x : Label K => K.cos x.θ) s := LiftsOn.id.snd.snd.fst.fst.cos
  refine LiftsOn.glue₂ (DetectOn.lt (.const 0) c) (DetectOn.lt c (.const 0)) ?_
    ((p true).mono fun _ g => ⟨g.1,decide_eq_true g.2⟩)
    ((p false).mono fun _ g => ⟨g.1,decide_eq_false (not_lt.mpr g.2.le)⟩)
  intro x hx
  refine lt_or_gt_of_ne ?_
  wax h [h.eyes_cos (m x hx).1 (m x hx).2]

variable [ArcTheory]

omit [IntegrationTheory] [ElemTheory] in
theorem stepY (n : ripe a) (hx : x ∈ wet a) (e : Step a x y) :
    |live a y - live a x| ≤ 0.01*spanY a := by
  have k := (h.live_step hx e).div (h.spanY_price n).low
  rw [sub_self] at k
  have w := fleck k
  rw [abs_div] at w
  wax h [w]

theorem hems_hol (n : ripe a) (hx : x ∈ wet a) :
    Hol (hems a) (rowboat a x) := by
  refine (cuff_hol (live a x / spanY a)).comp (f:=fun y => live a y / spanY a) ?_ ?_
  · simp only [div_eq_mul_inv]
    exact (h.hol_live hx).mul (.const _)
  intro y e
  rw [mem_disc,← sub_div,← sub_self (soil a)]
  exact (h.live_step hx e).div (h.spanY_price n).low

variable [TransferTheory] [FilterTheory] [AxK.Theory]

theorem twist_small (hx : x ∈ wet a) (g : nearY a x) (i) :
    |twist a b i x| ≤ 1e-7*spanY a := by
  cases i <;> simp only [twist,cond]
  · wax h [h.live_cold hx]
  rw [abs_mul]
  wax h [g,h.factor_close (glance x) x.v (h.view_neck hx g)]

theorem yard_close (i) (hx : x ∈ wet a) :
    |yard a b i x - live a x| ≤ 1e-7*spanY a := by
  by_cases g : nearY a x
  · rw [yard,add_sub_cancel_left,abs_mul]
    have m : hems a x ∈ Icc 0 1 := cuff_box _
    wax h [m,h.twist_small hx g i]
  rw [h.yard_far i (by wax h [g])]
  wax h

omit [AxK.Theory] in
theorem twist_lifts (i) :
    LiftsOn (twist a b i) {x ∈ wet a | nearY a x} := by
  cases i
  · exact (h.ice_lifts.sub h.live_lifts).mono fun _ g => g.1
  refine (h.live_lifts.mono fun _ g => g.1).mul (LiftsOn.sub ?_ (.const _))
  refine h.lift_glances (fun x hx => ⟨hx.1, h.nearY_eyes hx.2⟩) fun i => ?_
  refine ((h.lifts_factor i).comp
    ((LiftsOn.id.snd.fst.pair h.view_lifts).mono fun _ hx => hx.1.1)
    (fun x hx => ?_)).congr ?_
  · change lipRoom a 1.9 (view a x)
    wax h [h.view_neck hx.1.1 hx.1.2]
  · intro x hx
    change markFactor a b i x = _
    rw [← hx.2]

omit [AxK.Theory] in
theorem yard_lifts (i) : LiftsOn (yard a b i) (wet a) :=
  h.lift_splits (3*spanY a) (10*spanY a) (by wax h)
    ((h.live_lifts.mono fun _ g => g.1).add
      ((h.hems_lifts.mono fun _ g => g.1).mul (h.twist_lifts i)))
    ((h.live_lifts.mono fun _ g => g.1).congr fun _ g => (h.yard_far i g.2).symm)

theorem twist_hol (n : ripe a) (hx : x ∈ wet a) (g : |live a x| ≤ 9*spanY a) (i) :
    Hol (twist a b i) (rowboat a x) := by
  cases i
  · exact (h.hol_ice hx).sub (h.hol_live hx)
  refine (h.hol_live hx).mul (Hol.sub ?_ (.const _))
  intro y r m
  have eye : Eyes a x := by wax h [g]
  refine (h.arc_factor (glance x) r.snd.fst (h.hol_view hx r m)
    (fun t ct => Air.trans (Air.symm (h.view_air hx (m zero_mem_delta))) (h.view_air hx (m ct)))
    (fun t ct => h.view_neck (h.wet_step hx (m ct))
      (by wax h [g,h.stepY n hx (m ct)]))).congr fun t ct => ?_
  change markFactor a b _ _ = markFactor a b _ _
  rw [h.eyes_step hx eye (m ct)]

theorem yard_hol (n : ripe a) (i) (hx : x ∈ wet a) :
    Hol (yard a b i) (rowboat a x) := by
  by_cases g : |live a x| ≤ 9*spanY a
  · exact (h.hol_live hx).add ((h.hems_hol n hx).mul (h.twist_hol n hx g i))
  exact (h.hol_live hx).congr fun _ e =>
    (h.yard_far i (by wax h [g,h.stepY n hx e])).symm

theorem yard_step (n : ripe a) (i) (hx : x ∈ wet a) (e : Step a x y) :
    High (soil a) (yard a b i y - yard a b i x) := by
  rw [← add_zero (soil a)]
  refine e.along.diff (h.yard_hol n i hx) fun y e => ?_
  apply (h.spanY_price n).price.of_abs_le
  wax h [h.yard_close i hx,h.yard_close i (h.wet_step hx e),h.stepY n hx e]

variable {v : Label K}

theorem d_factor (hx : x ∈ wet a) (g : nearY a x) (p : Pace v) :
    ∃ q, HasDifZ (fun x => markFactor a b (glance x) x) x v q ∧ |q| ≤ (a.d 733)⁻¹ := by
  obtain ⟨_,d,k,_⟩ := h.d_view hx p
  obtain ⟨q,f,val⟩ := h.factor_slope (glance x) d x.v (h.view_neck hx g) k
  have t : HasDifZ (markFactor a b (glance x)) x v q :=
    f.congr_line (.of_forall fun t => by
      have k : (x+t•v).v = x.v := by
        change x.v + t*v.v = _
        rw [p.2.1,mul_zero,add_zero]
      unfold markFactor
      rw [k])
  refine ⟨q,t.congr ((disc_mem_nhdsZ (soil a)).mono fun y hy => ?_), val⟩
  simp only [mem_ofPred_eq]
  rw [h.eyes_step hx (h.nearY_eyes g) (h.toStep hy)]

omit [ArcTheory] [TransferTheory] [IntegrationTheory] [ElemTheory] [AxK.Theory] [FilterTheory] in
theorem vel_py (hx : x ∈ wet a) (p : Pace v) :
    |py a x * v.θ| ≤ 0.2 := by wax h [p,h.py_bound hx] with Pace

theorem d_twist (hx : x ∈ wet a) (g : nearY a x) (p : Pace v) (i) :
    ∃ q, HasDifZ (twist a b i) x v q ∧ |q| ≤ 1e-8 := by
  obtain ⟨q,l,t⟩ := h.d_live hx p
  cases i
  · obtain ⟨_,f,k⟩ := h.d_ice hx p
    exact ⟨_,f.sub l,by wax h [t,k]⟩
  obtain ⟨w,f,m⟩ := h.d_factor hx g p
  refine ⟨_,l.mul (f.sub (.const _)),?_⟩
  rw [sub_zero]
  have z : |q*(markFactor a b (glance x) x - 1)| ≤ 5e-9 := by
    rw [abs_mul]
    wax h [t,h.vel_py hx p,h.factor_close (glance x) x.v (h.view_neck hx g)]
  have u : |live a x * w| ≤ 5e-9 := by wax h [m,g]
  wax h [z,u]

omit [TransferTheory] [AxK.Theory] [FilterTheory] in
theorem d_hems (hx : x ∈ wet a) (p : Pace v) :
    ∃ q, HasDifZ (hems a) x v q ∧ |q| ≤ (spanY a)⁻¹ := by
  obtain ⟨q,l,t⟩ := h.d_live hx p
  have d : HasDifZ (fun x => live a x / spanY a) x v (q / spanY a) := by
    simpa only [mul_zero,add_zero,div_eq_mul_inv] using l.mul (.const (spanY a)⁻¹)
  refine ⟨_,d.comp (cuff_at _),(cuff_slope _ _).trans ?_⟩
  wax h [t,h.vel_py hx p]

theorem d_yard (n : ripe a) (hx : x ∈ wet a) (p : Pace v) (i) :
    ∃ q, HasDifZ (yard a b i) x v q ∧ |q - py a x*v.θ| ≤ 2e-7 := by
  obtain ⟨q,l,t⟩ := h.d_live hx p
  by_cases g : nearY a x
  · obtain ⟨u,f,k⟩ := h.d_hems hx p
    obtain ⟨w,e,m⟩ := h.d_twist hx g p i
    have z : |u*twist a b i x| ≤ 1e-7 := by wax h [k,h.twist_small hx g i]
    have c : hems a x ∈ Icc 0 1 := cuff_box _
    have r : |hems a x*w| ≤ 1e-8 := by wax h [c,m]
    exact ⟨_,l.add (f.mul e),by wax h [z,r,t]⟩
  exact ⟨_,l.congr ((disc_mem_nhdsZ _).mono fun _ e =>
    (h.yard_far i (by wax h [g,h.stepY n hx (h.toStep e)])).symm), by wax h [t]⟩

end Watch
end

/-!
### Repetition of the matched latitudes
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open scoped Rapid
attribute [local irreducible] HasDifZ High Low
attribute [local instance] beacon

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

structure Circuit (a : Wave) (t : X) : Prop where
  time : IntK (t 0 / a.τ)
  angle : IntK (t 1 / (2*K.pi))
  c : t 2 = 0
  y : t 3 = 0

def slew (a : Wave) (t : X) : X := vec4 (a.p.slow*t 0) (t 1) 0 0

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h
variable {t : X}

theorem returns (r : Circuit a t) : Returns a.p (slew a t) :=
  ⟨show a.p.Time ((a.p.slow*t 0)/a.p.slow) by
      rw [mul_div_cancel_left₀ _ h.valid.slow.ne_zero]; exact h.valid.time r.time,
    ⟨_,r.angle,(mul_div_cancel₀ _ (by wax h [TS.pi_bounds])).symm⟩, rfl,rfl⟩

variable {z x : X}

theorem circuit_launch (r : Circuit a t) (g : b.Collar z) (v i) :
    b.launch v (z+t) i = b.launch v z i + t i.castSucc := by
  have τ : b.τ = a.τ := h.launches.τ
  have w := h.launches.quality.periods v z (z+t) _ _ g
    (by simp [r.c]) (by simp [r.y]) r.time r.angle
    (by rw [τ,div_mul_cancel₀ _ h.valid.τ.ne_zero]; rfl)
    (by rw [div_mul_cancel₀ _ (by wax h [TS.pi_bounds])]; rfl)
  have e := congrFun w i
  unfold Vane.offset at e
  wax h [e]

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]

theorem circuit_x (r : Circuit a t) (g : b.Collar z) (v) :
    b.x v (z+t) = b.x v z := by
  have w : paper a v (b.launch v (z+t)) = paper a v (b.launch v z) + slew a t := by
    funext i
    fin_cases i <;>
      simp [slew,paper,markPt,h.circuit_launch r g,mul_add,add_assoc,r.c]
  rw [h.x_eq,w,h.x_eq,groove,h.wickGap.period _ _ trivial (h.returns r)]
  simp [groove,slew]

theorem circuit_depth (r : Circuit a t) (g : lipRoom a 1.98 x) (i v) :
    depth a b i v (x+t) = depth a b i v x := by
  have w : markPt a v (x+t) = markPt a v x + slew a t := by
    funext n; fin_cases n <;> simp [markPt,slew,r.c,r.y,mul_add,add_assoc]
  unfold depth
  refine Eq.trans ?_ (h.circuit_x r (h.in_view i v g) v)
  congr 1
  unfold screen
  rw [w,(h.glintL i).period _ _ _ (h.returns r)]
  · funext n; fin_cases n <;> simp [r.c]
  · wax h [g] with markPt

theorem circuit_row (r : Circuit a t) (g : lipRoom a 1.9 x) (i n v) :
    row a b i n v (x+t) = row a b i n v x := by
  rw [row,← iterZ_add_const]
  refine iterZ_congr ((disc_mem_nhdsZ (net a)).mono fun y e =>
    h.circuit_depth r (h.bend g (h.toAir (high_same v) e) (by wax h)) i v) n _

theorem circuit_factor (r : Circuit a t) (g : lipRoom a 1.9 x) (i v) :
    factor a b i v (x+t) = factor a b i v x := by
  suffices pocket a b i v (x+t) = pocket a b i v x by unfold factor; rw [this]
  refine integralZ_congr' fun s hs => ?_
  rw [boxZ_set_k,uIcc_of_le zero_le_one] at hs
  have w : roll s (x+t) = roll s x + t := by
    funext n; fin_cases n <;> simp [roll,r.y]
  rw [kern,w,h.circuit_row r (h.roll_room g hs)]
  rfl

end Watch

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
variable {x k : Label K}

section
omit [Morn] [Shed] [Legacy]

theorem turn_c (r : a.Turn k) (x : Label K) : (x+k).c = x.c :=
  show x.c + k.c = _ by rw [r.c, add_zero]

theorem turn_v (r : a.Turn k) (x : Label K) : (x+k).v = x.v :=
  show x.v + k.v = _ by rw [r.v, add_zero]

theorem turn_wet (r : a.Turn k) (hx : x ∈ wet a) : x+k ∈ wet a := by
  change (x+k).c ∈ seas a
  rw [turn_c r]
  exact hx

theorem turn_circuit (r : a.Turn k) :
    Circuit a (vec4 k.t (k.ψ-k.θ) 0 0) :=
  ⟨r.t,show IntK ((k.ψ-k.θ)/_) by rw [sub_div]; exact r.ψ.sub r.θ,rfl,rfl⟩

end

variable [TrackTheory]

omit [Morn] [Shed] [Legacy] in
theorem turn_base (r : a.Turn k) (x : Label K) :
    a.base (x+k) = Lens.send (a.base x) k.t (k.ψ-k.θ) := by
  have w := TrackTheory.laws.deck (x.atT (a.clock x)) ((x+k).atT (a.clock (x+k))) 0 1
    (turn_c r x) (show IntK ((x.θ+k.θ-x.θ)/_) by rw [add_sub_cancel_left]; exact r.θ)
  change a.base (x+k) = Lens.send (a.base x) (a.clock (x+k) - a.clock x)
    (x.ψ+k.ψ-x.ψ-(x.θ+k.θ-x.θ)) at w
  unfold Wave.clock at w
  rwa [turn_v r,add_sub_add_right_eq_sub,
    show (x+k).t-x.t=_ from add_sub_cancel_left _ _, add_sub_cancel_left,add_sub_cancel_left] at w

include h
variable [GenericTheory]

theorem turn_glance (r : a.Turn k) (hx : x ∈ wet a) :
    glance (x+k) = glance x := by
  rw [← h.side_eq (turn_wet r hx),← h.side_eq hx,turn_base r]
  rfl

theorem turn_position (r : a.Turn k) (hx : x ∈ wet a) :
    live a (x+k) = live a x ∧
    prow a (x+k,0) 1 = prow a (x,0) 1 + (k.ψ-k.θ) := by
  have ang : IntK ((k.ψ-k.θ)/(2*K.pi)) := (turn_circuit r).angle
  have w := h.optic.worthy.periods _ (h.base_in hx) _ _ (h.valid.time r.t) ang
  rw [mul_div_cancel₀ _ (by wax h [TS.pi_bounds]),← turn_base r] at w
  have z (i) : (a.p.lens.base (a.base (x+k))).2.1 i - (a.base (x+k)).2.1 i =
      (a.p.lens.base (a.base x)).2.1 i - (a.base x).2.1 i :=
    congrArg (fun z => z.2.1 i) w
  have m := z 0
  have n := z 2
  nth_rw 2 [turn_base r] at m n
  constructor
  · simp [Lens.send] at n
    exact n
  · simp [Lens.send] at m
    rw [sub_add_eq_sub_sub_swap, sub_left_inj] at m
    exact sub_eq_iff_eq_add.mp m

theorem turn_live (r : a.Turn k) (hx : x ∈ wet a) : live a (x+k) = live a x :=
  (h.turn_position r hx).1

theorem turn_view (r : a.Turn k) (hx : x ∈ wet a) :
    view a (x+k) = view a x + vec4 k.t (k.ψ-k.θ) 0 0 := by
  unfold view
  rw [turn_c r,(h.turn_position r hx).2,h.turn_live r hx]
  funext n; fin_cases n
  exacts [rfl,rfl,(add_zero _).symm,(add_zero _).symm]

theorem turn_ice (r : a.Turn k) (hx : x ∈ wet a) : ice a (x+k) = ice a x := by
  have w : a.Turn (plain k) :=
    ⟨r.c,r.θ,show IntK (0/_) by rw [zero_div]; exact .zero,rfl,
      show IntK (0/_) by rw [zero_div]; exact .zero⟩
  have c y : ice a y = live a (plain y) := by
    unfold ice still heel
    rw [keel_train a]
    rfl
  rw [c,c,show plain (x+k) = plain x + plain k by simp [plain]; rfl]
  exact h.turn_live w hx

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]

theorem turn_yard (r : a.Turn k) (hx : x ∈ wet a) (i) :
    yard a b i (x+k) = yard a b i x := by
  have l := h.turn_live r hx
  by_cases g : nearY a x
  · unfold yard hems twist markFactor
    have j : lipRoom a 1.9 (view a x) := by wax h [h.view_neck hx g]
    rw [l,h.turn_glance r hx,h.turn_ice r hx,h.turn_view r hx,turn_v r,
      h.circuit_factor (turn_circuit r) j]
  rw [h.yard_far i (by wax h [l,g]),h.yard_far i (by wax h [g]),l]

end Watch
end

/-!
### Short sweeps along the legacy flow
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open scoped Rapid
attribute [local irreducible] HasDifZ High Low
attribute [local instance] beacon

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

abbrev sweep (a : Wave) (x : Label K) (t) := a.tune.orbit t x

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h
variable {x y k : Label K}

theorem boat_disc (x) : disc (soil a) x ⊆ rowboat a x := fun _ e => h.toStep e

theorem wet_buff : Buffered (soil a) (wet a) :=
  fun _ hx _ e => h.wet_step hx (h.toStep e)

theorem wet_band (hx : x ∈ wet a) : x ∈ slab (Icc 0.092 0.25) :=
  show x.c ∈ Icc _ _ by wax h [h.head_core hx]

variable [MusicTheory]

theorem music : a.Music := MusicTheory.music a h.valid

theorem spin_arc (hx : x ∈ wet a) {z : K → Label K} (g : Arc z)
    (m : MapsTo z delta (rowboat a x)) :
    Arc (fun t => a.tune (z t)) ∧
      Arc (fun t => a.tune.ω (z t)) ∧ Arc (fun t => a.tune.Ω (z t)) := by
  have e t (ht : t ∈ delta) := Pitch.trans (Pitch.symm (m zero_mem_delta)) (m ht)
  refine h.music.prism g (h.wet_band (h.wet_step hx (m zero_mem_delta)))
    (fun t ht => (e t ht).c.mono ?_) (fun t ht => (e t ht).v.mono ?_)
    (fun t ht => (e t ht).t'.mono ?_)
  · unfold Port.w Harbor.width
    price [h.dw,h.soils]
  all_goals unfold Port.delay; price [h.dw,h.soils]

theorem tune_paid : Paid (soil a) (wet a) a.tune :=
  .mk (h.music.paid.lifts.mono (fun _ => h.wet_band))
    (fun _ hx _ g m => (h.spin_arc hx g (m.mono_right (h.boat_disc _))).1)

theorem hol_ω (hx : x ∈ wet a) : Hol a.tune.ω (rowboat a x) :=
  fun _ g m => (h.spin_arc hx g m).2.1

theorem hol_X (hx : x ∈ wet a) : Hol a.tune.X (rowboat a x) :=
  fun _ g m => (Arc.const _).pair ((Arc.const _).pair
    (((h.spin_arc hx g m).2.1.pair (h.spin_arc hx g m).2.2).pair (.const _)))

theorem pace (hx : x ∈ wet a) : Pace (a.tune.X x) := by
  have c := h.music.close _ (h.wet_band hx)
  refine ⟨rfl,rfl,show a.tune.ω x ∈ _ from ?_,
    show |a.tune.Ω x| ≤ _ from ?_,by norm_num [Note.X,Label.t]⟩
  · have k : K.sqrt 27 ∈ Icc 5.195 5.197 := by wax h
    wax h [k,c] with Harbor.weight
  wax h [c]

theorem tune_ω (hx : x ∈ wet a) : a.tune.ω x ∈ Icc 0.192 0.193 :=
  (h.pace hx).2.2.1

omit [MusicTheory] in
theorem turn_dif {f : Note} (hx : x ∈ wet a)
    (s : ∀ y ∈ wet a, f (y+k) = f y) (v) :
    difZ f (x+k) v = difZ f x v := by
  have m : (fun y => f (y+k)) =ᶠ[nhdsZ x] f :=
    (h.wet_wide.near hx).mono fun _ => s _
  exact (iterZ_add_const 1 f x k (fun _ => v)).symm.trans (iterZ_congr m _ _)

theorem turn_spin (r : a.Turn k) (hx : x ∈ wet a) :
    a.tune.ω (x+k) = a.tune.ω x ∧ a.tune.Ω (x+k) = a.tune.Ω x := by
  have c y (hy : y ∈ wet a) := h.music.turn _ (h.wet_band hy) _ r
  unfold Note.ω Note.Ω
  rw [c x hx,turn_c r,h.turn_dif hx c]
  exact ⟨rfl,rfl⟩

theorem turn_X (r : a.Turn k) (hx : x ∈ wet a) :
    a.tune.X (x+k) = a.tune.X x := by
  unfold Note.X; rw [(h.turn_spin r hx).1,(h.turn_spin r hx).2]

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem sails : a.tune.Sails (seas a) :=
  Note.sails h.wet_buff h.tune_paid fun _ hx => h.music.band.toric _ (h.wet_band hx)

theorem lifts_X : LiftsOn a.tune.X (wet a) :=
  .pair (.const _) (.pair (.const _) ((h.sails.lifts_ω.pair h.sails.lifts_Ω).pair (.const _)))

variable [IntegrationTheory]

theorem turn_sweep (r : a.Turn k) (hx : x ∈ wet a) (t) :
    sweep a (x+k) t = sweep a x t + k := by
  have c {f : Note} (l : LiftsOn f (wet a)) (p : ∀ y ∈ wet a, f (y+k) = f y) :
      f.advance t (x+k) = f.advance t x := by
    unfold Note.advance
    rw [show (x+k).t=x.t+k.t from rfl,add_right_comm,
      ← boxZ_translate ((Note.lifts_time l (turn_wet r hx)).mono (subset_univ _))]
    exact integralZ_congr' fun u _ => p (x.atT u) hx
  unfold sweep Note.orbit
  rw [c h.sails.lifts_ω (fun _ hy => (h.turn_spin r hy).1),
    c h.sails.lifts_Ω (fun _ hy => (h.turn_spin r hy).2)]
  exact Prod.ext rfl (Prod.ext rfl
    (Prod.ext (Prod.ext (add_right_comm ..) (add_right_comm ..)) (add_right_comm ..)))

end Watch

omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem by_unit [IntegrationTheory] {f : K → K} (l : Lifts f)
    (d : ∀ t, ∃ q, HasDifZ f t 1 q ∧ |q| ≤ 1)
    (x y : K) : |f y-f x| ≤ |y-x| := by
  choose q r b using d
  wlog e : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm y]
    exact this y x (le_of_not_ge e)
  rcases lt_or_eq_of_le e with t | rfl
  · obtain ⟨z,_,g⟩ := mean_valueZ t (l.mono (subset_univ _)) (fun z _ => r z)
    rw [g,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (b z)
  simp

variable [MusicTheory] [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h
variable {x y : Label K} {r t : K}

theorem sweep_lifts (hx : x ∈ wet a) : Lifts (sweep a x) :=
  h.sails.lifts .id (.const _) fun _ _ => hx

theorem sweep_θ (hx : x ∈ wet a) (t) :
    |(sweep a x t).θ - x.θ| ≤ |t| := by
  have d := by_unit (h.sweep_lifts hx).snd.snd.fst.fst
    (fun t => ⟨_, (h.sails.dif hx t).snd.snd.fst.fst,
      show |a.tune.ω (sweep a x t)| ≤ _ by
        wax h [h.tune_ω (show sweep a x t ∈ _ from hx)]⟩) 0 t
  rwa [show sweep a x 0 = x from h.sails.zero hx,sub_zero] at d

theorem sweep_cost (hx : x ∈ wet a) (p : Price (soil a) t) :
    Price (soil a) (sweep a x t - x) := by
  have d := by_unit (h.sweep_lifts hx).snd.snd.fst.snd
    (fun t => ⟨_, (h.sails.dif hx t).snd.snd.fst.snd,
      (h.pace (show sweep a x t ∈ _ from hx)).2.2.2.1.trans (by wax h)⟩) 0 t
  rw [show sweep a x 0 = x from h.sails.zero hx,sub_zero] at d
  exact ((high_same x.c).price).pair ((high_same x.v).price.pair
    (((p.of_abs_le (h.sweep_θ hx t)).pair (p.of_abs_le d)).pair
      (show Price _ (x.t+t-x.t) by rwa [add_sub_cancel_left])))

theorem sweep_hol (hx : x ∈ wet a) (r) :
    Hol (fun z : Label K × K => sweep a z.1 z.2)
      (rowboat a x ×ˢ disc (soil a) r) := by
  intro z g m
  let y (x : Label K) t s := x.atT (x.t+t*s)
  have arc s : Arc (fun i => y (z i).1 (z i).2 s) :=
    g.fst.fst.pair (g.fst.snd.fst.pair (g.fst.snd.snd.fst.pair
      (g.fst.snd.snd.snd.add (g.snd.mul (.const _)))))
  have step s (hs : s ∈ Icc (0:K) 1) : MapsTo (fun i => y (z i).1 (z i).2 s)
      delta (rowboat a (y x r s)) := by
    intro i hi
    obtain ⟨e,p⟩ := m hi
    refine ⟨e.c,e.v,e.θ,e.ψ,?_⟩
    change High _ ((z i).1.t+(z i).2*s-(x.t+r*s))
    rw [add_sub_add_comm,← sub_mul]
    exact e.t'.add (((mem_disc.mp p).mul_price (Price.one.of_le hs.1 hs.2)).mono
      (by price [h.min_wc]))
  have k s (hs : s ∈ Icc (0:K) 1) := h.spin_arc (show y x r s ∈ _ from hx) (arc s) (step s hs)
  exact h.sails.arc g.snd g.fst (fun _ hi => h.wet_step hx (m hi).1)
    (fun s hs => (k s hs).2.1) (fun s hs => (k s hs).2.2)

theorem sweep_at (hx : x ∈ wet a) (r) : HolAt (sweep a x) r :=
  ⟨_, fun _ g m => h.sweep_hol hx r ((Arc.const x).pair g) fun _ t => ⟨.refl,m t⟩⟩

theorem sweep_step (hx : x ∈ wet a) (p : Price (soil a) r) (e : Step a x y)
    (f : High (soil a) (t-r)) :
    Step a (sweep a x r) (sweep a y t) := by
  have e' : Rush a 0 x y := by unfold Rush; simpa only [add_zero]
  rw [← add_zero (soil a)] at f
  have ride : Ride 0 (rowboat a x ×ˢ disc (soil a) r) (x,r) (y,t) :=
    Ticket.ride le_rfl (Ticket.and e'.ticket (Ticket.scale f)) fun q h v hv =>
      ⟨h.1 v hv,by rw [mem_disc,Prod.snd_add,add_sub_cancel_left]; exact h.2 v hv⟩
  have cost : ∀ z ∈ rowboat a x ×ˢ disc (soil a) r,
      Price (soil a) (sweep a z.1 z.2 - z.1) := fun z hz =>
    h.sweep_cost (h.wet_step hx hz.1)
      (by rw [← sub_add_cancel z.2 r]; exact (mem_disc.mp hz.2).price.add p)
  have k : High (soil a+0) (sweep a y t-y-(sweep a x r-x)) :=
    ride.high ((h.sweep_hol hx r).sub Hol.id.fst) cost
  rw [add_zero,sub_sub_sub_comm] at k
  have ad {u v : K} {p} (l : High p v) (m : High p (u-v)) : High p u :=
    by simpa only [sub_add_cancel] using m.add l
  exact ⟨e.c,e.v, ad e.θ k.snd.snd.fst.fst,
    ad e.ψ (k.snd.snd.fst.snd.mono h.min_wc.2.2),
    ad e.t' (k.snd.snd.snd.mono (h.min_wc.2.1.trans h.min_wc.2.2))⟩

variable [GenericTheory] [TrackTheory] [ElemTheory]

theorem sweep_live (hx : x ∈ wet a) (t) :
    |live a (sweep a x t) - live a x| ≤ |t| := by
  have m r : sweep a x r ∈ wet a := hx
  have d r : ∃ q, HasDifZ (fun r => live a (sweep a x r)) r 1 q ∧ |q| ≤ 1 := by
    obtain ⟨q,d,w⟩ := h.d_live (m r) (h.pace (m r))
    refine ⟨_,(h.sails.dif hx r).comp
      ⟨_, (h.hol_live (m r)).mono (h.boat_disc _)⟩,?_⟩
    rw [d.difZ]
    wax h [w,h.vel_py (m r) (h.pace (m r))]
  have g := by_unit (h.live_lifts.comp (h.sweep_lifts hx) fun r _ => m r) d 0 t
  rwa [show sweep a x 0 = x from h.sails.zero hx,sub_zero] at g

end Watch
end

/-!
### Matching the throat coordinates
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open scoped Rapid
attribute [local irreducible] HasDifZ High Low
attribute [local instance] beacon

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

section
variable (a : Wave) (b : Vane) (i : Bool)

def yardDot (x : Label K) := difZ (yard a b i) x (a.tune.X x)

def wire (x : Label K) (t) :=
  markG x * (yard a b (!i) (sweep a x t) - yard a b i x)

open Classical in
def lag (x : Label K) :=
  if ripe a ∧ nearY a x then peg (-(spanY a)) (spanY a) (wire a b i x) else 0

/-- Forward (`false`) and reverse (`true`). -/
def rower (x : Label K) := sweep a x (lag a b i x)

end

omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem mark_vals (x : Label K) : markG x = 1 ∨ markG x = -1 := by
  unfold markG
  cases glance x
  exacts [.inr rfl,.inl rfl]

omit [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] in
theorem mark_abs (x : Label K) : |markG x| = 1 := by
  rcases mark_vals x with e | e <;> rw [e] <;> norm_num

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]
variable [FilterTheory] [AxK.Theory] [TrackTheory] [MusicTheory]
namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h
variable {x y : Label K}

omit [MusicTheory] in
theorem yard_at (n : ripe a) (hx : x ∈ wet a) (i) : HolAt (yard a b i) x :=
  ⟨_,(h.yard_hol n i hx).mono (h.boat_disc _)⟩

theorem dot_range (n : ripe a) (hx : x ∈ wet a) (l : Eyes a x) (i) :
    markG x * yardDot a b i x ∈ Icc 0.18 0.19 := by
  obtain ⟨q,d,g⟩ := h.d_yard n hx (h.pace hx) i
  rw [yardDot,d.difZ]
  change |q - py a x * a.tune.ω x| ≤ _ at g
  have t := h.eyes_py hx l
  rcases mark_vals x with e | e <;> rw [e] at t ⊢
  · have u : py a x ∈ Icc 0.97 0.972 := by wax h [t]
    wax h [u,g,h.tune_ω hx]
  · have u : py a x ∈ Icc (-0.972) (-0.97) := by wax h [t]
    wax h [u,g,h.tune_ω hx]

omit [AxK.Theory] in
theorem short_eye (hx : x ∈ wet a) (l : nearY a x) {t} (m : |t| ≤ spanY a) :
    Eyes a (sweep a x t) ∧ markG (sweep a x t) = markG x := by
  constructor
  · wax h [h.sweep_live hx t,l,m]
  · exact congrArg (mark K) (h.eyes_same hx (h.nearY_eyes l)
      ((h.sweep_θ hx t).trans (by wax h [m])))

theorem wire_d (n : ripe a) (hx : x ∈ wet a) (l : nearY a x) (i) (t) (m : |t| ≤ spanY a) :
    ∃ q ∈ Icc (0.18:K) 0.19, HasDifZ (wire a b i x) t 1 q := by
  obtain ⟨u,e⟩ := h.short_eye hx l m
  refine ⟨_,h.dot_range n (x:=sweep a x t) hx u (!i),?_⟩
  have w := (h.sails.dif hx t).comp (h.yard_at n (x:=sweep a x t) hx (!i))
  rw [e]
  have d := (HasDifZ.const (markG x)).mul (w.sub (.const (yard a b i x)))
  rw [zero_mul,sub_zero,zero_add] at d
  exact d

theorem wire_center (hx : x ∈ wet a) (i) :
    |wire a b i x 0| ≤ 2e-7*spanY a := by
  rw [wire, show sweep a x 0 = x from h.sails.zero hx,abs_mul,mark_abs]
  wax h [h.yard_close (!i) hx,h.yard_close i hx]

theorem hinge (n : ripe a) (hx : x ∈ wet a) (l : nearY a x) (i) :
    Hinge (-(spanY a)) (spanY a) (wire a b i x) := by
  have f : Lifts (wire a b i x) :=
    .mul (.const _) (((h.yard_lifts (!i)).comp (h.sweep_lifts hx) fun _ _ => hx).sub (.const _))
  have d {t} (m : |t| ≤ spanY a) :
      difZ (wire a b i x) t 1 ∈ Icc 0.18 0.19 ∧
      HasDifZ (wire a b i x) t 1 (difZ (wire a b i x) t 1) := by
    obtain ⟨_,k,g⟩ := h.wire_d n hx l i t m
    rw [g.difZ]
    exact ⟨k,g⟩
  refine ⟨by wax h, ?_, ?_, f.mono (subset_univ _), ?_⟩
  · obtain ⟨t,⟨p,q⟩,e⟩ := mean_valueZ (show -(spanY a) < 0 by wax h)
      (f.mono (subset_univ _)) (fun t ⟨p,q⟩ => (d (by wax h [p,q])).2)
    wax h [e,h.wire_center hx i,(d (t:=t) (by wax h [p,q])).1]
  · obtain ⟨t,⟨p,q⟩,e⟩ := mean_valueZ (show 0 < spanY a by wax h)
      (f.mono (subset_univ _)) (fun t ⟨p,q⟩ => (d (by wax h [p,q])).2)
    wax h [e,h.wire_center hx i,(d (t:=t) (by wax h [p,q])).1]
  · intro t ht
    obtain ⟨k,g⟩ := d (abs_le.mpr ht)
    exact ⟨_,by wax h [k],g⟩

theorem lag_small (hx : x ∈ wet a) (i) :
    |lag a b i x| ≤ 2e-5*spanY a := by
  unfold lag
  split
  · rename_i nh
    have w := (h.hinge nh.1 hx nh.2 i).err (x:=0) (by wax h)
    rw [sub_zero] at w
    exact w.trans (by wax h [h.wire_center hx i])
  wax h

theorem lag_unique (n : ripe a) (hx : x ∈ wet a) (l : nearY a x) (i) {t}
    (m : |t| ≤ spanY a) (e : yard a b (!i) (sweep a x t) = yard a b i x) :
    lag a b i x = t := by
  rw [lag,ite_eq_left ⟨n,l⟩]
  exact (h.hinge n hx l i).uniq (abs_le.mp m) (by rw [wire,e,sub_self,mul_zero])

theorem lag_stop (hx : x ∈ wet a) (i)
    (g : ripe a → 3*spanY a ≤ |live a x|) :
    lag a b i x = 0 := by
  by_cases r : ripe a ∧ nearY a x
  · exact h.lag_unique r.1 hx r.2 i (by wax h) (by rw [sweep,h.sails.zero hx]; simp [h.yard_far _ (g r.1)])
  rw [lag,ite_eq_right r]

theorem row_stop (hx : x ∈ wet a) (i)
    (g : ripe a → 3*spanY a ≤ |live a x|) : rower a b i x = x := by
  rw [rower,h.lag_stop hx i g,sweep,h.sails.zero hx]

theorem match_yard (n : ripe a) (hx : x ∈ wet a) (i) :
    yard a b (!i) (rower a b i x) = yard a b i x := by
  by_cases l : nearY a x
  · rw [rower, lag, ite_eq_left ⟨n,l⟩]
    have c := (h.hinge n hx l i).root
    -- unfold wire at application
    rw [wire] at c
    have nz : markG x ≠ 0 := abs_pos.mp (by rw [mark_abs]; exact zero_lt_one)
    exact sub_eq_zero.mp ((mul_eq_zero.mp c).resolve_left nz)
  have g : 3*spanY a ≤ |live a x| := by wax h [l]
  rw [h.row_stop hx i (fun _ => g), h.yard_far _ g, h.yard_far _ g]

theorem row_live (hx : x ∈ wet a) (i) :
    |live a (rower a b i x) - live a x| ≤ 2e-5*spanY a :=
  (h.sweep_live hx _).trans (h.lag_small hx i)

theorem row_inv (hx : x ∈ wet a) (i) : rower a b (!i) (rower a b i x) = x := by
  by_cases g : ripe a → 3*spanY a ≤ |live a x|
  · rw [h.row_stop hx i g,h.row_stop hx _ g]
  obtain ⟨n,l⟩ := not_forall.mp g
  have w : sweep a (rower a b i x) (-lag a b i x) = x := by
    rw [rower,sweep,sweep, ← h.sails.add hx, add_neg_cancel,h.sails.zero hx]
  rw [rower,h.lag_unique n (x:=rower a b i x) hx
    (by wax h [l,h.row_live hx i]) _ (t := -lag a b i x)
    (by wax h [h.lag_small hx i]) (by rw [w,Bool.not_not,h.match_yard n hx]), w]

variable {k : Label K}

omit [AxK.Theory] in
theorem turn_lag (r : a.Turn k) (hx : x ∈ wet a) (i) :
    lag a b i (x+k) = lag a b i x := by
  have w : wire a b i (x+k) = wire a b i x := by
    funext t
    unfold wire markG
    rw [h.turn_sweep r hx,h.turn_glance r hx,h.turn_yard r hx,
      h.turn_yard r (x:=sweep a x t) hx]
  simp [lag,nearY,h.turn_live r hx,w]

omit [AxK.Theory] in
theorem turn_row (r : a.Turn k) (hx : x ∈ wet a) (i) :
    rower a b i (x+k) = rower a b i x + k := by
  rw [rower,h.turn_lag r hx,h.turn_sweep r hx]; rfl

theorem lag_lifts (i) : LiftsOn (lag a b i) (wet a) := by
  by_cases n : ripe a
  swap
  · exact (LiftsOn.const 0).congr fun _ hx => (h.lag_stop hx i (fun k => (n k).elim)).symm
  refine h.lift_splits (3*spanY a) (10*spanY a) (by wax h) ?_
    ((LiftsOn.const 0).congr fun _ hx => (h.lag_stop hx.1 i (fun _ => hx.2)).symm)
  have c : LiftsOn markG {x ∈ wet a | nearY a x} :=
    h.lift_glances (fun _ hx => ⟨hx.1,h.nearY_eyes hx.2⟩)
      fun j => (LiftsOn.const (mark K j)).congr fun _ hx => congrArg _ hx.2.symm
  refine (peg_lifts (fun _ hx => h.hinge n hx.1 hx.2 i) ?_).congr (fun x hx =>
    (ite_eq_left (show ripe a ∧ nearY a x from ⟨n,hx.2⟩)).symm)
  exact (c.comp LiftsOn.id.fst fun _ hx => hx.1).mul
    (((h.yard_lifts (!i)).comp
      (h.sails.lifts LiftsOn.id.snd LiftsOn.id.fst fun _ hx => hx.1.1)
      fun _ hx => hx.1.1).sub
    ((h.yard_lifts i).comp LiftsOn.id.fst fun _ hx => hx.1.1))

theorem row_lifts (i) : LiftsOn (rower a b i) (wet a) :=
  h.sails.lifts (h.lag_lifts i) .id (fun _ hx => hx)

theorem lag_cost (hx : x ∈ wet a) (i) : Price (soil a) (lag a b i x) := by
  by_cases n : ripe a
  · exact (h.spanY_price n).price.of_abs_le (by wax h [h.lag_small hx i])
  rw [h.lag_stop hx i (fun k => (n k).elim)]
  exact .zero

theorem lag_disc (n : ripe a) (hx : x ∈ wet a) (i) :
    disc (soil a) (lag a b i x) ⊆ Icc (-(spanY a)) (spanY a) := by
  intro t g
  have k := (mem_disc.mp g).div (h.spanY_price n).low
  rw [sub_self] at k
  wax h [h.lag_small hx i, fleck k]

theorem wire_cost (n : ripe a) (hx : x ∈ wet a) (hy : y ∈ wet a) (i) :
    Price (soil a) (wire a b i x (lag a b i y)) := by
  have m : sweep a x (lag a b i y) ∈ wet a := hx
  refine (h.spanY_price n).price.of_abs_le ?_
  rw [wire,abs_mul,mark_abs]
  wax h [h.sweep_live hx (lag a b i y),h.lag_small hy i,h.yard_close i hx,h.yard_close (!i) m]

theorem wire_hol (n : ripe a) (hx : x ∈ wet a) (l : nearY a x) (i) {r} (p : Price (soil a) r) :
    Hol (fun z : Label K × K => wire a b i z.1 z.2)
      (rowboat a x ×ˢ disc (soil a) r) := by
  exact ((Hol.const (markG x)).congr
    (fun _ e => congrArg (mark K) (h.eyes_step hx (h.nearY_eyes l) e.1).symm)).mul
    (((h.yard_hol n (!i) (x:=sweep a x r) hx).comp
      (h.sweep_hol hx r) (fun _ e => h.sweep_step hx p e.1 e.2)).sub
    ((h.yard_hol n i hx).comp Hol.id.fst (fun _ e => e.1)))
theorem lag_hol (hx : x ∈ wet a) (i) :
    Hol (lag a b i) (rowboat a x) := by
  by_cases l : ripe a → 4*spanY a ≤ |live a x|
  · exact (Hol.const 0).congr fun y e => (h.lag_stop (h.wet_step hx e) i
      (fun n => by wax h [l n,h.stepY n hx e])).symm
  obtain ⟨n,l⟩ := not_forall.mp l
  intro y g m
  have v t ht := h.wet_step hx (m (x:=t) ht)
  have u t (ht : t ∈ delta) : nearY a (y t) := by wax h [l,h.stepY n hx (m ht)]
  have z t ht : lag a b i (y t) = _ := ite_eq_left (And.intro n (u t ht))
  refine (peg_arc (p:=soil a) (fun t ht => h.hinge n (v t ht) (u t ht) i)
    ?_ ?_ ?_).congr (fun t ht => (z t ht).symm)
  all_goals rw [← z _ zero_mem_delta]
  · exact h.lag_disc n (v _ zero_mem_delta) i
  · intro f a s
    have c := h.wire_hol n hx (by wax h [l]) i
      (h.lag_cost (v _ zero_mem_delta) i) (g.pair a) (fun _ ht => ⟨m ht,s ht⟩)
    exact c
  · exact fun t ht => h.wire_cost n (v t ht) (v _ zero_mem_delta) i

theorem lag_step (hx : x ∈ wet a) (e : Step a x y) (i) :
    High (soil a) (lag a b i y - lag a b i x) := by
  rw [← add_zero (soil a)]
  exact e.along.high (h.lag_hol hx i) (fun _ e => h.lag_cost (h.wet_step hx e) i)

theorem row_step (hx : x ∈ wet a) (e : Step a x y) (i) :
    Step a (rower a b i x) (rower a b i y) :=
  h.sweep_step hx (h.lag_cost hx i) e (h.lag_step hx e i)

theorem row_hol (hx : x ∈ wet a) (i) :
    Hol (rower a b i) (rowboat a x) :=
  (h.sweep_hol hx _).comp (Hol.id.pair (h.lag_hol hx i))
    fun _ e => ⟨e,h.lag_step hx e i⟩

theorem row_rides (hx : x ∈ wet a) {r} (e : Ride r (rowboat a x) x y) (i) :
    Rush a r (rower a b i x) (rower a b i y) :=
  Pitch.boosted (e.map (h.row_hol hx i) fun _ e => h.row_step hx e i)

end Watch
end

/-!
### Sailing the apertures
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open scoped Rapid
attribute [local irreducible] HasDifZ High Low
attribute [local instance] beacon

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

def factorX (a : Wave) (b : Vane) (i : Bool) (x : Label K) :=
  1 + difZ (lag a b i) x (a.tune.X x)

def sail (a : Wave) (b : Vane) : a.Move where
  forward := rower a b false
  reverse := rower a b true
  rate x := factorX a b false x / a.tune.ω x

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]
variable [FilterTheory] [AxK.Theory] [TrackTheory] [MusicTheory]

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h

variable {x : Label K}

theorem row_at (hx : x ∈ wet a) (i) : HolAt (rower a b i) x :=
  ⟨_,(h.row_hol hx i).mono (h.boat_disc _)⟩

theorem lag_at (hx : x ∈ wet a) (i) : HolAt (lag a b i) x :=
  ⟨_,(h.lag_hol hx i).mono (h.boat_disc _)⟩

theorem row_d (hx : x ∈ wet a) (i) :
    difZ (rower a b i) x (a.tune.X x) = factorX a b i x • a.tune.X (rower a b i x) := by
  have hx' : sweep a x 0 ∈ wet a := hx
  have e : sweep a x 0 = x := h.sails.zero hx
  have d : HasDifZ (sweep a x) 0 1 (a.tune.X x) :=
    (h.sails.dif hx 0).congr_value (congrArg _ e)
  have dt : HasDifZ (fun t => t + lag a b i (sweep a x t)) 0 1 (factorX a b i x) := by
    have c := d.comp (h.lag_at hx' i)
    rw [e] at c
    exact HasDifZ.id.add c
  have g := (dt.comp (h.sweep_at hx _)).difZ
  have f : (fun t => sweep a x (t + lag a b i (sweep a x t))) =
      (fun t => rower a b i (sweep a x t)) :=
    funext fun t => h.sails.add hx t _
  have v : difZ (sweep a x) (lag a b i x) 1 = a.tune.X (rower a b i x) :=
    (h.sails.dif hx _).difZ
  rw [f,(d.comp (h.row_at hx' i)).difZ,e,zero_add,
    (h.sweep_at hx _).difZ_eq_smul,v] at g
  exact g

theorem factorX_range (hx : x ∈ wet a) (i) : factorX a b i x ∈ Icc 0.9 1.1 := by
  by_cases l : ripe a → 4*spanY a ≤ |live a x|
  · have e := difZ_congr ((disc_mem_nhdsZ (soil a)).mono
      (fun _ m => h.lag_stop (h.wet_buff hx m) i (fun n => by
        wax h [l n,h.stepY n hx (h.toStep m)]))) (a.tune.X x)
    rw [factorX,e,(HasDifZ.const _).difZ]
    wax h
  obtain ⟨n,l⟩ := not_forall.mp l
  have m : nearY a x := by wax h [l]
  obtain ⟨y,g⟩ : Eyes a (rower a b i x) ∧ markG (rower a b i x) = markG x :=
    h.short_eye hx m (by wax h [h.lag_small hx i])
  have hy : rower a b i x ∈ wet a := hx
  have f := h.yard_at n hy (!i)
  have k := ((h.row_at hx i).hasDifZ (a.tune.X x)).comp f
  have d := (k.congr ((h.wet_wide.near hx).mono fun _ hx => h.match_yard n hx i)).difZ
  rw [h.row_d hx,f.difZ_dir_smul] at d
  change yardDot a b i x = factorX a b i x * yardDot a b (!i) (rower a b i x) at d
  have r := h.dot_range n hx (h.nearY_eyes m) i
  rw [d,mul_left_comm,← g] at r
  wax h [r,h.dot_range n hy y (!i)]

omit [TransferTheory] [FilterTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
    [AxK.Theory] [TrackTheory] [GenericTheory] in
theorem tune_exact (hx : x ∈ wet a) : ExactPrice 0 (a.tune.ω x) := by
  obtain ⟨p,q⟩ := h.tune_ω hx
  refine ⟨Price.one.of_abs_le (by wax h [p,q]),?_⟩
  unfold Low
  intro e
  wax h [fleck e,p]

theorem rate_lifts : LiftsOn (sail a b).rate (wet a) := by
  have d := (h.lag_lifts false).difZ_local (fun _ hx => ⟨h.wet_buff hx,
    (h.lag_hol hx false).mono (h.boat_disc _)⟩)
  exact ((LiftsOn.const _).add
    (d.comp (LiftsOn.id.pair h.lifts_X) fun _ hx => ⟨hx,trivial⟩)).div
    h.sails.lifts_ω fun _ hx => (h.tune_exact hx).ne_zero

omit [AxK.Theory] in
theorem rate_turn {k} (r : a.Turn k) (hx : x ∈ wet a) :
    (sail a b).rate (x+k) = (sail a b).rate x := by
  unfold sail
  dsimp only
  rw [(h.turn_spin r hx).1,factorX,h.turn_X r hx,
    h.turn_dif hx (fun _ hy => h.turn_lag r hy false)]
  rfl

theorem rate_hol (hx : x ∈ wet a) : Hol (sail a b).rate (rowboat a x) :=
  fun _ g m =>
    let p t ht := h.tune_exact (h.wet_step hx (m (x:=t) ht))
    ((Arc.const _).add ((h.lag_hol hx false).arc_difZ (h.rowboat_wide _)
      g (h.hol_X hx g m) m)).div (h.hol_ω hx g m)
      (fun t ht => (p t ht).price) (p _ zero_mem_delta).low

theorem speed (hx : x ∈ wet a) : (sail a b).rate x ∈ Icc 3 12 :=
  show factorX a b false x / a.tune.ω x ∈ _ by
    wax h [h.factorX_range hx false,h.tune_ω hx]

theorem jac (hx : x ∈ wet a) :
    difZ (sail a b).forward x ((a.tune.ω x)⁻¹ • a.tune.X x) =
      (sail a b).rate x • a.tune.X ((sail a b).forward x) := by
  unfold sail
  dsimp only
  rw [(h.row_at hx false).difZ_dir_smul,h.row_d hx, smul_smul, div_eq_mul_inv,
    mul_comm]

end Watch
end

/-!
## Schedule after alignment
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open scoped Rapid
attribute [local irreducible] HasDifZ High Low
attribute [local instance] beacon

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]
abbrev Trial (a : Wave) (b : Vane) := (sail a b).schedule.Trial

omit [Morn] [Shed] [Legacy] in
theorem stream_probe {a : Wave} {x} :
    a.chime.probe x ↔ ∀ t ∈ delta, Slipstream a (x 0) (x t) :=
  ⟨fun p t ht =>
    let e := p t ht
    ⟨e.c,e.v,e.θ,e.ψ,e.t⟩,
   fun p t ht =>
    let e := p t ht
    ⟨e.c,e.v,e.θ,e.ψ,e.t'⟩⟩

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h

theorem pre_steps {x} (g : a.chime.Trial x) :
    MapsTo x delta (rowboat a (x 0)) :=
  fun _ ht => (h.gridHigh (stream_probe.mp g.probe _ ht)).right

theorem swell : boost a < a.w 40 - soil a ∧ a.w 40 ≤ a.w 48 := by
  price [h.speeds.2.1,h.soils.2.2,h.dw,h.valid.ladder]

variable [MusicTheory]

theorem chime_open : a.chime.Open (a.w 48) :=
  h.music.chimeOpen.weaken h.swell.2

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]
variable [FilterTheory] [AxK.Theory] [TrackTheory]

theorem trial_arc {x} (g : a.chime.Trial x) : Trial a b (fun t => rower a b false (x t)) := by
  have inv t (ht : t ∈ delta) : rower a b true (rower a b false (x t)) = x t :=
    h.row_inv (h.ridge_wet (g.maps ht)) false
  refine ⟨h.row_hol (h.ridge_wet (g.maps zero_mem_delta)) false g.arc (h.pre_steps g),
    fun _ ht => g.maps ht, ?_⟩
  change a.chime.Trial (fun t => rower a b true (rower a b false (x t)))
  refine ⟨g.arc.congr (fun t ht => (inv t ht).symm),fun _ ht => g.maps ht,
    stream_probe.mpr fun t ht => ?_⟩
  rw [inv t ht,inv 0 zero_mem_delta]
  exact stream_probe.mp g.probe t ht

theorem trial_rush {x} (g : Trial a b x) {s t} (hs : s ∈ delta) (ht : t ∈ delta) :
    Rush a (boost a) (x s) (x t) := by
  have c : a.chime.Trial (fun t => rower a b true (x t)) := g.probe
  have r := h.gridHigh ((stream_probe.mp c.probe s hs).symm.trans
    (stream_probe.mp c.probe t ht))
  have k := h.row_rides (h.ridge_wet (c.maps hs)) r (!true)
  rwa [h.row_inv (h.ridge_wet (g.maps hs)), h.row_inv (h.ridge_wet (g.maps ht))] at k

theorem trial_steps {x} (g : Trial a b x) :
    MapsTo x delta (rowboat a (x 0)) :=
  fun _ ht => ((h.trial_rush g zero_mem_delta ht).ride h.boost_pos.le).right

theorem trial_around {x y} (g : Trial a b x) (k : Arc y)
    (m : ∀ t ∈ delta, y t ∈ disc (a.w 48) (x t)) :
    Trial a b y := by
  have rides t ht : Ride (a.w 40 - soil a) (rowboat a (x t)) (x t) (y t) :=
    Pitch.ride (Pitch.of_high (mem_disc.mp (m t ht)) (by price [h.swell.2,h.min_wc]))
      (h.boost_pos.trans h.swell.1).le
  have rev t ht : Slipstream a (rower a b true (x t)) (rower a b true (y t)) :=
    (h.row_rides (h.ridge_wet (g.maps ht)) (rides t ht) true).mono (by price [h.swell.1])
  have n t ht := h.chime_open.buffered (g.maps ht) (m t ht)
  refine ⟨k,fun t => n t,?_⟩
  have c : a.chime.Trial (fun t => rower a b true (x t)) := g.probe
  change a.chime.Trial (fun t => rower a b true (y t))
  refine ⟨h.row_hol (h.ridge_wet (g.maps zero_mem_delta)) true k
    (fun t ht => Pitch.trans (h.trial_steps g ht) (rides t ht).right),
    fun t => n t,stream_probe.mpr fun t ht => ?_⟩
  exact ((rev 0 zero_mem_delta).symm.trans (stream_probe.mp c.probe t ht)).trans (rev t ht)

theorem trial_open : (sail a b).schedule.Open (a.w 48) where
  buffered := h.chime_open.buffered
  around := h.trial_around
  tiny {x} _ g k m := by
    have c : Trial a b (fun _ => x) :=
      ⟨.const _,fun _ _ => g,
       show a.chime.Trial _ from ⟨.const _,fun _ _ => g,stream_probe.mpr fun _ _ => .refl⟩⟩
    exact h.trial_around c k m
  along p m :=
    let q := h.chime_open.along ⟨p.left,p.right,p.rel⟩ m
    ⟨q.left,q.right,q.rel⟩

omit [AxK.Theory] in
theorem row_turn_pair {x y} (hx : x ∈ slab a.ridge) (t : a.Turn (y-x)) (i) :
    a.Turn (rower a b i y - rower a b i x) := by
  have e := h.turn_row t (h.ridge_wet hx) i
  rw [add_sub_cancel] at e
  rwa [e,add_sub_cancel_left]

theorem rate_chime : Wage a.chime (sail a b).rate where
  lifts := h.rate_lifts.mono fun _ => h.ridge_wet
  arc g := h.rate_hol (h.ridge_wet (g.maps zero_mem_delta)) g.arc (h.pre_steps g)
  eq p := by
    have e := h.rate_turn p.rel (h.ridge_wet p.left)
    rw [add_sub_cancel] at e
    exact e.symm

theorem sail_correct : (sail a b).Correct where
  openFee := h.trial_open
  forth := {
    lifts := (h.row_lifts false).mono fun _ => h.ridge_wet
    maps := fun _ hx => hx
    trial := h.trial_arc
    pair := fun p => ⟨p.left,p.right,h.row_turn_pair p.left p.rel false⟩
  }
  back := {
    lifts := (h.row_lifts true).mono fun _ => h.ridge_wet
    maps := fun _ hx => hx
    trial := fun g => g.probe
    pair := fun p => ⟨p.left,p.right,h.row_turn_pair p.left p.rel true⟩
  }
  left _ hx := h.row_inv (h.ridge_wet hx) false
  right _ hx := h.row_inv (h.ridge_wet hx) true
  cv _ _ := ⟨rfl,rfl⟩
  time g _ ht := (h.trial_rush g zero_mem_delta ht).t'.mono (by price [])
  delta x hx := by
    change Price 0 (x.t + lag a b false x - x.t)
    rw [add_sub_cancel_left]
    exact (h.lag_cost (h.ridge_wet hx) false).mono (by price [h.soils.1,h.dw])
  rateWage := h.rate_chime
  speed _ hx := h.speed (h.ridge_wet hx)
  jac _ hx := h.jac (h.ridge_wet hx)
  turn _ hx _ r := h.turn_row r (h.ridge_wet hx) false
  anchor x hx := by
    have k := h.ridge_wet hx
    exact h.row_stop (x:=x.anchor) k false fun _ => by wax h [h.anchor_out k]

end Watch
end

/-!
## Along the fresh solver: variation of depth
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open scoped Rapid
attribute [local irreducible] HasDifZ High Low
attribute [local instance] beacon

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

abbrev jump (a : Wave) := a.z.fee.wide

abbrev keelPt (a : Wave) (x : Label K) := prow a (x,0)
abbrev gauge (a : Wave) (b : Vane) (x : Label K) := b.x x.v (keelPt a x)

structure Spark (a : Wave) (x : Label K) : Prop where
  neck : lipRoom a 0.1 (view a x)
  tiny : (live a x)^2 ≤ 400*a.δ
  late : 20 ≤ a.y.age.val → glance x = true

/-- Pair of labels, following an arc in the moved schedule. -/
structure Wake (a : Wave) (b : Vane) (x y : Label K) : Prop where
  wet : x ∈ wet a
  rush : Rush a (boost a) x y
  slip : Slipstream a (rower a b true x) (rower a b true y)
namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h
variable {x y : Label K} (e : Wake a b x y)

theorem jump_pos : 0 < jump a := by price [h.valid.ladder]

theorem jump_net : jump a + 4*net a < a.y.x := by price [h.valid.ladder]

theorem jump_tail : jump a ≤ a.w 40 := by price [h.valid.ladder]

include e

theorem wake_step : Step a x y := (e.rush.ride h.boost_pos.le).right

theorem wake_wet : y ∈ wet a := h.wet_step e.wet (h.wake_step e)

variable [ArcTheory] [GenericTheory] [TrackTheory] (l : Spark a x)
include l

theorem wake_neck : lipRoom a 0.2 (view a y) :=
  h.bend l.neck (h.view_air e.wet (h.wake_step e)) (by wax h)

omit e l
variable [ElemTheory] [IntegrationTheory] [TransferTheory]

theorem shoulder_screen (hx : x ∈ wet a) (m : lipRoom a 0.2 (view a x)) :
    screen a (glance x) x.v (view a x) = keelPt a x := by
  rw [← h.knot_eq hx,← h.side_eq hx]
  exact h.screen_knot (h.base_in hx) (base_foot _ _) (h.base_I hx)
    (by rw [h.base_c hx]; wax h [h.heads hx])
    (show |live a x| ≤ _ by wax h [m] with view) _

theorem shoulder_room (hx : x ∈ wet a) (m : lipRoom a 0.2 (view a x)) :
    lipRoom a 0.93 (keelPt a x) := by
  rw [← h.shoulder_screen hx m]
  exact h.collar_small _ _ (by wax h [m])

theorem shoulder_depth (hx : x ∈ wet a) (m : lipRoom a 0.2 (view a x)) :
    gauge a b x = depth a b (glance x) x.v (view a x) := by
  rw [depth,h.shoulder_screen hx m]

end Watch

/-! ## Before alignment

Here the required fee for change in depth is not yet too expensive.
Control spatial changes by the expensive probes and use the small
drift from angular changes.
-/

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h

variable (n : a.y.age.val ≤ 18)
include n

theorem drift_gain : jump a + 10*net a < 1.09*a.mw := by
  price [h.dw_early (by omega),h.next_mild n]

variable [GenericTheory]

omit n in
theorem stamp_mark {x : X} (hx : b.Collar x) (v) :
    |stampPt a b v x 0 - markPt a v x 0| ≤ 0.1 ∧
    |stampPt a b v x 1 - markPt a v x 1| ≤ 0.1 := by
  change |_ + _ - (_ + _)| ≤ _ ∧ _
  rw [add_sub_add_left_eq_sub,← mul_sub]
  wax h [h.small hx v,h.collar.mp hx] with stampPt,markPt,paper

theorem mild_fixed {x y : X} {v w : K} (hx : b.Collar x)
    (ang : Air a b v w x y) (r : y 2 = x 2) (l : y 3 = x 3) :
    |stampPt a b w y 2 - stampPt a b v x 2| < a.p.pow (1.09*s 800) ∧
    |stampPt a b w y 0 - stampPt a b v x 0| ≤ 1 ∧
    |stampPt a b w y 1 - stampPt a b v x 1| ≤ 1 := by
  have hy : b.Collar y := by unfold Vane.Collar; rw [r,l]; exact hx
  obtain ⟨t,p,_,_⟩ := h.mark_breeze (h.need_move ang)
  refine ⟨?_,?_,?_⟩
  · have dw := h.dw_early (by omega)
    have d := h.launches.quality.drift v w x y (h.launches.dw.trans dw) hx r l
    rw [abs_sub_comm]
    exact h.lt _ (d.high (show 1.095*(s 800:ℝ) < _ by price [])) (by price [dw])
  · wax h [h.stamp_mark hx v,h.stamp_mark hy w,h.lt (s 260) t (by price [h.dw])]
  · wax h [h.stamp_mark hx v,h.stamp_mark hy w,h.lt (s 260) p (by price [h.dw])]

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [TransferTheory]

theorem mild_vane {x y : X} {v w : K} (hx : lipRoom a 0.93 x)
    (ang : Air a b v w x y)
    (r : High (jump a+net a) (y 2 - x 2))
    (l : High (jump a+net a) (y 3 - x 3)) :
    High (jump a) (b.x w y - b.x v x) := by
  let z := vec4 (y 0) (y 1) (x 2) (x 3)
  apply follow (b := b.x w z)
  · have t : Air a b v w x z :=
      ⟨ang.1,ang.2.1,ang.2.2.1,high_same _,high_same _⟩
    have m := h.mild_fixed n (h.collar.mpr (by wax h [hx])) t rfl rfl
    rw [h.x_eq,h.x_eq]
    change High _ (groove a (stampPt a b w z) - groove a (stampPt a b v x))
    refine ((h.valid.pow (1.08*s 800)).price.of_abs_le ?_).high
      (by price [h.dw_early (by omega),h.next_mild n])
    wax h [m,h.slide (x:=stampPt a b v x) (y:=stampPt a b w z) rfl rfl]
  · have g : High (jump a+net a) (y-z) := by
      refine high_pi_iff.mpr fun i => ?_
      fin_cases i
      exacts [high_same _, high_same _, r, l]
    have hz : lipRoom a 1.5 z := by wax h [hx] with z
    exact (h.x_cauchy hz (by price [h.jump_pos]) (high_same _) g).mono (by price [])

variable [TrackTheory] [MusicTheory] [FilterTheory] [AxK.Theory]

theorem mild_gauge {x y : Label K} (e : Wake a b x y) (k : lipRoom a 0.2 (view a x)) :
    High (jump a) (gauge a b y - gauge a b x) := by
  have t := e.slip
  have d : ¬ ripe a := by unfold ripe; omega
  rw [h.row_stop e.wet _ (fun i => (d i).elim),
    h.row_stop (h.wake_wet e) _ (fun i => (d i).elim)] at t
  have hx := in_laden e.wet
  have c : High (a.w 40) (cool (y,0)-cool (x,0)) :=
    (t.c.pair ((high_same _).pair ((t.θ.pair (high_same _)).pair (high_same _)))).pair
      (by exact show High _ ((0:NK)-0) by rw [sub_self]; exact .zero)
  have w : High (jump a+2*net a) (tailwind a (y,0)-tailwind a (x,0)) :=
    ((h.wind_price (in_laden (h.wake_wet e))).sub (h.wind_price hx)).high
      (by price [h.dw_early (by omega),h.drift_gain n,h.jump_pos])
  have hp : soil a ≤ a.w 40 := by price [h.swell,h.boost_pos]
  have z := w.add ((h.heel_credit hp hx c).mono
    (show jump a+2*net a ≤ a.w 40 by price [h.valid.ladder]))
  unfold tailwind at z
  rw [sub_sub_sub_comm,sub_sub_sub_comm (hull a _),sub_right_comm,sub_add_cancel] at z
  refine h.mild_vane n (h.shoulder_room e.wet k)
    (h.prow_air hx (aboard (h.wake_step e))) ?_ ?_
  · have m := z.snd.fst.apply 1
    change High _ ((hull a (y,0)).2.1 1 - (hull a (x,0)).2.1 1 - (0-0)) at m
    rw [sub_self,sub_zero] at m
    change High _ (((hull a (y,0)).2.1 1-3)/_ - ((hull a (x,0)).2.1 1-3)/_)
    rw [← sub_div,sub_sub_sub_cancel_right]
    exact (m.div h.valid.ps.low).mono (by price [h.dw])
  · have m := z.snd.fst.apply 2
    change High _ (keelPt a y 3 - keelPt a x 3 - (0-0)) at m
    rw [sub_self,sub_zero] at m
    exact m.mono (by price [h.dw])

end Watch

/-! ## Through alignment

Along solver probes with a positive aperture encounter,
the matched coordinate changes exceptionally little.
-/

abbrev baseline (a : Wave) (b : Vane) (i : Bool) (x : Label K) :=
  depth a b i x.v (flat (view a x))

abbrev center (a : Wave) (b : Vane) (x : Label K) :=
  ice a (rower a b true x)

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h

variable {x y : Label K}

theorem flat_neck (hx : x ∈ wet a) :
    lipRoom a 0.1 (flat (view a x)) := by wax h [h.heads hx] with view

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]
variable [TrackTheory]

theorem hol_baseline (hx : x ∈ wet a) (i) :
    Hol (baseline a b i) (rowboat a x) := by
  intro z g m
  have c := h.hol_view hx g m
  refine h.hol_depth i x.v (x:=flat (view a x)) (by wax h [h.flat_neck hx])
    (g.snd.fst.pair (av4 (c.apply 0) (c.apply 1) (c.apply 2) (.const 0))) ?_
  intro t ht
  obtain ⟨p,q,r,s,_⟩ := h.view_air hx (m ht)
  exact ⟨p,q,r,s, high_same 0⟩

omit [TrackTheory] in
theorem baseline_true (hx : x ∈ wet a) :
    baseline a b true x = a.D x.c :=
  h.level x.v (x:=flat (view a x)) (by wax h [h.flat_neck hx]) rfl

theorem baseline_high (n : ripe a) (e : Wake a b x y) {i}
    (t : 20 ≤ a.y.age.val → i = true) :
    High (jump a) (baseline a b i y - baseline a b i x) := by
  have g : High (jump a) (a.D y.c - a.D x.c) := by
    unfold Wave.D
    rw [sub_sub_sub_cancel_left]
    exact e.slip.symm.c.mono h.jump_tail
  by_cases j : 20 ≤ a.y.age.val
  · rwa [t j,h.baseline_true e.wet,h.baseline_true (h.wake_wet e)]
  have r := e.rush.ride h.boost_pos.le
  have f := (h.hol_baseline e.wet i).sub ((Hol.const a.peak).sub Hol.id.fst)
  have c z (hz : z ∈ rowboat a x) : Price (gapFee a) (baseline a b i z - a.D z.c) := by
    have m := h.level_cost i z.v (x:=flat (view a z))
      (by wax h [h.flat_neck (h.wet_step e.wet hz)]) rfl
    exact h.cut_price.price.add h.cut_price.price |>.of_abs_le
      (m.trans (by rw [two_mul]; exact le_abs_self _))
  have k : jump a ≤ gapFee a + boost a := by
    unfold ripe at n
    price [h.next_gap (by omega), h.speeds.1,h.dw_early (by omega)]
  have p : High (jump a) ((baseline a b i y - a.D y.c) - (baseline a b i x - a.D x.c)) :=
    (r.high f c).mono k
  rw [sub_sub_sub_comm] at p
  simpa only [sub_add_cancel] using p.add g

variable [FilterTheory] [MusicTheory] [AxK.Theory]

variable (n : ripe a)
include n

theorem center_eq (hx : x ∈ wet a) (s : |live a x| ≤ 0.1*spanY a) :
    center a b x = live a x * markFactor a b (glance x) x ∧
      0.99*|live a x| ≤ |center a b x| ∧ |center a b x| ≤ 1.01 * |live a x| := by
  have k := h.match_yard n hx true
  rw [Bool.not_true,
    (h.yard_near (by wax h [s,h.row_live hx true])).1,
    (h.yard_near (by wax h [s])).2] at k
  refine ⟨k, ?_⟩
  rw [center,k,abs_mul]
  wax h [h.factor_close (glance x) x.v (h.view_neck hx (by wax h [s]))]

omit n [ElemTheory] [IntegrationTheory] [TransferTheory] [MusicTheory] [AxK.Theory] [FilterTheory] in
theorem center_high (e : Wake a b x y) :
    High (jump a) (center a b y - center a b x) :=
  (h.ice_high (by price [h.swell,h.boost_pos])
    (show rower a b true x ∈ _ from e.wet) e.slip.c e.slip.θ).mono h.jump_tail

abbrev Breath (a : Wave) (x : Label K) := |live a x| ≤ a.p.pow (0.47*s 800)

theorem breath (l : Spark a x) (e : Wake a b x y) :
    Breath a x ∧ Breath a y := by
  have t : |live a x| ≤ a.p.pow (0.48*s 800) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by wax h),sq_abs]
    wax h [l.tiny,h.hot_tiny n]
  refine ⟨by wax h [t], ?_⟩
  have u := h.lt (0.48*s 800) (h.center_high e)
    (by price [h.hot n,h.valid.ladder])
  have p := (h.center_eq n e.wet (by wax h [t])).2
  have q := (h.center_eq n (h.wake_wet e)
    (by wax h [t,h.stepY n e.wet (h.wake_step e)])).2
  wax h [t,p,q,u]

theorem center_price (hx : x ∈ wet a) (m : Breath a x) : Price 0 (center a b x) :=
  Price.one.of_abs_le (by wax h [m,(h.center_eq n hx (by wax h [m])).2])

theorem center_error (hx : x ∈ wet a) (m : Breath a x)
    (t : 20 ≤ a.y.age.val → glance x = true) :
    High (jump a) (gauge a b x - (baseline a b (glance x) x - kap*(center a b x)^2)) := by
  have v := h.view_neck hx (by wax h [m])
  rw [h.shoulder_depth hx (by wax h [m,h.heads hx] with view),
    h.shape _ _ v,(h.center_eq n hx (by wax h [m])).1]
  unfold baseline markFactor
  rw [show (view a x) 3 = live a x from rfl,
    sub_sub_sub_cancel_right,add_sub_cancel_left]
  by_cases j : 20 ≤ a.y.age.val
  · rw [t j,h.flat_level _ (by wax h [h.flat_neck hx]) rfl,mul_zero]
    exact .zero
  have k : a.y.age.val = 19 := by unfold ripe at n; omega
  have w := h.level_slope (glance x) x.v (x:=flat (view a x))
    (by wax h [h.flat_neck hx]) rfl
  exact ((h.valid.pow (2.24*s 800)).price.of_abs_le (by wax h [m,w])).high
    (by price [h.next_gap k,h.cut_bounds,h.dw_early (by omega)])

theorem ripe_gauge (l : Spark a x) (e : Wake a b x y) :
    High (jump a) (gauge a b y - gauge a b x) := by
  obtain ⟨s,t⟩ := h.breath n l e
  have g := h.eyes_step e.wet (by wax h [s]) (h.wake_step e)
  apply follow (flip (h.center_error n e.wet s l.late))
  refine follow ?_ (h.center_error n (h.wake_wet e) t (fun k => g.trans (l.late k)))
  rw [g,sub_sub_sub_comm,← mul_sub,sq_sub_sq]
  refine (h.baseline_high n e l.late).sub ?_
  have p := (h.center_price n (h.wake_wet e) t).add (h.center_price n e.wet s)
  have k : Price 0 (kap:K) := Price.one.of_abs_le (by wax h)
  simpa only [zero_add] using k.mul_high (p.mul_high (h.center_high e))

omit n in
theorem spark_gauge (l : Spark a x) (e : Wake a b x y) :
    High (jump a) (gauge a b y - gauge a b x) := by
  by_cases n : ripe a
  · exact h.ripe_gauge n l e
  exact h.mild_gauge (by unfold ripe at n; omega) e (by wax h [l.neck])

end Watch
end

/-!
### Aperture probes, including a fattening
-/

section
open ZoomCalc ZoomCalc.Cart Harbor Ultra Set Filter G
open scoped FastInstances FastInstances.Normed

open scoped Rapid
attribute [local irreducible] HasDifZ High Low
attribute [local instance] beacon

variable [Zoom] [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy]

structure Froth (a : Wave) (x : Label K) (z : Cylinder K) : Prop where
  ridge : x ∈ slab a.ridge
  fat : z ∈ disc (a.w 1) (x,0)

abbrev ammo (a : Wave) (b : Vane) (z : Cylinder K) := b.a z.1.v (prow a z)
abbrev well (a : Wave) (b : Vane) (z : Cylinder K) := b.x z.1.v (prow a z)

def LitUp (a : Wave) (b : Vane) (z : Cylinder K) :=
  b.Collar (prow a z) ∧ 0 < b.q z.1.v (prow a z)

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h

theorem w_extra : boost a ≤ a.y.x ∧ soil a + a.y.x ≤ a.w 1 ∧ 0 ≤ a.y.x := by
  price [h.valid.ladder,h.soils.1,h.soils.2.2,h.speeds.2.1]

theorem boost_fees : b.angularFee ≤ breeze a + boost a ∧ b.fee ≤ net a + boost a := by
  have g : b.angularFee ≤ breeze a + boost a := by
    unfold Vane.angularFee
    rw [h.hub,h.launches.now]
    unfold boost Wave.j
    split
    · rename_i t; price [h.dw_early t]
    price [h.valid.ladder]
  exact ⟨g,max_le (by price [h.chain.2.2.2,h.boost_pos]) (by price [g,h.dw])⟩

variable {x y : Label K} {z w : Cylinder K} (f : Froth a x z)
include f

theorem froth_wet : x ∈ wet a := h.ridge_wet f.ridge

theorem froth_start : (x,0) ∈ laden a := in_laden (h.froth_wet f)

theorem froth_boost : Skim a (boost a) (x,0) z :=
  h.skim_of_high f.fat (by price [h.w_extra])

theorem froth_floats : Floats a (x,0) z := (h.froth_boost f).floats h.boost_pos.le

theorem froth_laden : z ∈ laden a := h.raft_ok (h.froth_start f) (h.froth_floats f)

theorem froth_wake (e : Wake a b x y) (g : Froth a y w) :
    Skim a (boost a) z w :=
  (h.froth_boost f).symm.trans ((Skim.label e.rush).trans (h.froth_boost g))

variable [ArcTheory] [TrackTheory] [GenericTheory]

theorem froth_fat : High a.y.x (z.1.v - x.v) ∧ High a.y.x (prow a z - keelPt a x) := by
  have hx := h.froth_start f
  have hi := h.w_extra.2.2
  have zc : High a.y.x (z.1-x) :=
    ((mem_disc.mp f.fat).mono (by price [h.w_extra,h.soils.1,h.dw])).fst
  have sk := h.skim_of_high f.fat h.w_extra.2.1
  refine ⟨zc.snd.fst,high_pi_iff.mpr fun i => ?_⟩
  fin_cases i
  · change High _ (prow a z 0 - prow a (x,0) 0)
    rw [prow_t,prow_t]
    exact zc.snd.snd.snd
  · exact h.long_skim hi hx sk (by price [h.soils.1,h.dw]) zc.snd.snd.fst.snd
  · exact (h.radius_skim hi hx sk).mono (by price [h.dw])
  · exact (h.lat_skim hi hx sk).mono (by price [h.soils.1,h.dw])

theorem froth_crest : Crest a (a.base x) x.v z.1.v (prow a z) :=
  have k := h.froth_wet f
  ⟨h.base_in k, base_foot _ _, .inl (h.base_I k),
    by rw [h.base_c k]; wax h [h.head_core k],
    by rw [h.base_c k]; wax h [h.valid.ridge_D f.ridge,h.δ_pos],
    h.froth_fat f⟩

variable [ElemTheory] [IntegrationTheory] [TransferTheory]

theorem froth_x (m : lipRoom a 0.2 (view a x)) :
    High (jump a) (well a b z - gauge a b x) :=
  h.crest_x (h.froth_crest f)
    (show lipRoom a 1.5 (keelPt a x) by wax h [h.shoulder_room (h.froth_wet f) m])

theorem froth_room (m : lipRoom a 0.2 (view a x)) : lipRoom a 1 (prow a z) :=
  h.bend (h.shoulder_room (h.froth_wet f) m)
    (h.prow_air (h.froth_start f) (h.froth_floats f)) (by wax h)

omit [ElemTheory] [IntegrationTheory] [TransferTheory] in
theorem froth_halo (m : lipRoom a 0.2 (view a x)) : Vane.Halo (cargo a z) :=
  h.eyes_halo (h.froth_wet f) (by wax h [m] with view)
    ((h.cargos h.boost_pos.le (h.froth_start f) (h.froth_boost f)).mono
      (by price [h.soils.1,h.dw,h.boost_pos]))

variable [AxK.Theory] [FilterTheory]

theorem froth_needed : b.Needed 53.6 z.1.v (prow a z) :=
  (h.crest_fresh (h.froth_crest f)).1

theorem froth_spark (p : LitUp a b z) :
    Spark a x ∧ ammo a b z ≤ 53.3*a.δ := by
  have c := h.froth_crest f
  have k := (h.meets c p.1 p.2).1
  rw [h.knot_eq (h.froth_wet f)] at k
  obtain ⟨s,t⟩ := h.meets_focus c p.1 p.2
  exact ⟨⟨k,s, fun n =>
    (h.side_eq (h.froth_wet f)).symm.trans (h.meets_true c p.1 p.2 n)⟩,t⟩

variable [MusicTheory]

theorem well_high (p : LitUp a b z) (e : Wake a b x y) (g : Froth a y w) :
    High (jump a) (well a b w - well a b z) :=
  let l := (h.froth_spark f p).1
  follow (flip (h.froth_x f (by wax h [l.neck])))
    (follow (h.spark_gauge l e) (h.froth_x g (h.wake_neck e l)))

end Watch

namespace Watch
variable {a : Wave} {b : Vane} (h : Watch a b)
include h

variable {z w : Cylinder K}

variable [ArcTheory] [TrackTheory] [GenericTheory]

theorem skim_moves (hz : z ∈ laden a) (e : Skim a (boost a) z w) :
    b.Moves b.angularFee b.fee z.1.v w.1.v (prow a z) (prow a w) ∧
      High b.fee (cargo a w - cargo a z) :=
  ⟨h.prow_skim h.boost_pos.le hz e h.boost_fees.1 h.boost_fees.2,
   (h.cargos h.boost_pos.le hz e).mono (by price [h.boost_fees.2,h.min_wc.1])⟩

theorem skim_ammo (hz : z ∈ laden a) (m : lipRoom a 1 (prow a z))
    (e : Skim a (boost a) z w) :
    Relative (boost a) (ammo a b z) (ammo a b w) := by
  obtain ⟨y,g,k,rfl,t,d,c,rfl⟩ := e.ride h.boost_pos.le
  obtain ⟨p,v⟩ := h.arc_stamp (by wax h [m])
    g.fst.snd.fst (h.hol_prow hz g k) (fun _ ht => h.prow_air hz (k ht))
  have r : Ride (boost a) delta 0 t := ⟨_, .id,fun _ h => h,rfl,t,d,c,rfl⟩
  unfold ammo
  rw [h.a_eq,h.a_eq]
  apply h.bias_relative (q:=light a.p+boost a) _ _ h.boost_pos.le (by price [h.dw])
  · exact r.diff (fun _ g m => (p.apply 0).comp g m) (fun s hs => (v s hs).1.price)
  · exact r.diff (fun _ g m => (p.apply 1).comp g m) (fun s hs => (v s hs).2.price)

omit [ArcTheory] [TrackTheory] [GenericTheory] in
theorem ammo_nonneg (z) : 0 ≤ ammo a b z := (h.bias_bounds _ _).1

theorem ammo_bound (hz : z ∈ laden a) (m : lipRoom a 1 (prow a z))
    (e : Skim a (boost a) z w) (c : ammo a b z ≤ 53.3*a.δ) :
    ammo a b w ≤ 56*a.δ := by
  obtain ⟨q,r,v⟩ := h.skim_ammo hz m e
  rw [v]
  refine (mul_le_mul_of_nonneg_left (show 1+q ≤ 1.01 by
    wax h [fleck (r.mono h.boost_pos.le)]) (h.ammo_nonneg z)).trans ?_
  wax h [c,h.δ_pos]

theorem wind (hz : z ∈ laden a) (m : lipRoom a 1 (prow a z))
    (e : Skim a (boost a) z w) (u : High (jump a) (well a b w - well a b z)) :
    b.Wind z.1.v w.1.v (prow a z) (prow a w) := by
  let q := b.q z.1.v (prow a z)
  let D := |q| + a.δ' + ammo a b z * b.surcharge
  have dz : a.δ' ≤ D := (le_add_of_nonneg_left (abs_nonneg q)).trans
    (le_add_of_nonneg_right (mul_nonneg (h.ammo_nonneg z)
      h.launches.quality.surcharge_pos.le))
  have dx : Low (jump a) D := by
    unfold Low
    intro p
    have r := h.valid.δ'.low
    unfold Low at r
    exact r (p.of_abs_le (by rw [abs_of_pos h.valid.δ'.pos]; exact dz.trans (le_abs_self _)))
  have uw : High 0 ((well a b w - well a b z)/D) := (u.div dx).mono (by price [])
  have c := h.launches.quality.surcharge_pos
  have p : Price 0 (ammo a b z * b.surcharge / D) :=
    Price.one.of_le (div_nonneg (mul_nonneg (h.ammo_nonneg _) c.le)
      (h.valid.δ'.pos.le.trans dz))
      (div_le_one_of_le₀ (le_add_of_nonneg_left (add_nonneg (abs_nonneg q)
        h.valid.δ'.pos.le)) (h.valid.δ'.pos.le.trans dz))
  obtain ⟨r,k,v⟩ := h.skim_ammo hz m e
  have cost := h.launches.quality.surcharge_fee
  rw [h.launches.now] at cost
  have lo : High 0 (r/b.surcharge) :=
    (k.div cost.low).mono (sub_nonneg.mpr h.speeds.2.2.le)
  have ub : High 0 ((ammo a b w-ammo a b z)/D) := by
    rw [v,mul_add,mul_one,add_sub_cancel_left]
    have r := p.mul_high lo
    rw [div_mul_eq_mul_div,mul_assoc,mul_div_cancel₀ _ c.ne',zero_add] at r
    exact r
  refine ⟨(h.skim_moves hz e).1,?_⟩
  rw [h.launches.next]
  change High 0 ((well a b w - ammo a b w - (well a b z - ammo a b z))/D)
  rw [sub_sub_sub_comm,sub_div]
  exact uw.sub ub

variable [MusicTheory] [AxK.Theory] [FilterTheory]
variable [ElemTheory] [IntegrationTheory] [TransferTheory]

theorem trial_wake {x} (t : Trial a b x) {r s} (hr : r ∈ delta) (hs : s ∈ delta) :
    Wake a b (x r) (x s) :=
  have c : a.chime.Trial (fun r => rower a b true (x r)) := t.probe
  ⟨h.ridge_wet (t.maps hr),h.trial_rush t hr hs,
    (stream_probe.mp c.probe _ hr).symm.trans (stream_probe.mp c.probe _ hs)⟩

theorem vista : a.Vista b (sail a b) where
  toCorrect := h.sail_correct
  fresh := h.fresh
  clear := h.clear_hit
  arc x z t g m := by
    have f s (hs : s ∈ delta) : Froth a (x s) (z s) := ⟨t.maps hs,m s hs⟩
    have skim r s hr hs := h.froth_wake (f r hr) (h.trial_wake t hr hs) (f s hs)
    have k := h.froth_laden (f 0 zero_mem_delta)
    have ra : MapsTo z delta (raft a (z 0)) :=
      fun s hs => (skim 0 s zero_mem_delta hs).floats h.boost_pos.le
    refine ⟨h.hol_hull k g ra,fun s hs => h.skim_moves k (skim 0 s zero_mem_delta hs),?_⟩
    have needed s hs := h.froth_needed (f s hs)
    by_cases e : ∃ r ∈ delta, LitUp a b (z r)
    swap
    · refine .inl fun s hs => ⟨(needed s hs).1,fun c => ?_⟩
      rw [zero_mul]
      exact le_of_not_gt fun p => e ⟨s,hs,c,p⟩
    obtain ⟨r,hr,p⟩ := e
    obtain ⟨l,d⟩ := h.froth_spark (f r hr) p
    have neck s (hs : s ∈ delta) : lipRoom a 0.2 (view a (x s)) :=
      h.wake_neck (h.trial_wake t hr hs) l
    have room s hs := h.froth_room (f s hs) (neck s hs)
    have coll s hs := h.collar.mpr (show lipRoom a 2 (prow a (z s)) by wax h [room s hs])
    have well s hs := h.well_high (f r hr) p (h.trial_wake t hr hs) (f s hs)
    exact .inr ⟨⟨g.fst.snd.fst.pair (h.hol_prow k g ra),fun s hs =>
      ⟨needed s hs,coll s hs,
       by
        rw [h.launches.now]
        exact h.ammo_bound (h.froth_laden (f r hr)) (room r hr) (skim _ _ hr hs) d,
       h.wind k (room _ zero_mem_delta) (skim _ _ zero_mem_delta hs)
         (follow (flip (well _ zero_mem_delta)) (well s hs))⟩⟩,
      fun s hs => h.froth_halo (f s hs) (neck s hs)⟩

end Watch
end

/-!
### Assembly
-/

open ZoomCalc Harbor Stage Desk
attribute [local instance] beacon

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy] [Script]
variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [TransferTheory]
variable [FilterTheory] [AxK.Theory] [TrackTheory] [MusicTheory]
variable [ADS.Wave.Seat] [Tuned] [Stable] [Legacy.StableBook] [polish.Read]

theorem horizon : Horizon where
  main a b lane eq peak valid launches :=
    have h : Watch a b :=
      ⟨eq.symm ▸ bright lane, valid, launches, peak.uniq (Crystal.apex_reads _)⟩
    ⟨sail a b,h.vista⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.Graze.horizon

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Graze
