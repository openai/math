module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Helm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour.Range
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Island.Birth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gap.Arithmetic

/-!
# Return from the oscillator and assembly

Parts:

* Local: Local return from oscillator orbit to the physical shell
* World: Conic gluing across the itinerary
* Final: Birth from the joined endpoint; Ray theory assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Toll

open ZoomCalc

open T.Glide Rotor Filter

-- We keep a fixed standing set of analysis instances in the internal joining proof
-- (these are among the parameters on the provider of the Ray theories).

set_option linter.unusedSectionVars false

attribute [local irreducible] stepR
variable [Zoom] [Request] [Design] [Forecast]
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [GeometryTheory] [PlaneTheory]

/-!
## Local: Local return from oscillator orbit to the physical shell

Use the rate factorization in `Chart`. The path graph, through the new ambient
Hamiltonian `R` and the chart mixed generating function, is obtained by solving
the single scalar equation for a correction to the *input* time momentum.
This equation has an easy contraction proof despite the very fine price demanded
of the final stationarity error, since the contraction is for small difference
from input; no smallness requirement on the absolute profile. Everything is an
actual equality in K. Solving also with a small RHS makes transversality
of the full shell system a differentiation instead of a determinant check.
Then `Shell` pushes down the residual error simply by a ratio.
-/

section Local

set_option genSizeOf false
set_option genInjectivity false

structure Join (s : Tour) where
  p : s.Pilot
  g : s.Gate
  t : Tempo
  H : Graph
  f : s.Field
  c : s.Chart
  m : s.Motion
  hs : s.Ready
  hp : p.Valid
  hH : s.Course g t H
  hf : s.Envelope p g t s.pages (s.budget 0.24) f
  hc : c.Valid p f H
  hm : m.Valid p f g t

theorem zeroTurn : Turn (0 : K) := by rw [Turn, zero_div]; exact IntK.zero

namespace Join

variable {s : Tour} (b : Join s) {i : s.index} {z : Point} {v : K}

def S (i : s.index) := mixed (b.c.S i)
def R (i : s.index) (v : K) := b.m.path b.p b.f v i

-- arguments (v,z,r) = path time, spatial point, desired RHS of R

abbrev Arg := K × Point × K
structure Good (i : s.index) (x : Arg) : Prop where
  pv : Price 0 x.1
  old : s.Old i 8 x.2.1
  right : Price (s.fare 13) x.2.2

def T (i : s.index) (x : Arg) (u : K) : K :=
  (x.2.2 - b.m.delta x.1 i (b.c.go i (x.2.1, u))) / b.c.rate i (x.2.1, u)

def root (i : s.index) (x : Arg) : K := fixedZ (b.T i x) (disc (s.fare 12) 0)

def B (i : s.index) (x : Arg) : Orbit := b.c.go i (x.2.1, b.root i x)

def P (i : s.index) (v : K) (z : Point) := (b.B i (v,z,0)).2

variable {x y : Arg} {u : K}
include b

theorem good (hz : s.Old i 8 z) (hv : Price 0 v) : Good i (v,z,0) := ⟨hv,hz,Price.zero⟩

theorem step (hx : Good i x) (d : y ∈ disc (s.fare 13) x) : Good i y := by
  have p := (mem_disc.mp d).price
  refine ⟨?_,hx.old.stable b.hs s.fit8 (p.snd.fst.mono (by rtoll s)),?_⟩
  · exact sub_add_cancel y.1 _ ▸ (p.fst.mono (by rtoll s)).add hx.pv
  · simpa using p.snd.snd.add hx.right

theorem departs (hx : Good i x) (hu : u ∈ disc (s.fare 12) 0) : s.Depart i (x.2.1,u) :=
  ⟨hx.old,by simpa using (disc_anti (show s.fare 6 ≤ _ by rtoll s) hu).price⟩

theorem anchor (hx : Good i x) : s.Depart i (x.2.1,0) :=
  b.departs hx mem_disc_self

theorem open_quay {w} (hx : Good i x) (d : w ∈ disc (s.fare 7) (x.2.1,(0:K))) :
    s.Depart i w :=
  ⟨hx.old.stable b.hs s.fit8 (d.price.fst.mono (by rtoll s)),
    (by simpa using d.price.snd : Price (s.fare 7) w.2).mono (by rtoll s)⟩

theorem go_lip (hx : Good i x) :
    PriceLip (-s.fare 7 - s.fare 7) (b.c.go i) (disc (s.fare 7) (x.2.1,0)) := by
  refine (b.hc.run (b.anchor hx)).hol.priceLip_disc_sub (c := (x.2.1.1,0)) fun w dw => ?_
  have p := (b.hc.run (b.open_quay hx dw)).price
  exact (p.fst.sub_trans (dw.price.fst.fst.mono (by rtoll s))).pair (p.snd.sub Price.zero)

theorem rate_exact (hx : Good i x) :
    ∃ r, ∀ w ∈ disc (s.fare 12) (x.2.1,0), ExactPrice r (b.c.rate i w) := by
  have a := b.hc.run (b.anchor hx)
  have lip := a.hol_rate.priceLip_disc fun _ d => (b.hc.run (b.open_quay hx d)).rate.1
  obtain ⟨r,hr⟩ := exists_exact a.rate.2.ne_zero
  refine ⟨r,fun w dw => ?_⟩
  have p := lip.price (disc_anti (by rtoll s) dw) mem_disc_self dw.price
  simpa using hr.add (p.high ((hr.low_iff.mp a.rate.2).trans_lt (by rtoll s)))

theorem d12 (d : y ∈ disc (s.fare 13) x) (du : u ∈ disc (s.fare 12) 0) :
    (y.2.1,u) ∈ disc (s.fare 12) (x.2.1,0) :=
  (d.snd.fst.mono (by rtoll s)).pair du

theorem hol_T (hx : Good i x) :
    Hol (Function.uncurry (b.T i)) (disc (s.fare 13) x ×ˢ disc (s.fare 12) 0) := by
  obtain ⟨r,hr⟩ := b.rate_exact hx
  have maps : Set.MapsTo (fun w => (w.1.2.1,w.2))
      (disc (s.fare 13) x ×ˢ disc (s.fare 12) (0:K)) (disc (s.fare 7) (x.2.1,0)) :=
    fun _ h => disc_anti (by rtoll s) (b.d12 h.1 h.2)
  have a := b.hc.run (b.anchor hx)
  refine (Hol.id.fst.snd.snd.sub ?_).div
    (a.hol_rate.comp (Hol.id.fst.snd.fst.pair Hol.id.snd) maps)
    (fun _ h => hr _ (b.d12 h.1 h.2))
  refine (b.hm.hol hx.pv a.new).comp
    (Hol.id.fst.fst.pair (a.hol.comp (Hol.id.fst.snd.fst.pair Hol.id.snd) maps)) (fun w h => ?_)
  have p := (b.go_lip hx).price (maps h) mem_disc_self (b.d12 h.1 h.2).price
  exact (h.1.fst.mono (by rtoll s)).pair (p.high (by rtoll s))

theorem basin (hx : Good i x) : BasinZ (b.T i x) (disc (s.fare 12) 0) := by
  refine BasinZ.of_hol ((b.hol_T hx).comp (f := (x, ·)) ((Hol.const x).pair Hol.id)
    (fun _ d => ⟨mem_disc_self,d⟩)) ?_ (p := s.fare 13 - s.fare 7) (by rtoll s)
  intro u du
  rw [sub_zero]
  have a := b.hc.run (b.departs hx du)
  exact (hx.right.sub (((b.hm.step _ hx.pv).paid a.new).mono (by rtoll s))).div a.rate.2

theorem hol_root (hx : Good i x) : Hol (b.root i) (disc (s.fare 13) x) :=
  hol_fixedZ_prod (fun _ d => b.basin (b.step hx d)) (b.hol_T hx)

theorem root_mem (hx : Good i x) : b.root i x ∈ disc (s.fare 12) 0 := (b.basin hx).mem

theorem dep (hx : Good i x) : s.Depart i (x.2.1,b.root i x) :=
  b.departs hx (b.root_mem hx)

theorem equation (hx : Good i x) (du : u ∈ disc (s.fare 12) 0) :
    b.root i x = u ↔ b.R i x.1 (b.c.go i (x.2.1,u)) = x.2.2 := by
  have a := b.hc.run (b.departs hx du)
  change _ ↔ b.p.R i _ + b.f i _ + b.m.delta x.1 i _ = _
  rw [a.lands, add_comm, ← eq_sub_iff_add_eq',mul_comm,← eq_div_iff a.rate.2.ne_zero]
  exact ⟨by rintro rfl; exact (b.basin hx).fixed.symm, fun h => (b.basin hx).eq du h.symm⟩

theorem nil (hx : Good i x) : b.R i x.1 (b.B i x) = x.2.2 :=
  (b.equation hx (b.root_mem hx)).mp rfl

theorem new (hx : Good i x) : b.p.New i 9 (b.B i x) :=
  (b.hc.run (b.dep hx)).new

theorem lifts_root :
    LiftsOn (Function.uncurry b.root) {u | Good u.1 u.2} := by
  refine BasinZ.lifts_fixedZ (fun _ h => b.basin h) (LiftsOn.const 0) ?_
  have map : Set.MapsTo (fun w => (w.1.1,w.1.2.2.1,w.2))
      {w : (s.index × Arg) × K | Good w.1.1 w.1.2 ∧ w.2 ∈ disc (s.fare 12) 0} s.quay :=
    fun _ h => b.departs h.1 h.2
  exact (LiftsOn.id.fst.snd.snd.snd.sub (b.hm.lifts.comp
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.fst.pair (b.hc.lifts.comp
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.snd.fst.pair LiftsOn.id.snd)) map)))
    (fun _ h => ⟨h.1.pv,(b.hc.run (map h)).new⟩))).div
    (b.hc.lifts_rate.comp
      (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.snd.fst.pair LiftsOn.id.snd)) map)
    (fun _ h => (b.hc.run (map h)).rate.2.ne_zero)

theorem lifts_B :
    LiftsOn (Function.uncurry b.B) {u | Good u.1 u.2} :=
  b.hc.lifts.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.snd.fst.pair b.lifts_root))
    (fun _ h => b.dep h)

theorem hol_B (hx : Good i x) : Hol (b.B i) (disc (s.fare 13) x) :=
  (b.hc.run (b.anchor hx)).hol.comp (Hol.id.snd.fst.pair (b.hol_root hx))
    (fun _ d => disc_anti (by rtoll s) (b.d12 d (b.root_mem (b.step hx d))))

theorem close_B (hx : Good i x) (d : y ∈ disc (s.fare 13) x) :
    b.B i y ∈ disc (s.fare 10) (b.B i x) := by
  have cl {y} (d : y ∈ disc (s.fare 13) x) :
      High (s.fare 10) (b.B i y - b.c.go i (x.2.1,0)) :=
    let u := b.d12 d (b.root_mem (b.step hx d))
    ((b.go_lip hx).price (disc_anti (by rtoll s) u) mem_disc_self u.price).high (by rtoll s)
  exact (cl d).sub_trans (cl mem_disc_self).sub_symm

theorem hol_P (hz : s.Old i 8 z) (hv : Price 0 v) :
    Hol (b.P i v) (disc (s.fare 13) z) :=
  (b.hol_B (b.good hz hv)).snd.comp ((Hol.const v).pair (Hol.id.pair (Hol.const 0)))
    (fun _ d => (mem_disc.mp mem_disc_self).pair (d.pair mem_disc_self))

/-! ### Regularity and the pushed flow -/

theorem plain {n r} {f : s.Field} (hf : s.Envelope b.p b.g b.t n r f)
    {w} (hw : b.p.New i 9 w) :
    Hol (f i) (disc (s.fare 10) w) := by
  have hz : (0 : Actions) ∈ s.fan := mem_box_self
  exact ((hf.orb hw).comp ((Hol.const 0).pair Hol.id)
    (fun _ d => ⟨hz,d⟩)).congr fun _ d =>
      congrArg _ (act_zero (hw.stable_new b.hp b.hs s.fit9
        (d.price.mono (by rtoll s))).ax_pos.ne')

theorem hol_R {w} (hw : b.p.New i 9 w) (hv : Price 0 v) :
    Hol (b.R i v) (disc (s.fare 10) w) :=
  (((b.hp.hol_R b.hs s.fit9 hw).mono (disc_anti (by rtoll s))).add (b.plain b.hf hw)).add
    (b.plain (b.hm.step _ hv) hw)

attribute [local irreducible] HolAt

theorem joint_R {w} (hw : b.p.New i 9 w) (hv : Price 0 v) :
    HolAt (Function.uncurry (b.R i)) (v,w) :=
  ((((b.hp.hol_R b.hs s.fit9 hw).at_disc mem_disc_self).comp HolAt.id.snd).add
    (((b.plain b.hf hw).at_disc mem_disc_self).comp HolAt.id.snd)).add ((b.hm.hol hv hw).at_disc mem_disc_self)

theorem test (hx : Good i x) :
    Shell.test (b.S i) (b.R i x.1) x.2.1.1 (b.B i x).2 = (x.2.2,x.2.1.2) := by
  let a := b.hc.run (b.dep hx)
  exact Prod.ext ((congrArg _ a.dst).trans (b.nil hx)) a.spat

section
variable (hz : s.Old i 8 z) (hv : Price 0 v)
include hz hv

theorem paper : (i,polar (z.1,b.P i v z)) ∈ b.c.paper :=
  ⟨_,b.dep (b.good hz hv),mem_disc_self⟩

theorem map : Shell.map (b.S i) (b.P i v) z = b.B i (v,z,0) :=
  (b.hc.run (b.dep (b.good hz hv))).dst

theorem hol_S : HolAt (b.S i) (z.1,b.P i v z) := by
  let w : Orbit := (z.1,b.P i v z)
  have a : HolAt ax w := HolAt.id.snd.apply _
  have o : HolAt polar w :=
    ((HolAt.id.fst.apply _).pair (HolAt.id.fst.apply _)).pair
      ((a.inv (b.new (b.good hz hv)).ax_pos.ne').smul HolAt.id.snd)
  have h := ((b.hc.hol_S _ _ (b.paper hz hv)).at_disc mem_disc_self).comp o
  exact ((((HolAt.id.fst.apply 0).mul (HolAt.id.snd.apply 0)).add
    ((HolAt.id.fst.apply 1).mul a)).add
    ((HolAt.id.fst.apply 3).mul (HolAt.id.snd.apply 3))).add (a.mul h)

theorem hol_dst : HolAt (b.R i v) (Shell.map (b.S i) (b.P i v) z) := by
  rw [b.map hz hv]
  exact (b.hol_R (b.new (b.good hz hv)) hv).at_disc mem_disc_self

theorem hol_test : HolAt (Shell.test (b.S i) (b.R i v) z.1) (b.P i v z) :=
  Shell.holAt_test (m := (z.1,b.P i v z)) (b.hol_S hz hv) (b.hol_dst hz hv)

attribute [local irreducible] difZ Hol

theorem inverse (w : K × Shell.N) :
    ∃ p, difZ (Shell.test (b.S i) (b.R i v) z.1) (b.P i v z) p = w ∧
      (Price 0 w → Price (-s.fare 14) p) := by
  let x := ((0 : K),z.2)
  let a (y : K × Shell.N) : Arg := (v,(z.1,y.2),y.1)
  let iv (y) := (b.B i (a y)).2
  have g := b.good hz hv
  have m : Set.MapsTo a (disc (s.fare 13) x) (disc (s.fare 13) (v,z,0)) :=
    fun _ d => mem_disc_self.pair ((mem_disc_self.pair d.snd).pair d.fst)
  have h : Hol iv (disc (s.fare 13) x) :=
    (b.hol_B g).snd.comp
      ((Hol.const v).pair (((Hol.const z.1).pair Hol.id.snd).pair Hol.id.fst)) m
  refine ⟨difZ iv x w, ?_, fun hw =>
    (h.price_difZ_disc (fun _ d => (b.hc.run (b.dep (b.step g (m d)))).price.snd)
      mem_disc_self hw).mono (by rtoll s)⟩
  have t : HolAt (Shell.test (b.S i) (b.R i v) z.1) (iv x) := b.hol_test hz hv
  refine (t.difZ_comp (f := iv) (h.at_disc mem_disc_self) w).symm.trans
    ((difZ_congr ?_ w).trans (difZ_id _ _))
  exact eventually_of_mem (disc_mem_nhdsZ _) fun _ d => b.test (b.step g (m d))

theorem regular : Shell.Regular (b.S i) (b.R i v) (b.P i v) z where
  holS := b.hol_S hz hv
  holR := b.hol_dst hz hv
  holP := (b.hol_P hz hv).at_disc mem_disc_self
  solves := eventually_of_mem (disc_mem_nhdsZ s.g) fun _ d =>
    b.test (b.good (hz.stable b.hs s.fit8 d.price) hv)
  simple := by
    let l := (b.hol_test hz hv).difZLinear
    have sur : Function.Surjective l := fun w =>
      (b.inverse hz hv w).imp fun _ h => h.1
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Shell.V, Shell.N, Module.finrank_prod])).mpr sur,sur⟩

theorem ratio : Price (-s.fare 14) (Shell.ratio (b.S i) (b.R i v) (z.1,b.P i v z)) := by
  have eq : (fun x => OpticK.dx (b.S i) x 0) = fun x => x.2 0 :=
    funext fun _ => dx_mixed _ _ (.inl rfl)
  obtain ⟨p,h,hp⟩ := b.inverse hz hv (1,0)
  have normal : Shell.normal (b.S i) (b.R i v) (z.1,b.P i v z) = p := by
    rw [Shell.normal, ← h]
    exact Function.leftInverse_invFun (b.regular hz hv).simple.1 _
  rw [Shell.ratio, ← (Shell.holAt_dx (b.hol_S hz hv)).difZ_apply, eq,
    HolAt.id.snd.difZ_apply, HolAt.id.difZ_snd, difZ_id, normal]
  exact (hp (Price.one.pair Price.zero)).apply 0

def L (i : s.index) (v : K) := Shell.graph (b.S i) (b.P i v)

def Y (i : s.index) (v : K) (z : Point) := b.m.G i (Shell.map (b.S i) (b.P i v) z)

theorem gen_dst :
    HolAt (b.m.G i) (Shell.map (b.S i) (b.P i v) z) := by
  rw [b.map hz hv]
  exact (b.plain b.hm.gen (b.new (b.good hz hv))).at_disc mem_disc_self

theorem hol_L : HolAt (b.L i v) z := (b.regular hz hv).hol_graph

theorem hol_Y : HolAt (b.Y i v) z := (b.gen_dst hz hv).comp (b.regular hz hv).hol_map

theorem error : Price s.fee (err (b.L i) (b.Y i) v z) := by
  have g := b.good hz hv
  have r := b.regular hz hv
  unfold err L Y
  rw [r.drift (b.gen_dst hz hv), Shell.deform r, b.map hz hv, ← mul_sub]
  · exact ((b.ratio hz hv).mul (b.hm.residual hv (b.new g))).mono
      (show s.fare 241.26 ≤ _ + s.fare 241.27 by rtoll s)
  · rw [b.map hz hv]
    exact b.joint_R (b.new g) hv
  · exact ((b.hol_B g).snd.at_disc mem_disc_self).comp
      (f := fun u => (u,z,0)) (HolAt.id.pair (HolAt.const _))
  · exact eventually_of_mem (disc_mem_nhdsZ _) fun _ d =>
      b.test (b.step g (d.pair mem_disc_self))

/-! ### Physical path difference and generator -/

def path (i : s.index) (x : K × Point) :=
  (-b.root i (x.1,x.2,0), b.m.G i (b.B i (x.1,x.2,0)))

theorem path_L : b.H z + (b.path i (v,z)).1 = b.L i v z := by
  have h : b.P i v z 0 = b.root i (v,z,0) - b.H z :=
    (b.hc.run (b.dep (b.good hz hv))).time
  rw [L, Shell.graph, S, dx_mixed _ _ (.inl rfl)]
  simp only [path,h,neg_sub, ← sub_eq_add_neg]

theorem path_Y : (b.path i (v,z)).2 = b.Y i v z := by
  rw [Y, b.map hz hv]
  rfl

theorem hol_path : Hol (b.path i) (disc (s.fare 13) (v,z)) := by
  let g := b.good hz hv
  refine ((b.hol_root g).neg.pair ((b.plain b.hm.gen (b.new g)).comp
    (b.hol_B g) (fun _ d => b.close_B g d))).comp
    (Hol.id.fst.pair (Hol.id.snd.pair (Hol.const 0))) ?_
  exact fun _ d => d.fst.pair (d.snd.pair mem_disc_self)

theorem scalar :
    b.c.rate i (z,b.root i (v,z,0)) * b.root i (v,z,0) +
      b.m.delta v i (b.B i (v,z,0)) = 0 := by
  have t := (b.hc.run (b.dep (b.good hz hv))).lands
  exact (congrArg (· + _) t.symm).trans (b.nil (b.good hz hv))

theorem path_scalar :
    (b.path i (v,z)).1 =
      b.m.delta v i (b.B i (v,z,0)) / b.c.rate i (z,b.root i (v,z,0)) := by
  refine (eq_div_iff (b.hc.run (b.dep (b.good hz hv))).rate.2.ne_zero).mpr ?_
  rw [path,mul_comm]
  exact (mul_neg _ _).trans (neg_eq_iff_add_eq_zero.mpr (b.scalar hz hv))

theorem paid : Price (s.budget 0.15) (b.path i (v,z)) := by
  let g := b.good hz hv
  have p : Price (s.budget 0.15) (b.path i (v,z)).1 := by
    rw [b.path_scalar hz hv]
    exact (((b.hm.step _ hv).paid (b.new g)).div (b.hc.run (b.dep g)).rate.2).mono (by rtoll s)
  exact p.pair ((b.hm.gen.paid (b.new g)).mono (by rtoll s))

omit hv in
theorem starts : (b.path i (0,z)).1 = 0 := by
  rw [b.path_scalar hz Price.zero, b.hm.start]; exact zero_div _

theorem lip (h : ¬s.Old i 7 z) : b.path i (v,z) = 0 := by
  let g := b.good hz hv
  obtain ⟨e,f⟩ := b.hm.vanishes hv (b.new g) (h <| (b.hc.run (b.dep g)).lip ·)
  exact Prod.ext (by rw [b.path_scalar hz hv,e,zero_div]; rfl) f

omit hz in
theorem conic_R {w} (hw : b.p.New i 9 w) {a : K} (ha : 0 < a) (ea : ExactPrice 0 a) :
    b.R i v (OpticK.scale a w) = a * b.R i v w := by
  simp only [R, Motion.path, Pi.add_apply, Pilot.R_scale ha.ne', mul_add,
    b.hf.conic hw a ha ea, (b.hm.step _ hv).conic hw a ha ea]

theorem conic {a : K} (ha : 0 < a) (ea : ExactPrice 0 a) :
    b.path i (v,Plate.zoom a z) = a • b.path i (v,z) := by
  let y := Plate.zoom a z
  let g := b.good hz hv
  have gy : Good i (v,y,0) := b.good (hz.scale ha ea) hv
  have eq : b.c.go i (y,a*b.root i (v,z,0)) = OpticK.scale a (b.B i (v,z,0)) :=
    (b.hc.run (b.dep g)).conic a ha ea
  have root : b.root i (v,y,0) = a * b.root i (v,z,0) := by
    refine (b.equation gy ?_).mpr ?_
    · simpa [mem_disc] using ea.price.mul_high (mem_disc.mp (b.root_mem g))
    · rw [eq,b.conic_R hv (b.new g) ha ea,b.nil g]; exact mul_zero _
  change (-b.root i (v,y,0), b.m.G i (b.c.go i (y,b.root i (v,y,0)))) = _
  rw [root,eq,b.hm.gen.conic (b.new g) a ha ea, ← mul_neg]
  rfl

theorem carry (k : X4) (k2 : k 2 = 0) (k3 : Turn (k 3))
    (e : b.H (z.1+k,z.2) = b.H z)
    (hr : let w := b.B i (v,z,0); b.R i v (w.1+k,w.2) = b.R i v w)
    (hg : let w := b.B i (v,z,0); b.m.G i (w.1+k,w.2) = b.m.G i w) :
    b.P i v (z.1+k,z.2) = b.P i v z ∧
      b.path i (v,(z.1+k,z.2)) = b.path i (v,z) := by
  let y := (z.1+k,z.2)
  let w := b.B i (v,z,0)
  let g := b.good hz hv
  have gy := b.good (hz.shift b.hs s.fit8 k k2 k3) hv
  have run : b.c.go i (y,b.root i (v,z,0)) = (w.1+k,w.2) :=
    (b.hc.run (b.dep g)).shift k k2 k3 e
  have root : b.root i (v,y,0) = b.root i (v,z,0) :=
    (b.equation gy (b.root_mem g)).mpr
      (((congrArg _ run).trans hr).trans (b.nil g))
  have eq : b.B i (v,y,0) = (w.1+k,w.2) := by rw [B,root]; exact run
  have p := congrArg Prod.snd eq
  exact ⟨p, Prod.ext (congrArg Neg.neg root) ((congrArg _ eq).trans hg)⟩

omit hz in
theorem periodic_R {w} (hw : b.p.New i 9 w) (k : X4) (hk : b.t.Deck k) :
    b.R i v (w.1+k,w.2) = b.R i v w := by
  simp only [R, Motion.path, Pi.add_apply, Pilot.R_shift k hk.pitch,
    b.hf.periodic hw k hk, (b.hm.step _ hv).periodic hw k hk]

theorem periodic (k : X4) (hk : b.t.Deck k) :
    b.P i v (z.1+k,z.2) = b.P i v z ∧
      b.path i (v,(z.1+k,z.2)) = b.path i (v,z) :=
  b.carry hz hv k hk.pitch hk.circuit (b.hH.periodic z hz.ne k hk)
    (b.periodic_R hv (b.new (b.good hz hv)) k hk)
    (b.hm.gen.periodic (b.new (b.good hz hv)) k hk)

theorem soft (h : ¬s.Old i 3 z) (a : K) :
    b.path i (v,(slide 0 a z.1,z.2)) = b.path i (v,z) := by
  have e : b.H (slide 0 a z.1,z.2) = b.H z := by
    by_contra ne
    obtain ⟨j,t⟩ := b.hH.support _ (hz.toTube.on_stage b.hs s.fit8) hz.ne ⟨a,ne⟩
    obtain rfl := hz.toTube.uniq b.hs s.fit8 (t.mono (by norm_num))
    exact h ⟨t.mono (by norm_num),hz.axial⟩
  let g := b.good hz hv
  let w := b.B i (v,z,0)
  have hw := b.new g
  have nw : ¬b.p.New i 1 w :=
    fun u => h ((b.hc.run (b.dep g)).hard (u.mono_new (by norm_num)))
  refine (b.carry hz hv ![0,a,0,0] rfl zeroTurn e ?_ (b.hm.gen.soft hw nw a)).2
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (Pilot.R_shift ![0,a,0,0] rfl) (b.hf.soft hw nw a))
    ((b.hm.step _ hv).soft hw nw a)

end

theorem lifts_path :
    LiftsOn (Function.uncurry b.path) {u | Price 0 u.2.1 ∧ s.Old u.1 8 u.2.2} :=
  (b.lifts_root.neg.pair (b.hm.gen.lifts.comp (LiftsOn.id.fst.pair b.lifts_B)
    (fun _ h => b.new h))).comp
    (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair (LiftsOn.id.snd.snd.pair (LiftsOn.const 0))))
    (fun _ h => b.good h.2 h.1)

end Join

end Local

/-!
## World: Conic gluing across the itinerary

All the local station paths of `Local` are separately supported in their own
tubes. We sum them conically (no partition of unity needed), checking the
residual error scales correctly even though regularity of the *input*
profile is not assumed globally. The glue₂ arguments are instead for
existence of lifts through the interfaces of the supports.
-/

section World

namespace Join

variable {s : Tour} (b : Join s) {i : s.index} {z : Point} {v : K}

variable [FourierTheory]

open Island
attribute [local irreducible] difZ Hol HolAt

/-! ### Tube mask -/

def spot (z : Point) : SpotArg := ((z.1 2,z.1 3), z.2)

def pole (x : SpotArg) : X4 := ![0,0,x.1.1,x.1.2]

open Spin (clamp clamp_lifts clamp_hol clamp_price clamp_one clamp_ne)

def cube (r : ℝ) (w : K × KV 3) :=
  clamp r w.1 * clamp r (w.2 0) * clamp r (w.2 1) * clamp r (w.2 2)

section
variable {r : ℝ} {w : K × KV 3}

theorem lifts_cube : Lifts (cube r) :=
  (((clamp_lifts.comp LiftsOn.id.fst (fun _ _ => trivial)).mul
    (clamp_lifts.comp (LiftsOn.id.snd.apply 0) (fun _ _ => trivial))).mul
    (clamp_lifts.comp (LiftsOn.id.snd.apply 1) (fun _ _ => trivial))).mul
    (clamp_lifts.comp (LiftsOn.id.snd.apply 2) (fun _ _ => trivial))

theorem hol_cube : Hol (cube r) (disc r w) :=
  ((((clamp_hol _).comp Hol.id.fst (fun _ d => d.fst)).mul
    ((clamp_hol _).comp (Hol.id.snd.apply 0) (fun _ d => d.snd.apply 0))).mul
    ((clamp_hol _).comp (Hol.id.snd.apply 1) (fun _ d => d.snd.apply 1))).mul
    ((clamp_hol _).comp (Hol.id.snd.apply 2) (fun _ d => d.snd.apply 2))

theorem cube_one (d : High r w) : cube r w = 1 := by
  rw [cube, clamp_one d.fst, clamp_one (d.snd.apply 0),
    clamp_one (d.snd.apply 1), clamp_one (d.snd.apply 2)]
  simp

theorem cube_ne (d : cube r w ≠ 0) : Price r w := by
  simp only [cube,mul_ne_zero_iff] at d
  refine (clamp_ne d.1.1.1).pair ?_
  intro i
  fin_cases i
  · exact clamp_ne d.1.1.2
  · exact clamp_ne d.1.2
  · exact clamp_ne d.2

end

theorem lifts_pole : Lifts pole := by
  refine LiftsOn.pi fun j => ?_
  fin_cases j
  exact LiftsOn.const 0
  exact LiftsOn.const 0
  exact LiftsOn.id.fst.fst
  exact LiftsOn.id.fst.snd

theorem hol_pole {u} : Hol pole u := by
  refine hol_pi_iff.mpr fun j => ?_
  fin_cases j
  exact Hol.const 0
  exact Hol.const 0
  exact Hol.id.fst.fst
  exact Hol.id.fst.snd

theorem price_pole {x y} {p} (d : Price p (y-x)) : Price p (pole y - pole x) := by
  intro j
  fin_cases j
  exact Price.zero.sub Price.zero
  exact Price.zero.sub Price.zero
  exact d.fst.fst
  exact d.fst.snd

def errata (i : s.index) (x : SpotArg) : K × KV 3 :=
  (x.1.1-s.p i,x.2-gl s.b (pole x))

def mask (k : ℝ) (i : s.index) (x : SpotArg) := cube (s.lip k) (errata i x)

theorem mask_price {k x} : Price 0 (mask k i x) :=
  ((((clamp_price _).mul (clamp_price _)).mul (clamp_price _)).mul
    (clamp_price _)).mono (by simp)

section
variable {k : ℝ} (hk : s.Fits k)
include b hk

theorem lifts_mask : Lifts (Function.uncurry (mask k : s.index → _)) := by
  have h : Lifts (fun u : s.index × SpotArg => u.2.1.1 - s.p u.1) :=
    LiftsOn.id.snd.fst.fst.sub (b.hs.lifts.comp LiftsOn.id.fst fun _ _ => trivial)
  refine LiftsOn.glue₂ (DetectOn.high h s.cost1) (DetectOn.not_price h (s.lip k))
    (fun _ _ => or_iff_not_imp_right.mpr fun p =>
      (not_not.mp p).high (by rtoll s [hk.2])) ?_ ?_
  · refine lifts_cube.comp ((h.mono (fun _ _ => trivial)).pair
      (LiftsOn.id.snd.snd.sub (b.hs.geometry.lifts_gl.comp
        (lifts_pole.comp LiftsOn.id.snd (fun _ _ => trivial))
        (fun u d => ⟨u.1,d.2⟩)))) (fun _ _ => trivial)
  · exact (LiftsOn.const 0).congr fun _ d =>
      (not_ne_iff.mp fun ne => d.2 (cube_ne ne).fst).symm

theorem hol_mask (x) : Hol (mask k i) (disc (s.fare 3) x) := by
  by_cases p : High s.cost1 (x.1.1-s.p i)
  · have h : s.Near (pole x) := ⟨i,p⟩
    refine (hol_cube (w := errata i x)).comp
      ((Hol.id.fst.fst.sub (Hol.const _)).pair (Hol.id.snd.sub
        ((b.hs.geometry.heading h).hol.comp hol_pole
          (fun _ d => (price_pole d.price).high (by rtoll s)))))
      (fun y d => ?_)
    have e := b.hs.gl_lip h (by rtoll s) (price_pole d.price)
    change High _ ((y.1.1-s.p i)-(x.1.1-s.p i),
      (y.2-gl s.b (pole y))-(x.2-gl s.b (pole x)))
    rw [sub_sub_sub_cancel_right,sub_sub_sub_comm]
    exact (d.fst.fst.mono (by rtoll s [hk.1])).pair
      ((d.snd.mono (by rtoll s [hk.1])).sub (e.high (by rtoll s [hk.1])))
  · exact (Hol.const 0).congr fun _ d => (not_ne_iff.mp fun ne =>
      p ((d.fst.fst.sub_symm.mono (by rtoll s)).sub_trans
        ((cube_ne ne).fst.high (by rtoll s [hk.2])))).symm

theorem period_mask (x : SpotArg) (a) (ha : Turn a) :
    mask k i ((x.1.1,x.1.2+a),x.2) = mask k i x := by
  by_cases p : Price (s.lip k) (x.1.1-s.p i)
  · have h : s.Near (pole x) := ⟨i,p.high (by rtoll s [hk.2])⟩
    have e := (b.hs.geometry.heading h).periodic ![0,0,0,a] rfl ha
    have t : pole ((x.1.1,x.1.2+a),x.2) = pole x + ![0,0,0,a] := by
      ext j; fin_cases j <;> simp [pole]
    simp only [mask, errata, t, e]
  · exact (not_ne_iff.mp fun ne => p (cube_ne ne).fst).trans
      (not_ne_iff.mp fun ne => p (cube_ne ne).fst).symm

theorem spot_gl (p : Price (s.lip k) (z.1 2-s.p i)) :
    gl s.b (pole (spot z)) = gl s.b z.1 := by
  have h : s.Near z.1 := ⟨i,p.high (by rtoll s [hk.2])⟩
  rw [show pole (spot z) = z.1 + ![-z.1 0,-z.1 1,0,0] by
    ext j; fin_cases j <;> simp [pole, spot]]
  exact (b.hs.geometry.heading h).periodic _ rfl zeroTurn

theorem mask_ne (ax : z.2 0 = 1) (d : mask k i (spot z) ≠ 0) :
    s.Old i k z := by
  have p := cube_ne d
  refine ⟨⟨ax.symm ▸ one_pos,p.fst,?_⟩,by rw [ax]; exact ExactPrice.one⟩
  rw [ax, inv_one, one_smul, ← b.spot_gl hk p.fst]
  exact p.snd

theorem mask_one (ax : z.2 0 = 1) {j} (t : s.Tube i j z)
    (e : s.lip k < s.lip j) : mask k i (spot z) = 1 := by
  have p := t.dir
  rw [ax, inv_one, one_smul, ← b.spot_gl hk (t.pitch.mono e.le)] at p
  exact cube_one ((t.pitch.high e).pair (p.high e))

end

/-! ### Sum over stations -/

def pin (z : Point) := Plate.zoom (z.2 0)⁻¹ z

open Classical in
def part (x : K × Point) (i : s.index) :=
  if s.Tube i 8 x.2 then (x.2.2 0) • b.path i (x.1,pin x.2) else 0

def route (v : K) (z : Point) := integralZ (tabZ _) (b.part (v,z))

def D (v : K) : Graph := fun z => (b.route v z).1
def G (v : K) : Graph := fun z => (b.route v z).2
def F (v : K) := b.H + b.D v

theorem pin_ax (pos : 0 < z.2 0) : (pin z).2 0 = 1 := inv_mul_cancel₀ pos.ne'

theorem old_pin {k} (t : s.Tube i k z) : s.Old i k (pin z) :=
  ⟨t.scale (inv_pos.mpr t.pos),by rw [pin_ax t.pos]; exact ExactPrice.one⟩

theorem tube_zoom {k a} (pos : 0 < a) :
    s.Tube i k (Plate.zoom a z) ↔ s.Tube i k z := by
  refine ⟨fun t => ?_, fun t => t.scale pos⟩
  have e : s.Tube i k (Plate.zoom a⁻¹ (Plate.zoom a z)) := t.scale (inv_pos.mpr pos)
  rwa [← Plate.zoom_mul, inv_mul_cancel₀ pos.ne', Plate.zoom_one] at e

theorem pin_zoom {a} (pos : 0 < a) : pin (Plate.zoom a z) = pin z := by
  change Plate.zoom (a * z.2 0)⁻¹ _ = _
  rw [← Plate.zoom_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ pos.ne', mul_one]
  rfl

theorem single (t : s.Tube i 8 z) :
    b.route v z = (z.2 0) • b.path i (v,pin z) := by
  rw [route, tabInt_single i, part, ite_eq_left t]
  exact fun _ ne => ite_eq_right (fun u => ne (u.uniq b.hs s.fit8 t))

theorem off (nt : ¬∃ i, s.Tube i 8 z) : b.route v z = 0 :=
  tabInt_zero (fun i => ite_eq_right (fun t => nt ⟨i,t⟩))

theorem route_zoom (v : K) (z : Point) {a} (pos : 0 < a) :
    b.route v (Plate.zoom a z) = a • b.route v z := by
  by_cases h : ∃ i, s.Tube i 8 z
  · obtain ⟨i,t⟩ := h
    rw [b.single ((tube_zoom pos).mpr t), b.single t, pin_zoom pos]
    exact mul_smul _ _ _
  · rw [b.off (by simpa only [tube_zoom pos] using h), b.off h, smul_zero]

theorem agree (hz : s.Old i 8 z) (hv : Price 0 v) : b.route v z = b.path i (v,z) := by
  rw [b.single hz.toTube, pin, b.conic hz hv (inv_pos.mpr hz.pos)
    (by simpa using hz.axial.inv), smul_inv_smul₀ hz.pos.ne']

theorem zero_D : b.D 0 = 0 := by
  funext z
  change (b.route 0 z).1 = 0
  by_cases h : ∃ i, s.Tube i 8 z
  · obtain ⟨i,t⟩ := h
    rw [b.single t, Prod.smul_fst, b.starts (old_pin t), smul_zero]
  · rw [b.off h]; rfl

theorem shift_route (k : X4) (k2 : k 2 = 0) (k3 : Turn (k 3))
    (e : ∀ i, s.Tube i 8 z → b.path i (v, pin (z.1+k,z.2)) = b.path i (v,pin z)) :
    b.route v (z.1+k,z.2) = b.route v z := by
  by_cases h : ∃ i, s.Tube i 8 z
  · obtain ⟨i,t⟩ := h
    rw [b.single (t.shift b.hs s.fit8 k k2 k3), b.single t, e _ t]
  · rw [b.off h]
    refine b.off ?_
    rintro ⟨i,t⟩
    refine h ⟨i,?_⟩
    simpa using t.shift b.hs s.fit8 (-k) (by simp [k2])
      (by rw [Turn, Pi.neg_apply, neg_div]; exact IntK.neg k3)

theorem periodic_route (hv : Price 0 v) (k : X4) (hk : b.t.Deck k) :
    b.route v (z.1+k,z.2) = b.route v z :=
  b.shift_route k hk.pitch hk.circuit fun _ t =>
    (b.periodic (old_pin t) hv k hk).2

theorem cover (on : s.On z) (ne : z.2 ≠ 0) (h : Hard (b.F 1) z) :
    ∃ i, s.Tube i 3 z := by
  obtain ⟨a,ha⟩ := h
  by_cases e : b.H (slide 0 a z.1,z.2) = b.H z
  · by_contra n
    refine ha (congrArg₂ (· + ·) e (congrArg Prod.fst ?_))
    exact b.shift_route ![0,a,0,0] rfl zeroTurn fun i t =>
      b.soft (old_pin t) Price.one (fun u =>
        n ⟨i,(tube_zoom (inv_pos.mpr t.pos)).mp u.toTube⟩) a
  · obtain ⟨i,t⟩ := b.hH.support z on ne ⟨a,e⟩
    exact ⟨i,t.mono (by norm_num)⟩

theorem price_route (hz : z ∈ Plate.band) (hv : Price 0 v) :
    Price s.paid (b.route v z) := by
  by_cases h : ∃ i, s.Tube i 8 z
  · obtain ⟨i,t⟩ := h
    rw [b.single t]
    exact (((Plate.mem_band.mp hz).price.apply 0).smul (b.paid (old_pin t) hv)).mono
      (show s.budget 0.1 ≤ _ by rtoll s)
  · rw [b.off h]
    exact Price.zero

include b

theorem low (hz : z ∈ Plate.band) (t : s.Tube i 8 z) : Low s.cost2 (z.2 0) := by
  refine Low.of_not fun p => ?_
  have h := (p.smul (t.dir_price b.hs s.fit8)).high (show 0 < _ by rtoll s)
  rw [smul_inv_smul₀ t.pos.ne'] at h
  exact (Plate.mem_band.mp hz).low h

theorem lifts_part :
    LiftsOn (Function.uncurry b.part) (strip ×ˢ Set.univ) := by
  refine LiftsOn.glue₂
    (DetectOn.lt (LiftsOn.const 0) (LiftsOn.id.fst.snd.snd.apply 0))
    (DetectOn.lt (LiftsOn.id.fst.snd.snd.apply 0) (LiftsOn.const (mon s.cost3)))
    (fun _ _ => or_iff_not_imp_left.mpr fun h => (not_lt.mp h).trans_lt (mon_pos _))
    ?_ ((LiftsOn.const 0).congr ?_)
  · let U := {x : (K × Point) × s.index | x ∈ strip ×ˢ Set.univ ∧ 0 < x.1.2.2 0}
    have p : LiftsOn (fun x => pin x.1.2) U := LiftsOn.id.fst.snd.fst.pair
      (((LiftsOn.id.fst.snd.snd.apply 0).inv (fun _ h => h.2.ne')).smul LiftsOn.id.fst.snd.snd)
    have m := (b.lifts_mask s.fit8).comp (LiftsOn.id.snd.pair
      (((p.fst.apply 2).pair (p.fst.apply 3)).pair p.snd)) (fun _ _ => trivial)
    have hit {x} (h : x ∈ U)
        (ne : mask 8 x.2 (spot (pin x.1.2)) ≠ 0) :=
      b.mask_ne s.fit8 (pin_ax h.2) ne
    refine LiftsOn.glue₂ (DetectOn.neK m (LiftsOn.const 0)) (DetectOn.neK m (LiftsOn.const 1))
      (fun _ _ => or_iff_not_imp_left.mpr fun h n =>
        zero_ne_one ((not_ne_iff.mp h).symm.trans n))
      ?_ ((LiftsOn.const 0).congr ?_)
    · exact ((LiftsOn.id.fst.snd.snd.apply 0).smul
        (b.lifts_path.comp (LiftsOn.id.snd.pair
          (LiftsOn.id.fst.fst.pair (p.mono fun _ h => h.1)))
        (fun _ h => ⟨h.1.1.1.1,hit h.1 h.2⟩))).congr fun _ h =>
          (ite_eq_left ((tube_zoom (inv_pos.mpr h.1.2)).mp (hit h.1 h.2).toTube)).symm
    · intro x h
      symm
      rw [Function.uncurry, part]
      split
      next t =>
        rw [b.lip (old_pin t) h.1.1.1.1, smul_zero]
        exact fun u => h.2 (b.mask_one s.fit8 (pin_ax t.pos) u.toTube (by rtoll s))
      exact rfl
  · intro x h
    symm
    refine ite_eq_right fun t => ?_
    have a := (b.low h.1.1.2 t).mon_lt_abs (show _ < s.cost3 by rtoll s)
    rw [abs_of_pos t.pos] at a
    exact h.2.not_gt a

theorem lifts_route : LiftsOn (Function.uncurry b.route) strip := b.lifts_part.tabIntOn

section
open Plate (zoom)
variable (hz : z ∈ Plate.band) (t : s.Tube i 8 z) {y : Point} (d : y ∈ disc (s.fare 14) z)
include hz t d

theorem near : zoom (z.2 0)⁻¹ y ∈ disc (s.fare 13) (pin z) := by
  have p := (b.low hz t).inv.smul (mem_disc.mp d).price.snd
  change Price _ (_ • (y.2 - z.2)) at p
  rw [smul_sub] at p
  exact (d.fst.mono (by rtoll s)).pair (p.high (by rtoll s))

theorem pin_old : s.Old i 8 (zoom (z.2 0)⁻¹ y) :=
  (old_pin t).stable b.hs s.fit8 ((b.near hz t d).price.mono (by rtoll s))

theorem tube_near : s.Tube i 8 y :=
  (tube_zoom (inv_pos.mpr t.pos)).mp (b.pin_old hz t d).toTube

theorem via (hv : Price 0 v) :
    b.route v y = (z.2 0) • b.path i (v, zoom (z.2 0)⁻¹ y) := by
  rw [← b.agree (b.pin_old hz t d) hv, b.route_zoom _ _ (inv_pos.mpr t.pos),
    smul_inv_smul₀ t.pos.ne']

theorem as_L (hv : Price 0 v) : b.F v y = z.2 0 * b.L i v (zoom (z.2 0)⁻¹ y) := by
  change b.H y + (b.route v y).1 = _
  rw [← b.path_L (b.pin_old hz t d) hv, mul_add, b.via hz t d hv,
    b.hH.conic (b.tube_near hz t d).ne (inv_pos.mpr t.pos), mul_inv_cancel_left₀ t.pos.ne']
  rfl

theorem as_Y (hv : Price 0 v) : b.G v y = z.2 0 * b.Y i v (zoom (z.2 0)⁻¹ y) := by
  rw [G, b.via hz t d hv, ← b.path_Y (b.pin_old hz t d) hv]
  rfl

omit t in
theorem off_near (h : ¬∃ i, s.Tube i 8 z) : b.route v y = 0 := by
  refine b.off ?_
  rintro ⟨i,t⟩
  exact h ⟨_,b.tube_near (Plate.disc_subset_band hz (by rtoll s) d) t d.sub_symm⟩

end

theorem hol_route (x) (hx : x ∈ strip) :
    Hol (Function.uncurry b.route) (disc (s.fare 14) x) := by
  obtain ⟨v,z⟩ := x
  obtain ⟨hv,hz⟩ := hx
  by_cases h : ∃ i, s.Tube i 8 z
  · obtain ⟨i,t⟩ := h
    refine ((Hol.const (z.2 0)).smul ((b.hol_path (old_pin t) hv).comp
      (Hol.id.fst.pair (Hol.id.snd.fst.pair
        ((Hol.const (z.2 0)⁻¹).smul Hol.id.snd.snd)))
      (fun _ d => (d.fst.mono (by rtoll s)).pair (b.near hz t d.snd)))).congr
      (fun y d => (b.via hz t d.snd ?_).symm)
    simpa using (d.fst.price.mono (by rtoll s)).add hv
  · exact (Hol.const 0).congr fun _ d => (b.off_near hz d.snd h).symm

/-! ### Glued residual -/

section
open Plate (zoom)
omit b

theorem dif_zoom {f g : Graph} {a : K} (hg : HolAt g (zoom a⁻¹ z))
    (e : ∀ᶠ y in nhdsZ z, f y = a * g (zoom a⁻¹ y)) (u : Point) :
    difZ f z u = a * difZ g (zoom a⁻¹ z) (zoom a⁻¹ u) := by
  have h : HolAt (zoom a⁻¹) z :=
    HolAt.id.fst.pair ((HolAt.const _).smul HolAt.id.snd)
  have d : difZ (zoom a⁻¹) z u = zoom a⁻¹ u := by
    unfold zoom
    rw [HolAt.id.fst.difZ_pair ((HolAt.const _).smul HolAt.id.snd),
      HolAt.id.snd.difZ_const_smul, HolAt.id.difZ_snd, HolAt.id.difZ_fst, difZ_id]
  exact (difZ_congr e u).trans (((hg.comp h).difZ_const_smul a u).trans
    (by rw [hg.difZ_comp h,d]; rfl))

theorem char_zoom {f g : Graph} {a : K} (hg : HolAt g (zoom a⁻¹ z))
    (e : ∀ᶠ y in nhdsZ z, f y = a * g (zoom a⁻¹ y)) (ha : a ≠ 0) :
    zoom a⁻¹ (Plate.charVec f z) = Plate.charVec g (zoom a⁻¹ z) := by
  have dp : Plate.dp f z = Plate.dp g (zoom a⁻¹ z) := by
    funext j
    rw [Plate.dp, Plate.dp, dif_zoom hg e]
    rw [show zoom a⁻¹ (0, Pi.single j 1) = a⁻¹ • (0, Pi.single j 1) from
      Prod.ext (smul_zero _).symm rfl,
      hg.difZ_dir_smul, smul_eq_mul, mul_inv_cancel_left₀ ha]
  rw [Plate.charVec, Plate.charVec, dp]
  refine Prod.ext rfl ?_
  change a⁻¹ • -Plate.dx f z = -Plate.dx g _
  rw [smul_neg]
  congr 1
  funext j
  rw [Pi.smul_apply, smul_eq_mul, Plate.dx, Plate.dx, dif_zoom hg e,
    inv_mul_cancel_left₀ ha,
    show zoom a⁻¹ (Pi.single j.succ 1, 0) = (Pi.single j.succ 1, 0)
      from Prod.ext rfl (smul_zero _)]

end

theorem hol_v (o : s.Old i 8 z) (hv : Price 0 v) :
    HolAt (fun u => b.L i u z) v :=
  ((HolAt.const _).add (((b.hol_path o hv).fst.at_disc mem_disc_self).comp
    (f := fun u => (u,z)) (HolAt.id.pair (HolAt.const z)))).congr
      (eventually_of_mem (disc_mem_nhdsZ 0) fun _ d =>
        b.path_L o (by simpa using d.price.add hv))

theorem glued (hz : z ∈ Plate.band) (hv : Price 0 v) :
    Price s.fee (err b.F b.G v z) := by
  by_cases h : ∃ i, s.Tube i 8 z
  · obtain ⟨i,t⟩ := h
    let o : s.Old i 8 (Plate.zoom (z.2 0)⁻¹ z) := old_pin t
    have e : (fun u => b.F u z) =ᶠ[nhdsZ v] fun u => z.2 0 • b.L i u (pin z) :=
      eventually_of_mem (disc_mem_nhdsZ 0) fun _ d =>
        b.as_L hz t mem_disc_self (by simpa using d.price.add hv)
    rw [err, difZ_congr e, (b.hol_v (old_pin t) hv).difZ_const_smul,
      Plate.drift, dif_zoom (b.hol_Y o hv)
        (eventually_of_mem (disc_mem_nhdsZ _) fun _ d => b.as_Y hz t d hv),
      char_zoom (b.hol_L o hv)
        (eventually_of_mem (disc_mem_nhdsZ _) fun _ d => b.as_L hz t d hv) t.pos.ne',
      smul_eq_mul, ← mul_sub]
    simpa only [zero_add] using!
      ((Plate.mem_band.mp hz).price.apply 0).mul (b.error o hv)
  · have e : (fun u => b.F u z) = (fun _ => b.H z) := by
      funext u
      change b.H z + (b.route u z).1 = _
      rw [b.off h]
      exact add_zero _
    have g : b.G v =ᶠ[nhdsZ z] fun _ => 0 :=
      eventually_of_mem (disc_mem_nhdsZ _) fun _ d =>
        congrArg Prod.snd (b.off_near hz d h)
    rw [err, e, Plate.drift, difZ_congr g, difZ_const, difZ_const, sub_zero]
    exact Price.zero

theorem at_center {k} (hk : s.Fits k) (t : s.Tube i k z) :
    |s.ann.x (z.1 2) - s.center| ≤ 0.001 * s.center :=
  (b.hs.close_of_price hk t.pitch).trans (mul_le_mul_of_nonneg_right
    (by norm_num) b.hs.scene.center_pos.le)

theorem support (ne : b.route v z ≠ 0) :
    |s.ann.x (z.1 2) - s.center| ≤ 0.001 * s.center := by
  by_cases h : ∃ i, s.Tube i 8 z
  · obtain ⟨_,t⟩ := h
    exact b.at_center s.fit8 t
  · exact (ne (b.off h)).elim

theorem width : s.fare 14 ≤ s.width := by
  rw [Scene.width, ← s.m.agree (by decide)]
  exact show _ ≤ s.fare 40 by rtoll s

theorem journey : Route s.toScene b.t b.H (b.F 1) := by
  refine ⟨b.D,b.G,?_,?_,b.zero_D,rfl,fun _ hv _ hz => b.glued hz hv⟩
  · exact {
      conic := fun v _ z _ _ hr => congrArg Prod.fst (b.route_zoom v z hr)
      periodic := fun _ hv _ _ k hk => congrArg Prod.fst (b.periodic_route hv k hk)
      support := fun _ _ _ ne => b.support fun e => ne (congrArg Prod.fst e)
      hol := fun x hx => (b.hol_route x hx).fst.mono (disc_anti b.width)
      lifts := b.lifts_route.fst
      paid := fun _ hv _ hz => (b.price_route hz hv).fst
    }
  · exact {
      conic := fun v _ z _ _ hr => congrArg Prod.snd (b.route_zoom v z hr)
      periodic := fun _ hv _ _ k hk => congrArg Prod.snd (b.periodic_route hv k hk)
      support := fun _ _ _ ne => b.support fun e => ne (congrArg Prod.snd e)
      hol := fun x hx => (b.hol_route x hx).snd.mono (disc_anti b.width)
      lifts := b.lifts_route.snd
      paid := fun _ hv _ hz => (b.price_route hz hv).snd
    }

end Join

end World

/-!
## Final: Birth from the joined endpoint; Ray theory assembly

Record both the spatial seed germ and the canonical mixed chart germ, along
with ambient orbital profile and action code, in the format required by the
`Island` constructor of a gift. Then chain the station construction theorems
for the two uses: ordinary emission profiles (many stations) and a junction
(single tangent chamber; includes an outer normalization).
-/

section Final

namespace Join

variable {s : Tour} (b : Join s) {i : s.index} {z : Point} {v : K}

variable [FourierTheory]

open Island Island.Station
attribute [local irreducible] difZ Hol HolAt

def record (i : s.index) : Station where
  mask := mask 4 i
  seed := b.P i 1
  S := b.c.S i
  R := b.R i 1
  code := b.m.code i
  onSeed := {z | s.Old i 8 z}
  onS := {x | (i,x) ∈ b.c.paper}
  onR := {w | b.p.New i 5 w ∧ Price (s.gy 400) (b.p.R i w)}

theorem expanded {w} (h : w ∈ (b.record i).onR) : b.p.New i 9 w :=
  h.1.mono_new (by norm_num)

theorem joint : Joint s.index b.record where
  mask := b.lifts_mask s.fit4
  seed := b.lifts_B.snd.comp
    (LiftsOn.id.fst.pair ((LiftsOn.const 1).pair (LiftsOn.id.snd.pair (LiftsOn.const 0))))
    (fun _ d => b.good d Price.one)
  S := b.hc.lifts_S
  R := (((b.hp.lifts_R b.hs s.fit9).add b.hf.lifts).add
    (b.hm.step 1 Price.one).lifts).mono (fun _ d => b.expanded d)
  code := b.hm.lifts_code

theorem seed_bounds :
    Bounds (s.fare 20) (b.P i 1) {z | s.Old i 8 z} where
  wide x o := fun _ d => Old.stable o b.hs s.fit8 (d.price.mono (by rtoll s))
  hol x o := (b.hol_P o Price.one).mono (disc_anti (by rtoll s))
  price x o := (b.hc.run (b.dep (b.good o Price.one))).price.snd.mono (by rtoll s)

theorem S_bounds : Bounds (s.fare 20) (b.c.S i) (b.record i).onS where
  wide x h := by
    obtain ⟨y,o,d⟩ := h
    exact fun _ e => ⟨_,o,disc_subset d (disc_anti (by rtoll s) e)⟩
  hol x h := (b.hc.hol_S _ _ h).mono (disc_anti (by rtoll s))
  price x h := (b.hc.price_S _ _ h).mono (by rtoll s)

theorem aprons {w} (h : b.p.New i 9 w) :
    Price (s.gy 400) (b.p.R i w) ↔ Price (s.gy 400) (b.R i 1 w) := by
  have f := (b.hf.paid h).mono (show s.gy 400 ≤ _ by rtoll s)
  have d := ((b.hm.step _ Price.one).paid h).mono (show s.gy 400 ≤ _ by rtoll s)
  simp only [R, Motion.path, Pi.add_apply]
  exact ⟨fun p => (p.add f).add d, fun p => by simpa using (p.sub d).sub f⟩

theorem R_bounds : Bounds (s.fare 20) (b.R i 1) (b.record i).onR where
  wide x h := by
    intro y d
    have c := h.1.action_lip b.hs s.fit5 (by rtoll s) d.price
    have l : Price (s.gy 400) (b.p.R i y - b.p.R i x) :=
      (b.hp.lip_ham b.hs s.fit5 h.1.zone (by rtoll s) c).mono (by rtoll s)
    exact ⟨h.1.stable_new b.hp b.hs s.fit5 (d.price.mono (by rtoll s)),
      by simpa using l.add h.2⟩
  hol x h := (b.hol_R (b.expanded h) Price.one).mono (disc_anti (by rtoll s))
  price x h := ((b.aprons (b.expanded h)).mp h.2).mono (by rtoll s)

theorem onS_period {x} (hx : x ∈ (b.record i).onS) (u : K) (hu : Turn u) :
    ((x.1.1,x.1.2+u),x.2) ∈ (b.record i).onS := by
  let k : X4 := ![0,0,0,u]
  have dk : b.t.Deck k :=
    ⟨by change Turn (_*0); rw [mul_zero]; exact zeroTurn,
     by change Turn (_*0); rw [mul_zero]; exact zeroTurn,rfl,hu⟩
  obtain ⟨y,o,d⟩ := hx
  let t := ((y.1.1+k,y.1.2),y.2)
  refine ⟨t, ⟨o.1.shift b.hs s.fit8 k rfl hu,o.2⟩, ?_⟩
  let w := polar (b.c.pair i y)
  have eq : (b.c.go i t).2 = (b.c.go i y).2 :=
    (congrArg Prod.snd ((b.hc.run o).shift k rfl hu (b.hH.periodic _ o.1.ne k dk))).trans rfl
  have g : polar (b.c.pair i t) = ((w.1.1,w.1.2+u),w.2) := by
    rw [Chart.pair, eq]
    exact Prod.ext (Prod.ext (add_zero _) rfl) rfl
  change _ ∈ disc _ (polar (b.c.pair i t))
  rw [g]
  have c : High (s.fare 7) ((x.1.2+u)-(w.1.2+u)) := by
    rw [add_sub_add_right_eq_sub]; exact d.fst.snd
  exact (d.fst.fst.pair c).pair d.snd

theorem active (a : (b.record i).Active z) : s.Old i 4 z :=
  b.mask_ne s.fit4 a.1 a.2

theorem solves (a : (b.record i).Active z) :
    (b.record i).Solves (s.fare 20) (b.F 1) z := by
  have old := b.active a
  have o : s.Old i 8 z := old.mono (by norm_num)
  have g := b.good o Price.one
  have run := b.hc.run (b.dep g)
  have eq : (b.record i).destination z = b.B i (1,z,0) := run.dst
  have w := run.near old
  refine {
    price := ?_
    seed := o
    paper := b.paper o Price.one
    lands := ?_
    axial := ?_
    energy := ?_
    equation := b.test g
    inverse := ?_
    fence := ?_
  }
  · let r := b.hs.scene.regular
    have d : |z.1 2 - s.b.p₀| < s.b.wide := (o.toTube.heading b.hs s.fit8).band
    have p := (r.wide.val.of_abs_le (d.le.trans (le_abs_self _))).add
      (r.p₀.mono (by simp))
    rw [sub_add_cancel] at p
    exact (p.mono (by rtoll s)).pair ((o.price b.hs s.fit8).mono (by rtoll s))
  · rw [eq]
    exact ⟨w,(b.aprons (b.new g)).mpr (by rw [b.nil g]; exact Price.zero)⟩
  · have e := congrFun run.spat 0
    unfold Shell.spat at e
    rw [Fin.succ_zero_eq_one, dx_mixed _ _ (.inr rfl)] at e
    exact e.trans a.1
  · change _ = -(b.H z + (b.route 1 z).1)
    rw [b.agree o Price.one]
    exact run.time.trans (by simp only [path, ← sub_eq_add_neg, neg_sub])
  · intro y p
    obtain ⟨v,e,r⟩ := b.inverse o Price.one y
    exact ⟨v,(r p).mono (by rtoll s),e⟩
  · rw [eq]
    intro n
    by_contra ne
    have h := run.hard (b.hm.support_code w ne)
    exact n (b.mask_one s.fit4 a.1 h.toTube (by rtoll s))

theorem valid (i : s.index) : (b.record i).Valid (s.fare 20) s.η b.t (b.F 1) where
  mask := ⟨fun _ _ => Set.subset_univ _,
    fun x _ => (b.hol_mask s.fit4 x).mono (disc_anti (by rtoll s)),
    fun _ _ => mask_price.mono (by rtoll s)⟩
  seed := b.seed_bounds
  S := b.S_bounds
  R := b.R_bounds
  code := ⟨fun _ _ => Set.subset_univ _,
    fun x _ => (b.hm.hol_code i x).mono (disc_anti (by rtoll s)),
    fun x _ => (b.hm.price_code i x).mono (by rtoll s)⟩
  period_mask := b.period_mask s.fit4
  period_seed o k hk := ⟨Old.shift o b.hs s.fit8 k hk.pitch hk.circuit,
    (b.periodic o Price.one k hk).1⟩
  period_S h u hu := ⟨b.onS_period h u hu,b.hc.periodic_S i _ h u hu⟩
  period_R h k hk :=
    ⟨⟨h.1.shift k hk.pitch,by rw [Pilot.R_shift k hk.pitch]; exact h.2⟩,
      b.periodic_R Price.one (b.expanded h) k hk⟩
  orbit h u := ⟨h.1.act_new _,by rw [Station.spatial,Pilot.R,action_act h.1.ax_pos.ne']; exact h.2⟩
  conic h _ := b.conic_R Price.one (b.expanded h)
  license h := b.hm.license h.1 h.2
  solves := b.solves

theorem born : Island.Ready s.toScene b.t (b.F 1) (s.fare 20) s.η s.index b.record where
  cost := by rtoll s
  margin := by eprice [s.weight_pos]
  center_pos := b.hs.scene.center_pos
  center_price := b.hs.center_price.mono (by rtoll s)
  center_low := b.hs.center_low.mono (by rtoll s)
  freq_pos := b.hH.valid.freq_pos
  freq_price := b.hH.valid.freq_price.mono (by rtoll s)
  m_pos := b.hH.valid.m_pos
  m_price := b.hH.valid.m_price.mono (by eprice [s.weight_pos])
  m_int := b.hH.valid.m_int
  conic := b.journey.conic b.hH.conic
  short := by
    refine ⟨mon_pos _,?_⟩
    have h : High 0 s.η := (Price.mon _).high (by rtoll s)
    have l : Low 0 (1/10000000 : K) := by
      simpa using (Price.ofNat (n := 10000000)).inv (by norm_num)
    exact lt_of_le_of_lt (le_abs_self _) ((h.abs_lt l).trans_le (abs_of_pos (by norm_num)).le)
  joint := b.joint
  valid := b.valid
  location _ _ a := b.at_center s.fit4 (b.active a).toTube
  spaced i j x y ne ax ay := by
    have h := (b.hs.spaced ne).add
      (((b.active ax).pitch.sub (b.active ay).pitch).high (by rtoll s))
    rw [sub_sub_sub_comm,add_sub_cancel] at h
    exact h.mono (by rtoll s)
  cover x o ne h := by
    obtain ⟨i,t⟩ := b.cover o ne h
    exact ⟨i,t.pos,b.mask_one s.fit4 (pin_ax t.pos) (old_pin t).toTube (by rtoll s)⟩

variable [Rule] [BirthTheory] [LensTheory] [SpinTheory] [GapTheory]

theorem itinerary (s : Tour) (hs : s.Ready) :
    ∃ p : s.Pilot, p.Valid ∧
      ∀ g t H, s.Course g t H → s.Closed g → s.Marks p g t →
        ∃ H', Route s.toScene t H H' ∧ Gift s.toScene t H' := by
  obtain ⟨p,hp,entry⟩ := LensTheory.station s hs
  refine ⟨p,hp,?_⟩
  intro g t H course closed marks
  obtain ⟨f,c,hf,hc⟩ := entry g closed t H course
  obtain ⟨m,hm⟩ := SpinTheory.motion s hs p hp g closed t course.valid marks f hf
  let w : Join s := ⟨p,g,t,H,f,c,m,hs,hp,course,hf,hc,hm⟩
  exact ⟨_,w.journey,BirthTheory.gift _ _ _ _ _ _ _ w.born⟩

omit [Zoom] [Request] [Design] [Forecast]

theorem supplyEmission : EmissionTheory where
  normalize e valid := by
    have hs := Gap.AtEmission.ready valid
    obtain ⟨p,hp,n⟩ := itinerary e.tour hs
    refine ⟨p.A,⟨hp.lifts_A,hp.cross,hp.last⟩,?_⟩
    intro t H input
    obtain ⟨g,c,cl,marks⟩ := GapTheory.emission e valid hs p hp t H input
    exact n g t H c cl marks

theorem supplyJunction [OuterTheory] : JunctionTheory where
  normalize j book := by
    intro setup t H input
    have hs := Gap.AtJ.ready setup
    obtain ⟨p,hp,n⟩ := itinerary j.tour hs
    obtain ⟨δ,small,g,l,cl,marks⟩ := GapTheory.junction j setup book hs p hp t input.valid
    obtain ⟨L,route,c⟩ := OuterTheory.narrow j setup book hs δ small g l t H input
    obtain ⟨H',next,gift⟩ := n g t L c cl marks
    exact ⟨L,H',route,next,gift⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.J.Ray.Tour.Join.supplyEmission
  SmoothBranching.ADS.Ext.J.Ray.Tour.Join.supplyJunction

end Join

end Final

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Tour
