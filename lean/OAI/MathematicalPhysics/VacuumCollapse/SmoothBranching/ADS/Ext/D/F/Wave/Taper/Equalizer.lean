module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Taper.Lasting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.EchoSeance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveAirbag
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Spectral tuner, echo theater, and assembled stockroom

Cost projectors for the emitting wave tapes (ADS `demit`),
the spatial masks to be used on them, and some laws for carrying
material a short distance. This gathers the requirements for the
stockroom as `Caravan`: window geometry, chart and phase control
at envelope scale, and echo stability. Installs these from the
other results, in particular translating between Cartesian
support footprints and `Early` to apply the echo results.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Taper

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped XPay

section

open ZoomCalc T.Glide Pict
open scoped Matrix FastAdd
open scoped Classical ComplexConjugate
open Function

variable [Request] [Design] [Forecast] [Zoom]
variable (f : Gateway)

/-- Placement of small tape vocabulary up to its bar fits under
the choir's wall. -/
structure Dial : Prop where
  win : f.Won
  hall : f.road.Hall
  fit : bar f ≤ f.c.wall
  width {W} : Weft f (bar f) W → Foot (Taper.hall f) W → UniformZ f.c.F75 W

/-! ## Filtering at a point

The allowed payees used at any pocket point form a finite chamber.
However, many different pockets or clocks may share a point down
in spacetime. We filter without selecting any of these chambers;
indeed, evaluate by summing over all ticket holders, restricting
to a chamber only in the proofs.
-/

abbrev Gate (n : Interval f) (ℓ) :=
  f.road.Tickets ℓ ∧ f.road.pay.cost ℓ = n.val

def cut (n : Interval f) (u : Spool.Pair → KC) (ℓ : f.register.Label) : KC :=
  if Gate f n ℓ then f.road.chime u ℓ else 0

def single (n : Interval f) (u : Spool.Pair → KC) : KC := ∑ᶠ ℓ, cut f n u ℓ

def listen (n : Interval f) (u : Spool.Pair → KC) : Spool.Pair → KC :=
  fun x => single f n fun y => u (y+x)

abbrev Hum := f.road.Hums (V := KC) (bar f)

variable {f} {p : Spool.Place} {u : Spool.Pair → KC}
  {n : Interval f} {ℓ : f.register.Label}

theorem Gate.neg (g : Gate f n ℓ) : Gate f n (-ℓ) :=
  ⟨g.1.neg, (f.road.pay.cost_neg _).trans g.2⟩

theorem cut_hit (h : cut f n u ℓ ≠ 0) :
    Gate f n ℓ ∧ f.road.chime u ℓ ≠ 0 := by
  unfold cut at h
  split at h
  · exact ⟨‹_›, h⟩
  · contradiction

theorem single_zero (n : Interval f) : single f n (fun _ => 0) = 0 := by
  simp [single, cut]

namespace Dial

variable (d : Dial f) (hu : Hum f p u)
include d hu

theorem played (h : cut f n u ℓ ≠ 0) : f.road.Plays (bar f) p ℓ :=
  hu.plays d.win.keyed d.fit (cut_hit h).1.1 (cut_hit h).2

variable (n)

theorem among : support (cut f n u) ⊆ f.road.roll p :=
  fun _ h => (d.win.chamber p).mem_of (d.played hu h) d.fit

theorem finite : HasFiniteSupport (cut f n u) :=
  (Finset.finite_toSet _).subset (d.among n hu)

theorem read : single f n u = ∑ ℓ ∈ f.road.roll p, cut f n u ℓ :=
  finsum_eq_sum_of_support_subset _ (d.among n hu)

theorem chime_all (tk : f.road.Tickets ℓ) :
    ∑ n, cut f n u ℓ = f.road.chime u ℓ := by
  by_cases z : f.road.chime u ℓ = 0
  · simp [cut, z]
  let m : Interval f := ⟨_, Nat.lt_succ_of_le (hu.plays d.win.keyed d.fit tk z).cost⟩
  rw [Fintype.sum_eq_single m]
  · exact ite_eq_left (show Gate f m ℓ from ⟨tk, rfl⟩)
  · exact fun i h => ite_eq_right (fun g : Gate f i ℓ => h (Fin.ext g.2.symm))

theorem real (r : ∀ x, conj (u x) = u x) : conj (single f n u) = single f n u := by
  rw [single, map_finsum _ (d.finite n hu)]
  refine Eq.trans (finsum_congr ?_) (finsum_comp_equiv (Equiv.neg _))
  intro i
  change conj (cut f n u i) = cut f n u (-i)
  unfold cut
  by_cases g : Gate f n i
  · rw [ite_eq_left g, ite_eq_left g.neg]
    simpa only [r, neg_neg] using (Road.chime_conj (ℓ := -i) d.win.keyed u).symm
  · have b : ¬Gate f n (-i) := fun j => g (by simpa using j.neg)
    rw [ite_eq_right g, ite_eq_right b, map_zero]

variable [FourierTheory]

theorem all : ∑ n, single f n u = u 0 := by
  simp only [fun n => d.read n hu]
  rw [Finset.sum_comm, hu.expand_zero (d.win.chamber p) d.fit]
  exact Finset.sum_congr rfl fun _ i => d.chime_all hu ((d.win.chamber p).tickets i)

theorem listen_eq :
    listen f n u = fun x =>
      ∑ i ∈ f.road.roll p, waveZ (f.road.pairFreq i) x • cut f n u i := by
  funext x
  rw [listen, d.read n (hu.translate x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut
  split
  · exact hu.chime_translate d.win.keyed _
  · rw [smul_zero]

theorem listen_hum : Hum f p (listen f n u) := by
  rw [d.listen_eq n hu]
  exact Road.Hums.sum fun _ _ => Road.Hums.single d.win.keyed _ (d.played hu)

theorem listen_chime (tk : f.road.Tickets ℓ) :
    f.road.chime (listen f n u) ℓ =
      if f.road.pay.cost ℓ = n.val then f.road.chime u ℓ else 0 := by
  suffices f.road.chime (listen f n u) ℓ = cut f n u ℓ from this.trans (by simp [cut, Gate, tk])
  rw [d.listen_eq n hu, Road.chime_roll (d.win.chamber p) _ tk]
  split
  · rfl
  · next h => exact (by_contra fun z => h (d.among n hu z)).symm

end Dial

/-! ### Synchronizing filtered observations

A spacetime rotation may act nontrivially on the observed
components, but also mixes no tickets: the same cost cut is made
on each side, commuting with the linear operation on components.
-/

namespace Dial

variable (n) (d : Dial f)
variable {q : Spool.Place} {a b : Spool.Pair → KM}

def point (v : Spool.Pair → KM) : KM :=
  .of fun i j => single f n fun x => v x i j

include d

theorem point_eq
    (ha : ∀ i j, Hum f p fun x => a x i j)
    {s : Finset f.register.Label} (sub : f.road.roll p ⊆ s) :
    point n a = ∑ i ∈ s, if Gate f n i then f.road.chime a i else 0 := by
  apply Matrix.ext
  intro j k
  rw [point, Matrix.of_apply, single, Matrix.sum_apply, finsum_eq_sum_of_support_subset _
    ((d.among n (ha j k)).trans (Finset.coe_subset.mpr sub))]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut
  split
  · exact Road.chime_linear _ (Matrix.entryLinearMap KC KC j k) ..
  · rfl

theorem link
    (ha : ∀ i j, Hum f p fun x => a x i j)
    (hb : ∀ i j, Hum f q fun x => b x i j)
    (M : KM →ₗ[KC] KM) (e : ∀ x, a x = M (b x)) :
    point n a = M (point n b) := by
  rw [d.point_eq n ha (Finset.subset_union_left (s₂ := f.road.roll q)),
    d.point_eq n hb (Finset.subset_union_right (s₁ := f.road.roll p)), map_sum, funext e]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact Road.chime_linear ..
  · rw [map_zero]

end Dial

/-! ## Global filtering -/

variable (f)

def step (k : Keys) (x : Spool.Pair) : Keys :=
  pack (ctrl k) (headKey k + f.road.key.period * x.2) (sky k + Pi.single 1 (2*K.pi*x.1))

def loop (U : TLine) (i j : Fin 4) (k : Keys) (X : K4) : Spool.Pair → KC :=
  fun x => U (step f k x) X i j

def tune (U : TLine) (n : Interval f) : TLine :=
  fun k X => .of fun i j => single f n (loop f U i j k X)

variable {f} {U : TLine} {v : K4}

theorem step_zero (k) : step f k 0 = k := by
  simp [step, unpack]

theorem step_step (k x y) : step f (step f k x) y = step f k (y+x) := by
  rw [add_comm y]
  simp [step, pack, ctrl, headKey, mul_add, add_assoc, Pi.single_add]

theorem listen_loop (i j k X) :
    loop f (tune f U n) i j k X = listen f n (loop f U i j k X) := by
  funext x
  simp only [loop, tune, Matrix.of_apply, listen]
  congr 1
  funext y
  rw [loop, step_step]

namespace Dial
variable (n)
variable (d : Dial f) (h : Tunable f U)

include h

theorem hum (hv : v ∈ f.c.box) (k i j) :
    Hum f (f.c.place (sky k) v) (loop f U i j k (f.c.b.pocketChart v)) :=
  ((h.weft i j).hears _).loop hv _ _

theorem off {X} (hx : X ∉ Taper.hall f) (i j k) :
    loop f U i j k X = fun _ => 0 :=
  funext fun _ => by_contra fun s => hx (h.foot i j _ s)

theorem site (k X) : ∃ p, ∀ i j, Hum f p (loop f U i j k X) := by
  by_cases hx : X ∈ Taper.hall f
  · obtain ⟨_, hv, rfl⟩ := hx.2
    exact ⟨_, hum h hv k⟩
  exact ⟨0, fun i j => by rw [off h hx]; exact Road.Hums.zero⟩

theorem foot (i j) : Foot (Taper.hall f) (component (tune f U n) i j) := by
  intro k X s
  by_contra hx
  apply s
  change single f n (loop f U i j k X) = 0
  rw [off h hx, single_zero]

theorem quiet : QuietKeys (tune f U n) := by
  intro t t' θ θ' a
  funext X
  apply Matrix.ext
  intro i j
  refine congrArg (single f n) (funext fun x => ?_)
  rw [loop, loop, step, step]
  exact congrArg (fun v => v X i j) (h.quiet t t' _ _ _)

theorem symm : Symm (tune f U n) := by
  intro k X
  exact Matrix.ext fun i j => congrArg (single f n) (funext fun _ => (h.symm _ _).apply i j)

include d

theorem pair : Pair (tune f U n) (tune f U n) :=
  fun k X i j =>
    let ⟨_, b⟩ := site h k X
    d.real n (b i j) (fun _ => h.real _ _ _ _)

theorem action (c : Sky) (X Y : K4) (M : KM →ₗ[KC] KM)
    (act : ∀ r a, U (key r (c+a)) X = M (U (key r a) Y)) (r a) :
    tune f U n (key r (c+a)) X = M (tune f U n (key r a) Y) := by
  obtain ⟨_, hx⟩ := site h (key r (c+a)) X
  obtain ⟨_, hy⟩ := site h (key r a) Y
  refine d.link n (a := fun x => U (step f (key r (c+a)) x) X)
    (b := fun x => U (step f (key r a) x) Y) hx hy M ?_
  intro x
  simp only [step, pack, ctrl, headKey, pass_key, sky_key, add_assoc]
  exact act ..

theorem sync : Sync f.c.emit (tune f U n) where
  turn r a b := funext fun X => d.action n h _ _ _
    ((LinearMap.mulRight KC a.turn.mc).comp (LinearMap.mulLeft KC a.turn.mcᵀ))
    (fun _ _ => congrFun (h.sync.turn ..) X) r b
  beat hw r b := funext fun X => d.action n h _ _ _ .id
    (fun _ _ => congrFun (h.sync.beat hw ..) X) r b

variable [FourierTheory] (i j : Fin 4)

theorem sum : ∑ n, tune f U n = U := by
  funext k X
  obtain ⟨_, hx⟩ := site h k X
  apply Matrix.ext
  intro i j
  rw [Finset.sum_apply, Finset.sum_apply, Matrix.sum_apply]
  refine (d.all (hx i j)).trans ?_
  rw [loop, step_zero]

theorem tuned (tk : f.road.Tickets ℓ) (hv : v ∈ f.c.box) (t θ a) :
    note f (component (tune f U n) i j) ℓ v t θ a =
      if f.road.pay.cost ℓ = n.val then note f (component U i j) ℓ v t θ a else 0 := by
  change f.road.chime
    (loop f (tune f U n) i j (pack t θ a) (f.c.b.pocketChart v)) ℓ = _
  rw [listen_loop]
  exact d.listen_chime n (hum h hv ..) tk

theorem env (tk : f.road.Tickets ℓ) (t θ z) (hz : z.2 ∈ f.c.box) :
    f.road.env (Sweep.slice (component (tune f U n) i j) t) ℓ θ z =
      if f.road.pay.cost ℓ = n.val then
        f.road.env (Sweep.slice (component U i j) t) ℓ θ z else 0 := by
  have e := d.tuned n h i j tk hz t θ z.1
  unfold note at e
  rw [Road.env, e, Road.env]
  split <;> simp

theorem sings (t) : f.road.Sings (bar f) (Sweep.slice (component (tune f U n) i j) t) := by
  apply Road.Sings.of_loop
  · intro v hv θ a
    change Hum f _ (loop f (tune f U n) i j (pack t θ a) (f.c.b.pocketChart v))
    rw [listen_loop]
    exact d.listen_hum n (hum h hv (pack t θ a) i j)
  · intro ℓ v tk hv θ a
    by_cases e : f.road.pay.cost ℓ = n.val
    · exact ((h.weft i j).sings t |>.hol tk hv θ a).congr fun z hz =>
        ((d.env n h i j tk t θ z (d.hall.box hv hz)).trans (ite_eq_left e)).symm
    · exact (Hol.const 0).congr fun z hz =>
        ((d.env n h i j tk t θ z (d.hall.box hv hz)).trans (ite_eq_right e)).symm
  · intro ℓ v s tk hv hs θ a
    rw [d.env n h i j tk _ _ _ hv, d.env n h i j tk _ _ _ hv,
      ((h.weft i j).sings t).deck tk hv hs]

open ZoomCalc.LiftsOn renaming id → lid

theorem lift_chime : Lifts fun z : (Keys × K4) × f.register.Label =>
    f.road.chime (loop f U i j z.1.1 z.1.2) z.2 := by
  have l : Lifts fun z : (Keys × K4) × f.register.Label =>
      (ctrl z.1.1, z.2, headKey z.1.1, sky z.1.1, z.1.2) :=
    (lid.fst.fst.apply (Sum.inr 1)).pair (lid.snd.pair ((lid.fst.fst.apply (Sum.inr 0)).pair
      ((LiftsOn.pi (fun i => lid.fst.fst.apply (Sum.inl i))).pair lid.fst.snd)))
  exact l.post ((h.weft i j).proj_lifts d.win)

variable [GenericTheory]

theorem lifts : Lifts (component (tune f U n) i j) := by
  refine d.win.lift_sum (G := fun z : Keys × K4 => cut f n (loop f U i j z.1 z.2))
    ?_ ?_ (fun _ _ s => (cut_hit s).1.1)
  · refine ((lid.snd.label_cost d.win.pay).eq (LiftsOn.const n.val)).split ?_ ?_
    · refine ((d.lift_chime h i j).mono (Set.subset_univ _)).congr fun z hz => ?_
      exact (ite_eq_left (show Gate f n z.2 from ⟨hz.1.2, hz.2⟩)).symm
    · exact (LiftsOn.const 0).congr fun z hz => (ite_eq_right (fun g : Gate f n z.2 => hz.2 g.2)).symm
  · rintro ⟨k, X⟩
    obtain ⟨_, s⟩ := site h k X
    exact d.finite n (s i j)

theorem weft : Weft f (bar f) (component (tune f U n) i j) where
  lifts := d.lifts n h ..
  sings := d.sings n h i j
  ctrl _ _ a X := (Hol.const _).congr fun _ _ =>
    congrArg (fun v => v X i j) (quiet n h 0 _ 0 _ a)
  theta _ _ a X := (Hol.const _).congr fun _ _ =>
    congrArg (fun v => v X i j) (quiet n h 0 _ 0 _ a)

theorem channels : Channels f U (tune f U) where
  sum := d.sum h
  channel n := ⟨symm n h, d.pair n h, d.sync n h, quiet n h, fun i j => d.weft n h i j, foot n h⟩
  tuned n tk hv i j := d.tuned n h i j tk hv

omit h

theorem tuner : Tuner f where
  split g := ⟨_, d.channels g⟩
  width g := {
    lifts := LiftsOn.matrix fun i j => (g.weft i j).lifts
    hol := fun z _ e b i j => (d.width (g.weft i j) (g.foot i j)).hol z e b }
  price {V p} g hp := by
    intro k X i j
    by_cases hx : X ∈ Taper.hall f
    · obtain ⟨v, hv, rfl⟩ := hx.2
      let c := d.win.chamber (f.c.place (sky k) v)
      have e := ((g.weft i j).hears (ctrl k)).expand hv (headKey k) (sky k) c d.fit
      rw [← unpack k]
      exact (congrArg (Price p) e).mpr (Price.sum fun _ t => hp (c.tickets t) hv i j _ _ _)
    · rw [show V k X i j = 0 from by_contra fun n => hx (g.foot i j k n)]
      exact Price.zero

end Dial
end

/-! ## The geometry for filtering -/

section
open ZoomCalc T.Glide Pict
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]
variable (c : Chance) (f : Gateway)

def early (x : K) : Prop := Fuzzy x (2 * c.emit.width)

def late (x : K) : Prop := Fuzzy (-x) (0.3 * c.d.Ldiam)

def walk (x : K) : Prop := late c x ∧ early c x

abbrev sear := c.ω * 0.272

theorem width_exact : ExactPrice (sear c) c.emit.width :=
  c.emit.width_exact

variable {c f} {x y : K} {X u : K4}

omit [Request] [Design] [Forecast] in
theorem price_alley {a b x : K} {p : ℝ}
    (l : Fuzzy (-x) a) (r : Fuzzy x b) (s : Price p a) (t : Price p b) :
    Price p x :=
  (le_total 0 x).elim (fun h => r.price h t)
    (fun h => by simpa using (l.price (neg_nonneg.mpr h) s).neg)

theorem work_walk (h : c.emit.workX x) : walk c x := by
  obtain ⟨l, r⟩ := c.emit.workX_iff.mp h
  exact ⟨l, r.trans_right (by linarith only [c.emit.width_pos])⟩

theorem pool_walk : X ∈ pool f ↔ walk f.c (f.c.b.level X) :=
  and_congr_left fun _ => Frame.within_iff (mul_nonneg (by norm_num) f.c.L_pos.le)

theorem work_pool : f.c.emit.work ⊆ pool f :=
  fun _ h => pool_walk.mpr (work_walk h)

theorem late_exact (c : Chance) : ExactPrice (2*c.db) (0.3 * c.d.Ldiam) := by zprice [c.L_exact]
theorem early_exact (c : Chance) : ExactPrice (sear c) (2 * c.emit.width) := by zprice [width_exact c]

theorem walk_halo (h : walk c x) : c.halo x :=
  c.db_halo₂ (price_alley h.1 h.2 (late_exact c).1
    ((early_exact c).1.mono (by xpay c.y.pos [])))

theorem walk_step (h : walk c x) (d : High (sear c) (y-x)) : walk c y :=
  ⟨Fuzzy.perturb h.1 (late_exact c).2 (by
    rw [← neg_sub' y x]
    exact d.neg.mono (by xpay c.y.pos [])), Fuzzy.perturb h.2 (early_exact c).2 d⟩

/-! The portion of our walk visible through the window is in the box.
Use the tapered floor of that window for the estimate at negative depth. -/
section
variable (v : c.Valid)
include v

omit v in
theorem edge (h : u ∈ c.window) :
    Fuzzy (-(u 2)) (c.emit.base (u 3)) := by
  have e := Fuzzy.neg h.1
  rw [neg_mul, neg_neg] at e
  exact e

theorem window_band (h : u ∈ c.window) : u ∈ c.b.pocketBand :=
  v.halo_band (c.db_halo₂ (price_alley (edge h) h.2 ((c.emit.base_price v _).mono
    (show 2*c.db ≤ c.ω * 0.270 by xpay c.y.pos [])) (by zprice [c.L_exact])))

theorem window_chart (h : u ∈ c.window) : c.b.level (c.b.pocketChart u) = u 2 :=
  Door.level_chart v.regular (window_band v h)

theorem via_window (h : u ∈ c.window)
    (k : early c (c.b.level (c.b.pocketChart u))) : u ∈ c.box := by
  rw [window_chart v h] at k
  exact ⟨h, price_alley (edge h) k (c.emit.base_price v _) ((early_exact c).1.mono
    (by xpay c.y.pos []))⟩

theorem window_pos (e : early c (u 2)) (p : 0 ≤ u 2) : u ∈ c.box := by
  have b : 0 < 1e-6 * c.emitFloor (u 3) := c.emit.base_pos v _
  have r : 2 * c.emit.width ≤ 2 * c.d.Ldiam :=
    mul_le_mul_of_nonneg_left ((c.emit.width_le).trans
      (show 1e-10*c.d.Ldiam ≤ _ by linarith only [c.L_pos])) (by norm_num)

  have h : u ∈ c.window :=
    ⟨Fuzzy.of_le (by rw [neg_mul]; exact (neg_nonpos.mpr b.le).trans p), Fuzzy.trans_right e r⟩
  exact via_window v h (by rw [window_chart v h]; exact e)

theorem seat_box (h : walk c (c.b.level X)) (p : 0 ≤ c.b.level X) :
    X ∈ c.b.pocketChart '' c.box := by
  obtain ⟨u, b, rfl⟩ := Door.exists_pocket v.regular (v.halo_tube (walk_halo h))
  rw [Door.level_chart v.regular b] at h p
  exact ⟨_, window_pos v h.2 p, rfl⟩

end

/-! ### Zone, masks -/

theorem gate_inner (h : f.road.InHalf .gate x) : x < 0.06 * f.c.emit.width := by
  have lo : Low (sear f.c) (0.06 * f.c.emit.width) := by zprice [width_exact f.c]
  have hi {y} (k : High (sear f.c) y) : y < 0.06 * f.c.emit.width :=
    (le_abs_self y).trans_lt ((k.abs_lt lo).trans_eq
      (abs_of_pos (mul_pos (by norm_num) f.c.emit.width_pos)))
  have mid : High (sear f.c) f.center :=
    ((Price.mon (f.c.ω * 0.275))).high (by xpay f.c.y.pos [])
  rcases h with h|h
  · exact h.trans_lt (hi mid)
  · have d : Price (0.41 * f.c.ω) (x - f.center) := h
    exact hi (by simpa using (d.high (show sear f.c < _ by xpay f.c.y.pos [])).add mid)

theorem gate_zone (h : f.road.InHalf .gate x) : zone f x :=
  Fuzzy.of_le ((gate_inner h).le.trans (by linarith only [f.c.emit.width_pos]))

theorem outside (h : ¬zone f x) {ℓ} : f.road.Dorm ℓ x where
  mid g := (h (gate_zone g)).elim
  out q := (h (gate_zone q.gate)).elim

abbrev nudge (c : Chance) := 0.9 * c.ω

theorem nudge_adj (r : f.c.Room) (h : Price (nudge f.c) (x-y)) : Adj f x y :=
  have s : f.c.Radial f.center .regular x y :=
    h.sub_symm.mono ((r.normal_le ..).trans (by eprice [f.c.y.pos, r.2]))
  ⟨fun e => Fuzzy.perturb e (width_exact f.c).2 (h.high (by xpay f.c.y.pos [])),
    Road.Dorm.move r s, Road.Pays.move r s⟩

theorem seat_through (v : f.c.Valid) (hu : u ∈ f.c.box) (h : zone f (u 2)) :
    f.c.emit.seat (f.c.b.pocketChart u) = 1 := by
  have p : Low (2*f.c.db) (1.1e-5*f.c.d.Ldiam) := by zprice [f.c.L_exact]
  have a := (hu.2.high (by xpay f.c.y.pos [])).abs_lt p
  rw [abs_of_pos (mul_pos (by norm_num) f.c.L_pos), abs_lt] at a
  change f.c.emit.seatX (f.c.b.level _) = _
  rw [window_chart v hu.1]
  apply f.c.emit.seatX_one
  · rw [neg_mul]
    exact a.1.le
  · have upper := Fuzzy.coeff h f.c.emit.width_pos.le (show (1 : ℝ) < 6/5 by norm_num)
    rw [map_div₀, map_ofNat, map_ofNat] at upper
    exact upper.trans (by rw [show (6:K)/5 = 1.2 by norm_num]; exact f.c.emit.ranking.1)

variable (c)

def screen (m : K → K) : K4 → K := m ∘ c.b.level

structure Screen (m : K → K) : Prop where
  soft : UniformZ (sear c) m
  walk {x : K} : m x ≠ 0 → Taper.walk c x

section
variable [ElemTheory]

theorem seat_screen : Screen c c.emit.seatX where
  soft := c.emit.seatX_uniform
  walk {x} h := by
    obtain ⟨l, r⟩ := c.emit.seatX_range h
    change -1.9e-5*c.d.Ldiam < x at l
    change x < 1.9*c.emit.width at r
    exact ⟨Fuzzy.of_le (by linarith only [l, c.L_pos]),
      Fuzzy.of_le (by linarith only [r, c.emit.width_pos])⟩

theorem trim_screen : Screen c (1-c.emit.trimX) where
  soft := ⟨(LiftsOn.const _).sub c.emit.trimX_uniform.lifts,
    fun x => (Hol.const _).sub (c.emit.trimX_uniform.hol x)⟩
  walk h := work_walk (by_contra fun k => h (sub_eq_zero.mpr (c.emit.trimX_off k).symm))

theorem hook_screen : Screen c c.emit.hookX where
  soft := c.emit.hookX_uniform
  walk h := work_walk (by_contra fun k => h (c.emit.hookX_off k))

end

variable {c} {m : K → K}

theorem Screen.lifts (h : Screen c m) (v : c.Valid) :
    Lifts (mask (screen c m)) :=
  (LiftsOn.id.snd.post (h.soft.lifts.comp v.lifts_level (fun _ _ => trivial))).ofK

variable (f)

abbrev slateDisc (u : K4) (a : Sky) := (f.road.width .regular u).slab a u

def blanket (g : K4 → KC) : Sweep.Score := g ∘ Prod.snd

section
variable [FourierTheory] {f} (w : f.Won)
include w
open scoped Classical

theorem blanket_env {ℓ} (tk : f.road.Tickets ℓ) (g t θ) :
    f.road.env (Sweep.slice (blanket g) t) ℓ θ =
      if 0 = ℓ then fun z : Sky × K4 => g (f.c.b.pocketChart z.2) else 0 := by
  funext z
  have e : f.road.proj (Sweep.slice (blanket g) t) ℓ (f.road.point θ z.1 z.2) =
      if 0 = ℓ then g (f.c.b.pocketChart z.2) else 0 :=
    Road.chime_const w.keyed tk (g (f.c.b.pocketChart z.2))
  rw [Road.env, e]
  split
  · next h => rw [← h, Road.phase_zero, neg_zero, KC.phase_zero, one_mul]
  · rw [mul_zero]; rfl

theorem blanket_ok {g}
    (lift : Lifts (blanket g))
    (foot : ∀ ⦃X⦄, g X ≠ 0 → X ∈ pool f)
    (hol : ∀ ⦃u⦄, u ∈ f.c.box → ∀ a,
      Hol (fun z => g (f.c.b.pocketChart z.2)) (slateDisc f u a)) :
    Wet f 0 (blanket g) where
  lifts := lift
  ctrl _ _ _ X := Hol.const (g X)
  theta _ _ _ X := Hol.const (g X)
  sings _ := by
    apply Road.Sings.of_loop
    · exact fun u _ _ _ => Road.Hums.const w.keyed (g (f.c.b.pocketChart u))
    · intro _ _ tk hu θ a
      rw [blanket_env w tk]
      split
      · exact hol hu a
      · exact Hol.const _
    · intro _ _ _ tk _ _ _ _
      rw [blanket_env w tk]
      split <;> rfl
  band _ _ x := foot x

end

variable (b : House)

/-- The box charts give image holomorphy and width over a regular slab. -/
structure Cab : Prop where
  law : b.Lawful
  fit : f.c = b.c
  win : f.Won
  standing : f.road.Standing
  hall : f.road.Hall
  image {u' : K4} {a z} : u' ∈ f.c.box → z ∈ slateDisc f u' a →
    f.c.b.pocketChart z.2 ∈ disc b.track (f.c.b.pocketChart u')

variable {f b}

namespace Cab

variable (s : Cab f b)

include s

theorem valid : f.c.Valid := by rw [s.fit]; exact s.law.chance

theorem ground (hu : u ∈ f.c.box) : f.c.b.pocketChart u ∈ b.ground := by
  have p : b.track < f.c.ω * 0.270 := by
    rw [s.fit]
    xpay b.c.y.pos []
  have hp := hu.2.high p
  have e := window_chart s.valid hu.1
  rw [s.fit] at e ⊢
  change High b.track (b.c.b.level _)
  rw [e]
  exact hp

theorem ga (hu : u ∈ f.c.box) (a i j) :
    Hol (fun z => b.ga (f.c.b.pocketChart z.2) i j) (slateDisc f u a) :=
  fun _ h d =>
    ((s.law.ga_rate.hol _ (s.ground hu)).comp (s.standing.chart hu a)
      fun _ => s.image hu) h d i j

variable (k : Screen f.c m)
include k

abbrev film (f : Gateway) (m) := fun X => (screen f.c m X : KC)

omit s in
theorem foot (h : film f m X ≠ 0) : X ∈ pool f :=
  pool_walk.mpr (k.walk fun e => h ((congrArg (fun x : K => (x : KC)) e).trans (by simp)))

theorem hol (hu : u ∈ f.c.box) (a) :
    Hol (fun z => film f m (f.c.b.pocketChart z.2)) (slateDisc f u a) := by
  have r := s.valid.room
  have rate : sear f.c ≤ f.c.normalWidth f.center .regular (u 2) :=
    (show sear f.c ≤ f.c.loWidth by eprice [f.c.y.pos, r.1, r.2]).trans (r.normal_ge ..)
  have h : Hol (fun z => m (z.2 2)) (slateDisc f u a) :=
    (k.soft.hol (u 2)).comp (Hol.id.snd.apply 2) fun _ hz =>
      High.mono hz.2.2.2.1 (rate.trans (le_max_left ..))
  have h' : Hol (fun z => (m (z.2 2) : KC)) (slateDisc f u a) :=
    fun _ e d => (h e d).ofK
  refine h'.congr fun z hz => ?_
  exact congrArg (fun x => (m x : KC)) (window_chart s.valid (s.hall.box hu hz).1).symm

variable [FourierTheory]

theorem mask : Wet f 0 (mask (screen f.c m)) :=
  blanket_ok s.win (g := film f m) (k.lifts s.valid) (fun _ => foot k) (fun _ => s.hol k)

theorem curtain (g : b.Shade (screen f.c m)) : Curtain b f (screen f.c m) where
  mask := s.mask k
  anchor i j := by
    refine blanket_ok s.win (g := fun X => film f m X * b.ga X i j) ?_
      (fun _ h => foot k (left_ne_zero_of_mul h))
      (fun _ hu a => (s.hol k hu a).mul (s.ga hu a i j))
    have w : Width b.c.F75 (0 : TLine) := ⟨LiftsOn.const 0, fun _ => Hol.const 0⟩
    have h := (s.law.blend_width w g).lifts
    refine ((h.linear ((Matrix.entryLinearMap KC KC i j).restrictScalars K))).congr fun z _ => ?_
    change b.blend (screen f.c m) 0 z.1 z.2 i j = film f m z.2 * b.ga z.2 i j
    rw [House.blend, Pi.zero_apply, Pi.zero_apply, zero_add, sub_zero,
      Matrix.smul_apply, Algebra.smul_def]
    rfl

omit k

omit [FourierTheory] in
theorem seat : seat b = f.c.emit.seat := by rw [s.fit]; rfl
omit [FourierTheory] in
theorem trim : trim b = f.c.emit.trim := by rw [s.fit]; rfl

omit [FourierTheory] in
theorem insert_est (h : Insert b X) :
    f.c.emit.seat X ≠ 0 ∧ 0.06 * f.c.emit.width < f.c.b.level X := by
  unfold Insert at h
  rw [s.seat, s.trim] at h
  exact ⟨h.1, f.c.emit.seat_trim_lower h.1 h.2⟩

theorem masks [ElemTheory] : Masks b f where
  seat_ok := by
    rw [s.seat]
    refine s.curtain (seat_screen f.c) ?_
    rw [s.fit]; exact s.law.seat_shade .emit
  trim_ok := by
    rw [s.trim]
    refine s.curtain (trim_screen f.c) ?_
    rw [s.fit]; exact s.law.trim_shade .emit
  hook_ok := by
    rw [show hook b = f.c.emit.hook by rw [s.fit]; rfl]
    exact s.mask (hook_screen f.c)
  seated hu z := by rw [s.seat]; exact seat_through s.valid hu z
  hall h := by
    obtain ⟨e, p⟩ := s.insert_est h
    have w := (seat_screen f.c).walk e
    exact ⟨pool_walk.mpr w, seat_box s.valid w
      ((mul_pos (by norm_num) f.c.emit.width_pos).trans p).le⟩
  open_wire hu h := by
    have p := (s.insert_est h).2
    rw [window_chart s.valid hu.1] at p
    exact ⟨fun g => p.asymm (gate_inner g), fun q => p.asymm (gate_inner q.gate)⟩

end Cab

end

/-! ## Handling small translations

We must translate the Cartesian material by any sufficiently small
amount and keep its budget. The acoustic reading after translation is
made by threading the translated pocket through the chart; a holomorphic
change-of-phase certificate along each slab suffices (only demanded
for active labels). Nontrivial phase changes need not be paid at all
on the belt: proximity itself hands on the label fees, while the
phases preserve silence.
-/

section
open ZoomCalc T.Glide Pict
open scoped Matrix FastAdd

variable [Request] [Design] [Forecast] [Zoom]
variable (f : Gateway)

abbrev chart := f.c.b.pocketChart
abbrev pocket := chart f '' f.c.box

theorem self {u a} : (a, u) ∈ slateDisc f u a :=
  ⟨mem_disc_self, mem_disc_self, mem_disc_self, mem_disc_self, mem_disc_self⟩

def ratio (ℓ) (a : Sky) (u v : K4) :=
  KC.phase (f.road.phase ℓ a v - f.road.phase ℓ a u)

structure Drift (h u v : K4) : Prop where
  chart : chart f v = chart f u + h
  near : Price (nudge f.c) (v-u)

structure Trip (h u : K4) (a : Sky) (T : Sky × K4 → K4) : Prop where
  hol : Hol T (slateDisc f u a)
  maps {z} : z ∈ slateDisc f u a → (z.1, T z) ∈ slateDisc f u a
  drift {z} : z ∈ slateDisc f u a → Drift f h z.2 (T z)
  phase {n ℓ} : n ≤ f.c.wall → f.road.Active n ℓ a u →
    Hol (fun z => ratio f ℓ z.1 z.2 (T z)) (slateDisc f u a)

def Travel (h : K4) : Prop :=
  ∀ u ∈ f.c.box, ∀ a, ∃ T, Trip f h u a T

variable {f}

section
variable {n : ℕ} {h u v : K4} {U : Sweep.Score}

namespace Drift

variable (d : Drift f h u v) (U)
include d

theorem loop (t θ a) :
    f.road.loop (Sweep.slice (shift h U) t) θ a u =
      f.road.loop (Sweep.slice U t) θ a v := by
  funext x
  exact congrArg (fun X => U (step f (pack t θ a) x, X)) d.chart.symm

theorem proj (t ℓ θ a) :
    f.road.proj (Sweep.slice (shift h U) t) ℓ (f.road.point θ a u) =
      f.road.proj (Sweep.slice U t) ℓ (f.road.point θ a v) := by
  rw [Road.proj_point, Road.proj_point, d.loop]

theorem env (t ℓ θ a) :
    f.road.env (Sweep.slice (shift h U) t) ℓ θ (a, u) =
      ratio f ℓ a u v * f.road.env (Sweep.slice U t) ℓ θ (a, v) := by
  simp only [Road.env, d.proj, ratio, ← mul_assoc, ← KC.phase_add]
  rw [sub_add_eq_add_sub, add_neg_cancel, zero_sub]

end Drift

variable {B : Set K4}

theorem belt_pocket (vf : f.c.Valid) (b : Belt f B) : B ⊆ pocket f := by
  intro X hx
  obtain ⟨v, hv, rfl⟩ := Door.exists_pocket vf.regular (vf.halo_tube
    (walk_halo (work_walk (b.work hx))))
  exact ⟨_, (b.box hv hx).1, rfl⟩

namespace Travel
variable (r : Travel f h) (s : f.road.Hall) (vf : f.c.Valid)
include r s

theorem drift (hu : u ∈ f.c.box) : ∃ v ∈ f.c.box, Drift f h u v := by
  obtain ⟨_, t⟩ := r u hu 0
  exact ⟨_, s.box hu (t.maps (self f)), t.drift (self f)⟩

include vf

theorem heard {ℓ y} (e : Hear f (shift h U) ℓ y) : ∃ x, Adj f x y ∧ Hear f U ℓ x := by
  obtain ⟨tk, _, hu, rfl, _, _, _, hit⟩ := e
  obtain ⟨_, hv, d⟩ := r.drift s hu
  rw [d.proj] at hit
  exact ⟨_, nudge_adj vf.room (price_pi_iff.mp d.near 2), tk, _, hv, rfl, _, _, _, hit⟩

theorem belt (b : Belt f B) {X} (hx : X ∈ B) : X+h ∈ B := by
  obtain ⟨_, hu, rfl⟩ := belt_pocket vf b hx
  obtain ⟨_, hv, d⟩ := r.drift s hu
  rw [← d.chart]
  exact b.stable hu hv d.near hx

theorem armor (w : Travel f (-h)) : Armor f (shift h) where
  heard _ _ _ _ := r.heard s vf
  garb _ _ _ b g := {
    patch := fun k X e => by
      have x : X+h ∈ _ := g.patch k e
      simpa using w.belt s vf b x
    tight := fun a => (r.heard s vf a).elim fun _ k => g.tight k.2 }

omit vf in
theorem weft (k : f.road.Keyed) (hn : n ≤ f.c.wall) (w : Weft f n U) :
    Weft f n (shift h U) where
  lifts := (LiftsOn.id.fst.pair (LiftsOn.id.snd.add (LiftsOn.const h))).post w.lifts
  ctrl _ _ _ X := w.ctrl _ _ _ (X+h)
  theta _ _ _ X := w.theta _ _ _ (X+h)
  sings t := by
    apply Road.Sings.of_loop
    · intro u hu θ a
      obtain ⟨_, e⟩ := r u hu a
      rw [(e.drift (self f)).loop]
      exact ((w.hears t).envelopes s hu hn θ a).hums _ (e.maps (self f))
    · intro ℓ u tk hu θ a
      obtain ⟨T, e⟩ := r u hu a
      by_cases p : f.road.Active n ℓ a u
      · exact ((e.phase hn p).mul
          (((w.sings t).hol tk hu θ a).comp (Hol.id.fst.pair e.hol) (fun _ => e.maps))).congr
          fun _ hz => ((e.drift hz).env ..).symm
      refine (Hol.const 0).congr ?_
      rintro ⟨b, v⟩ hz
      have q := mt ((((w.hears t).envelopes s hu hn θ a).hums _ (e.maps hz)).plays k hn tk) p
      rw [Road.env, (e.drift hz).proj, Road.proj_point, not_not.mp q, mul_zero]
    · intro ℓ u b tk hu j θ a
      obtain ⟨_, hv, d⟩ := r.drift s hu
      rw [d.env, d.env, (w.sings t).deck tk hv j,
        ratio, Road.phase_shift, Road.phase_shift, add_sub_add_right_eq_sub]
      rfl

theorem wet (k : f.road.Keyed) (p : Price (nudge f.c) h)
    (hn : n ≤ f.c.wall) (w : Wet f n U) :
    Wet f n (shift h U) where
  toWeft := r.weft s k hn w.toWeft
  band i X e := by
    have x : X+h ∈ pool f := w.band i e
    refine pool_walk.mpr (walk_step (pool_walk.mp x) (Door.high_level vf.regular ?_))
    rw [sub_add_cancel_left]
    exact p.neg.high (by xpay f.c.y.pos [])

end Travel
end

/-! ## Caravan

The rest of the stockroom assembly needs

* planetary inputs (`Cab`, back, width, travel; these are
  independent of the incoming material),
* echo laws.

Only the comparisons and width conversion remain here.
-/

variable (b : House) (a : Fan.Ash b.active)

variable (f) in
structure Caravan : Prop extends Cab f b where
  equipped : Equipped b a
  matchup : Compatible b a f
  rear {n U u} : Weft f n U → n ≤ f.c.wall → u ∈ f.c.box → ∀ t θ (z : Sky),
    Hol (fun v : K => U (pack t θ (z + Pi.single 2 v), chart f u)) (disc f.c.η 0)
  wide {n U} : Weft f n U → n ≤ f.c.wall → Foot (pocket f) U → UniformZ f.c.F75 U
  travel : ∃ r, ∀ ⦃h⦄, Price r h → Travel f h
  echo {E n U} : E ∈ b.active.air.move → n ≤ f.c.wall → Wet f n U → Wet f n (move E U)
  armor {E} : E ∈ b.active.air.move → Armor f (move E)

variable {b a}

namespace Caravan

variable (d : Caravan f b a)
include d
variable {u : K4} {n : ℕ} {U : Sweep.Score}

theorem eta (x) : f.c.η ≤ f.c.yWidth f.center x :=
  le_trans (by eprice [f.c.y.pos, d.valid.room.1, d.valid.room.2]) (f.c.yCore_le ..)

theorem arrival : Arrival f where
  win := d.win
  box hu v h := d.hall.box (a := 0) (z := (0, v)) hu ⟨mem_disc_self, h⟩
  slab _ _ _ h := ⟨h.1, h.2.1, h.2.2.1,
    High.mono h.2.2.2.1 (le_max_right ..), High.mono h.2.2.2.2 (d.eta _)⟩
  time := d.valid.time.elim fun _ t => t.inherited_pos.ne'
  height := by apply (Nat.cast_le (α := ℝ)).mp; xpay []

theorem blind (hu : u ∈ f.c.window) (miss : u ∉ f.c.box) (w : Wet f n U) (k) :
    U (k, chart f u) = 0 :=
  by_contra fun h => miss (via_window d.valid hu (w.band k h).2)

theorem loft (hn : n ≤ f.c.wall) (w : Wet f n U) : Loft f U where
  off hu m _ _ _ _ := (d.blind hu m w _).trans (d.blind hu m w _).symm
  back t θ u hu z := by
    by_cases v : u ∈ f.c.box
    · exact d.rear w.toWeft hn v t θ z
    exact (Hol.const 0).congr fun _ _ => (d.blind hu v w _).symm

theorem dial : Dial f :=
  have fee : bar f ≤ f.c.wall := by apply (Nat.cast_le (α := ℝ)).mp; xpay []
  ⟨d.win, d.hall, fee, fun w g => d.wide w fee fun k _ e => (g k e).2⟩

variable [FourierTheory] [ElemTheory]

theorem dock : Dock b a f where
  toArrival := d.arrival
  dusk := d.equipped.toDusk
  matchups := d.matchup
  net := d.standing
  tollpos := by apply (Nat.cast_pos (α := ℝ)).mp; xpay []
  room := by rw [d.fit]; apply (Nat.cast_le (α := ℝ)).mp; xpay []
  loft := d.loft
  mul l v w := v.mul w d.valid d.win d.hall l
  echo := d.echo
  tiny := by
    obtain ⟨r, t⟩ := d.travel
    exact ⟨max r (nudge f.c), fun hn w _ p =>
      (t (p.mono (le_max_left ..))).wet d.hall d.valid d.win.keyed
        (p.mono (le_max_right ..)) hn w⟩

theorem mint : Mint b a f where
  toDock := d.dock
  protect := d.armor
  shift := by
    obtain ⟨r, t⟩ := d.travel
    exact ⟨r, fun p => (t p).armor d.hall d.valid (t p.neg)⟩
  wide belt l w := by
    rw [← d.fit]
    exact d.wide w.toWeft l fun k => (w.belt k).trans (belt_pocket d.valid belt)
  work := work_pool
  outside h := Taper.outside h
  factors := by
    rintro _ _ _ _ _ _ l w k ⟨tk, _, hu, rfl, t, _, _, hit⟩
    obtain ⟨_, _, i, j, e, a, b⟩ :=
      (w.hears t).of_proj_mul_ne (k.hears t) l (d.win.chamber _) hu tk hit
    exact ⟨_, _, _, _, e.symm, i, j,
      ⟨i.toAllowed.mono ((Nat.le_add_right ..).trans l), _, hu, rfl, _, _, _, a⟩,
      ⟨j.toAllowed.mono ((Nat.le_add_left ..).trans l), _, hu, rfl, _, _, _, b⟩⟩

variable [GenericTheory]

theorem showhouse : Showing b a f :=
  have c : b.blank.cap = b.z.year.depth := (d.law.mint .emit).cap
  { toMint := d.mint
    equipped := d.equipped
    positive := by
      rw [c]
      show 0 < _
      apply (Nat.cast_pos (α := ℝ)).mp
      xpay []
    ceiling := by apply (Nat.cast_le (α := ℝ)).mp; xpay []
    size := by
      intro i h
      rw [c] at h
      refine (Nat.mul_le_mul_right _ h).trans ?_
      rw [d.fit]
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_mul]
      xpay [d.law.pages]
    masks := d.masks
    tuner := d.dial.tuner }

end Caravan
end

section

open ZoomCalc T.Glide Pict
open scoped Matrix FastAdd
open Clip Geo.Echo

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {u : K4}

/-! ## Tiny Cartesian translations lifted through a slab -/
section
variable (w : f.Usable) {z : Sky × K4} {a : Sky}
include w

theorem pocket_small (hz : z ∈ slateDisc f u a) :
    z.2 ∈ disc (2*f.c.η) u :=
  w.valid.cart_disc f.center .regular u hz.2

variable [ArcTheory]

theorem chart_small {b : House} (e : f.c = b.c) (hu : u ∈ f.c.box)
    (hz : z ∈ slateDisc f u a) :
    chart f z.2 ∈ disc b.track (chart f u) :=
  ((Geo.Spring.chart w.valid.regular).high_diff (w.valid.box_pocket hu)
    (pocket_small w hz) (by xpay f.c.y.pos [])).mono (by rw [e]; xpay b.c.y.pos [])

def tripMap (f : Gateway) (h : K4) (z : Sky × K4) := Geo.Spring.patch f.c.b (z.2, h)
abbrev thread (c : Chance) := c.f * ADS.c 72

variable {h : K4} (ph : High (thread f.c) h) (hu : u ∈ f.c.box)
include ph hu

theorem thread_hol : Hol (tripMap f h) (slateDisc f u a) := by
  refine ((Geo.Spring.patch_rate w.valid.regular).hol (u, 0)
    ⟨w.valid.box_pocket hu, rfl⟩).comp (Hol.id.snd.pair (Hol.const h)) ?_
  intro z hz
  exact (High.mono (pocket_small w hz) (by xpay f.c.y.pos [])).pair
    (show High _ (h-0) by rw [sub_zero]; exact ph.mono (by xpay f.c.y.pos []))

variable [ElemTheory]

theorem thread_tiny (hz : z ∈ slateDisc f u a) :
    Drift f h z.2 (tripMap f h z) ∧ (z.1, tripMap f h z) ∈ disc f.c.rim z := by
  have b := w.hall.box hu hz
  obtain ⟨_, e, p⟩ := Geo.Spring.patch_lifts w.valid.regular
    (b.2.high (by xpay f.c.y.pos [])) ph (by xpay f.c.y.pos [])
  exact ⟨⟨e, p.price.mono (by xpay f.c.y.pos [])⟩,
    High.pair mem_disc_self (p.mono (by xpay f.c.y.pos []))⟩

theorem trip : Trip f h u a (tripMap f h) where
  hol := thread_hol w ph hu
  phase hn ha := w.phase_ratio (T := fun z => (z.1, tripMap f h z)) hu hn ha
    (Hol.id.fst.pair (thread_hol w ph hu))
    (fun _ hz => (thread_tiny w ph hu hz).2)
  drift hz := (thread_tiny w ph hu hz).1
  maps hz := w.slab_rim hu hz (thread_tiny w ph hu hz).2

omit ph hu

theorem travel : ∃ r, ∀ ⦃h⦄, Price r h → Travel f h :=
  ⟨thread f.c + 1, fun _ p _ hu _ => ⟨_, trip w (p.high (lt_add_one _)) hu⟩⟩

end

/-! ## Echo theater

We translate between Cartesian footprints and `Early`. `Seance`
is expressed on individual songs; we let it act on joint scores,
which also allows us to use the ambient theater's lifting laws.
-/

variable {U : Sweep.Score} {E : mover} {X : K4} {n : ℕ} {s : Slip}

abbrev arena (f : Gateway) (s : Slip) := Atrium f.c.b s

structure Theater (f : Gateway) (s : Slip) (E : mover) : Prop where
  fit : f.Usable
  echo : HearsEcho f s E
  shutter : Shutter f.c.b s E
  lift {U : Sweep.Score} : Lifts U → Lifts (move E U)
  room (X : K4) : X ∈ arena f s ↔ InRange s (f.c.b.level X)
  test (x) : InRange s x ↔ late f.c x ∧ Fuzzy x (2*f.c.d.Ldiam)
  band {u : K4} : InRange s (u 2) → u ∈ f.c.b.pocketBand

variable {b : House}

theorem step_echo (v : b.Lawful) : Step b.c b.z :=
  ⟨b.y.dialPrices_step b.z v.age_ne v.old_page v.old v.fee, v.fee, v.old_page⟩

theorem theater [Seance] (v : b.Lawful) (e : f.c = b.c) (w : f.Usable)
    (g : E ∈ b.active.air.move) : Theater f b.z E where
  fit := w
  echo := Seance.echo w (by rw [e]; exact step_echo v)
    (by rw [e]; exact (v.arcade.move g).imp id And.right)
  shutter := by rw [e]; exact v.arcade.shutter g
  lift {U} h := by
    have c := v.valid.active.clear (lens_mild (τ := Fin 2))
    exact (c.2 E g).good (f := fun _ => U) (fun _ => h) ()
  room X := by rw [arena, e]; exact v.atrium_iff X
  test x := by rw [e]; exact v.inRange_iff x
  band h := by
    rw [e]
    exact v.chance.halo_band (b.c.db_halo₂ (v.inRange_price h))

def spectator : K → Sky → Sky := fun _ a => a

omit [Request] [Design] [Forecast] in
theorem lift_root (h : Lifts U) (k : Keys) : Lifts fun X => U (k, X) :=
  ((LiftsOn.const k).pair LiftsOn.id).post h

omit [Request] [Design] [Forecast] in
theorem packed_hit {k} (h : move E U (k, X) ≠ 0) :
    xfer E spectator (Sweep.slice U (ctrl k)) (headKey k, sky k, X) ≠ 0 := by
  rw [← unpack k] at h
  exact h

namespace Theater

variable (d : Theater f s E)
include d

theorem pool_room : pool f ⊆ arena f s := by
  intro X hx
  obtain ⟨l, r⟩ := pool_walk.mp hx
  rw [d.room, d.test]
  refine ⟨l, Fuzzy.trans_right r (mul_le_mul_of_nonneg_left
    (f.c.emit.width_le.trans ?_) (by norm_num))⟩
  exact mul_le_of_le_one_left f.c.L_pos.le (by norm_num)

theorem stage (hu : InRange s (u 2)) :
    chart f u ∈ pool f ↔ early f.c (u 2) := by
  rw [pool_walk, chart, Door.level_chart d.fit.valid.regular (d.band hu)]
  exact and_iff_right ((d.test _).mp hu).1

theorem arrived (p : Foot (pool f) U) (t) : Early f.c s (Sweep.slice U t) :=
  fun _ _ _ h k => (d.stage h).mp (p _ k)

theorem hit (w : Lifts U) (p : Foot (pool f) U) :
    Foot (arena f s) (move E U) :=
  fun k => d.shutter (sky k) _ (lift_root w k) ((p k).trans d.pool_room)

section
variable (w : Wet f n U)
include w

theorem footprint : Foot (pool f) (move E U) := by
  intro k X hx
  obtain ⟨u, hu, rfl⟩ := d.hit w.lifts w.band k hx
  exact (d.stage hu).mpr (d.echo.early (w.hears _).lifts (d.arrived w.band _)
    spectator hu (packed_hit hx))

theorem passive {D : Set K} (k : K → Keys) (X : K4)
    (h : ∀ Y, Hol (fun t => U (k t, Y)) D) :
    Hol (fun t => move E U (k t, X)) D := by
  by_cases a : X ∈ arena f s
  · exact fun x b c => d.echo.passive (g := fun t Y => U (k (x t), Y))
      (fun _ _ => lift_root w.lifts _) (fun Y _ => h Y b c) a (fun t => sky (k (x t)))
  exact (Hol.const 0).congr fun _ _ =>
    (by_contra fun e => a (d.hit w.lifts w.band _ e)).symm

theorem wet (hn : n ≤ f.c.wall) : Wet f n (move E U) where
  lifts := d.lift w.lifts
  sings t := d.echo.fresh hn (w.hears t).lifts (w.sings t) (d.arrived w.band t) spectator
  band := d.footprint w
  ctrl t θ a X := d.passive w _ X (w.ctrl t θ a)
  theta t θ a X := d.passive w _ X (w.theta t θ a)

end

/-! Belt-local hard material, and armor -/

theorem adj {v} (j : Jump f.c s u v) : Adj f (v 2) (u 2) := by
  apply nudge_adj d.fit.valid.room
  rcases j with l | r
  · exact price_pi_iff.mp l.1 2
  · rw [r.1, sub_self]; exact Price.zero

variable {B : Set K4}

theorem sheath (b : Belt f B) (g : Garb f B U) (t) :
    Sheath f s (Sweep.slice U t) where
  tight _ hu θ a := by
    by_contra h
    exact g.tight ⟨.zero _, _, hu, rfl, t, θ, a, h⟩
  inside hu h := b.box (d.band hu) (g.patch _ h)

section

variable (hn : n ≤ f.c.wall) (w : Weft f n U)
include hn w

theorem garb (b : Belt f B) (g : Garb f B U) : Garb f B (move E U) := by
  have l (t) := d.echo.sheath hn (w.hears t).lifts (w.sings t) (d.sheath b g t) spectator
  refine ⟨?_, ?_⟩
  · have p : Foot (pool f) U := fun k => (g.patch k).trans (b.work.trans work_pool)
    intro k X hx
    obtain ⟨u, hu, rfl⟩ := d.hit w.lifts p k hx
    have box := ((l _).inside hu (packed_hit hx)).1
    obtain ⟨v, hv, r, h⟩ := d.echo.tight_step hn (w.hears _).lifts (w.sings _)
      (d.sheath b g _) hu (packed_hit hx)
    exact b.stable hv box r.sub_symm (g.patch _ h)
  · rintro _ ⟨-, _, hu, -, t, _, _, k⟩
    exact k ((l t).tight hu ..)

theorem heard (m : Weft f n (move E U)) {ℓ y} (ne : ℓ ≠ 0)
    (h : Hear f (move E U) ℓ y) :
    ∃ x, Adj f x y ∧ Hear f U ℓ x := by
  obtain ⟨tk, u, hu, rfl, t, θ, a, hit⟩ := h
  obtain ⟨_, hv, j, k⟩ := d.echo.armor (b := spectator) hn (w.hears t).lifts
    (m.sings t) (θ := θ) (a := a) ne tk hu hit
  exact ⟨_, d.adj j, tk, _, hv, rfl, t, θ, a, k⟩

end

theorem armor : Armor f (move E) :=
  ⟨fun h w m => d.heard h w m, fun hn w _ => d.garb hn w⟩

end Theater

/-! ## Supplying the stockroom -/

variable [FourierTheory] [ElemTheory] [ArcTheory] [Seance]

theorem caravan {a : Fan.Ash b.active} (g : Equipped b a) (c : Compatible b a f)
    (w : f.Usable) : Caravan f b a where
  law := g.lawful
  fit := c.chance
  win := w.won
  standing := w.standing
  hall := w.hall
  image := chart_small w c.chance
  equipped := g
  matchup := c
  rear h hn hu t θ z := w.back_box (h.hears t) hu hn θ z
  wide h := h.wide w
  travel := travel w
  echo m hn h := (theater g.lawful c.chance w m).wet h hn
  armor m := (theater g.lawful c.chance w m).armor

public theorem stockroom [GenericTheory] [IntegrationTheory] [HullTheory] [RawTheory] :
    Stockroom where
  stock g c w := (caravan g c w).showhouse.stock
  wardrobe g c w := (caravan g c w).mint.wardrobe

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Wave.Taper.stockroom

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Taper
