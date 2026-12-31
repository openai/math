module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling.CollarWind

/-!
# The relay as a panel operation

Extract a calculus of the reading and the completed load from
their tile estimates. This treats impulse and patch simultaneously,
along with the inactive case. In particular:

* linearity in the driving data by analytic growth;
* stability in state by amplification;
* linearization in state and chain rule;
* congruence for agreement on the closed annulus;
* gradient identity, reciprocity, and temporal packets.

This yields the `Feedback` and `RelayTheory` providers.

Here `Station` specifies an allowed state family for a profile,
`Drive` a family of allowed inputs (signal and defect).
`Mount`, `Feed` for constant families. Both the unvaried
reading and point samples of the load instantiate `Viewer`, an
operator between such families and tile cells; the two thus
share their analytic calculus. Instance `feedback` finally takes
the two axes of the load input separately.

Compare ADS (qscreen, iprice and qpre), including the price choices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext Filter
open scoped Matrix

variable [Request] [Design] [Block] [AxK.Theory]

abbrev Input := Signal × Defect

def signal : Signal →ₗ[K] Input := LinearMap.inl ..
def repair : Defect →ₗ[K] Input := LinearMap.inr ..

variable {N : Panel} {X X' Y Y' : Type} [Reps X X'] [Reps Y Y']

def Station (W : Profile N.q) (S : Tile X) (c : X → Pair) : Prop :=
  ∀ M, N.marks = some M → Broadcast N M W S c

structure Drive (W : Profile N.q) (S : Tile X) (v : ℝ) (y : X → Input) : Prop where
  music {M} : Ticket N M W → Music M W S v (fun i => (y i).1)
  defect {M} : Ticket N M W → Field W S v (fun i => (y i).2)
  short {M} : Ticket N M W → ∀ i ∈ S.dom, ShortF (3 + 5.8*mon N.q.width) (y i).2

abbrev Mount (W : Profile N.q) (a : Pair) := Station W slot (fun _ => a)
abbrev Watt (W : Profile N.q) (v : ℝ) (e : Input) := Drive W slot v (fun _ => e)
abbrev Feed (W : Profile N.q) (e : Input) := ∃ v, Watt W v e

abbrev fee : ℝ := 12*life
abbrev loss : ℝ := 22*life

variable {M : Marks} {W : Profile N.q} {S : Tile X} {U : Tile Y} {u v : ℝ}
variable {c : X → Pair} {y : X → Input} {a : Pair} {e : Input}

theorem Station.order (g : Station W S c) (d : Drive W S v y)
    (m : N.marks = some M) : Order N M W S v c (fun i => (y i).1) (fun i => (y i).2) :=
  let b := g M m
  ⟨b, d.music b.ticket, d.defect b.ticket, d.short b.ticket _⟩

theorem Station.off (m : N.marks = none) : Station W S c := by
  unfold Station; simp [m]

theorem Station.reindex (g : Station W S c) {r} (hr : U.Map S r) :
    Station W U (fun j => c (r j)) :=
  fun _ m => (g _ m).reindex hr

theorem Station.at_i (g : Station W S c) {i} (hi : i ∈ S.dom) : Mount W (c i) :=
  g.reindex (.const hi)

theorem Mount.hold (g : Mount W a) : Station W S (fun _ => a) :=
  g.reindex (.const zero_mem_delta)

namespace Drive

theorem reindex (d : Drive W S v y) {r} (hr : U.Map S r) :
    Drive W U v (fun j => y (r j)) :=
  ⟨fun t => (d.music t).reindex hr, fun t => (d.defect t).reindex hr,
    fun t _ hj => d.short t _ (hr.mem hj)⟩

theorem at_i (d : Drive W S v y) {i} (hi : i ∈ S.dom) : Watt W v (y i) :=
  d.reindex (.const hi)

theorem off (m : N.marks = none) : Drive W S v y := by
  constructor <;> intro M t <;> cases t.marks.symm.trans m

theorem zero : Drive W S v (fun _ => 0) :=
  ⟨fun _ => Cell.zero, fun _ => Cell.zero, fun _ _ _ _ _ _ => rfl⟩

theorem mono (d : Drive W S v y) (h : u ≤ v) : Drive W S u y :=
  ⟨fun t => (d.music t).mono h, fun t => (d.defect t).mono h, d.short⟩

theorem add (d : Drive W S v y) {z} (d' : Drive W S v z) :
    Drive W S v (fun i => y i + z i) :=
  ⟨fun t => (d.music t).add (d'.music t), fun t => (d.defect t).add (d'.defect t),
    fun t i hi x hx h => by
      change (y i).2 x + (z i).2 x = 0
      rw [d.short t i hi x hx h, d'.short t i hi x hx h, add_zero]⟩

theorem smul (d : Drive W S v y) {s : X → K} (h : S.Cell u s) :
    Drive W S (u+v) (fun i => s i • y i) :=
  ⟨fun t => (h.comp .fst).smul (d.music t),
    fun t => (h.comp W.stage).smul (d.defect t),
    fun t i hi x hx h => by
      change s i • (y i).2 x = 0
      rw [d.short t i hi x hx h, smul_zero]⟩

end Drive

theorem Watt.hold (d : Watt W v e) : Drive W S v (fun _ => e) :=
  d.reindex (.const zero_mem_delta)

theorem Watt.feed (d : Watt W v e) : Feed W e := ⟨_, d⟩

theorem Feed.zero : Feed W 0 := ⟨0, Drive.zero⟩

theorem Feed.smul (d : Feed W e) (s : K) : Feed W (s • e) :=
  let ⟨_, h⟩ := d
  let ⟨_, p⟩ := exists_price s
  ⟨_, h.smul (.const p)⟩

/-! ## State stability -/

omit [AxK.Theory] in
theorem same_cost {b} (h : Same a b) : Cost u (b-a) := by
  constructor
  · intro x hx
    change Price u (b.1 x - a.1 x)
    rw [h.1 hx, sub_self]; exact .zero
  · change CostK u (b.2 - a.2)
    rw [h.2, sub_self]
    exact Cost.zero.screen

variable {A A' : Type} [Reps A A'] [Prices A] [Arcs A]

structure Viewer (W : Profile N.q) (V : Pair → Input → A) : Prop where
  cell {X X' : Type} [Reps X X'] {S : Tile X} {c y v} :
    Station W S c → Drive W S v y → S.Cell (v-loss) (fun i => V (c i) (y i))

variable [AddCommGroup A] [Module K A] [Cart A]
variable {V : Pair → Input → A} {b h j : Pair} {e' : Input}

variable [ArcTheory]
section
variable [GenericTheory] [IntegrationTheory] [ElemTheory]
variable [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]

theorem Station.nudge (g : Station W S c) {d} (f : Film W S fee d) :
    Station W S (fun i => c i + d i) :=
  fun _ m => (g _ m).nudge f

namespace Mount

variable (g : Mount W a)
include g

theorem ball (lh : Lit W h) (ph : Cost fee h) : Mount W (a+h) :=
  Station.nudge g (lh.film ph)

theorem line (lh : Lit W h) : ∀ᶠ z : K in nhdsZ 0, Mount W (a+z • h) := by
  obtain ⟨r, p⟩ := lh.cost
  refine eventually_nhdsZ_iff.mpr ⟨fee-r, fun z hz => g.ball (lh.smul z) ?_⟩
  rw [sub_zero] at hz
  simpa only [sub_add_cancel] using p.smul hz

/-- Path through `a` with specified variation up to scale. -/
theorem track (lh : Lit W h) (ph : Cost u h) :
    Station W slot (fun z => a + (mon (fee-u)*z) • h) :=
  Station.nudge g (((lh.film ph).smul ((Cell.const (Price.mon _)).mul Cell.slot_id)).mono
    (by price []))

variable {f : Pair → A}
  (hf : ∀ d, Station W slot d → slot.Cell v (fun z => f (d z)))
include hf

theorem gain (l : Lit W (b-a)) (hu : fee < u) (p : Cost u (b-a)) :
    Price (v+(u-fee)) (f b - f a) := by
  simpa only [← mon_add, sub_add_sub_cancel, sub_self, mon_zero, one_smul, add_sub_cancel,
    mul_zero, zero_smul, add_zero] using
    (hf _ (g.track l p)).range (sub_pos.mpr hu)

theorem no_change (l : Lit W (b-a)) (s : Same a b) : f a = f b := by
  symm
  refine eq_of_price fun r => ?_
  let q := max (fee+1) (r-v+fee)
  exact (g.gain hf l (show fee < q from (lt_add_one fee).trans_le (le_max_left ..))
    (same_cost s)).mono (by price [show r-v+fee ≤ q from le_max_right ..])

end Mount

theorem record_same (g : Mount W a) (l : Lit W (b-a)) (s : Same a b) :
    record N a = record N b := by
  funext k
  cases m : N.marks with
  | none => simp only [record, m]
  | some M =>
    have im : imageField N (plated N.q a) = imageField N (plated N.q b) :=
      funext fun T => g.no_change (f := fun h => imageField N (plated N.q h) T)
        (fun _ h => ((h M m).plate.image_cell (g M m).ticket.reader).at_t T) l s
    have r : rpt N a = rpt N b := by
      unfold rpt
      simp only [s.2, through_image N, im]
    simp only [record, m, origin, upd, r]

omit [AxK.Theory] [ArcTheory] [Reps A A'] [Cart A] [Arcs A] in
def response (V : Pair → Input → A) (a : Pair) (e : Input) :=
  variedAt (fun b => V b e) a

namespace Viewer

variable (F : Viewer W V) (g : Mount W a)
include F g

theorem gain (d : Watt W v e)
    (l : Lit W (b-a)) (hu : postage ≤ u) (p : Cost u (b-a)) :
    Price (v+u-postage) (V b e - V a e) :=
  (g.gain (f := fun h => V h e) (fun _ t => F.cell t d) l
    ((by price [] : fee < postage).trans_le hu) p).mono (by price [])

theorem same (d : Feed W e) (l : Lit W (b-a)) (s : Same a b) : V a e = V b e :=
  let ⟨_, h⟩ := d
  g.no_change (f := fun r => V r e) (fun _ t => F.cell t h) l s

omit [AddCommGroup A] [Module K A] [Cart A] in
theorem aperture (d : Feed W e) :
    Aperture W fee a (fun r => V r e) :=
  let ⟨_, h⟩ := d
  fun _ f => (F.cell (g.hold.nudge f) h.hold).toVal

theorem hd (d : Feed W e) (lh : Lit W h) :
    HasDifZ (fun z : K => V (a + z • h) e) 0 1 (response V a e h) :=
  ((F.aperture g d).line lh).hasDifZ 1

theorem response_same (d : Feed W e) (l : Lit W (b-a)) (s : Same a b)
    (lh : Lit W h) (lj : Lit W j) (sj : Same h j) :
    response V a e h = response V b e j := by
  refine difZ_congr ?_ 1
  filter_upwards [g.line lh] with z gz
  refine F.same gz d ?_ (s.add (sj.smul z))
  rw [add_sub_add_comm]
  exact l.add ((lj.smul z).sub (lh.smul z))

end Viewer
end

/-! ## Linearity in the drive -/

namespace Viewer

variable (F : Viewer W V) (g : Mount W a)
include F g

section
omit [ArcTheory]

theorem no_price (d : ∀ r, Watt W r e) : V a e = 0 := by
  refine zero_of_price fun r => ?_
  simpa only [add_sub_cancel_right] using (F.cell g (d (r+loss))).price zero_mem_delta

theorem zero : V a 0 = 0 :=
  F.no_price g fun _ => Drive.zero

omit g in
theorem off (m : N.marks = none) : V a e = 0 :=
  F.no_price (Station.off m) fun _ => Drive.off m

end

theorem basis (d : Feed W e) (d' : Feed W e') (r s : K) :
    V a (r • e + s • e') = r • V a e + s • V a e' := by
  let f (z : K × K) := V a (z.1 • e + z.2 • e')
  have z : f 0 = 0 := by
    simpa only [f, Prod.fst_zero, Prod.snd_zero, zero_smul, add_zero] using F.zero g
  obtain ⟨u, h⟩ := d
  obtain ⟨v, k⟩ := d'
  let w := min u v
  have ball (p) : (analytic (disc p 0)).Cell (p+w-loss) f := by
    have i : (analytic (disc p (0 : K × K))).Cell p (fun x => x) :=
      ⟨.analytic_id, fun hx => by simpa only [sub_zero] using (mem_disc.mp hx).price⟩
    exact F.cell g.hold (((h.hold.mono (min_le_left ..)).smul i.fst).add
      ((k.hold.mono (min_le_right ..)).smul i.snd))
  have hol : HolAt f 0 := ⟨0, (ball 0).hol⟩
  have lin (x) : f x = difZ f 0 x := by
    obtain ⟨q, hq⟩ := exists_price (x-0)
    refine eq_of_price fun t => ?_
    obtain ⟨p, p₁, p₂⟩ : ∃ p, p < q ∧ p ≤ w-loss+2*q-t :=
      ⟨_, (min_le_left ..).trans_lt (sub_one_lt q), min_le_right ..⟩
    have b := ball p
    have i := b.hol.price_sub_difZ_disc (fun _ hx => b.price hx) (mem_disc.mpr (hq.high p₁)) hq
    simp only [z, sub_zero] at i
    exact i.mono (by price [p₂])
  have m : f (r, s) = r • f (1, 0) + s • f (0, 1) := by
    rw [lin, lin, lin, ← hol.difZ_dir_smul, ← hol.difZ_dir_smul, ← hol.difZ_dir_add]
    simp
  simpa [f] using m

theorem add (d : Feed W e) (d' : Feed W e') : V a (e+e') = V a e + V a e' := by
  simpa using F.basis g d d' 1 1

theorem smul (d : Feed W e) (r : K) : V a (r • e) = r • V a e := by
  simpa using F.basis g d d r 0

variable [GenericTheory] [IntegrationTheory] [ElemTheory]
variable [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]

theorem response_zero (lh : Lit W h) : response V a 0 h = 0 := by
  refine ((HasDifZ.const 0).congr ?_).difZ
  filter_upwards [g.line lh] with z gz using (F.zero gz).symm

theorem response_add (d : Feed W e) (d' : Feed W e') (lh : Lit W h) :
    response V a (e+e') h = response V a e h + response V a e' h := by
  refine (((F.hd g d lh).add (F.hd g d' lh)).congr ?_).difZ
  filter_upwards [g.line lh] with z gz using (F.add gz d d').symm

theorem response_smul (d : Feed W e) (lh : Lit W h) (r : K) :
    response V a (r • e) h = r • response V a e h := by
  refine (((F.hd g d lh).const_smul r).congr ?_).difZ
  filter_upwards [g.line lh] with z gz using (F.smul gz d r).symm

omit g

theorem path_fixed {c} (p : Station W slot c) (d : Feed W e) :
    HasDifZ (fun z => V (c z) e) 0 1 (response V (c 0) e (vary c)) := by
  cases m : N.marks with
  | none =>
    simp only [response, variedAt, F.off m, difZ_const]
    exact HasDifZ.const _
  | some M =>
    exact (F.aperture (p.at_i zero_mem_delta) d).path (p _ m).toFilm

theorem path {c y r} (p : Station W slot c) (d : Drive W slot v y)
    (dr : Drive W slot u r) (hr : ∀ z, y 0 + z • r z = y z) :
    HasDifZ (fun z => V (c z) (y z)) 0 1
      (response V (c 0) (y 0) (vary c) + V (c 0) (r 0)) := by
  have b := (d.at_i zero_mem_delta).feed
  have i := (HasDifZ.id (x := (0 : K)) (v := 1)).smul
    (((F.cell p dr).arc ⟨.id, fun _ hz => hz⟩).hasDifZ zero_mem_delta 1)
  rw [one_smul, zero_smul, add_zero] at i
  refine ((F.path_fixed p b).add i).congr ?_
  filter_upwards [delta_near] with z hz
  simpa only [one_smul, hr] using
    (F.basis (p.at_i hz) b (dr.at_i hz).feed 1 z).symm

end Viewer

omit [ArcTheory] in
theorem Feed.add (d : Feed W e) (d' : Feed W e') : Feed W (e+e') :=
  let ⟨_, h⟩ := d
  let ⟨_, k⟩ := d'
  ⟨_, (h.mono (min_le_left ..)).add (k.mono (min_le_right ..))⟩

end

/-! ## Relay load and response -/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext Filter
open scoped Matrix

variable [Request] [Design] [Block]

def forward (N : Panel) (a : Pair) (e : Input) : Pair :=
  match N.marks with
  | none => 0
  | some M => Parcel.load N M a e.1 e.2

def bend (N : Panel) (a : Pair) (e : Input) (h : Pair) : Pair :=
  vary (fun z => forward N (a+z • h) e)

def Stripe (a : Pair) : Prop := ∀ T n, (a.2 T).1 n = 0

theorem stripe_forward (N a e) : Stripe (forward N a e) := by
  unfold forward
  split <;> exact fun _ _ => rfl

theorem stripe_bend (N a e h) : Stripe (bend N a e h) := by
  intro T n
  change difZ (fun z : K => ((forward N (a+z • h) e).2 T).1 n) 0 1 = 0
  simp only [stripe_forward _ _ _ T n, difZ_const]

abbrev account (N : Panel) (a : Pair) (e : Input) :=
  record N a e.1

structure Cursor where
  x : KV 4
  mem : x ∈ cabin
  p : K × KS2

namespace Cursor

variable (q : Cursor)

def sample (a : Pair) :=
  (a.1 q.x, readK a.2 q.p)

def probe (N : Panel) (a : Pair) (e : Input) :=
  q.sample (forward N a e)

theorem varied {c} {d}
    (h : HasDifZ (fun z : K => q.sample (c z)) 0 1 d) :
    q.sample (vary c) = d :=
  Prod.ext h.fst.difZ (Shelf.point_dTime h.snd)

theorem sample_zero : q.sample 0 = 0 := rfl
theorem sample_add (a b) : q.sample (a+b) = q.sample a + q.sample b := rfl
theorem sample_smul (a) (r : K) : q.sample (r • a) = r • q.sample a := rfl

variable [WidthTheory]

def cabin_at (x) (h : x ∈ cabin) : Cursor := ⟨x, h, 0, KSph.toSph 0⟩

def knob_at (p : K × KS2) : Cursor := ⟨_, face_mem p.1 p.2, p⟩

theorem cost {a u} (h : ∀ r : Cursor, Price u (r.sample a)) : Cost u a :=
  ⟨fun x hx => (h (cabin_at x hx)).1, fun p => (h (knob_at p)).2⟩

theorem same {a b} (h : ∀ r : Cursor, r.sample a = r.sample b) : Same a b :=
  ⟨fun _ hx => congrArg Prod.fst (h (cabin_at _ hx)),
    funext fun T =>
      have e (n) := congrArg Prod.snd (h (knob_at (T, n)))
      Prod.ext (funext fun n => congrArg Prod.fst (e n))
        (let h' := congrArg Prod.snd (e (KSph.toSph 0)); h')⟩

end Cursor

variable [AxK.Theory]
variable {N : Panel} {W : Profile N.q} {u v : ℝ}
variable {X X' : Type} [Reps X X'] {S : Tile X} {c : X → Pair} {y : X → Input}

omit [AxK.Theory] in
theorem Plays.sample {p : Pilot} {U : Profile p} (g : Plays U S v c) (q : Cursor) :
    S.Cell v (fun i => q.sample (c i)) where
  lifts := by
    have a := LiftsOn.comp (U := S.dom) g.joint.bulk (.pair .id (.const q.x))
      (fun _ h => ⟨h, q.mem⟩)
    have b := LiftsOn.comp (U := S.dom) g.joint.screen (.pair .id (.const q.p))
      (fun _ h => ⟨h, trivial⟩)
    exact a.pair b
  price h := ⟨(g.cost h).bulk _ q.mem, (g.cost h).screen _⟩
  arc h := ((g.path h).bulk _ q.mem).pair ((g.path h).screen _)
  eq h := Prod.ext ((g.same h).1 q.mem) (congrArg (readK · q.p) (g.same h).2)

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory]
variable [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]

theorem account_view : Viewer W (account N) := by
  constructor
  intro X X' _ S c y v g d
  cases m : N.marks with
  | none =>
    simp only [account, record, m]
    exact .zero
  | some M =>
    have h := g.order d m
    exact (h.record_cell h.music).mono (by price [])

variable [WidthTheory] [Cal.ZoomTheory] [EE.Theory]

theorem Station.run (g : Station W S c) (d : Drive W S v y) :
    Film W S (v-loss) (fun i => forward N (c i) (y i)) := by
  cases m : N.marks with
  | none =>
    simp only [forward, m]
    exact .zero
  | some M =>
    simp only [forward, m]
    exact (g.order d m).load_film

theorem Cursor.view (q : Cursor) : Viewer W (q.probe N) :=
  ⟨fun g d => (g.run d).plays.sample q⟩

variable {a b h j : Pair} {e e' : Input}

namespace Mount

variable (g : Mount W a)
include g

theorem lit_forward (d : Feed W e) : Lit W (forward N a e) :=
  let ⟨_, u⟩ := d
  (g.run u).plays.lit zero_mem_delta

theorem cost (d : Watt W v e) : Cost (v-postage) (forward N a e) :=
  ((g.run d).plays.cost zero_mem_delta).mono (by price [])

theorem stable_price (d : Watt W v e)
    (l : Lit W (b-a)) (hu : postage ≤ u) (p : Cost u (b-a)) :
    Price (v+u-postage) (record N b e.1 - record N a e.1) ∧
    Cost (v+u-postage) (forward N b e - forward N a e) :=
  ⟨account_view.gain g d l hu p, Cursor.cost fun q => q.view.gain g d l hu p⟩

theorem same (d : Feed W e) (l : Lit W (b-a)) (s : Same a b) :
    Same (forward N a e) (forward N b e) :=
  Cursor.same fun q => q.view.same g d l s

theorem zero : Same (forward N a 0) 0 :=
  Cursor.same fun q => q.view.zero g

theorem add (d : Feed W e) (d' : Feed W e') :
    Same (forward N a (e+e')) (forward N a e + forward N a e') :=
  Cursor.same fun q => q.view.add g d d'

theorem smul (d : Feed W e) (r : K) :
    Same (forward N a (r • e)) (r • forward N a e) :=
  Cursor.same fun q => q.view.smul g d r

theorem fruitless (d : Feed W e) (z : ∀ r, Watt W r (e'-e)) :
    Same (forward N a e) (forward N a e') := by
  refine Cursor.same fun q => ?_
  change q.probe N a e = q.probe N a e'
  simpa only [add_sub_cancel, q.view.no_price g z, add_zero] using
    (q.view.add g d (z 0).feed).symm

theorem sample (d : Feed W e) (lh : Lit W h) (q : Cursor) :
    q.sample (bend N a e h) = response (q.probe N) a e h :=
  q.varied (q.view.hd g d lh)

theorem same_bend (g' : Mount W b) (d : Feed W e) (l : Lit W (b-a)) (s : Same a b)
    (lh : Lit W h) (lj : Lit W j) (sj : Same h j) :
    Same (bend N a e h) (bend N b e j) := by
  refine Cursor.same fun q => ?_
  rw [g.sample d lh, g'.sample d lj]
  exact q.view.response_same g d l s lh lj sj

theorem bend_add (d : Feed W e) (lh : Lit W h) (lj : Lit W j) :
    Same (bend N a e (h+j)) (bend N a e h + bend N a e j) := by
  refine Cursor.same fun q => ?_
  rw [q.sample_add, g.sample d (lh.add lj), g.sample d lh, g.sample d lj]
  exact (q.view.aperture g d).add lh lj

theorem bend_smul (d : Feed W e) (lh : Lit W h) (r : K) :
    Same (bend N a e (r • h)) (r • bend N a e h) := by
  refine Cursor.same fun q => ?_
  rw [q.sample_smul, g.sample d (lh.smul _), g.sample d lh]
  exact (q.view.aperture g d).smul lh r

theorem bend_zero (d : Feed W e) : Same (bend N a e 0) 0 := by
  simpa only [zero_smul] using g.bend_smul d (g.lit_forward d) 0

theorem zero_bend (lh : Lit W h) : Same (bend N a 0 h) 0 := by
  refine Cursor.same fun q => ?_
  rw [q.sample_zero, g.sample Feed.zero lh]
  exact q.view.response_zero g lh

theorem add_bend (d : Feed W e) (d' : Feed W e') (lh : Lit W h) :
    Same (bend N a (e+e') h) (bend N a e h + bend N a e' h) := by
  refine Cursor.same fun q => ?_
  rw [q.sample_add, g.sample (d.add d') lh, g.sample d lh, g.sample d' lh]
  exact q.view.response_add g d d' lh

theorem smul_bend (d : Feed W e) (lh : Lit W h) (r : K) :
    Same (bend N a (r • e) h) (r • bend N a e h) := by
  refine Cursor.same fun q => ?_
  rw [q.sample_smul, g.sample (d.smul r) lh, g.sample d lh]
  exact q.view.response_smul g d lh r

end Mount

theorem Station.change {c y r} (p : Station W slot c) (d : Drive W slot v y)
    (dr : Drive W slot u r) (hr : ∀ z, y 0 + z • r z = y z) :
    Same (vary (fun z => forward N (c z) (y z)))
      (bend N (c 0) (y 0) (vary c) + forward N (c 0) (r 0)) := by
  refine Cursor.same fun q => ?_
  have i : q.sample (bend N (c 0) (y 0) (vary c)) =
      response (q.probe N) (c 0) (y 0) (vary c) := by
    cases m : N.marks with
    | none =>
      apply q.varied
      simp only [response, variedAt, Cursor.probe, forward, m, difZ_const]
      exact HasDifZ.const _
    | some M =>
      exact (p.at_i zero_mem_delta).sample (d.at_i zero_mem_delta).feed
        ((p M m).diff.plays.lit zero_mem_delta) _
  rw [q.sample_add, i]
  exact q.varied (q.view.path p d dr hr)

namespace Mount
variable (g : Mount W a)
include g

theorem bend_film (d : Watt W v e) (lh : Lit W h) (ph : Cost u h) :
    Film W slot (v+u-postage) (fun _ => bend N a e h) :=
  (Film.unscaled (d := fun z => forward N (a + z • h) e) ((g.track lh ph).run d)
    (by zprice [] : Low (fee-u) _)).mono (by price [])

theorem lit_bend (d : Feed W e) (lh : Lit W h) : Lit W (bend N a e h) :=
  let ⟨_, k⟩ := d
  let ⟨_, p⟩ := lh.cost
  (g.bend_film k lh p).plays.lit zero_mem_delta

theorem short (d : Feed W e) :
    ShortF (3 + 6*mon N.q.width) (forward N a e).1 := by
  obtain ⟨_, d⟩ := d
  cases m : N.marks with
  | none => simp only [forward, m]; exact fun _ _ _ => rfl
  | some M => simp only [forward, m]; exact (g.order d m).load_short zero_mem_delta

theorem stop {k} (d : Feed W (signal k)) :
    ShortF (3 + mon N.q.width) (forward N a (signal k)).1 := by
  obtain ⟨_, d⟩ := d
  cases m : N.marks with
  | none => simp only [forward, m]; exact fun _ _ _ => rfl
  | some M => simp only [forward, m]; exact (g.order d m).signal_short zero_mem_delta rfl

theorem bend_stop {k} (d : Feed W (signal k)) (lh : Lit W h) :
    ShortF (3 + mon N.q.width) (bend N a (signal k) h).1 := by
  intro x hx r
  refine ((HasDifZ.const 0).congr ?_).difZ
  filter_upwards [g.line lh] with z gz using (gz.stop d x hx r).symm

theorem even (d : Feed W e) (b : EvenPair a) (v : EvenV e.2) :
    EvenPair (forward N a e) := by
  obtain ⟨_, d⟩ := d
  cases m : N.marks with
  | none => simp only [forward, m]; exact EvenPair.zero
  | some M => simp only [forward, m]; exact (g.order d m).load_even zero_mem_delta b.bulk v

theorem bend_even (d : Feed W e) (lh : Lit W h)
    (b : EvenPair a) (c : EvenPair h) (v : EvenV e.2) :
    EvenPair (bend N a e h) := by
  constructor
  · intro x hx
    let q := Cursor.cabin_at x hx
    have p := q.view.hd g d lh
    rw [← g.sample d lh] at p
    have m := ((HasDifZ.const parityM).mul p.fst).mul (HasDifZ.const parityM)
    rw [zero_mul, zero_add, mul_zero, add_zero] at m
    refine (m.congr ?_).difZ
    filter_upwards [g.line lh] with z gz using
      ((gz.even d (b.add (c.smul z)) v).bulk x hx).symm
  · intro T n
    rw [stripe_bend _ _ _ _ T (-n), stripe_bend _ _ _ _ T n]

omit [GenericTheory] [IntegrationTheory] [ElemTheory] [KBridgeTheory]
  [WidthTheory] [Cal.ZoomTheory] [EE.Theory] in
theorem det {M} (m : N.marks = some M) : ∀ x ∈ cabin, (a.1 x).det ≠ 0 :=
  let ⟨_, l⟩ := (g M m).line
  fun _ hx => (l.strong_at (Profile.close zero_mem_delta hx)).det.low.ne_zero

theorem balances (d : Feed W e) (present : N.marks ≠ none) :
    Balances a (forward N a e) e.2 := by
  have h := (g.lit_forward d).wide.neat
  obtain ⟨M, m⟩ := Option.ne_none_iff_exists'.mp present
  obtain ⟨_, d⟩ := d
  have o := g.order d m
  rw [← test_iff cycle_pos (o.ready zero_mem_delta).wide.neat h
    (g.det m) (o.defect.neatF zero_mem_delta)]
  simp only [forward, m]
  exact o.load_tests zero_mem_delta

theorem compat {k} (ha : Neat cycle a) (d : Feed W (signal k)) :
    Compat a (forward N a (signal k)) := by
  cases m : N.marks with
  | none =>
    simp only [forward, m]
    refine ⟨fun x _ => ?_, congrFun (charges ha).time_zero, congrFun (charges ha).axis_zero⟩
    funext i
    simp [EE.Spot.divDen, EE.divDen, EE.Spot.dm, Cal.D_const]
  | some M =>
    rw [← faith_iff cycle_pos ha (g.lit_forward d).wide.neat (g.det m)]
    simp only [forward, m]
    obtain ⟨_, d⟩ := d
    have h := (g.order d m).load_tests zero_mem_delta
    change Tests _ _ _ (fun _ => 0) at h
    simpa only [Tests, Faith, zero_dotProduct, slab_zero] using h

end Mount

/-! ## Potential and reciprocity -/

namespace Mount
variable (g : Mount W a)
include g

theorem potential (d : Feed W e) (lh : Lit W h)
    {U : Profile N.q} (q : U.q ≤ W.q) (g' : Mount U a) (lh' : Lit U h)
    (z : ∀ Y, LitF U Y → tax e.2 Y = 0) :
    work cycle (forward N a e) h = dRecord N a e.1 h := by
  cases m : N.marks with
  | none =>
    simp only [forward, dRecord, record, m, difZ_const, work_zero]
  | some M =>
    obtain ⟨_, d⟩ := d
    obtain ⟨u, p⟩ := lh.cost
    let s := mon (fee-u)
    have v : Same (vary (fun t => a + (s*t) • h)) (s • h) := by
      simpa only [mul_one, zero_mul, zero_add, smul_zero, add_zero] using
        ((Runs.const a).add ((Runs.const h).smul ((Shoots.const s).mul Shoots.id))).varies
    have i := ((g.track lh p).order d m).record_hd q ((g'.track lh' p) M m).toLive z
    rw [mul_zero, zero_smul, add_zero, work_congr _ (.refl _) v, work_comm, work_smul, work_comm]
      at i
    have j := (unscale (a := fun t : K => record N (a+t • h) e.1) (mon_pos _).ne' i).difZ
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (mon_pos _).ne', one_mul] at j
    simp only [forward, m]
    exact j.symm

theorem gradient {k} (d : Feed W (signal k)) (lh : Lit W h) :
    work cycle (forward N a (signal k)) h = dRecord N a k h := by
  refine g.potential d lh le_rfl g lh (fun Y _ => ?_)
  change tax (fun _ => 0) Y = 0
  simp only [tax, zero_dotProduct, slab_zero]

theorem work_hd (d : Feed W e) (lh : Lit W h) (lj : Lit W j) :
    HasDifZ (fun z : K => work cycle (forward N (a+z • h) e) j) 0 1
      (work cycle (bend N a e h) j) := by
  obtain ⟨u, p⟩ := lh.cost
  let s := mon (fee-u)
  obtain ⟨_, d⟩ := d
  have f := (g.track lh p).run d
  have c : Same (vary (fun z => forward N (a + (s*z) • h) e)) (s • bend N a e h) := by
    simp only [mul_comm s, ← smul_smul]
    exact g.bend_smul d.feed lh s
  have lifts (r : Pair) (l : Lit W r) : LiftsOn r.1 cabin ∧ Lifts (readK r.2) :=
    ⟨l.wide.bulk.reg.liftsOn, l.wide.screen.reg.liftsOn⟩
  have i := ((f.path.runs.change c).shoots_work cycle (Runs.const j)
    (fun _ hz => lifts _ (f.plays.lit hz)) (fun _ _ => lifts _ lj)).dif
  rw [work_smul, work_comm _ _ 0, work_zero, add_zero] at i
  simpa only [s, smul_eq_mul, inv_mul_cancel_left₀ (mon_pos _).ne'] using
    unscale (a := fun z : K => work cycle (forward N (a+z • h) e) j) (mon_pos _).ne' i

theorem hessian {k} (d : Feed W (signal k)) (lh : Lit W h) (lj : Lit W j) :
    work cycle (bend N a (signal k) h) j =
      difZ (fun z : K => dRecord N (a + z • h) k j) 0 1 := by
  rw [← (g.work_hd d lh lj).difZ]
  refine difZ_congr ?_ 1
  filter_upwards [g.line lh] with z gz using gz.gradient d lj

theorem reciprocity {k} (d : Feed W (signal k)) (lh : Lit W h) (lj : Lit W j) :
    work cycle (bend N a (signal k) h) j =
      work cycle (bend N a (signal k) j) h := by
  let f (z : K × K) := record N (a + (z.1 • h + z.2 • j)) k
  have t : HolAt f 0 := (account_view.aperture g d).plane lh lj
  rw [g.hessian d lh lj, g.hessian d lj lh]
  refine Eq.trans ?_ ((t.difZ_comm (1, 0) (0, 1)).trans ?_)
  · symm
    conv_lhs => rw [← difZ_line]
    refine difZ_congr (Eventually.of_forall fun z => ?_) 1
    rw [← difZ_line]
    simp [f, dRecord, add_assoc]
  · conv_lhs => rw [← difZ_line]
    refine difZ_congr (Eventually.of_forall fun z => ?_) 1
    rw [← difZ_line]
    simp [f, dRecord, add_assoc,
      show ∀ r : K, r • h + z • j = z • j + r • h from fun _ => add_comm ..]

end Mount

end

/-! ## Temporal packets

Dualize hollow fields by special slow tests under the slab
pairing. In particular for relay outputs, whose angular knob
is zero, testing the work against slow pairs detects hollowness
*exactly* (in the converse direction we take no improvement
to yaw in defining slow tests). This lets us use reciprocity
for packet preservation by the differentiated relay. And
`potential` for packet preservation by repair — this is the
version of the gradient relation even with a defect, testing
only slow variations.
-/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext StageFloor Kin.Slab
open scoped Matrix

variable [Request] [Design] [Block]

def moment (r : K → K) (f : KV 4 → K) (x : KV 4) : K :=
  ∫ᶻ t in 0..cycle, r t * f (ktx t (ksp x))

variable [GenericTheory] [IntegrationTheory] [KBridgeTheory]

theorem column_zero {f : KV 4 → K} (h : NeatF cycle f)
    (z : ∀ y, ktx 0 y ∈ cabin → (∫ᶻ t in 0..cycle, f (ktx t y)) = 0) :
    slab cycle f = 0 := by
  have hl := h.smooth.liftsOn
  change (∫ᶻ t in 0..cycle, ∫ᶻ r in 3..4, r ^ 2 * ringAvg f t r) = 0
  rw [integralZ_swap_finite]
  · refine Eq.trans (integralZ_congr fun r hr => ?_) (integralZ_zero _)
    rw [integralZ_const_mul]
    refine mul_eq_zero_of_right _ ?_
    unfold ringAvg
    rw [integralZ_swap_finite]
    · exact Eq.trans (integralZ_congr fun n _ => z _ (box_spoke _ hr n)) (integralZ_zero _)
    · exact lifts_spoke hl (.fst .id) (.const r) (.snd .id) fun _ _ => box_spoke _ hr _
  · exact lifts_weight hl (.fst .id) (.snd .id) fun _ hx => hx.2

variable {p : Pilot} {W : Profile p}

theorem tax_hollow {D Y}
    (d : NeatF cycle D) (z : HollowF cycle W.q D) (y : LitF W Y) :
    tax D Y = 0 := by
  apply column_zero (d.dot y.wide.neat)
  intro x hx
  simp only [show ∀ a b : KV 4, a ⬝ᵥ b = ∑ i, b i * a i from dotProduct_comm]
  rw [integralZ_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have l := (y.wide.neat.apply i).atColumn (tx_cabin.mp hx)
  have r : Roll cycle W.q (fun t => Y (ktx t x) i) :=
    ⟨l.per, l.lifts, fun T => (y.scan T x (tx_cabin.mpr (tx_cabin.mp hx))).apply i⟩
  have e := congrFun (z x hx _ r) i
  rw [integralZ_apply] at e
  exact e

omit [GenericTheory] [IntegrationTheory] [KBridgeTheory] in
theorem matrix_row (f : K → KMat 4 4) (i j) :
    (∫ᶻ t in 0..cycle, f t) i j = ∫ᶻ t in 0..cycle, f t i j := by
  change (integralZ _ (show K → Fin 4 → Fin 4 → K from f)) i j = _
  rw [integralZ_apply, integralZ_apply]

theorem work_hollow {b h} (l : Lit W b) (s : Stripe b)
    (n : Neat cycle h) (z : HollowPair cycle W.q h) :
    work cycle b h = 0 := by
  have cancel {x y : K} (a : x = 0) (b : y = 0) : x+y = 0 := by rw [a, b, add_zero]
  unfold work
  apply cancel
  · apply column_zero (l.wide.neat.bulk.eePair n.bulk)
    intro x hx
    simp only [EE.pair, integralZ_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have g := (l.wide.neat.bulk.entry i j).atColumn (tx_cabin.mp hx)
    have r : Roll cycle W.q (fun t => b.1 (ktx t x) i j) :=
      ⟨g.per, g.lifts, fun T =>
        by
          have w : Hol (fun t => (b.1 (ktx t x) : Fin 4 → Fin 4 → K))
              (disc (W.q T) T) := (l.scan T).bulk x (tx_cabin.mpr (tx_cabin.mp hx))
          exact (w.apply i).apply j⟩
    have e := congrArg (fun m : KMat 4 4 => m i j) (z.bulk x hx _ r)
    dsimp only at e
    rw [matrix_row] at e
    exact e
  · let m := KSph.toSph (0 : KV 3)
    have ll : Lifts (fun t => readK b.2 (t, m)) :=
      l.wide.screen.reg.liftsOn.comp (.pair .id (.const _)) (mapsTo_univ ..)
    have per := l.wide.screen.per
    have f : Roll cycle W.q (fun t => (b.2 t).2.1) :=
      ⟨fun _ _ hj => congrArg (fun a => a.2.1) (per _ _ hj),
        ll.snd.fst, fun T => ((l.scan T).screen m).snd.fst⟩
    have g : Roll cycle W.q (fun t => (b.2 t).2.2) :=
      ⟨fun _ _ hj => congrArg (fun a => a.2.2) (per _ _ hj),
        ll.snd.snd, fun T => ((l.scan T).screen m).snd.snd⟩
    have e := congrArg (fun a => a.2.1) (z.screen m _ f)
    have e' := congrArg (fun a => a.2.2) (z.screen m _ g)
    dsimp only at e e'
    rw [snd_integralZ, fst_integralZ] at e
    rw [snd_integralZ, snd_integralZ] at e'
    unfold Stripe at s
    simp only [pair, s, zero_mul, integralZ_zero, zero_add, integralZ_add]
    exact cancel e e'

variable {r : K → K}

theorem moment_detect {f : KV 4 → K} (n : NeatF cycle f)
    (m : NeatF cycle (moment r f))
    (j : NeatF cycle (fun x => moment r f x * r (x 0)))
    (z : slab cycle (fun x => moment r f x * r (x 0) * f x) = 0) :
    ∀ x ∈ cabin, moment r f x = 0 := by
  apply slab_detect cycle_pos m
  have c := column_zero ((m.mul m).add ((NeatF.const (-cycle)).mul (j.mul n))) (by
    intro y _
    let a := moment r f (ktx 0 y)
    have e (t) : moment r f (ktx t y) = a := by simp [moment, a]
    have h : (∫ᶻ t in 0..cycle, r t * f (ktx t y)) = a := by simp [moment, a]
    simp only [integralZ_add, e, ktx_zero, mul_assoc]
    rw [integralZ_const, integralZ_const_mul, integralZ_const_mul, h]
    simp [boxZ_mass_k])
  rwa [slab_add, slab_mul, z, mul_zero, add_zero] at c

omit [IntegrationTheory] [KBridgeTheory] in
theorem roll_cell (lr : Roll cycle W.q r) : ∃ u, W.hour.Cell u r := by
  obtain ⟨u, h⟩ := (KModel.compactZ_Icc 0 cycle).exists_price_image
    (LiftsOn.mono lr.lifts (subset_univ _))
  refine ⟨u, {
    lifts := lr.lifts
    price := ?_
    eq := ?_
    arc := ?_
  }⟩
  · rintro _ ⟨ha, T, ma⟩; exact lr.hol T ha ma
  · rintro _ _ ⟨j, hj, rfl⟩; exact lr.per _ _ hj
  · intro t _
    obtain ⟨s, hs, j, hj, rfl⟩ := Shelf.wind cycle_pos t
    rw [lr.per _ _ hj]; exact h _ hs

variable [ArcTheory] [AxK.Theory] [KmanTheory] {u : ℝ}

omit [KBridgeTheory] [ArcTheory] in
theorem moment_field (yaw : W.yaw = p.width)
    {f : KV 4 → K} {v} (hf : Field (basic W.worthy) slot v (fun _ => f))
    (hr : W.hour.Cell u r) :
    Field W slot (-life+(u+v)) (fun _ => moment r f) := by
  let B := basic W.worthy
  have cast : B.hour.Map W.hour id := {
    lifts := .id
    mem := mapsTo_univ ..
    path := by
      rintro _ ⟨h, T, g⟩
      exact ⟨h, T, fun _ hz => (mem_disc.mpr ((mem_disc.mp (g hz)).mono (W.hi T)))⟩
    sync := fun h => h
  }
  have m : ((W.room slot).prod B.hour).Map (B.room slot)
      (fun z => (z.1.1, ktx z.2 (ksp z.1.2))) :=
    (B.hall slot).in_tx (.pair (W.stage.comp .fst) .snd)
      ((W.hall slot).space.toVal.comp .fst) (fun _ h => by
        change Orbit p.width (fun _ => p.width) _
        rw [show (fun _ : K => p.width) = (fun _ => W.yaw) from funext fun _ => yaw.symm]
        exact h.1.2)
  exact ((hr.comp (cast.comp .snd)).mul (hf.comp m)).interval
    (by rw [sub_zero]; exact cycle_price.price)

variable {a : Pair} (z : ∀ b, Lit W b → work cycle a b = 0)
include z

omit [GenericTheory] [IntegrationTheory] [KBridgeTheory] in
theorem bulk_test (sa : SymF a.1)
    {f : KV 4 → K} (l : Field W slot u (fun _ => f)) (i j) :
    slab cycle (fun x => f x * a.1 x i j) = 0 := by
  let E : KMat 4 4 := (2 : K)⁻¹ • (Matrix.single i j 1 + Matrix.single j i 1)
  have sym : E.IsSymm := by
    simp only [Matrix.IsSymm, E, Matrix.transpose_smul, Matrix.transpose_add,
      Matrix.transpose_single, add_comm]
  have g (A : KMat 4 4) (s : A.IsSymm) : EE.pair A E = A i j := by
    have h k l : EE.pair A (Matrix.single k l 1) = A k l := by
      simp [EE.pair, Matrix.single, ite_and]
    unfold E
    rw [EE.pair_smul, EE.pair_add, h, h, s.apply i j, ← two_mul]
    exact inv_mul_cancel_left₀ (by norm_num) _
  let b : Pair := (fun x => f x • E, 0)
  obtain ⟨v, pE⟩ := exists_price E
  have t : Film W slot (u+v) (fun _ => b) :=
    ⟨l.smul (.const pE), .zero, fun _ x _ => sym.smul _⟩
  have e := z b (t.plays.lit zero_mem_delta)
  simp [work, b, pair] at e
  exact (slab_congr cycle (fun x hx => by rw [EE.pair_smul, g _ (sa x hx)])).trans e

omit [GenericTheory] [IntegrationTheory] [KBridgeTheory] in
theorem dial_test (h : W.hour.Cell u r) :
    (∫ᶻ t in 0..cycle, r t * dialL a.2 t) = 0 ∧
    (∫ᶻ t in 0..cycle, r t * dialV a.2 t) = 0 := by
  have t {s : K → K × K} (c : W.hour.Cell u s) : work cycle (0, stripe s) a = 0 := by
    have l : Film W slot u (fun _ => (0, stripe s)) :=
      ⟨.zero, stripe_cell (c.comp .snd), fun _ _ _ => Matrix.isSymm_zero⟩
    exact (work_comm ..).trans (z _ (l.plays.lit zero_mem_delta))
  have d := And.intro (t (h.pair .zero)) (t (Cell.zero.pair h))
  simpa [work, pair, stripe, dialL, dialV, EE.pair, slab_zero] using d

theorem hollow_of [KShellTheory] (yaw : W.yaw = p.width)
    (wa : Wide cycle p.width a) (sa : Stripe a) :
    HollowPair cycle W.q a where
  bulk := by
    obtain ⟨v, p⟩ := (lit W.worthy wa).cost
    have h := (lit W.worthy wa).film (S := slot) p
    intro y hy r lr
    obtain ⟨u, c⟩ := roll_cell lr
    refine Matrix.ext fun i j => ?_
    rw [matrix_row]
    let f (x) := a.1 x i j
    have m := moment_field yaw (f := f) (h.bulk.entry i j) c
    have j' : Field W slot _ (fun _ x => moment r f x * r (x 0)) :=
      m.mul (c.comp (Map.snd.comp (W.hall slot).clock))
    have d := moment_detect (wa.neat.bulk.entry i j) (m.plays.lit zero_mem_delta).wide.neat
      (j'.plays.lit zero_mem_delta).wide.neat (bulk_test z wa.sym j' i j) _ hy
    rw [moment, ksp_ktx] at d
    exact d
  screen := by
    intro n r lr
    obtain ⟨u, c⟩ := roll_cell lr
    obtain ⟨h, j⟩ := dial_test z c
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [fst_integralZ]
      change (∫ᶻ t in 0..cycle, r t * (a.2 t).1 n) = 0
      unfold Stripe at sa
      simp [sa]
    · rw [snd_integralZ, fst_integralZ]
      exact h
    · rw [snd_integralZ, snd_integralZ]
      exact j

omit z

namespace Mount

variable [KShellTheory] [SS.ToolsTheory] [ElemTheory]
variable [WidthTheory] [Cal.ZoomTheory] [EE.Theory]
variable {N : Panel} {U : Profile N.q}
variable (g : Mount (N := N) (basic U.worthy) a) (g' : Mount U a) (yaw : U.yaw = N.q.width)
include g g' yaw

theorem bend_hollow {k h} (d : Feed (N := N) (basic U.worthy) (signal k))
    (d' : Feed U (signal k)) (w : Wide cycle N.q.width h) (zh : HollowPair cycle U.q h) :
    HollowPair cycle U.q (bend N a (signal k) h) := by
  have l := lit U.worthy w
  refine hollow_of ?_ yaw (g.lit_bend d l).wide (stripe_bend _ _ _ _)
  intro j lj
  rw [g.reciprocity d l (lit U.worthy lj.wide)]
  exact work_hollow (g'.lit_bend d' lj) (stripe_bend _ _ _ _) w.neat zh

theorem repair_hollow {D} (d : Feed (N := N) (basic U.worthy) (repair D))
    (w : NeatF cycle D) (zh : HollowF cycle U.q D) :
    HollowPair cycle U.q (forward N a (repair D)) := by
  refine hollow_of ?_ yaw (g.lit_forward d).wide (stripe_forward _ _ _)
  intro j lj
  rw [g.potential d (lit U.worthy lj.wide) U.hi g' lj (fun _ => tax_hollow w zh)]
  change dRecord N a 0 j = 0
  have e (b) : record N b 0 = 0 := (record_linear N b).map_zero
  simp only [dRecord, e, difZ_const]

end Mount

end

/-! ## Realizing the relay specification

Use profiles to run the width queries; frozen parameter tiles
for joint lifts; slot tiles for paths.
-/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext Filter

variable [Request] [Design] [Block]
variable {p : Pilot} {N : Panel} {W : Profile N.q} {M : Marks}
variable {u v : ℝ} {T : K} {k : Signal} {a h : Pair} {D : Defect}

/-! ### Width queries -/

def tilt (w : p.Worthy) (r : 0 ≤ u) : Profile p :=
  { basic w with yaw := u, pos := r }

def liftTime (w : p.Worthy) (q : K → ℝ) (lo : ∀ t, -life ≤ q t) (hi : ∀ t, q t ≤ 0) :
    Profile p :=
  { basic w with q, lo, hi }

def pick (w : p.Worthy) (T : K) (lo : -life ≤ u) (hi : u ≤ 0) :=
  liftTime w (fun t => if t = T then u else 0)
    (fun _ => by split; exact lo; price [])
    (fun _ => by split; exact hi; exact le_rfl)

theorem picked {w : p.Worthy} {lo hi}
    (h : Lit (pick w T (u := u) lo hi) a) : Scan T u a := by
  simpa [pick, liftTime] using h.scan T

theorem tilted {w : p.Worthy} {r : 0 ≤ u}
    (ha : Wide cycle p.width a) (y : Yaw u a) : Lit (tilt w r) a :=
  ⟨ha, y, ha.scan⟩

def Range (W : Profile N.q) (k : Signal) : Prop :=
  ∀ t, W.q t ≠ 0 → SigScan N k t (W.q t)

theorem range_basic {w : N.q.Worthy} : Range (N := N) (basic w) k :=
  fun _ h => (h rfl).elim

theorem range_tilt {w : N.q.Worthy} {r : 0 ≤ u} :
    Range (N := N) (tilt w r) k :=
  fun _ h => (h rfl).elim

theorem range_pick {w : N.q.Worthy} {lo hi} (s : SigScan N k T u) :
    Range (N := N) (pick w T (u := u) lo hi) k := by
  intro t
  simp only [pick, liftTime]
  split
  · subst t; exact fun _ => s
  · simp

theorem Permit.extend (l : Permit N M) (tone : Tone N k)
    (s : ∀ t, W.q t ≠ 0 → Hol k (disc (life + W.q t) (ftn*t))) :
    (bandTile M W).Val k := by
  refine l.band tone fun t => ?_
  by_cases e : W.q t = 0
  · refine (tone.on _ l.marks (ftn*t)).mono ?_
    rw [← l.rad_disc, e]
    exact disc_anti (by price [l.fine])
  · exact s t e

theorem permit (g : Ready N a) (m : N.marks = some M) : Permit N M :=
  ⟨(g.cal M m).tested, m⟩

theorem ticket (l : Permit N M) (s : Range W k) : Ticket N M W :=
  ⟨l, fun i => l.extend (l.tone i) (fun t e => (s t e).2 M l.marks i)⟩

variable [AxK.Theory]

theorem power (s : Range W k) (tone : Tone N k) (p : SigCost v k) :
    Watt W v (signal k) :=
  ⟨fun l => Music.single (l.toPermit.extend tone (fun t e => (s t e).1)) p,
    fun _ => Cell.zero, fun _ _ _ _ _ _ => rfl⟩

variable [GenericTheory]

theorem feed (s : Range W k) (tone : Tone N k) : Feed W (signal k) :=
  let ⟨_, p⟩ := tone_cost tone
  (power s tone p).feed

theorem input {w : N.q.Worthy} (tone : Tone N k) :
    Feed (N := N) (basic w) (signal k) :=
  feed range_basic tone

variable [ArcTheory] [KmanTheory]

omit [GenericTheory] in
theorem picked_lit {w : p.Worthy} {lo hi} (ha : Wide cycle p.width a) (s : Scan T u a) :
    Lit (pick w T (u := u) lo hi) a := by
  refine ⟨ha, (lit w ha).yaw, fun t => ?_⟩
  simp only [pick, liftTime]
  split; · subst t; exact s
  exact ha.scan _

omit [GenericTheory] in
theorem picked_litF {w : p.Worthy} {lo hi} (ha : WideF cycle p.width D) (s : ScanF T u D) :
    LitF (pick w T (u := u) lo hi) D := by
  refine ⟨ha, (litF w ha).yaw, fun t => ?_⟩
  simp only [pick, liftTime]
  split; · subst t; exact s
  exact ha.scan _

variable [KShellTheory]

theorem power_repair (h : Wanted N D) (l : LitF W D) (p : CostF v D) :
    Watt W v (repair D) :=
  ⟨fun _ => Cell.zero, fun _ => l.film p, fun _ _ _ => h.short⟩

theorem feed_repair (h : Wanted N D) (l : LitF W D) :
    Feed W (repair D) :=
  let ⟨_, p⟩ := l.cost
  (power_repair h l p).feed

theorem inbox {w : N.q.Worthy} (h : Wanted N D) :
    Feed (N := N) (basic w) (repair D) :=
  feed_repair h (litF w h.wide)

theorem silent {D'} (h : Feed W (repair D)) (k : Feed W (repair D'))
    (s : EqOn D D' cabin) (r) : Watt W r (repair D' - repair D) := by
  rw [← map_sub]
  have l := k.add (h.smul (-1))
  rw [neg_one_smul, ← sub_eq_add_neg, ← map_sub] at l
  obtain ⟨_, l⟩ := l
  refine ⟨fun _ => Cell.zero, fun t => Field.resize (l.defect t) ?_, l.short⟩
  intro _ _ x hx
  change Price _ (D' x - D x)
  rw [s hx, sub_self]
  exact .zero

variable [IntegrationTheory] [ElemTheory] [KBridgeTheory] [SS.ToolsTheory]
variable (g : Ready N a)
include g

theorem mount (s : Range W k) (l : Lit W a) : Mount W a :=
  fun _ m => (ticket (permit g m) s).broadcast g l

theorem base : Mount (N := N) (basic g.worthy) a :=
  mount g (range_basic (k := 0)) (lit g.worthy g.wide)

theorem stable {b} (wb : Wide cycle N.q.width b) (p : Cost postage (b-a)) :
    Ready N b := by
  have t := (base g).ball ((lit g.worthy wb).sub (lit _ g.wide)) (p.mono (by price []))
  rw [add_sub_cancel] at t
  exact ⟨g.worthy, wb, fun M m => ((t M m).ready zero_mem_delta).cal M m⟩

end

section

/-! ### Relay operations -/

open ZoomCalc Kin AxK Kiosk Tile Set Ext

variable [Request] [Design] [Block]

@[instance_reducible] def feedback : Feedback where
  pulseLoad N a k := forward N a (signal k)
  patch N a D := forward N a (repair D)

attribute [local instance] feedback

theorem load_impulse (N a k) : impulse N a k = forward N a (signal k) := by
  unfold impulse
  split
  next m => simp only [forward, m]
  rfl

theorem load_patch (N a D) : patch N a D = forward N a (repair D) :=
  rfl

theorem load_dif (N a k h) : dImpulse N a k h = bend N a (signal k) h := by
  unfold dImpulse
  simp only [load_impulse]
  rfl

theorem silent_even (k) : EvenV (signal k).2 := by
  intro x _
  change 0 = parity 0
  simp [parity]

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory]
variable [AxK.Theory] [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]
variable [WidthTheory] [Cal.ZoomTheory] [EE.Theory]
variable {N : Panel} {a h : Pair} {k : Signal} {D : Defect}
variable (g : Ready N a)
include g

theorem output (t : Tone N k) : Impulse N a k := by
  have G := base g
  have d := input (w := g.worthy) t
  constructor <;> rw [load_impulse]
  · exact (G.lit_forward d).wide
  · exact fun h => G.even d h (silent_even _)
  · intro p hp y
    have r := range_tilt (N := N) (w := g.worthy) (r := hp) (k := k)
    exact ((mount g r (tilted g.wide y)).lit_forward (feed r t)).yaw
  · intro T u lo hi s sc
    have r := range_pick (w := g.worthy) (lo := lo) (hi := hi) s
    exact picked ((mount g r (picked_lit g.wide sc)).lit_forward (feed r t))
  · exact G.stop d
  · exact fun h => G.cost (power range_basic t h)
  · exact fun w => G.gradient d (lit _ w)
  · exact G.compat g.wide.neat d

theorem differential (t : Tone N k) (w : Wide cycle N.q.width h) :
    Differential N a k h := by
  have G := base g
  have d := input (w := g.worthy) t
  have l := lit g.worthy w
  constructor <;> simp only [load_dif]
  · exact (G.lit_bend d l).wide
  · exact fun ea eh => G.bend_even d l ea eh (silent_even _)
  · intro p hp y yh
    have r := range_tilt (N := N) (w := g.worthy) (r := hp) (k := k)
    exact ((mount g r (tilted g.wide y)).lit_bend (feed r t) (tilted w yh)).yaw
  · intro T u lo hi s sc sh
    have r := range_pick (w := g.worthy) (lo := lo) (hi := hi) s
    exact picked ((mount g r (picked_lit g.wide sc)).lit_bend (feed r t) (picked_lit w sh))
  · exact G.bend_stop d l
  · intro _ _ p q
    exact (G.bend_film (power range_basic t p) l q).plays.cost zero_mem_delta
  · intro q s
    let U := liftTime g.worthy q (fun T => (s T).1) (fun T => (s T).2.1)
    have r : Range (N := N) U k := fun T _ => (s T).2.2.1
    have m := mount g r ⟨g.wide, (lit g.worthy g.wide).yaw, fun T => (s T).2.2.2⟩
    exact G.bend_hollow m rfl d (feed r t) w
  · exact fun w' => G.reciprocity d l (lit _ w')

theorem fixup (h : Wanted N D) : Repair N a D := by
  have G := base g
  have d := inbox (w := g.worthy) h
  have b := G.balances d h.present
  constructor <;> simp only [load_patch]
  · exact (G.lit_forward d).wide
  · exact G.even d
  · intro p hp y yd
    have m := mount g (range_tilt (r := hp) (w := g.worthy) (k := 0)) (tilted g.wide y)
    exact (m.lit_forward (feed_repair h ⟨h.wide, yd, h.wide.scan⟩)).yaw
  · intro T u lo hi s sc sd
    have r := range_pick (w := g.worthy) (lo := lo) (hi := hi) s
    exact picked ((mount g r (picked_lit g.wide sc)).lit_forward
      (feed_repair h (picked_litF h.wide sd)))
  · exact G.short d
  · exact fun p => G.cost (power_repair h (litF _ h.wide) p)
  · intro q s
    let U := liftTime g.worthy q (fun T => (s T).1) (fun T => (s T).2.1)
    have r : Range (N := N) U 0 := fun T _ => (s T).2.2.1
    have m := mount g r ⟨g.wide, (lit g.worthy g.wide).yaw, fun T => (s T).2.2.2⟩
    exact G.repair_hollow m rfl d h.wide.neat
  · exact b.div
  · exact b.time
  · exact b.axis

theorem service : Console N a := by
  have G := base g
  have diff {b} (w : Wide cycle N.q.width b) :
      Lit (basic g.worthy) (b-a) := (lit _ w).sub (lit _ g.wide)
  constructor <;> try simp only [load_impulse, load_patch, load_dif, map_zero, map_add, map_smul]
  · exact output g
  · exact differential g
  · exact fixup g
  · exact G.zero
  · exact fun t u => G.add (input t) (input u)
  · exact fun t => G.smul (input t)
  · exact fun t => G.bend_zero (input t)
  · exact fun t h j => G.bend_add (input t) (lit _ h) (lit _ j)
  · exact fun t h => G.bend_smul (input t) (lit _ h)
  · exact fun h => G.zero_bend (lit _ h)
  · exact fun t u h => G.add_bend (input t) (input u) (lit _ h)
  · exact fun t h => G.smul_bend (input t) (lit _ h)
  · exact fun _ => G.zero
  · exact fun d e => G.add (inbox d) (inbox e)
  · exact fun d => G.smul (inbox d)
  · exact stable g
  · intro k u v b t p w
    exact G.stable_price (e := signal k) (power range_basic t p) (diff w)
  · exact fun b => record_same G (diff b.wide)
  · exact fun t b => G.same (input t) (diff b.wide)
  · exact fun t b s h j => G.same_bend (base b) (input t) (diff b.wide) s (lit _ h) (lit _ j)
  · exact fun b s d e z => (G.same (inbox d) (diff b.wide) s).trans
      ((base b).fruitless (inbox d) (silent (inbox d) (inbox e) z))

end

/-! ### Families -/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext

variable [Request] [Design] [Block]
variable {N : Panel}
variable {X X' : Type} [Reps X X'] {s : Set X} {c : X → Pair}
variable {k : X → Signal} {D : X → Defect} {v : ℝ}

theorem joint_empty : Joint ∅ c := by
  constructor
  · unfold JointF
    rw [empty_prod]
    exact (LiftsOn.const 0).congr (by simp)
  · unfold JointK
    rw [empty_prod]
    exact (LiftsOn.const 0).congr (by simp)

def spool (f : K → Signal) : K → Signal :=
  fun z t => ZoomCalc.shiftZ (fun u => f u t) z

theorem spool_zero (f) : spool f 0 = variation f := by
  funext t
  rw [spool, ZoomCalc.shiftZ, slopeZ_zero]; rfl

theorem signal_path (f z) :
    signal (f 0) + z • signal (spool f z) = signal (f z) := by
  rw [← map_smul, ← map_add]
  refine congrArg signal (funext fun t => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, spool, smul_shiftZ, add_sub_cancel]

variable [AxK.Theory] {w : N.q.Worthy}

theorem signal_joint (h : ∀ i ∈ s, Tone N (k i) ∧ SigCost v (k i))
    (j : LiftsOn (Function.uncurry k) (s ×ˢ univ)) :
    Drive (N := N) (basic w) (frozen s) v (fun i => signal (k i)) where
  music l := Music.frozen_family
    (fun i hi => l.band_plain (h i hi).1 (fun _ => rfl))
    (fun i hi => (h i hi).2) j
  defect _ := Cell.zero
  short _ _ _ _ _ _ := rfl

variable [ArcTheory]

omit [AxK.Theory] in
theorem spool_path {f} (h : PathTone N f) : PathTone N (spool f) where
  tone z hz := by
    by_cases e : z = 0
    · rw [e, spool_zero]
      exact tone_variation h
    have r : spool f z = z⁻¹ • (f z - f 0) :=
      funext fun _ => shift_val _ e
    rw [r]
    exact tone_smul (tone_sub (h.tone z hz) (h.tone 0 zero_mem_delta)) _
  arc t := (h.arc t).shift
  cost := by
    obtain ⟨v, p⟩ := h.cost
    exact ⟨v, fun z hz t => (h.arc t).price_shift (fun _ g => p _ g t) z hz⟩

theorem signal_slot {f} (h : PathTone N f) :
    ∃ v, Drive (N := N) (basic w) slot v (fun z => signal (f z)) :=
  let ⟨_, p⟩ := h.cost
  ⟨_, fun l => Music.in_slot (fun _ hz => l.band_plain (h.tone _ hz) (fun _ => rfl)) p h.arc,
    fun _ => Cell.zero, fun _ _ _ _ _ _ => rfl⟩

variable [GenericTheory] [KmanTheory] [KShellTheory]

theorem repair_joint (h : ∀ i ∈ s, Wanted N (D i) ∧ CostF v (D i)) (j : JointF s D) :
    Drive (N := N) (basic w) (frozen s) v (fun i => repair (D i)) :=
  ⟨fun _ => Cell.zero,
    fun _ => Field.frozen (fun i hi => litF _ (h i hi).1.wide) (fun i hi => (h i hi).2) j,
    fun _ i hi => (h i hi).1.short⟩

theorem repair_slot {f} (h : ∀ z ∈ delta, Wanted N (f z) ∧ CostF v (f z)) (p : PathF f) :
    Drive (N := N) (basic w) slot v (fun z => repair (f z)) :=
  ⟨fun _ => Cell.zero,
    fun _ => Field.in_slot (fun i hi => litF _ (h i hi).1.wide) (fun i hi => (h i hi).2) p,
    fun _ i hi => (h i hi).1.short⟩

variable [IntegrationTheory] [ElemTheory] [KBridgeTheory] [SS.ToolsTheory]

theorem station_joint (ne : s.Nonempty) (h : ∀ i ∈ s, Ready N (c i)) (j : Joint s c) :
    ∃ w, Station (N := N) (basic w) (frozen s) c := by
  obtain ⟨i, hi⟩ := ne
  refine ⟨(h i hi).worthy, fun M m => ?_⟩
  have g z hz := ((h z hz).cal M m).close
  exact {
    toFilm := Film.frozen (fun z hz => lit _ (h z hz).wide) (fun z hz => (g z hz).cost) j
    near := fun e => g _ e
    ticket := (base (h i hi) M m).ticket
    aligned := fun e => (base (h _ e) M m).aligned zero_mem_delta
  }

theorem station_slot {f} (h : PathReady N f) :
    Station (N := N) (basic (h.ready _ zero_mem_delta).worthy) slot f := by
  intro M m
  have g z hz := ((h.ready z hz).cal M m).close
  exact {
    toFilm := Film.in_slot (fun z hz => lit _ (h.ready z hz).wide)
      (fun z hz => (g z hz).cost) h.path
    near := fun e => g _ e
    ticket := (base (h.ready _ zero_mem_delta) M m).ticket
    aligned := fun e => (base (h.ready _ e) M m).aligned zero_mem_delta
  }

end

/-! ### Relay providers -/

section

open ZoomCalc Kin Tile Set Ext

attribute [local instance] feedback

variable [Request] [Design] [Block] [Wave.Loom]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory]
variable [AxK.Theory] [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]
variable [WidthTheory] [Cal.ZoomTheory] [EE.Theory]

theorem relay : RelayTheory where
  record_linear := record_linear
  console := service
  tone_zero := tone_zero
  tone_add := tone_add
  tone_sub := tone_sub
  tone_smul := tone_smul
  tone_cost := tone_cost
  tone_variation := tone_variation
  frame_lifts := frame_lifts
  predict := predict
  pred_stable m l := Permit.pred_stable ⟨l, m⟩
  arc_record h k :=
    let ⟨_, d⟩ := signal_slot (w := (h.ready _ zero_mem_delta).worthy) k
    (account_view.cell (station_slot h) d).arc ⟨.id, fun _ hz => hz⟩
  var_record h k := by
    have w := (h.ready _ zero_mem_delta).worthy
    obtain ⟨_, d⟩ := signal_slot (w := w) k
    obtain ⟨_, r⟩ := signal_slot (w := w) (spool_path k)
    have e := (account_view.path (station_slot h) d r (signal_path _)).difZ
    rw [spool_zero] at e
    exact e
  path_impulse h k := by
    simp only [load_impulse]
    obtain ⟨_, d⟩ := signal_slot (w := (h.ready _ zero_mem_delta).worthy) k
    exact ((station_slot h).run d).path
  var_impulse h k := by
    simp only [load_impulse, load_dif]
    have w := (h.ready _ zero_mem_delta).worthy
    obtain ⟨_, d⟩ := signal_slot (w := w) k
    obtain ⟨_, r⟩ := signal_slot (w := w) (spool_path k)
    simpa only [spool_zero] using (station_slot h).change d r (signal_path _)
  path_patch h k p := ((station_slot h).run (repair_slot k p)).path
  joint_record := by
    intro X R _ s N f k v h j q l
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact (LiftsOn.const 0).congr (by simp)
    obtain ⟨_, g⟩ := station_joint ne h j
    exact (account_view.cell g (signal_joint q l)).lifts
  joint_impulse := by
    intro X R _ s N f k v h j q l
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact joint_empty
    obtain ⟨_, g⟩ := station_joint ne h j
    simp only [load_impulse]
    exact (g.run (signal_joint q l)).plays.joint
  joint_patch := by
    intro X R _ s N f k v h j q l
    rcases s.eq_empty_or_nonempty with rfl|ne
    · exact joint_empty
    obtain ⟨_, g⟩ := station_joint ne h j
    exact (g.run (repair_joint q l)).plays.joint

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Paneling.feedback
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.Paneling.relay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling
