module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarTransport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarStage

/-!
# Reads in Gaussian coordinates

Remove the Gaussian map by taking its pullback metric as an input.
`ribbon` is the uncalibrated reading in this setting — we can do
all our calculations with it without yet imposing that the metric
has Gaussian normal form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile StageFloor Set
open scoped Matrix

variable [Request] [Design] [Block]

open Tram hiding tempo

/-! ## The reading -/

def slipRate (d : Dials) (T : K) : K :=
  -(dialV d T) / dialL d T

def senseTap (w : ℝ) (d : Dials) (g : Inn) (τ : TestFn) (i : Fin 2) (T φ : K) :=
  sense (dialL d T)⁻¹ (slipRate d T) φ τ (readout w g T i)

/-- Frame measurements. -/
def samples (N : Panel) (d : Dials) (g : Inn) (T φ : K) : N.reader.Sample :=
  fun j i k => (sift d)^[j.val] (senseTap N.q.width d g (N.reader.test k) i) T φ

def decoded (N : Panel) (c : Pair) (T φ : K) : Spectrum :=
  N.reader.decode (samples N c.2 c.1 T φ)

def imageField (N : Panel) (c : Pair) (T : K) : Spectrum :=
  rev⁻¹ • ∫ᶻ φ in 0..rev,
    Spectrum.observe (turntable (-φ)) (decoded N c T φ)

def received (N : Panel) (M : Marks) (c : Pair) (x : KV 2) (k : Signal) (T : K) : K :=
  Spectrum.dot
    (Spectrum.observe (turntable (-angle c.2 T - M.step x 1)) (imageField N c T))
    (k (clock c.2 T + M.step x 0))

def ribbon (N : Panel) (M : Marks) (c : Pair) (x : KV 2) (k : Signal) : K :=
  ftn * ∫ᶻ T in 0..cycle, tempo c.2 T * received N M c x k T

variable {N : Panel} {M : Marks}

/-- Transition to the Gaussian frame. -/
def plated (p : Pilot) (c : Pair) : Pair :=
  (gauze p.width c.1, c.2)

theorem raw_samples (N c T φ) :
    rawJets N.q.width N.reader c T φ = samples N c.2 (plated N.q c).1 T φ := by
  have e k i : tap N.q.width c (N.reader.test k) i =
      senseTap N.q.width c.2 (plated N.q c).1 (N.reader.test k) i :=
    funext fun _ => funext fun _ => tap_sense ..
  unfold rawJets samples
  simp only [e]

theorem through_image (N : Panel) (c) :
    auspice N.q.width N.reader c = imageField N (plated N.q c) := by
  unfold auspice
  simp only [raw_samples]
  rfl

theorem rpt_ribbon (N c M x) :
    rpt N c (M.step x) = ribbon N M (plated N.q c) x := by
  unfold rpt
  rw [through_image]
  rfl

def ribbonL (N : Panel) (M : Marks) (c : Pair) (x : KV 2) : Signal →ₗ[K] K where
  toFun := ribbon N M c x
  map_add' := by
    intros
    simp only [ribbon, received, Pi.add_apply, Spectrum.dot_add, mul_add, integralZ_add]
  map_smul' := by
    intro r k
    simp only [ribbon, received, Pi.smul_apply, Spectrum.dot_smul, RingHom.id_apply,
      smul_eq_mul, mul_left_comm _ r, integralZ_const_mul]

theorem record_linear (N c) : IsLinearMap K (record N c) := by
  cases g : N.marks with
  | none =>
    constructor <;> intros <;> simp [record, g]
  | some M =>
    have e : record N c = (ribbonL N M (plated N.q c)
        (Classical.epsilon fun x => Price 0 x ∧ upd N c M x = 0)) := by
      funext k
      simp only [record, g, origin, rpt_ribbon]
      rfl
    rw [e]
    exact LinearMap.isLinear _

/-! ## Estimates -/

variable {X X' : Type} [Reps X X'] {S : Tile X}
variable {u v : ℝ} {c : X → Pair} {x : X → KV 2} {k : X → Signal}

abbrev decodeTile (N : Panel) : Tile N.reader.Sample :=
  analytic (disc (-lumen) 0)

theorem decoder_cell (r : N.reader.Ok) :
    (decodeTile N).Cell (-9*life) N.reader.decode where
  lifts := r.decode.liftsOn
  price h := r.price _ h
  eq h := congrArg _ h.2.2
  arc h := r.decode.hol 0 mem_disc_self h.1 h.2

variable [AxK.Theory]

theorem Profile.ground {p : Pilot} (W : Profile p) :
    ((W.desk S).prod sky).Map (W.room S)
      (fun z => (z.1.1, face z.1.2 z.2)) := by
  have h : sky.Val (fun n => (3 : K) • n.val) :=
    Val.frozen ((LiftsOn.const _).smul LiftsOn.id.ksph_val)
  apply (W.hall S).in_tx .fst (h.comp .snd)
  intro a ha
  obtain ⟨n, _, e⟩ := ha.2
  change (fun z => (a z).2) = _ at e
  simp only [show ∀ z, (a z).2 = n from congrFun e]
  exact .const (by rw [krad_ray (by norm_num)]; exact floor_three)

variable [ArcTheory]

theorem Bright.ratio {p : Pilot} {W : Profile p} (B : Bright W S c) :
    (W.desk S).Cell 0 (fun z => slipRate (c z.1).2 z.2) := by
  simp only [slipRate, div_eq_mul_inv]
  exact (B.V.neg.mul B.Li).mono (by price [])

variable [ElemTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]

section

variable {p : Pilot} {W : Profile p} {g : X → Inn}

omit [KBridgeTheory] in
theorem Field.raw (h : Field W S u g) (i) :
    ((W.desk S).prod sky).Cell (-2*p.width+u)
      (fun z => readout p.width (g z.1.1) z.1.2 i z.2) := by
  refine ((cell_readout h i).comp W.ground).congr ?_
  intro z _
  dsimp only
  rw [ptr_face]
  rfl

theorem Bright.tap_cell (B : Bright W S c) (h : Field W S u g)
    {τ} (ht : GoodTest τ) (i) :
    Echoes W S (-2*p.width+u) (fun a => senseTap p.width (c a).2 (g a) τ i) := by
  have m : ((mirror W S).prod sky).Map ((W.desk S).prod sky) (fun z => (z.1.1, z.2)) :=
    .pair (.comp .fst .fst) .snd
  have raw := (h.raw i).comp m
  have d := cell_sense (S := mirror W S) (ψ := Prod.snd)
    (M := fun z => readout p.width (g z.1.1) z.1.2 i)
    ht (B.Li.comp .fst) (B.ratio.comp .fst) (wheel.comp .snd)
    raw
  exact d

end

variable {W : Profile N.q}

namespace Bright

variable (B : Bright W S c) (r : N.reader.Ok)
include B r

theorem sample_probe {g} (h : Field W S u g) :
    (mirror W S).Cell (-2*N.q.width+u)
      (fun z => samples N (c z.1.1).2 (g z.1.1) z.1.2 z.2) :=
  Cell.pi fun j => Cell.pi fun i => Cell.pi fun l =>
    (B.tap_cell h (r.test l) i).sift_iter B j.val

theorem sample_cell :
    (mirror W S).Cell (-2*N.q.width)
      (fun z => samples N (c z.1.1).2 (c z.1.1).1 z.1.2 z.2) :=
  (B.sample_probe r B.bulk).mono (by price [])

theorem dial_in :
    (mirror W S).Map (decodeTile N)
      (fun z => samples N (c z.1.1).2 (c z.1.1).1 z.1.2 z.2) :=
  (B.sample_cell r).toVal.map fun _ h =>
    mem_disc.mpr (by rw [sub_zero]; exact ((B.sample_cell r).price h).high (by price [W.thin]))

theorem decoded_cell :
    (mirror W S).Cell (-9*life)
      (fun z => decoded N (c z.1.1) z.1.2 z.2) :=
  (decoder_cell r).comp (B.dial_in r)

theorem portrait :
    (mirror W S).Cell (-9*life)
      (fun z => Spectrum.observe (turntable (-z.2)) (decoded N (c z.1.1) z.1.2 z.2)) :=
  ((platen.comp minus_spin).comp .snd).observe (B.decoded_cell r)

theorem image_cell :
    (W.desk S).Cell (-9*life) (fun z => imageField N (c z.1) z.2) :=
  (B.portrait r).average rev_price

end Bright

namespace Permit

variable (L : Permit N M) (B : Bright W S c) (hx : S.Cell 0 x)
include L B hx

omit [ElemTheory] [KmanTheory] [KBridgeTheory] in
theorem declination :
    (W.desk S).Cell 0
      (fun z => turntable (-angle (c z.1).2 z.2 - M.step (x z.1) 1)) :=
  (B.turn.neg.sub (((L.step₁ hx).mono (by norm_num)).comp .fst)).table

omit [ElemTheory] [KmanTheory] [KBridgeTheory] in
theorem hear (hk : Music M W S v k) :
    (W.desk S).Cell v
      (fun z => k z.1 (clock (c z.1).2 z.2 + M.step (x z.1) 0)) :=
  hk.comp (.pair .fst (B.tune L hx))

theorem receiver (hk : Music M W S v k) :
    (W.desk S).Cell (v - 9*life)
      (fun z => received N M (c z.1) (x z.1) (k z.1) z.2) :=
  (((L.declination B hx).observe
    (B.image_cell L.reader)).contract (L.hear B hx hk)).mono (by price [])

theorem bill (hk : Music M W S v k) :
    S.Cell (v - 9*life) (fun i => ribbon N M (c i) (x i) (k i)) :=
  ((Cell.const (Price.mon life)).mul
    ((B.pace.mul (L.receiver B hx hk)).interval
      (u := -life) (a := 0) (b := cycle) (by rw [sub_zero]; exact cycle_price.price))).mono
      (by price [])

end Permit

end Paneling
end

/-! ## Plating -/

section
namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile StageFloor Set
open scoped Matrix
open Tram hiding tempo

variable [Request] [Design] [Block] [AxK.Theory]

variable {X X' : Type} [Reps X X'] {S : Tile X}
variable {p : Pilot} {W : Profile p} {c : X → Pair}

structure Live (W : Profile p) (S : Tile X) (c : X → Pair) : Prop
    extends Film W S 0 c where
  near {i} : i ∈ S.dom → NearPilot p (c i)

namespace Live

variable (h : Live W S c)
include h

theorem bright : Bright W S c :=
  ⟨h.toFilm, fun g => beat_of (h.near g)⟩

theorem reindex {Y Y' : Type} [Reps Y Y'] {U : Tile Y} {r}
    (hr : U.Map S r) : Live W U (fun j => c (r j)) :=
  ⟨h.toFilm.reindex hr, fun g => h.near (hr.mem g)⟩

variable [ArcTheory] [KShellTheory] [SS.ToolsTheory] [KmanTheory]

theorem line : ∃ q, Line (W.hall S) q (fun i => (c i).1) := by
  obtain ⟨u, hu, close⟩ := W.worthy.close
  refine Line.of_closed W.width h.bulk (fun _ g => h.sym g.1.1 _)
    ⟨min 1 u, lt_min (by norm_num) hu, ?_⟩
  rintro ⟨i, x⟩ g hx
  have d : ExactPrice (-0) (srad x) := by
    rw [neg_zero]; exact floor_exact W.width.le (subset_kThick hx)
  have e := close x (.inl hx.1) 0 d 0 (by decide) 0 .zero
  rw [iterZ_zero, mul_zero, add_zero] at e
  exact (((h.near g.1.1).bulk x hx).mono (min_le_left ..)).sub_trans (e.mono (min_le_right ..))

variable [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem plate : Bright W S (fun i => plated p (c i)) := by
  obtain ⟨_, l⟩ := h.line
  refine {
    bulk := l.gauze_cell
    screen := h.screen
    sym := ?_
    beat := fun e => h.bright.beat e
  }
  intro i hi x hx
  have e := l.sym (l.chute_slip.mem (Profile.close hi hx))
  change Matrix.IsSymm (gauze (W.hall S).w _ _)
  unfold gauze gpull Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, e.eq]

end Live

variable [ArcTheory] [KShellTheory] [SS.ToolsTheory] [KmanTheory]
variable [ElemTheory] [GenericTheory] [IntegrationTheory] [KBridgeTheory]

theorem frame_lifts {r : Reader} {a T}
    (hp : p.Worthy) (hr : r.Ok)
    (hw : Wide cycle p.width a) (hn : NearPilot p a) :
    Lifts (fun φ => r.decode (rawJets p.width r a T φ)) := by
  let N : Panel := ⟨p, r, none⟩
  let W : Profile N.q := basic hp
  have h : Live W slot (fun _ => a) :=
    ⟨(lit hp hw).film hn.cost, fun _ => hn⟩
  change Lifts (fun φ => N.reader.decode (rawJets N.q.width N.reader a T φ))
  simp only [raw_samples]
  exact ((h.plate.decoded_cell (N := N) hr).at_i
    (i := (0, T)) ⟨zero_mem_delta, trivial⟩).lifts

end Paneling
end

/-! ## Calibration -/

section
namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile Set
open scoped Matrix

variable [Request] [Design] [Block]

abbrev pad : Tile (KV 2) :=
  analytic {x | Price 0 x}

theorem pad_cell : pad.Cell 0 (fun x => x) :=
  ⟨.analytic_id, fun g => g⟩

def Aligned (f : KV 2 → KV 2) : Prop :=
  ∀ x, Price 0 x → Price 1 (f x - x)

def jog (f : KV 2 → KV 2) (x : KV 2) :=
  x - f x

theorem pad_at {A A' : Type} [Arcs A] [Reps A A'] {f} (hf : pad.Val (A := A) f) {x}
    (hx : Price 0 x) : HolAt f x :=
  hf.hol.atZ ⟨0, fun _ g =>
    by simpa only [sub_add_cancel, mem_ofPred] using (mem_disc.mp g).price.add hx⟩

variable [ArcTheory]

theorem aligned_iff [IntegrationTheory] {f : KV 2 → KV 2} (hf : pad.Val f) :
    Aligned f ↔ Price 1 (f 0) ∧
      ∀ x y, Price 0 x → Price 0 y → Price 1 (difZ f x y - y) := by
  have g := hf.sub Val.analytic_id
  constructor
  · intro h
    refine ⟨by simpa only [sub_zero] using h _ .zero, fun x y hx hy => ?_⟩
    have e := g.hol.price_difZ_line h (x := x) (v := y)
      (fun _ hz => hx.add (by simpa only [zero_add] using (High.price hz).smul hy))
    rwa [(pad_at hf hx).difZ_sub HolAt.id, difZ_id] at e
  · rintro ⟨h₀, h⟩ x hx
    have a t (ht : Price 0 t) : Price 0 ((t : K) • x) := by
      simpa only [zero_add] using ht.smul hx
    have r : Tram.Runs {t : K | Price 0 t} (fun t => f (t • x) - t • x)
        (fun t => difZ f (t • x) x - x) := by
      refine ⟨g.lifts.comp (.smul .id (.const _)) (fun t => a t), ?_⟩
      intro t ht
      have d : HasDifZ (fun t => t • x) t 1 x := by
        simpa using (HasDifZ.id (x := t) (v := 1)).smul (.const x)
      exact (d.comp (pad_at hf (a _ ht))).sub d
    have m : uIcc 0 1 ⊆ {t : K | Price 0 t} := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      change Price 0 t; zprice +sign [ht.1, ht.2]
    have e := r.price m (w := 0) (by rw [sub_zero]; exact .one)
      (fun _ ht => h _ _ (a _ ht) hx)
    simp only [one_smul, zero_smul, sub_zero, add_zero] at e
    simpa only [sub_add_cancel] using e.add h₀

omit [ArcTheory] in
theorem jog_price {f : KV 2 → KV 2} (h : Aligned f) {x} (hx : Price 0 x) :
    Price 1 (jog f x) :=
  (h _ hx).sub_symm

def dialed (f : KV 2 → KV 2) :=
  Classical.epsilon fun x => Price 0 x ∧ f x = 0

namespace Aligned

variable {f : KV 2 → KV 2} (h : Aligned f) (hf : pad.Val f)
include h hf

theorem lip : PriceLip 1 (jog f) pad.dom := by
  intro x hx y hy u g
  have m : pad.Val (jog f) := Val.analytic_id.sub hf
  rw [add_comm]
  refine m.hol.price_sub_scaled (fun _ => jog_price h) hx hy (fun _ ht => ?_)
  change Price 0 (_ : KV 2)
  refine Price.add hy ?_
  simpa only [neg_add_cancel, zero_add] using (High.price ht).smul ((Price.mon (-u)).smul g)

theorem basin : BasinZ (jog f) pad.dom :=
  ⟨⟨0, show Price 0 (0 : KV 2) from Price.zero⟩, .price 0, fun _ _ _ _ => exists_price _,
    fun _ hx => (jog_price h hx).mono zero_le_one,
    _, zero_lt_one, h.lip hf⟩

theorem spec : Price 0 (dialed f) ∧ f (dialed f) = 0 := by
  have b := h.basin hf
  refine Classical.epsilon_spec (p := fun x => Price 0 x ∧ f x = 0) ⟨_, b.mem, ?_⟩
  exact sub_eq_self.mp b.fixed

theorem dialed_eq : dialed f = fixedZ (jog f) pad.dom :=
  ((h.basin hf).eq (h.spec hf).1 (sub_eq_self.mpr (h.spec hf).2)).symm

theorem stable {x u} (hx : Price 0 x) (g : Price u (f x)) :
    Price u (dialed f - x) := by
  apply ((h.basin hf).price_iff (h.spec hf).1 hx).mpr
  simpa [jog, (h.spec hf).2] using g

end Aligned

variable {X X' : Type} [Reps X X'] {S : Tile X}

omit [ArcTheory] in
theorem pad_map {x} (hx : S.Cell 0 (A := KV 2) x) : S.Map pad x :=
  hx.toVal.map fun _ hi => hx.price hi

theorem dialed_cell {f : X → KV 2 → KV 2}
    (hf : (S.prod pad).Val (fun z => f z.1 z.2)) (h : ∀ i ∈ S.dom, Aligned (f i)) :
    S.Cell 0 (fun i => dialed (f i)) := by
  have it (n : ℕ) : S.Cell 0 (fun i => (jog (f i))^[n] 0) := by
    induction n with
    | zero => exact Cell.zero
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      have e := hf.comp (.pair .id (pad_map ih))
      exact (ih.toVal.sub e).cell fun _ hi =>
        (jog_price (h _ hi) (ih.price hi)).mono zero_le_one
  apply Cell.limit
  intro u
  obtain ⟨n, hn⟩ := exists_nat_gt u
  refine ⟨_, it n, fun i hi => ?_⟩
  have e : pad.Val (f i) := hf.comp (.pair (.const hi) .id)
  have a := h i hi
  have z : Price 0 (0 : KV 2) := .zero
  rw [a.dialed_eq e]
  exact ((a.basin e).price_iterate (a.lip e) z (p := 1) (by rw [sub_zero]; exact jog_price a z)
    n).mono (by price [hn])

variable [AxK.Theory] [KShellTheory] [SS.ToolsTheory] [KmanTheory]
variable [ElemTheory] [GenericTheory] [IntegrationTheory] [KBridgeTheory]

structure Broadcast (N : Panel) (M : Marks) (W : Profile N.q)
    (S : Tile X) (c : X → Pair) : Prop
    extends Live W S c where
  ticket : Ticket N M W
  aligned {i} : i ∈ S.dom → Aligned (upd N (c i) M)

def initial (N : Panel) (M : Marks) (c : Pair) :=
  dialed (upd N c M)

variable {N : Panel} {M : Marks} {W : Profile N.q} {c : X → Pair}

/-- Preconditioned ticks (before target subtraction). -/
def tally (N : Panel) (c : Pair) (M : Marks) (x : KV 2) : KV 2 :=
  M.inv *ᵥ (fun j => ribbon N M (plated N.q c) x (M.ticks j))

section
omit [ArcTheory] [AxK.Theory] [KShellTheory] [SS.ToolsTheory] [KmanTheory]
  [ElemTheory] [GenericTheory] [IntegrationTheory] [KBridgeTheory]

theorem upd_tally (N c M x) :
    upd N c M x = tally N c M x - M.inv *ᵥ M.target := by
  simp only [upd, Matrix.mulVec_sub, rpt_ribbon, tally]

theorem Permit.record (L : Permit N M) (a) :
    Kiosk.record N a = ribbon N M (plated N.q a) (initial N M a) := by
  unfold Kiosk.record
  simp only [L.marks, origin, rpt_ribbon]
  rfl

end

namespace Ticket

variable (L : Ticket N M W) (h : Live W S c)
include L h

theorem tally_cell {x} (hx : S.Cell 0 x) :
    S.Cell (-10*life) (fun i => tally N (c i) M (x i)) := by
  have e := Cell.pi fun j => L.bill h.plate hx (L.music (S := S) j)
  have d := (Cell.const L.inv_cost).mulVec e
  exact d.mono (by price [])

theorem updater :
    (S.prod pad).Val (fun z => upd N (c z.1) M z.2) := by
  simp only [upd_tally]
  exact (L.tally_cell (h.reindex .fst) (pad_cell.comp .snd)).toVal.sub (.const _)

theorem pad_upd {i} (hi : i ∈ S.dom) : pad.Val (upd N (c i) M) :=
  by
    have e := (L.updater h).comp (.pair (.const hi) .id)
    exact e

theorem cal_iff {i} (hi : i ∈ S.dom) :
    Cal N (c i) ↔ Aligned (upd N (c i) M) := by
  rw [aligned_iff (L.pad_upd h hi)]
  constructor
  · intro g
    exact ⟨(g M L.marks).zero, (g M L.marks).jac⟩
  · intro g m e
    rw [L.marks, Option.some.injEq] at e
    subst m
    exact ⟨L.toTested, h.near hi, g.1, g.2⟩

end Ticket

namespace Broadcast

variable (b : Broadcast N M W S c)
include b

theorem start_cell :
    S.Cell 0 (fun i => initial N M (c i)) :=
  dialed_cell (b.ticket.updater b.toLive) (fun _ hi => b.aligned hi)

theorem starts {i} (hi : i ∈ S.dom) : upd N (c i) M (initial N M (c i)) = 0 :=
  ((b.aligned hi).spec (b.ticket.pad_upd b.toLive hi)).2

theorem record_cell {v k} (hk : Music M W S v k) :
    S.Cell (v - 9*life) (fun i => record N (c i) (k i)) := by
  simp only [b.ticket.toPermit.record]
  exact b.ticket.bill b.plate b.start_cell hk

theorem ready {i} (hi : i ∈ S.dom) : Ready N (c i) :=
  ⟨W.worthy, (b.plays.lit hi).wide, (b.ticket.cal_iff b.toLive hi).mpr (b.aligned hi)⟩

end Broadcast

theorem Ticket.broadcast {a} (L : Ticket N M W)
    (hr : Ready N a) (hl : Lit W a) :
    Broadcast N M W S (fun _ => a) :=
  let g := (hr.cal M L.marks).close
  let h : Live W S (fun _ => a) := ⟨hl.film g.cost, fun _ => g⟩
  ⟨h, L, fun hi => (L.cal_iff h hi).mp hr.cal⟩

end Paneling
end

/-! ## Neighborhoods -/

section

open ZoomCalc Kin AxK Kiosk Tile Set Paneling

variable [Request] [Design] [Block] {u v : ℝ}

/-- Amplification argument over a slot. -/
theorem Tile.Cell.range {A A' : Type} [Arcs A] [Reps A A'] [AddCommGroup A]
    [Module K A] [Prices A] [Cart A] [ArcTheory]
    {g : K → A} (h : slot.Cell u g) (hv : 0 < v) :
    Price (u+v) (g (mon v) - g 0) :=
  (h.arc ⟨.id, fun _ hz => hz⟩).price_sub (fun _ hz => h.price hz)
    ((Price.mon v).high hv) zero_mem_delta (by rw [sub_zero]; exact Price.mon _)

namespace Paneling

variable {p : Pilot}

theorem knob_size {d} (h : Cost u d) (T) :
    Price u (dialL d.2 T) ∧ Price u (dialV d.2 T) :=
  (h.screen (T, KSph.toSph 0)).2

theorem Beat.nudge {a} (h : Beat a) {d} (hd : Cost life d) :
    Beat (a+d.2) where
  lapse T := by
    change Price _ (dialL a T + dialL d.2 T - 1)
    rw [add_sub_right_comm]
    exact (h.lapse T).add ((knob_size hd T).1.mono (by price []))
  sync T := by
    change Price _ (dialL a T + dialL d.2 T - (dialL a 0 + dialL d.2 0))
    rw [add_sub_add_comm]
    exact (h.sync T).add (((knob_size hd T).1.sub (knob_size hd 0).1).mono (by price []))
  rate T := (h.rate T).add (knob_size hd T).2

theorem near_nudge {a} (h : NearPilot p a) {d} (hd : Cost life d) :
    NearPilot p (a+d) := by
  have b := (beat_of h).nudge hd
  refine ⟨h.cost.add (hd.mono (by price [])), ?_, b.lapse, b.sync, b.rate⟩
  intro x hx
  change Price _ (a.1 x + d.1 x - p.g x)
  rw [add_sub_right_comm]
  exact (h.bulk _ hx).add ((hd.bulk _ hx).mono (by price []))

variable {X X' Y Y' : Type} [Reps X X'] [Reps Y Y'] {S : Tile X} {U : Tile Y}
variable {c d : X → Pair} [AxK.Theory]
variable {N : Panel} {M : Marks}

theorem Broadcast.reindex {W : Profile N.q} (b : Broadcast N M W S c)
    {r} (hr : U.Map S r) :
    Broadcast N M W U (fun j => c (r j)) :=
  ⟨b.toLive.reindex hr, b.ticket, fun g => b.aligned (hr.mem g)⟩

variable [ArcTheory] [KmanTheory]

theorem Bright.nudge {W : Profile p} (h : Bright W S c) (g : Film W S life d) :
    Bright W S (fun i => c i + d i) :=
  ⟨h.toFilm.add (g.mono (by price [])), fun e => (h.beat e).nudge (g.plays.cost e)⟩

theorem Live.nudge {W : Profile p} (h : Live W S c) (g : Film W S life d) :
    Live W S (fun i => c i + d i) :=
  ⟨h.toFilm.add (g.mono (by price [])), fun e => near_nudge (h.near e) (g.plays.cost e)⟩

variable [SS.ToolsTheory] [KShellTheory] [KBridgeTheory]
variable [GenericTheory] [IntegrationTheory] [ElemTheory]

theorem Broadcast.nudge {W : Profile N.q} (b : Broadcast N M W S c)
    (g : Film W S (12*life) d) :
    Broadcast N M W S (fun i => c i + d i) := by
  refine ⟨b.toLive.nudge (g.mono (by price [])), b.ticket, ?_⟩
  intro i hi x hx
  have m : slot.Map S (fun _ => i) := .const hi
  let q := 11*life
  have h := (b.toLive.reindex m).nudge
    (((g.reindex m).smul (Cell.slot_id.mul (.const (Price.mon (-q))))).mono
      (by unfold q; price []))
  have e := (b.ticket.tally_cell h (.const hx)).range (v := q) (by unfold q; price [])
  simp only [← mon_add, add_neg_cancel, mon_zero, one_smul, zero_mul, zero_smul, add_zero] at e
  refine Price.sub_trans ?_ (b.aligned hi _ hx)
  rw [upd_tally, upd_tally, sub_sub_sub_cancel_right]
  exact e.mono (by unfold q; price [])

end Paneling
end

/-! ## Calibration from a forecast

Compare readings *before* solving for offsets; then use the
stability of the calibration zero. This way there are no analytic
parameter requirements on lamp inputs to the forecast.
-/

section
namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile Set

variable [Request] [Design] [Block]
variable {X X' : Type} [Reps X X'] {S : Tile X}
variable {N : Panel} {M : Marks} {u v : ℝ}

def score (M : Marks) (x : KV 2) (k : Signal) (τ α late : K → K) (a : K → Spectrum) :=
  ftn * ∫ᶻ T in 0..cycle, τ T *
    Spectrum.dot
      (Spectrum.observe (turntable (-α T - M.step x 1)) (a T))
      (k (ftn*T + late T + M.step x 0))

abbrev frost := frozen (boxZ 0 cycle).set

variable [ArcTheory] [AxK.Theory] [IntegrationTheory] [GenericTheory]

theorem Permit.cost_score (L : Permit N M)
    {k} (hk : Tone N k) (hv : SigCost v k)
    {x} (hx : S.Cell 0 x)
    {τ α l : X × K → K} {a : X × K → Spectrum}
    (ht : (S.prod frost).Cell 0 τ)
    (hα : (S.prod frost).Cell 0 α)
    (hl : (S.prod frost).Cell (resolution M) l)
    (ha : (S.prod frost).Cell (-u) a) :
    S.Cell (v-u) (fun i => score M (x i) k
      (fun T => τ (i, T)) (fun T => α (i, T)) (fun T => l (i, T)) (fun T => a (i, T))) := by
  have late₀ := ((L.step₀ hx).mono (show resolution M ≤ _ by price [])).comp
    (Map.fst (T := frost))
  have time : (S.prod frost).Val
      (fun z => ftn*z.2 + l z + M.step (x z.1) 0) :=
    (((Val.frozen ((LiftsOn.const _).mul .id)).comp .snd).add hl.toVal).add late₀.toVal
  have sample : (S.prod frost).Cell v (fun z => k (ftn*z.2 + l z + M.step (x z.1) 0)) :=
    { lifts := time.lifts.post hk.lifts
      eq := fun e => congrArg k (time.eq e)
      price := fun _ => hv _
      arc := fun {b} h => by
        obtain ⟨T, _, e⟩ := h.2
        apply hk.on _ L.marks (ftn*T) (time.arc h)
        rw [← L.rad_disc]
        intro z hz
        have g := (S.prod frost).mem h hz
        dsimp only
        rw [show (b z).2 = T from congrFun e z, add_assoc]
        exact add_mem_disc (((hl.price g).add (late₀.price g)).high (by price []))
    }
  have img := (hα.neg.sub (((L.step₁ hx).mono (by norm_num)).comp .fst)).table.observe ha
  have size : Price (-life) (boxZ 0 cycle).mass := by
    rw [boxZ_mass_k, sub_zero]; exact cycle_price.price
  have c := (Cell.const (Price.mon life)).mul ((ht.mul (img.contract sample)).integral size)
  exact c.mono (by price [])

open Wave Wave.Lab
variable [Loom]

def targetImage (g : LabTen) (T : K) :=
  Spectrum.observe (getQ (centerConn g)) (lamp g (ftn*T))

namespace Permit

variable (L : Permit N M)

omit [ArcTheory] [AxK.Theory] [GenericTheory] [IntegrationTheory] [Loom] in
private theorem lift_dot {a b : X → Spectrum} {s} (ha : LiftsOn a s) (hb : LiftsOn b s) :
    LiftsOn (fun i => Spectrum.dot (a i) (b i)) s := by
  have pair {a b : X → Spectrum2} (ha : LiftsOn a s) (hb : LiftsOn b s) :
      LiftsOn (fun i => Ext.EE.pair (a i) (b i)) s :=
    .sum fun _ _ => .sum fun _ _ => (ha.entry ..).mul (hb.entry ..)
  exact (pair ha.fst hb.fst).add
    (.sum fun i _ => .sum fun j _ => pair ((ha.snd.apply i).apply j) ((hb.snd.apply i).apply j))

omit [ArcTheory] [AxK.Theory] [GenericTheory] in
theorem fore_score {g k} (hg : Lamp u g) (hk : Tone N k) (M : Marks) (x) :
    fore g (M.step x) k = score M x k 1 0 0 (targetImage g) := by
  let f t := Spectrum.dot (Spectrum.observe (getQ (centerConn g) *
    turntable (-(M.step x) 1)) (lamp g t)) (k (t + M.step x 0))
  have lifts : Lifts f :=
    lift_dot (Spectrum.liftsOn_observe (.const _) hg.lifts)
      ((LiftsOn.id.add (.const _)).post hk.lifts)
  have e := boxZ_scale (a := 0) (b := cycle) (c := ftn)
    (LiftsOn.mono lifts (subset_univ _))
  have one : Nat.card (Cart.Index K) = 1 := by
    change Nat.card Unit = 1
    simp
  rw [smul_zero, smul_eq_mul (a := ftn) (b := cycle), ftn_cycle, one, pow_one] at e
  change integralZ _ f = _
  rw [← e]
  simp only [score, Pi.one_apply, Pi.zero_apply, neg_zero, zero_sub, add_zero, one_mul,
    f, Spectrum.observe_mul]
  rfl

omit [ArcTheory] [AxK.Theory] [GenericTheory] [IntegrationTheory] in
theorem bulb {g} (hg : Lamp u g) : frost.Cell (-u) (targetImage g) :=
  (Cell.const hg.axes).observe
    ((Val.frozen (((LiftsOn.const _).mul .id).post hg.lifts)).cell (fun _ _ => hg.cost _))

include L

theorem estimate {g k} (hg : Lamp u g) (hk : Tone N k) (hv : SigCost v k) :
    pad.Cell (v-u) (fun x => fore g (M.step x) k) := by
  simp only [fore_score hg hk]
  have e := L.cost_score hk hv pad_cell .one .zero .zero ((bulb hg).comp .snd)
  exact e

theorem pred_val {g} (hg : Lamp u g) : pad.Val (M.pred g) := by
  have t := Cell.pi fun j => L.estimate hg (L.tone j) (L.tick_cost j)
  have e := (Cell.const L.inv_cost).mulVec t
  unfold Marks.pred
  simp only [Matrix.mulVec_sub]
  exact e.toVal.sub (.const _)

theorem norm_iff {g} (hg : Lamp u g) :
    NormPred M g ↔ Aligned (M.pred g) := by
  rw [aligned_iff (L.pred_val hg)]
  exact ⟨fun b => ⟨b.zero, b.jac⟩, fun b => ⟨b.1, b.2⟩⟩

end Permit

section
omit [ArcTheory] [AxK.Theory] [IntegrationTheory] [GenericTheory] [Loom]

variable {A A' : Type} [Reps A A'] [Prices A] [Arcs A]
  [AddCommGroup A] [Module K A] [Cart A]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

omit [Reps A A'] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A'] in
def ramp (q : ℝ) (f g : K → A) (z : K × K) :=
  f z.2 + (z.1 * mon (-q)) • (g z.2 - f z.2)

theorem ramp_cell (q) {f g : K → A}
    (hf : frost.Cell u f) (hg : frost.Val g)
    (e : ∀ T, Price (u+q) (g T - f T)) :
    (slot.prod frost).Cell u (ramp q f g) := by
  have d := (hg.sub hf.toVal).cell (fun T _ => e T)
  have a := (Cell.slot_id.mul (.const (Price.mon (-q)))).comp
    (Map.fst (T := frost))
  exact (hf.comp .snd).add ((a.smul (d.comp .snd)).mono (by price []))

end

namespace Permit

variable (L : Permit N M)
include L

/-- The forecast calibration condition is stable under
`life/8` changes of forecast data. -/
theorem pred_stable {g h} (hg : Lamp u g) (hh : Lamp v h)
    (d : SigCost (life/8) (lamp h - lamp g))
    (a : Price (life/8) (getQ (centerConn h) - getQ (centerConn g))) :
    NormPred M g → NormPred M h := by
  rw [L.norm_iff hg, L.norm_iff hh]
  let q := life/8
  have A := ramp_cell q (Cell.const hg.axes) (.const _)
    (fun _ => a.mono (by unfold q; price []))
  have bulb {f w} (hf : Lamp w f) : frost.Cell (-w) (fun T => lamp f (ftn*T)) :=
    (Val.frozen (((LiftsOn.const _).mul .id).post hf.lifts)).cell (fun _ _ => hf.cost _)
  have I := A.observe (ramp_cell q (bulb hg) (bulb hh).toVal
    (fun _ => (d _).mono (by unfold q; price [hg.low])))
  intro e x hx
  have diff j : Price (-markerCost-u+q)
      (fore h (M.step x) (M.ticks j) - fore g (M.step x) (M.ticks j)) := by
    have t := L.cost_score (L.tone j) (L.tick_cost j) (.const hx) .one .zero .zero I
    rw [fore_score hh (L.tone j), fore_score hg (L.tone j)]
    simpa only [ramp, ← mon_add, add_neg_cancel, mon_zero, one_smul, add_sub_cancel,
      zero_mul, zero_smul, add_zero] using! t.range (v := q) (by unfold q; price [])
  apply Price.sub_trans _ (e x hx)
  simp only [Marks.pred, ← Matrix.mulVec_sub, sub_sub_sub_cancel_right]
  exact (L.inv_cost.mulVec (q := -markerCost-u+q) diff).mono (by unfold q; price [hg.high])

end Permit

abbrev headroom : ℝ := life - Design.c 126 * lumen

variable [KmanTheory] [KShellTheory] [SS.ToolsTheory] [ElemTheory] [KBridgeTheory]

section

variable {W : Profile N.q} {a g}
  (L : Permit N M) (h : Live W slot (fun _ => a)) (hg : Lamp u g) (ha : Accurate N a g)
include L h hg ha

theorem forecast_error {k x} (hk : Tone N k) (hv : SigCost v k) (hx : Price 0 x) :
    Price (v-u+headroom) (ribbon N M (plated N.q a) x k - fore g (M.step x) k) := by
  have z := zero_mem_delta
  have close T := (h.bright.beat z).speed_error (h.bright.L.at_i z).lifts ha.lapse T
  have turn : (W.desk slot).Cell (-life+(2*life-lumen)) (fun y => angle a.2 y.2) := by
    refine h.bright.sway_to_turn fun _ _ T => ?_
    change Price _ (dialV _ T - ave _ * tempo _ T)
    have size := h.bright.V.ave.price z
    have e := price_ave_sub (h.bright.V.at_i z).lifts ha.rate
    have err := size.mul (close T)
    rw [mul_sub, mul_one] at err
    exact ((ha.rate T).sub_trans e.sub_symm).sub_trans (err.sub_symm.mono (by price []))
  have m : frost.Map (W.desk slot) (fun T => (0, T)) :=
    .pair (.const z) (.discrete (subset_univ _))
  have bt := h.bright.offset_aux (fun _ _ => ha.lapse)
  have c := L.cost_score hk hv (.const hx)
    (ramp_cell headroom .one (h.bright.pace.comp m).toVal
      (fun T => (close T).mono (by price [])))
    (ramp_cell headroom .zero (turn.comp m).toVal (fun T => by
      rw [sub_zero]
      exact (turn.price (x := (0, T)) ⟨z, trivial⟩).mono (by price [])))
    (ramp_cell headroom .zero (bt.comp m).toVal (fun T => by
      rw [sub_zero]
      exact (bt.price (x := (0, T)) ⟨z, trivial⟩).mono (by price [L.fine])))
    (ramp_cell headroom (Permit.bulb hg)
      ((h.plate.image_cell L.reader).comp m).toVal (fun T => by
        have e := ha.electric T
        rw [through_image] at e
        exact e.mono (by price [hg.low])))
  have e := c.range (v := headroom) (by price [])
  simp only [ramp, ← mon_add, add_neg_cancel, mon_zero, one_smul, add_sub_cancel,
    zero_mul, zero_smul, add_zero] at e
  rw [Permit.fore_score hg hk]
  unfold ribbon received
  simp only [clock_late]
  exact e

end

theorem predict {a g} (w : N.q.Worthy) (wide : Wide cycle N.q.width a)
    (near : NearPilot N.q a) (mark : N.marks = some M) (test : Tested N M)
    (hg : Lamp u g) (pn : NormPred M g) (ha : Accurate N a g) :
    Cal N a ∧
      ∃ x, Price 0 x ∧ M.pred g x = 0 ∧ ∀ k, Tone N k → ∀ v, SigCost v k →
        Price (v-u) (record N a k) ∧
        Price (v+life-Design.c 129*lumen) (record N a k - fore g (M.step x) k) := by
  have L : Permit N M := ⟨test, mark⟩
  have t : Ticket N M (basic w) := L.ticket (fun _ => rfl)
  have h : Live (basic w) slot (fun _ => a) :=
    ⟨(lit w wide).film near.cost, fun _ => near⟩
  have z := zero_mem_delta
  have pg := (L.norm_iff hg).mp pn
  have pv := L.pred_val hg
  let err := life - Design.c 127*lumen
  have e y (hy : Price 0 y) : Price err (upd N a M y - M.pred g y) := by
    simp only [upd, Marks.pred, ← Matrix.mulVec_sub, sub_sub_sub_cancel_right, rpt_ribbon]
    exact (L.inv_cost.mulVec (q := -markerCost-u+headroom)
      (fun j => forecast_error L h hg ha (L.tone j) (L.tick_cost j) hy)).mono (by
        unfold err; price [hg.high])
  have al : Aligned (upd N a M) := fun y hy =>
    ((e y hy).mono (by unfold err; price [])).sub_trans (pg y hy)
  let x := dialed (M.pred g)
  let y := initial N M a
  obtain ⟨hy, ey⟩ : Price 0 y ∧ upd N a M y = 0 := al.spec (t.pad_upd h z)
  have hx : Price 0 x := (pg.spec pv).1
  have xy : Price err (x-y) := by
    apply pg.stable pv hy
    simpa only [ey, sub_zero] using (e y hy).sub_symm
  refine ⟨(t.cal_iff h z).mpr al, x, hx, (pg.spec pv).2, ?_⟩
  intro k hk v hv
  rw [L.record]
  change Price _ (ribbon _ _ _ y _) ∧ Price _ (ribbon _ _ _ y _ - _)
  have d := forecast_error L h hg ha hk hv hy
  have g' := L.estimate hg hk hv
  constructor
  · simpa only [sub_add_cancel] using ((d.mono (by price [] : v-u ≤ _)).add (g'.price hy))
  · have est := g'.hol.price_sub_scaled (fun _ => g'.price)
      (x := x) (y := y) hx hy (q := err) (fun _ hz => by
        change Price 0 (_ : KV 2)
        refine hy.add ?_
        simpa only [neg_add_cancel, zero_add] using
          (High.price hz).smul ((Price.mon (-err)).smul xy))
    exact (d.mono (by price [hg.high])).sub_trans
      (est.sub_symm.mono (by unfold err; price [hg.high]))

end Paneling
end

/-! ## Differentials along lit directions

Only finite-dimensional holomorphic calculus is needed to
differentiate the operations on cabin states. We test the
operations on squares; this gives linearity and a chain rule
through a one-parameter family (using its shifted series).
-/

section
namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile Set

variable [Request] [Design] [Block] [ArcTheory]

variable {A A' : Type} [Reps A A'] [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]

abbrev square := slot.prod slot

omit [ArcTheory] [Prices A] [AddCommGroup A] [Module K A] [Cart A] in
theorem square_at {f} (h : square.Val (A := A) f) :
    HolAt f 0 := by
  refine ⟨0, fun _ ha m => h.arc ?_⟩
  simp only [MapsTo, mem_disc, sub_zero] at m
  exact ⟨⟨ha.fst, fun _ hz => (m hz).fst⟩, ha.snd, fun _ hz => (m hz).snd⟩

omit [Prices A] [AddCommGroup A] [Module K A] [Cart A] in
theorem square_rescale {f : K × K → A} {s : K} (hs : s ≠ 0)
    (h : square.Val (fun z => f (s • z))) : HolAt f 0 := by
  have g : HolAt (fun z => f (s • z)) (s⁻¹ • 0) := by
    rw [smul_zero]; exact square_at h
  have e := g.comp ((HolAt.const s⁻¹).smul (.id (x := 0)))
  simpa only [smul_inv_smul₀ hs] using e

omit [Reps A A'] in
theorem diagonal {f : K × K → A} (h : HolAt f 0) :
    HasDifZ (fun z => f (z, z)) 0 1
      (difZ (fun z => f (z, 0)) 0 1 + difZ (fun z => f (0, z)) 0 1) := by
  change HolAt f (0, 0) at h
  have i := HasDifZ.id (x := (0 : K)) (v := 1)
  have j := HasDifZ.const (x := (0 : K)) (v := 1) (0 : K)
  rw [((i.pair j).comp h).difZ, ((j.pair i).comp h).difZ, ← h.difZ_dir_add,
    Prod.mk_add_mk, zero_add, add_zero]
  exact (i.pair i).comp h

omit [ArcTheory] [Reps A A'] [Cart A] [Arcs A] in
theorem shift_val (f : K → A) {t} (ht : t ≠ 0) :
    ZoomCalc.shiftZ f t = t⁻¹ • (f t - f 0) := by
  rw [← smul_shiftZ, inv_smul_smul₀ ht]

def windup (c : K → Pair) (t : K) :=
  if t = 0 then vary c else t⁻¹ • (c t - c 0)

omit [ArcTheory] in
theorem start (c : K → Pair) : windup c 0 = vary c := ite_eq_left rfl

omit [ArcTheory] in
theorem run (c : K → Pair) (t : K) : c 0 + t • windup c t = c t := by
  by_cases ht : t = 0
  · subst t; rw [zero_smul, add_zero]
  · rw [windup, ite_eq_right ht, smul_inv_smul₀ ht, add_sub_cancel]

variable {c : K → Pair} {p : Pilot} {W : Profile p} {u v fee : ℝ}

theorem run_eqs (hc : PathPair c) :
    (∀ x, (fun t => (windup c t).1 x) = ZoomCalc.shiftZ (fun t => (c t).1 x)) ∧
    (∀ x, (fun t => readK (windup c t).2 x) = ZoomCalc.shiftZ (fun t => readK (c t).2 x)) := by
  constructor
  · intro x
    funext t
    by_cases ht : t = 0
    · rw [ht, start, ZoomCalc.shiftZ, slopeZ_zero]
      rfl
    · rw [windup, ite_eq_right ht, shift_val _ ht]
      rfl
  · rintro ⟨T, n⟩
    funext t
    by_cases ht : t = 0
    · rw [ht, start, ZoomCalc.shiftZ, slopeZ_zero]
      exact Shelf.point_dTime ((hc.screen _).hasDifZ zero_mem_delta 1)
    · rw [windup, ite_eq_right ht, shift_val _ ht]
      rfl

variable [AxK.Theory] [KmanTheory]

section
variable [KShellTheory] [GenericTheory]

theorem Film.wind (h : Film W slot u c) :
    Film W slot u (windup c) := by
  obtain ⟨a, b⟩ := run_eqs h.path
  apply Film.in_slot
  · intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, start]; exact h.diff.plays.lit zero_mem_delta
    obtain ⟨q, hq⟩ := exists_price z⁻¹
    rw [windup, ite_eq_right hz0]
    exact ((h.sub (h.reindex (.const zero_mem_delta))).smul (.const hq)).plays.lit hz
  · intro z hz
    constructor
    · intro x hx
      rw [congrFun (a x)]
      exact (h.path.bulk x hx).price_shift (fun _ g => (h.plays.cost g).bulk x hx) _ hz
    · intro x
      rw [congrFun (b x)]
      exact (h.path.screen x).price_shift (fun _ g => (h.plays.cost g).screen x) _ hz
  · exact ⟨fun x hx => (a x).symm ▸ (h.path.bulk x hx).shift,
      fun x => (b x).symm ▸ (h.path.screen x).shift⟩

end

/-- Test on small squares through `a`. -/
def Aperture (W : Profile p) (fee : ℝ) (a : Pair) (f : Pair → A) : Prop :=
  ∀ ⦃d⦄, Film W square fee d → square.Val (fun z => f (a + d z))

omit [ArcTheory] [AxK.Theory] [KmanTheory] [Reps A A'] [Cart A] [Arcs A] in
def variedAt (f : Pair → A) (a h : Pair) :=
  difZ (fun t : K => f (a+t • h)) 0 1

namespace Aperture

variable [KShellTheory] [GenericTheory]
variable {f : Pair → A} {a h j : Pair}

omit [Prices A] [AddCommGroup A] [Module K A] [Cart A] in
theorem plane (g : Aperture W fee a f)
    (hh : Lit W h) (hj : Lit W j) :
    HolAt (fun z : K × K => f (a + (z.1 • h + z.2 • j))) 0 := by
  obtain ⟨u, hu⟩ := hh.cost
  obtain ⟨v, hv⟩ := hj.cost
  let q := fee - min u v
  apply square_rescale (mon_pos q).ne'
  have s := (Cell.const (Price.mon q)).mul Cell.slot_id
  apply g
  exact (((hh.film hu).smul (s.comp .fst)).mono (by unfold q; price [min_le_left u v])).add
    (((hj.film hv).smul (s.comp .snd)).mono (by unfold q; price [min_le_right u v]))

omit [Prices A] [AddCommGroup A] [Module K A] [Cart A] in
theorem line (g : Aperture W fee a f) (hh : Lit W h) :
    HolAt (fun t : K => f (a+t • h)) 0 := by
  have e := HolAt.comp (f := fun z : K => (z, (0 : K))) (x := 0) (g.plane hh hh)
    ((HolAt.id (x := 0)).pair (.const 0))
  simpa only [zero_smul, add_zero] using e

theorem add (g : Aperture W fee a f) (hh : Lit W h) (hj : Lit W j) :
    variedAt f a (h+j) = variedAt f a h + variedAt f a j := by
  simpa only [variedAt, zero_smul, zero_add, add_zero, smul_add] using
    (diagonal (g.plane hh hj)).difZ

theorem smul (g : Aperture W fee a f) (hh : Lit W h) (s : K) :
    variedAt f a (s • h) = s • variedAt f a h := by
  simpa only [variedAt, smul_smul, zero_add, smul_eq_mul, mul_one] using
    (hasDifZ_line_iff.mpr (((g.line hh).hasDifZ 1).dir_smul s)).difZ

theorem path (g : Aperture W fee (c 0) f) (hc : Film W slot u c) :
    HasDifZ (fun z => f (c z)) 0 1 (variedAt f (c 0) (vary c)) := by
  have m : HolAt (fun z : K × K => f (c 0 + z.1 • windup c z.2)) 0 := by
    let q := max (fee-u) 0
    apply square_rescale (mon_pos q).ne'
    apply g
    have s := (Cell.const (Price.mon q)).mul Cell.slot_id
    have e := s.toVal.map (D := delta) (fun _ hz =>
      ((Price.mon q).mono (le_max_right _ _)).mul_high hz |>.mono (by simp))
    exact ((hc.wind.reindex (e.comp .snd)).smul (s.comp .fst)).mono
      (by price [show fee-u ≤ q from le_max_left ..])
  simpa only [variedAt, run, start, zero_smul, add_zero, difZ_const] using diagonal m

end Aperture

end Paneling
end

/-! ## First variations of reads -/

section
namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile Set
open scoped Matrix

variable [Request] [Design] [Block]

def stateRead (N : Panel) (M : Marks) (c : Pair) (x : KV 2) (k : Signal) :=
  variedAt (fun a => ribbon N M a x k) c

def offsetRead (N : Panel) (M : Marks) (c : Pair) (x : KV 2) (k : Signal) :=
  difZ (fun y => ribbon N M c y k) x

variable {N : Panel} {M : Marks} {W : Profile N.q}
variable {X X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}
variable {c : X → Pair} {x : X → KV 2} {k : X → Signal} {i : X}

variable [ArcTheory] [AxK.Theory] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [KmanTheory] [KBridgeTheory]

namespace Permit

variable (L : Permit N M) (B : Bright W S c)
  (hx : S.Cell 0 x) (hk : Music M W S v k)
include L B hx hk

theorem explore (hi : i ∈ S.dom) :
    Aperture W life (c i) (fun a => ribbon N M a (x i) (k i)) :=
  fun _ h => (L.bill ((B.reindex (.const hi)).nudge h)
    (hx.comp (.const hi)) (hk.reindex (.const hi))).toVal

theorem offset_at (hi : i ∈ S.dom) :
    HolAt (fun y => ribbon N M (c i) y (k i)) (x i) :=
  pad_at (L.bill (B.reindex (.const hi)) pad_cell (hk.reindex (.const hi))).toVal (hx.price hi)

theorem offset_cell {y} (hy : S.Cell 0 y) :
    S.Cell (v-9*life) (fun i => offsetRead N M (c i) (x i) (k i) (y i)) := by
  have n := L.bill (B.reindex .fst)
    ((hx.comp .fst).add (((Cell.slot_id.comp .snd).smul (hy.comp .fst)).mono (by simp)))
    (hk.reindex .fst)
  exact n.slot_diff.congr fun i _ =>
    difZ_line (f := fun v => ribbon N M (c i) v (k i)) (x := x i) (v := y i)

theorem state_cell {d} (hd : Film W S u d) :
    S.Cell (u+v-10*life) (fun i => stateRead N M (c i) (x i) (k i) (d i)) := by
  let s := mon (life-u)
  have n := L.bill ((B.reindex .fst).nudge
    (((hd.reindex .fst).smul (((Cell.const (Price.mon (life-u))).mul Cell.slot_id).comp .snd)).mono
      (by price []))) (hx.comp .fst) (hk.reindex .fst)
  have l : Low (life-u) s := by unfold s; zprice []
  refine ((((Cell.const l.inv).smul n.slot_diff).mono (by price [])).congr fun i hi => ?_)
  exact (unscale (a := fun t => ribbon N M (c i + t • d i) (x i) (k i))
    l.ne_zero (((n.at_i hi).hol.atZ delta_near).hasDifZ 1)).difZ.symm

end Permit

theorem Permit.path [KShellTheory] (L : Permit N M) {a g η}
    (B : Bright W slot a) (hx : slot.Cell 0 g)
    (hk : Music M W slot v (fun _ => η)) :
    HasDifZ (fun z => ribbon N M (a z) (g z) η) 0 1
      (stateRead N M (a 0) (g 0) η (vary a) +
       offsetRead N M (a 0) (g 0) η (difZ g 0 1)) := by
  have e : square.Val (fun z => ribbon N M (a z.1) (g z.2) η) :=
    (L.bill (B.reindex .fst) (hx.comp .snd) (hk.reindex .fst)).toVal
  have p := (L.explore B hx hk zero_mem_delta).path B.toFilm
  have q := ((hx.hol.atZ delta_near).hasDifZ 1).comp (L.offset_at B hx hk zero_mem_delta)
  have d := diagonal (square_at e)
  rw [p.difZ, q.difZ] at d
  exact d

end Paneling
end

/-! ## Rebalancing

By changing the test signal by preconditioned ticks we can
control both offset derivatives. They will be prescribed to solve
compatibility obstructions. For a mere record gradient both
targets are zero; in this case variation of the *calibrated*
reading uses only the state differential of `ribbon`, tested on
the rebalanced signal.
-/

namespace Paneling

open ZoomCalc Kin AxK Kiosk Tile Set
open scoped Matrix

variable [Request] [Design] [Block]

section
variable {A : Type} [AddCommGroup A] [Module K A]

theorem axes {n : ℕ} (x : KV n) :
    (∑ j, x j • Pi.single j (1 : K)) = x := by
  funext i
  simp [Pi.single_apply]

theorem basis_price {n : ℕ} (i : Fin n) :
    Price 0 (Pi.single i 1 : KV n) := by
  intro j
  rw [Pi.single_apply]; split
  · exact Price.one
  · exact Price.zero

theorem axes_diff [Prices A] [Arcs A] [Cart A] [ArcTheory]
    {n : ℕ} {f : KV n → A} {x} (h : HolAt f x) (v) :
    difZ f x v = ∑ j, v j • difZ f x (Pi.single j 1) := by
  conv => lhs; rw [← axes v]
  simp only [h.difZ_dir_sum, h.difZ_dir_smul]

end

def suspicion (N : Panel) (M : Marks) (a : Pair) (k : Signal) : KV 2 :=
  fun j => offsetRead N M (plated N.q a) (initial N M a) k (Pi.single j 1)

def steering (N : Panel) (M : Marks) (a : Pair) : KMat 2 2 :=
  Matrix.of fun i j => difZ (upd N a M) (initial N M a) (Pi.single j 1) i

def redirect (N : Panel) (M : Marks) (a : Pair) (k : Signal) (r : KV 2) : KV 2 :=
  (r - suspicion N M a k) ᵥ* (steering N M a)⁻¹

def rebalance (N : Panel) (M : Marks) (a : Pair) (k : Signal) (r : KV 2) : Signal :=
  k + ∑ j, (redirect N M a k r ᵥ* M.inv) j • M.ticks j

/-- Zero obstruction and zero test need no adjustment. -/
theorem balance_zero (N M a) : rebalance N M a 0 0 = 0 := by
  have e c x : ribbon N M c x 0 = 0 := map_zero (ribbonL N M c x)
  have h : suspicion N M a 0 = 0 := by
    funext j
    simp only [suspicion, offsetRead, e, difZ_const, Pi.zero_apply]
  simp [rebalance, redirect, h]

theorem balance_read (N M a d k r x) :
    ribbon N M (plated N.q d) x (rebalance N M a k r) =
      ribbon N M (plated N.q d) x k +
      redirect N M a k r ⬝ᵥ (upd N d M x + M.inv *ᵥ M.target) := by
  rw [upd_tally, sub_add_cancel, tally, Matrix.dotProduct_mulVec]
  change ribbonL N M (plated N.q d) x _ = _
  simp only [rebalance, map_add, map_sum, map_smul]
  rfl

variable {N : Panel} {M : Marks} {W : Profile N.q}
variable {X X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}
variable {c : X → Pair} {k : X → Signal} {i : X}

variable [ArcTheory] [AxK.Theory] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [KmanTheory] [KBridgeTheory] [KShellTheory] [SS.ToolsTheory]

namespace Broadcast

variable (b : Broadcast N M W S c)
include b

theorem upd_at (hi : i ∈ S.dom) :
    HolAt (upd N (c i) M) (initial N M (c i)) :=
  pad_at (b.ticket.pad_upd b.toLive hi) (b.start_cell.price hi)

theorem steering_near (hi : i ∈ S.dom) : Price 1 (steering N M (c i) - 1) := by
  have e := ((b.ready hi).cal _ b.ticket.marks).jac
  intro j k
  have d := (e _ _ (b.start_cell.price hi) (basis_price k)) j
  rw [Matrix.sub_apply, Matrix.one_apply, ← Pi.single_apply]
  exact d

theorem steering_det (hi : i ∈ S.dom) : ExactPrice 0 (steering N M (c i)).det := by
  have g := Tram.disc_high (Tram.disc_cell Price.one).det
    ((b.steering_near hi).high zero_lt_one)
  rw [Matrix.det_one] at g
  zprice [g]

theorem steering_cell : S.Cell 0 (fun i => steering N M (c i)) := by
  have pv := b.ticket.updater b.toLive
  have h := pv.cell (fun z hz => show Price 0 (upd N (c z.1) M z.2) from by
    simpa only [sub_add_cancel] using ((b.aligned hz.1 _ hz.2).mono zero_le_one).add hz.2)
  apply Cell.matrix
  intro j l
  have n := (h.comp (.pair .fst (pad_map
    ((b.start_cell.comp .fst).add
      (((Cell.slot_id.comp .snd).smul (.const (basis_price l))).mono (by simp)))))).slot_diff
  simp only [difZ_line] at n
  exact n.apply j

theorem rebalanced (hk : Music M W S v k)
    {r} (hr : S.Cell (v-9*life) r) :
    Music M W S (v-10*life) (fun i => rebalance N M (c i) (k i) (r i)) := by
  have g : S.Cell (v-9*life) (fun i => suspicion N M (c i) (k i)) :=
    Cell.pi fun j => b.ticket.offset_cell b.plate b.start_cell hk (.const (basis_price j))
  have d : S.Cell (0+(v-9*life)) (fun i => redirect N M (c i) (k i) (r i)) := by
    simp only [redirect, ← Matrix.mulVec_transpose]
    exact (b.steering_cell.matrix_inv
      (fun _ hi => (b.steering_det hi).low)).transpose.mulVec (hr.sub g)
  simp only [Music, rebalance, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, ← Matrix.mulVec_transpose]
  have e := (Cell.const b.ticket.inv_cost).transpose.mulVec d
  exact (hk.mono (by price [])).add (Cell.sum_all fun j =>
    (((e.apply j).comp .fst).smul (b.ticket.music j)).mono (by price []))

theorem steering_hd (hi : i ∈ S.dom) (y) :
    HasDifZ (upd N (c i) M) (initial N M (c i)) y (steering N M (c i) *ᵥ y) := by
  have e := (b.upd_at hi).hasDifZ y
  rw [axes_diff (b.upd_at hi)] at e
  convert! e using 1
  funext j
  rw [Matrix.mulVec, dotProduct_comm, dotProduct, Finset.sum_apply]
  rfl

theorem balanced (hk : Music M W S v k) (hi : i ∈ S.dom) (r y) :
    offsetRead N M (plated N.q (c i)) (initial N M (c i))
      (rebalance N M (c i) (k i) r) y = r ⬝ᵥ y := by
  let a := suspicion N M (c i) (k i)
  let d := redirect N M (c i) (k i) r
  let x := initial N M (c i)
  have t := b.ticket.offset_at b.plate b.start_cell hk hi
  have e := t.hasDifZ y
  rw [axes_diff t] at e
  change HasDifZ _ x y (y ⬝ᵥ a) at e
  have p := (b.steering_hd hi y).add (.const (M.inv *ᵥ M.target))
  rw [add_zero] at p
  have g : HasDifZ (fun z => d ⬝ᵥ (upd N (c i) M z + M.inv *ᵥ M.target))
      x y (d ⬝ᵥ (steering N M (c i) *ᵥ y)) :=
    HasDifZ.sum fun j _ => (p.apply j).const_smul (d j)
  have both := (e.add g).difZ
  simp only [offsetRead, balance_read]
  rw [both, Matrix.dotProduct_mulVec, dotProduct_comm y]
  unfold d redirect a
  rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (b.steering_det hi).ne_zero.isUnit,
    Matrix.vecMul_one, sub_dotProduct, add_sub_cancel]

end Broadcast

theorem Broadcast.envelope {a η} (b : Broadcast N M W slot a)
    (hk : Music M W slot v (fun _ => η)) :
    HasDifZ (fun z => record N (a z) η) 0 1
      (stateRead N M (plated N.q (a 0)) (initial N M (a 0))
        (rebalance N M (a 0) η 0) (vary (fun z => plated N.q (a z)))) := by
  have z := zero_mem_delta
  have d := b.ticket.toPermit.path b.plate b.start_cell
    ((b.rebalanced hk .zero).reindex (.const z))
  rw [b.balanced hk z, zero_dotProduct, add_zero] at d
  have e := d.sub (.const (redirect N M (a 0) η 0 ⬝ᵥ (M.inv *ᵥ M.target)))
  rw [sub_zero] at e
  refine e.congr (Filter.eventually_of_mem delta_near fun _ hi => ?_)
  dsimp only
  rw [balance_read, b.starts hi, zero_add, add_sub_cancel_right, b.ticket.toPermit.record]

end Paneling

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
