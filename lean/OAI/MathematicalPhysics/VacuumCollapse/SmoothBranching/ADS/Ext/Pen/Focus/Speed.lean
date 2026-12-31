module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OFocusCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerKeyPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Glimmer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Reducing the optics estimates to tickets at flashes

In this file:

* Optical axis theorem from the grammar conditions and pointwise
  checks of `Scope.Ready`. This works for both ordinary (pen)
  and studio (large angular cone) constructions.
* A criterion for readiness by paying for certain tests at each
  flash (window).
* Ordinary optical speeds and readiness.

See `O.Focus.Core`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Focus

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open ZoomCalc DSL Lucid
open Avg (Port)
open Raw (PriceOn)
open OpticK (Phase)

variable [Zoom]
variable {s : Staff} {k : Key} {kind : Which}

section Readout

variable {i : Type} [Finite i] {f : Focus i} {p : Snap s K}
variable {ct : K} {I : Iris} {Ω : Port}

theorem Align.sees (h : f.Align k p kind ct) :
    (f.scope I).Sees Ω (f.weight I) (k.w 800000) where
  weight := h.entropy
  lifts z _ := LiftsOn.sum fun e _ => (LiftsOn.const _).mul <|
    (h.lifts e).comp (LiftsOn.id.pair (.const z.1)) (fun _ hx => hx)

theorem Align.dc_weight (h : f.Align k p kind ct) : f.weight I 0 = 0 := by
  funext z
  exact Finset.sum_eq_zero fun e _ => by rw [h.dc, Pi.zero_apply, mul_zero]

theorem Align.read [ScopeTheory] [ClockTheory] {H : OP i} {z}
    (h : f.Align k p kind ct)
    (hg : (f.scope I).Good Ω H) (hz : z ∈ Ω) :
    f.Signal I z H ((f.dev p kind I).J H) := by
  obtain ⟨v, hl, _⟩ := hg.regular z hz
  refine ⟨hg.periodic z hz,
    hl.comp (LiftsOn.id.pair (.const z)) (fun _ _ => mem_disc_self),
    Clock.periodic_paint _ z, ?_, Scope.mode_paint h.sees hg hz, ?_⟩
  · let R := f.weight I
    let H' : OP i := fun q => H (q.1, z)
    let data (κ) (x : Phase 4) := R κ z * Clock.mode H' κ x
    have hl' : Lifts H' := hl.comp (LiftsOn.id.fst.pair (.const z))
      (fun _ _ => mem_disc_self)
    have hd : Clock.LiftsSeq data :=
      ((h.sees.lifts z hz).comp (.fst .id) (fun _ hx => hx)).mul
        (Clock.lifts_mode_seq hl')
    refine (Clock.band_paint hd (Clock.weight_bounded h.entropy) ?_).lifts.comp
      (.pair .id (.const z)) (Set.mapsTo_univ _ _)
    intro κ hk hn
    funext x
    suffices R κ z * Clock.mode H κ z = 0 from this
    by_cases hzκ : κ = 0
    · rw [hzκ, show R 0 = 0 from h.dc_weight, Pi.zero_apply, zero_mul]
    · rw [hg.pass.vanish hz hk hzκ (Or.inl hn), mul_zero]
  · intro κ hk hn hm
    by_contra! hx
    exact hm (hg.pass.vanish hz hk hn (or_iff_not_imp_left.mpr fun he => hx (not_not.mp he)))

end Readout

section Axis

private theorem pass {i : Type} [Finite i] {f : Focus i} {I : Iris} {Ω : Port} {g}
    (h : f.plan.Fine g) :
    (f.scope I).Pass Ω (fun κ z => Clock.mode g κ z.1) where
  vanish {z κ} _ hk _ hb := by
    by_cases hκ : κ ∈ (f.scope I).freq
    · exact (NearZ.mem (h.face κ hκ _ (hb.resolve_left (not_not.mpr hκ))) : _)
    · exact congrFun (h.band.spectrum κ hk (fun he => hκ ⟨hk, he⟩)) z.1
  arc {z κ q} hit test _ := by
    obtain ⟨-, w, hw, y, hy, hy0, ey⟩ := test
    refine ((Arc.const (w.e (y 0))).mul (h.soft κ hit.freq w hw _ hy0 hy
      (fun t ht => (ey t ht).1))).congr fun t ht => ?_
    beta_reduce
    rw [(ey t ht).2.1, (ey t ht).2.2, mul_assoc]

/-- Shorthand for scope readiness in the Focus API. -/
abbrev Sharp {i : Type} [Finite i] (f : Focus i) (p : Snap s K) (kind : Which)
    (I : Iris) (Ω : Port) (Q : OH) (w ε : ℝ) : Prop :=
  (f.scope I).Ready I.zone Ω (f.weight I) I.cut (p.traceM kind) Q w ε

theorem axis_of_sharp [ClockTheory] [LucidTheory] [ScopeTheory]
    {t : Tune} {σ β ρ : Type} [Finite ρ]
    {D : Set (MI σ)} {G : Score.Gr t σ β ρ} {a : t.Note}
    {p : Panel β ρ → Snap s K} {I : Panel β ρ → Iris} {Q}
    {A : Ether β ρ} {Ω : Panel β ρ → Port} {w ε : ℝ}
    (hs : Stock D G a p) (ha : A.Fluid)
    (cut : A (fun b z => (I (b, z.1)).cut z.2))
    (fare : ∀ e, A (fun b z => (I (b, z.1)).fare e z.2))
    (clear : ∀ c, A c → ∀ b z, z ∈ Ω b → Hol (Backdrop.slice c b) ((I b).through z))
    {f} (tint : Tint D G a f) (aligned : ∀ b θ, ∃ ct, (f b θ).Align k (p b) kind ct)
    (wide : ∀ b, Avg.Wide w (Ω b))
    (sharp : ∀ b θ, (f b θ).Sharp (p b) kind (I b) (Ω b) (Q b) w ε) :
    (frame A D G Ω w ε).At a
      (fun b θ => (f b θ).dev (p b) kind (I b))
      (fun b θ => (f b θ).watch (I b) (Ω b)) Q := by
  have nil : G 0 0 := sub_self (1 : Sheet β t.key ρ) ▸ hs.sub hs.zero_mem hs.one hs.one
  have good {n} (hn : n ∈ D) (g) (hg : G n g) : Hull.Good g :=
    have ⟨_, h⟩ := hs.broad
    fun b => (h n hn g hg b).lifts
  let U e b θ := (f b θ).μ e
  refine Scope.axis ha hs.broad (fun _ hn _ hg => hs.before hn hg)
    (fun _ hn _ hg => hs.mean hn hg) wide sharp ?_ ?_ ?_ ?_ ?_ ?_
  · intro b θ θ' h
    rw [tint.stable b θ θ' h]
  · exact Lucid.tint.of_backdrop ha hs.one cut (fun _ _ _ => rfl)
      fun b z hz => (sharp b z.1).χ_price _ hz
  · intro i j
    let m : Sheet β t.key ρ := fun b z =>
      (p (b, z.2.1)).traceM kind i j (z.2.2, 0)
    have hm : G 0 m := by
      unfold m Snap.traceM
      split
      · exact hs.nominal i j
      · exact nil
    refine Lucid.tint.of_record ha hm (good hs.zero_mem _ hm) ?_
      fun b z hz => (sharp b z.1).M_price i j _ hz
    intro b θ z
    change (p b).traceM kind i j z = (p b).traceM kind i j (z.1, 0)
    unfold Snap.traceM
    split <;> rfl
  · exact Scope.lifted_sum (U := U) (fun e => ha.good (fare e)) (fun e b => tint.lifts b e)
      (fun _ _ _ _ _ => rfl)
  · exact fun b _ _ z hit _ hq v c hc => clear c hc b z hit.here v.arc hq.1
  · intro n hn g hg free
    refine .of_proj ?_ free (fun b θ => (aligned b θ).choose_spec.dc_weight)
    have hp : G n (Sheet.proj a g) := by
      have eq : Sheet.proj a g = Sheet.before (Set.Iio a) g -
          Sheet.before (Set.Iic a) g := funext fun b => by
        rw [Pi.sub_apply, Sheet.before, Sheet.before, Clocks.before_Iic]
        rfl
      exact eq ▸ hs.sub hn (hs.before hn hg) (hs.mean hn hg)
    have hf := tint.fine hn hp (fun _ => Clocks.only_proj _ _)
    exact ⟨fun b θ => (hf b θ).band.periodic, fun b θ => pass (hf b θ),
      Scope.weave_paint_sum (U := U) ha (good hn) fare
        (tint.paint hn hp (fun _ => Clocks.only_proj _ _)) (fun _ _ _ _ _ => rfl)⟩

end Axis

/-- The logarithmic derivative of the representative along
a line in the window. -/
def beat (w : Axis.Window) (y dy : K4) : KC :=
  ∑ j, (dy j : KC) * tone w y j

variable [ArcTheory]

/-- Cost of a test for velocity v. First choose a window
tangent dy that projects to the spatial velocity v.1; it must
give the right representative frequency. Then after multiplying
by d (at most ε more expensive than the optical weight), we can
follow that line in the window, and we can provide momentum
traveling at speed d·v.2. -/
def Ticket (Ω U : Port) (z : Phase 4) (w : Axis.Window) (y : K4)
    (R : KC) (ε : ℝ) (v : Phase 4) (t : K) : Prop :=
  ∃ dy, difZ w.chart y dy = v.1 ∧
    Price ε ((t : KC) - R * beat w y dy) ∧
    (R ≠ 0 → ∀ d : K, Price (-ε) ((d : KC) / R) →
      Price w.rate (d • dy) ∧
      ∃ m : K → K4, Arc m ∧ m 0 = z.2 ∧ difZ m 0 1 = d • v.2 ∧
        Set.MapsTo (fun t => (w.chart (y + t • (d • dy)), m t)) delta (Ω ∩ U))

section Ticket

variable {Ω : Port} {z : Phase 4} {w : Axis.Window} {y : K4}
variable {ε : ℝ} {R : KC}
variable {i : Type} [Finite i] {f : Focus i} {I : Iris} {κ : Clock i}
variable {p : Snap s K} {ct : K}

theorem dirs {A : Type} [AddCommGroup A] [Module K A] [Arcs A] [Prices A] [Cart A]
    {F : K4 → A} (h : HolAt F y) (v : K4) :
    difZ F y v = ∑ j, v j • difZ F y (Pi.single j 1) := by
  rw (occs := .pos [1]) [show v = ∑ j, v j • Pi.single j (1 : K) from ?_]
  · rw [h.difZ_dir_sum]; simp only [h.difZ_dir_smul]
  · ext j; simp [Pi.single_apply]

private theorem beat_dif (hg : w.Good) (hy : y ∈ w.S) (d : K) (dy : K4) :
    difZ w.e y (d • dy) = (d : KC) * beat w y dy * w.e y := by
  have h : HolAt w.e y := hg.hol_e _ hy
  rw [h.difZ_dir_smul, KC.smul_def, mul_assoc, dirs h, beat, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [KC.smul_def, mul_assoc]
  exact congrArg (_ * ·) (hg.d_e _ hy j)

theorem at_zero {A : Type} [AddCommGroup A] [Module K A] [Arcs A] [Prices A] [Cart A]
    {f : K → A} (h : Arc f) : HolAt f 0 := by
  refine ⟨0, h.hol.mono ?_⟩
  simp [delta, disc]

private theorem flash_probe
    {v : Phase 4} {d : K} {dy : K4}
    (hw : w ∈ f.plan.windows κ)
    (h : Flash k p kind ct z.1 (fun e => f.μ e κ z.1) w y)
    (hdy : difZ w.chart y dy = v.1)
    (cheap : Price w.rate (d • dy))
    {m : K → K4} (hm : Arc m) (hm0 : m 0 = z.2) (hm' : difZ m 0 1 = d • v.2)
    (maps : Set.MapsTo (fun t => (w.chart (y + t • (d • dy)), m t))
      delta (Ω ∩ I.through z)) :
    ∃ q ∈ (f.scope I).test κ z, q.Valid Ω z ∧
      q.dir = d • v ∧ q.rate = -((d : KC) * beat w y dy) := by
  let Y (t : K) := y + t • (d • dy)
  have Y0 : Y 0 = y := by simp [Y]
  have Yr : Arc Y := .line _ _
  let x (t : K) := w.chart (Y t)
  have discY := mapsTo_line_disc y cheap
  have hole : HolAt w.e y := h.good.hol_e _ h.mem
  have ne := h.good.e _ h.mem
  let u (y' : K4) := w.e y * (w.e y')⁻¹
  have holu : HolAt u y := (HolAt.const _).mul (hole.inv ne)
  have holx := h.good.chart.thick _ h.mem
  have xr : Arc x := holx.line cheap
  refine ⟨⟨fun t => (x t, m t), fun t => u (Y t)⟩,
    ⟨fun _ ht => (maps ht).2, w, hw, Y, Yr, Y0.symm ▸ h.mem, ?_⟩,
    ⟨xr.pair hm, fun _ ht => (maps ht).1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [Y0]
    exact ⟨discY ht, rfl, rfl⟩
  · change (w.chart (Y 0), m 0) = z
    rw [Y0, h.center, hm0]
  · change u (Y 0) = 1
    rw [Y0]
    exact mul_inv_cancel₀ ne
  · exact fun t ht => ((h.rep y mem_disc_self).mul
      (h.rep_inv _ (discY ht))).mono (by simp)
  · exact HolAt.comp (f := Y) (g := u) (by rw [Y0]; exact holu) (at_zero Yr)
  · rw [Probe.dir, (at_zero xr).difZ_pair (at_zero hm), hm']
    unfold x Y
    have hx : HolAt w.chart y := ⟨_, holx⟩
    rw [difZ_line, hx.difZ_dir_smul, hdy]
    rfl
  · change difZ (fun t => u (y + t • (d • dy))) _ _ = _
    rw [difZ_line, (HolAt.const _).difZ_mul (hole.inv ne), hole.difZ_inv ne,
      beat_dif h.good h.mem, difZ_const, zero_mul, zero_add]
    field_simp

private theorem Ticket.price
    {v : Phase 4} {t : K} {q : ℝ} {c : KC} {L : Phase 4 →ₗ[K] KC}
    (ticket : Ticket Ω (I.through z) z w y R ε v t)
    (hw : w ∈ f.plan.windows κ)
    (h : Flash k p kind ct z.1 (fun e => f.μ e κ z.1) w y)
    (ne : R ≠ 0)
    (hc : Price q c)
    (tests : ∀ a ∈ (f.scope I).test κ z, a.Valid Ω z → Price q (L a.dir + a.rate * c)) :
    Price (ε + q) ((t : KC) * c - R * L v) := by
  obtain ⟨dy, hdy, main, path⟩ := ticket
  obtain ⟨s, hs⟩ := exists_exact ne
  let d : K := mon (s - ε)
  have hd : ExactPrice (s - ε) (d : KC) := (ExactPrice.mon _).ofK
  obtain ⟨cheap, m, hm, h0, h', maps⟩ := path ne d
    ((hd.div hs).price.mono (by linarith only))
  obtain ⟨a, ha, hv, hd', hr⟩ := flash_probe hw h hdy cheap hm h0 h' maps
  have h1 := tests a ha hv
  rw [hd', hr, map_smul, KC.smul_def] at h1
  have fee : Price ε (R / (d : KC)) := (hs.div hd).price.mono (by linarith only)
  convert (main.mul hc).sub (fee.mul h1) using 1
  have : (d : KC) ≠ 0 := hd.low.ne_zero
  field_simp
  ring

/-- All charges at a flash: weight price even outside zone.
In zone, tickets for real and imaginary velocities. -/
structure Charge (Ω : Port) (I : Iris) (Q : OH) (ε : ℝ)
    (z : Phase 4) (w : Axis.Window) (y : K4) (R : KC) : Prop where
  fee : Price 0 R
  real : z ∈ I.zone → Ticket Ω (I.through z) z w y R ε (vReal Q z) 1
  imag : z ∈ I.zone → Ticket Ω (I.through z) z w y R ε (vImag Q z) 0

private theorem Charge.aim {Q : OH} (paid : Charge Ω I Q ε z w y R)
    (hw : w ∈ f.plan.windows κ)
    (h : Flash k p kind ct z.1 (fun e => f.μ e κ z.1) w y)
    (he : 0 < ε) (hz : z ∈ I.zone) :
    Scope.Target ((f.scope I).test κ z) Ω z R Q ε := by
  have ne : R ≠ 0 := by
    intro h0
    obtain ⟨_, _, main, _⟩ := paid.real hz
    rw [h0, KC.ofK_one, zero_mul, sub_zero] at main
    exact ExactPrice.one.low (main.high he)
  refine ⟨ne, ?_⟩
  intro q c L hc tests
  have hr := (paid.real hz).price hw h ne hc tests
  have hi := (paid.imag hz).price hw h ne hc tests
  rw [KC.ofK_one, one_mul] at hr
  rw [KC.ofK_zero, zero_mul] at hi
  rw [atX_eq, add_comm q]
  convert hr.add (show Price (ε + q) (KC.I * (0 - R * L (vImag Q z)))
    from (Price.I.mul hi).mono (by simp)) using 1
  ring

theorem sharp_of_charge {Q : OH} {v : ℝ}
    (he : 0 < ε) (hv : k.w 800000 ≤ v)
    (ha : f.Align k p kind ct)
    (wide : Avg.Wide v Ω)
    (nom : ∀ x, Price (-v) (p.nom x))
    (cut : PriceOn Ω 0 I.cut)
    (hol : ∀ z ∈ Ω, Hol I.cut (disc v z))
    (pay : ∀ z ∈ Ω, ∀ u w y, Flash k p kind ct z.1 u w y →
      Charge Ω I Q ε z w y (∑ e, I.fare e z * u e)) :
    f.Sharp p kind I Ω Q v ε := by
  have v0 := ((k.pos _).trans_le hv).le
  have find {κ z} (hit : (f.scope I).Hit Ω κ z) :=
    ha.flash hit.ne hit.freq z.1 (Classical.byContradiction hit.not_miss)
  exact {
    weight := ha.entropy.mono hv
    lifts := ha.sees.lifts
    nonneg := v0
    dc := fun z _ => congrFun ha.dc_weight z
    price := by
      intro κ z hit
      obtain ⟨w, _, y, flash⟩ := find hit
      exact (pay _ hit.here _ w y flash).fee.mono (neg_nonpos.mpr v0)
    wide := by
      intro z hz x hx
      have hn : NearZ z {x | I.cut x = 0} := Classical.byContradiction hz.2
      have hz0 := (hol z hz.1).eqOn_disc_of_eventuallyEq (.const 0) hn
      refine ⟨wide _ hz.1 hx, fun hm => hm ?_⟩
      exact ⟨v, fun _ hy => hz0 (disc_subset hx hy)⟩
    support := fun _ hz => Classical.byContradiction (fun he => hz.2 (Iris.mem_zone he))
    χ_price := fun _ hz => (cut _ hz).mono (neg_nonpos.mpr v0)
    M_price := by
      intro i j z _
      unfold Snap.traceM
      split
      · exact (nom z.1 i j).ofK
      · exact .zero
    aim := by
      intro κ z hit
      obtain ⟨w, hw, y, flash⟩ := find hit
      exact (pay _ hit.here _ w y flash).aim hw flash he
  }

end Ticket

/-! ### Paying for the ticket

In the hard/mask case we give the ticket argument for both
scales of cone at once. Use Rosen frame `F`, with `S` for the
diagonal scaling in the velocity budget. The trajectory at
nominal metric has tangent

    2 F S n

for some n. The pricing here is based on bounding n times the
angular fare. It's only components 0,1,2 that have to match
prescribed values up to error of the rate ε; we can use a
coarser bound for component 3 because the phase derivative in
that direction is cheap. After also accounting for perturbations
of the metric or an imaginary part we aim for `VectorFare` times
the real or imaginary normalized velocity (target `t = 1` or `0`).

We also have to pay for the path in momentum. For this we use
`Trip`, a separate obligation at the spatial path already
bought, i.e. after taking care of all window constraints.
-/

open Matrix

/-- Traveling at a prescribed speed with the spatial path already
fixed. -/
def Trip (U : Port) (z v : Phase 4) (b : ℝ) (d : K) : Prop :=
  ∀ x, Arc x → x 0 = z.1 → difZ x 0 1 = d • v.1 →
    Set.MapsTo x delta (disc b z.1) →
    ∃ m, Arc m ∧ m 0 = z.2 ∧ difZ m 0 1 = d • v.2 ∧
      Set.MapsTo (fun t => (x t, m t)) delta U

/-- Spatial velocity geometry and trip inclusion. -/
structure VectorFare (k : Key) (L : K) (F : Wing.M4)
    (U : Port) (z v : Phase 4) (t i : K) (ε : ℝ) (n : K4) : Prop where
  vel : F *ᵥ (fun j => 2 * S L j * n j) = v.1
  coarse (j) : Price (-k.w 20000) (i * n j)
  match0 : Price ε (t - i * n 0)
  matchY (j) : j ≠ 0 → j ≠ 3 → Price ε (i * n j)
  trip (d) : Price (k.w 150000) (d * L^2) → Trip U z v (k.w 145000) d

variable {p : Snap s K}

section

omit [ArcTheory]

def size (k : Key) := k.w 160000 - k.w 400000

theorem scale_exact (h : Mill.Fine k p.mill) : ExactPrice (size k) p.scale :=
  h.dials.q.1.div h.dials.α.1

/-- Dividing out the square scale only helps. -/
theorem scaleSq_low {L : K} (h : ExactPrice (size k) L) : Low 0 (L^2) :=
  (h.pow _).low.mono (by unfold size; penfee [])

theorem sum_pair (u g : Bool → KC) (e : Bool) (h : u (!e) = 0) :
    ∑ b, g b * u b = g e * u e := by
  cases e <;> simp_all

end

namespace HMFlash

variable {ct : K} {u : Bool → KC} {z : Phase 4} {w : Axis.Window} {y : K4}
variable {e : Bool} {s' : K} {a : Coord K} {β : K}

private def dy (L β : K) (n : K4) (j : Fin 4) : K :=
  2 * S L j * n j / D β j

section
variable {x : K4} {n : K4} {i : K}

omit [ArcTheory]

private theorem dy_mul (L β i : K) (c : KC) (n : K4) (j : Fin 4) :
    ((i : KC) * c) * dy L β n j =
      ((i * n j : K) : KC) * toll L β c j := by
  unfold dy toll
  push_cast
  ring

private theorem price_fee (h : HMFlash k p ct x u w y e s' a β)
    (hi : Price (-k.w 20000) i) :
    Price (k.w 154000) (((i : KC) * u e) * ((p.scale ^ 2 : K) : KC)) := by
  have hh := h.cheap 3
  simp [toll, D, S] at hh
  have two : Low 0 (2 : KC) := by penprice []
  rw [KC.ofK_pow]
  convert ((hi.ofK.mul hh).div two).mono (q := k.w 154000) (by penfee []) using 1
  ring

private theorem price_beat (h : HMFlash k p ct x u w y e s' a β)
    {ε : ℝ} (he : ε ≤ k.w 0) {t : K}
    (hc : ∀ j, Price (-k.w 20000) (i * n j))
    (h0 : Price ε (t - i * n 0))
    (hy : ∀ j, j ≠ 0 → j ≠ 3 → Price ε (i * n j)) :
    Price ε ((t : KC) - ((i : KC) * u e) * beat w y (dy p.scale β n)) := by
  rw [beat, Finset.mul_sum]
  rw [show (t : KC) = ∑ j : Fin 4, if j = 0 then (t : KC) else 0 from by simp]
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun j _ => ?_
  rw [← mul_assoc, dy_mul, mul_assoc]
  split
  next hj =>
    subst j
    convert h0.ofK.sub (((hc 0).ofK.mul h.main).mono (by penfee [he])) using 1
    rw [KC.ofK_sub, mul_sub, mul_one, lane]
    abel
  next hj =>
    rw [zero_sub]
    apply Price.neg
    by_cases hs : j = 3
    · subst j
      exact ((hc 3).ofK.mul h.ruling).mono (by penfee [he])
    · exact ((hy j hj hs).ofK.mul (h.moderate j)).mono (by simp)

end

private theorem dy_dif {x : K4}
    (h : HMFlash k p ct x u w y e s' a β)
    (hw : HolAt w.chart y)
    (n : K4) :
    difZ w.chart y (dy p.scale β n) =
      (p.stave.wing e).frame 0 s' a *ᵥ (fun j => 2 * S p.scale j * n j) := by
  funext i
  rw [dirs hw, Finset.sum_apply]
  rw [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : difZ w.chart y (Pi.single j 1) i =
      (p.stave.wing e).frame 0 s' a i j * D β j :=
    by rw [← hw.difZ_apply]; exact KC.ofK_injective (h.frame i j)
  have ne : D β j ≠ 0 := by unfold D; split_ifs <;> simp [h.ne]
  rw [Pi.smul_apply, eq, dy, smul_eq_mul, div_mul_eq_mul_div, mul_left_comm,
    ← mul_assoc, mul_div_cancel_right₀ _ ne]

private theorem near {x : K4}
    (h : HMFlash k p ct x u w y e s' a β)
    (hw : Hol w.chart (disc w.rate y)) {v : K4} (hv : Price (k.w 150000) v) :
    Set.MapsTo (fun t => w.chart (y + t • v)) delta (disc (k.w 145000) (w.chart y)) := by
  have hf := hw.mono (disc_anti h.rate)
  have hd {z} (hz : z ∈ disc (k.w 145000) y) (r : K4) (hr : Price 0 r) :
      Price (-k.w 10) (difZ w.chart z r) := by
    rw [dirs (show HolAt w.chart z from ⟨_, hf.center hz⟩)]
    refine Price.sum fun j _ => ((hr j).smul (q := -k.w 10) ?_).mono (by simp)
    intro i
    rw [← (show HolAt w.chart z from ⟨_, hf.center hz⟩).difZ_apply]
    exact price_ofK_iff.mp (h.jac z hz i j)
  intro t ht
  have hm : High (k.w 150000) ((y + t • v) - y) := mapsTo_line_disc y hv ht
  exact (hf.price_sub_of_difZ (fun _ => hd) (hm.mono (by penfee []))
    mem_disc_self hm.price).high (by penfee [])

private theorem ticket {Ω U : Port} {ε : ℝ} {v : Phase 4} {t i : K} {n : K4}
    (h : HMFlash k p ct z.1 u w y e s' a β)
    (center : w.chart y = z.1)
    (hw : Hol w.chart (disc w.rate y)) (he : ε ≤ k.w 0)
    (hi : Price (-k.w 20000) i)
    (hn : VectorFare k p.scale ((p.stave.wing e).frame 0 s' a)
      (Ω ∩ U) z v t i ε n) :
    Ticket Ω U z w y ((i : KC) * u e) ε v t := by
  let Y := dy p.scale β n
  have ha : HolAt w.chart y := ⟨_, hw⟩
  have hy : difZ w.chart y Y = v.1 := (h.dy_dif ha n).trans hn.vel
  refine ⟨Y, hy, h.price_beat he hn.coarse hn.match0 hn.matchY, ?_⟩
  intro ne d hd
  have transfer {x : K} {q : ℝ} (hx : Price q (((i : KC) * u e) * (x : KC))) :
      Price (-ε + q) (d * x) :=
    price_ofK_iff.mp <| by
      have := hd.mul hx
      rw [← mul_assoc, div_mul_cancel₀ _ ne] at this
      rwa [KC.ofK_mul]
  have cheap : Price (k.w 150000) (d • Y) := by
    intro j
    refine (transfer (x := Y j) (q := -k.w 20000 + k.w 155000) ?_).mono (by penfee [he])
    unfold Y
    rw [dy_mul]
    exact (hn.coarse j).ofK.mul (h.cheap j)
  have cm := cheap.mono (le_trans h.rate (by penfee []))
  refine ⟨cm, hn.trip d ((transfer (h.price_fee hi)).mono (by penfee [he]))
    _ (hw.line cm) ?_ ?_ ?_⟩
  · simpa only [zero_smul, add_zero]
  · rw [difZ_line, ha.difZ_dir_smul, hy]
  · rw [← center]
    exact h.near hw cheap

theorem charge {Ω : Port} {I : Iris} {Q : OH} {ε : ℝ} {i : K}
    (h : HMFlash k p ct z.1 u w y e s' a β)
    (flash : Flash k p kind ct z.1 u w y)
    (m : Mill.Fine k p.mill)
    (he : ε ≤ k.w 0)
    (fare : I.fare e z = i)
    (hi : Price (-k.w 20000) i)
    (real : z ∈ I.zone → ∃ n, VectorFare k p.scale ((p.stave.wing e).frame 0 s' a)
      (Ω ∩ I.through z) z (vReal Q z) 1 i ε n)
    (imag : z ∈ I.zone → ∃ n, VectorFare k p.scale ((p.stave.wing e).frame 0 s' a)
      (Ω ∩ I.through z) z (vImag Q z) 0 i ε n) :
    Charge Ω I Q ε z w y (∑ e, I.fare e z * u e) := by
  rw [sum_pair u (fun e => I.fare e z) e h.other, fare]
  have hw := flash.good.chart.thick y flash.mem
  refine ⟨?_, fun hz => h.ticket flash.center hw he hi (real hz).choose_spec,
    fun hz => h.ticket flash.center hw he hi (imag hz).choose_spec⟩
  have low := (scaleSq_low (scale_exact m)).ofK
  have := (h.price_fee hi).div low
  rw [mul_div_cancel_right₀ _ low.ne_zero] at this
  exact this.mono (by penfee [])

end HMFlash

end

/-!
## Ordinary optical velocity and glass speeds

The principal Hamiltonian can depend on the pen step; we use
the fixed nominal geometry with room in the errors (`Weather`
keeps this safe). We also interpret the directional reciprocals
from the glass test at a flashed point in the active zone.
-/

open ZoomCalc DSL Lucid
open Avg (Port)
open Raw (PriceOn)
open OpticK (Phase)

variable [Zoom]
variable {s : Staff} {k : Key} {kind : Which}

open Matrix
open ZoomCalc.KC (cmat cvec)

section Quadratic

theorem Qdot (g : MF) (z : Phase 4) :
    Score.Q g z = cvec z.2 ⬝ᵥ ((g z.1)⁻¹ *ᵥ cvec z.2) := by
  simp only [Score.Q, Score.form, mulVec, dotProduct, Finset.mul_sum, KC.cvec_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Zoom] in
theorem pair_swap {n : Type} [Fintype n] {A : Type} [CommRing A] {M : Matrix n n A}
    (h : M.IsSymm) (x y) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

theorem Qdp (g : MF) (z : Phase 4) (h : (g z.1).IsSymm) (j) :
    OpticK.dp (Score.Q g) z j = 2 * ((g z.1)⁻¹ *ᵥ cvec z.2) j := by
  have H := (HasDifZ.id (x := z.2) (v := Pi.single j 1)).cvec
  refine (difZ_congr_line ?_).trans
    ((H.dotZ ((HasDifZ.const (g z.1)⁻¹).mulVecZ H)).difZ.trans ?_)
  · exact Filter.Eventually.of_forall fun t => by simp only [Qdot, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
  · have e : cvec (Pi.single j (1 : K)) = Pi.single j (1 : KC) := by
      ext1 i
      simp [Pi.single_apply, apply_ite KC.ofK]
    rw [zero_mulVec, zero_add, pair_swap h.inv (cvec z.2), e, single_dotProduct, one_mul, two_mul]

theorem Qdx [ArcTheory] (g : MF) (z : Phase 4)
    (hg : HolAt g z.1) (hd : (g z.1).det ≠ 0) (j) :
    OpticK.dx (Score.Q g) z j =
      cvec z.2 ⬝ᵥ (-((g z.1)⁻¹ * Snap.partialMetric j g z.1 * (g z.1)⁻¹) *ᵥ cvec z.2) := by
  have H := HasDifZ.const (x := z.1) (v := Pi.single j 1) (cvec z.2)
  refine (difZ_congr_line ?_).trans
    ((H.dotZ (((hg.hasDifZ _).matrix_invZ hd).mulVecZ H)).difZ.trans ?_)
  · exact Filter.Eventually.of_forall fun t => by simp only [Qdot, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
  · rw [zero_dotProduct, zero_add, mulVec_zero, add_zero]
    rfl

end Quadratic

/-- Half of nominal spatial velocity. -/
def ray (p : Snap s K) (z : Phase 4) : K4 := (p.nom z.1)⁻¹ *ᵥ z.2

/-- Ordinary velocity data, used for either real or imaginary part. -/
structure BreezeAt (k : Key) (p : Snap s K) (z v : Phase 4) (t : K) : Prop where
  factor : Price 0 t
  drift : Price (k.w 690000) (v.1 - (2 * t) • ray p z)
  price : Price (-k.w 5) v

variable [ArcTheory] {p : Snap s K} {Ω : Port} {r : Stave.Gear}

section

private theorem inv_gap {A B : KM}
    (pb : Price (-k.w 0) B) (lb : Low (k.w 0) B.det)
    (gap : Price (k.w 700000) (A - B)) :
    A.det ≠ 0 ∧ Price (-k.w 1) A⁻¹ ∧ Price (k.w 699999) (A⁻¹ - B⁻¹) := by
  have mem : A ∈ disc (-k.w 0) B := gap.high (by penfee [])
  have price {C} (h : C ∈ disc (-k.w 0) B) : Price (-k.w 0) C := by
    exact sub_add_cancel C B ▸ (High.price h).add pb
  have det := Hol.id.detZ.high_sub_disc (fun _ h => (price h).detZ) mem
    mem_disc_self (gap.high (q := k.w 699999) (by penfee []))
  simp only [Fintype.card_fin] at det
  have la : Low (k.w 0) A.det := by
    rw [← add_sub_cancel B.det A.det]
    exact lb.add (det.mono (by penfee []))
  have pa := (price mem).matrix_invZ la
  have ib := pb.matrix_invZ lb
  have eq : A⁻¹ - B⁻¹ = -(A⁻¹ * (A-B) * B⁻¹) := by
    rw [mul_sub, sub_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr la.ne_zero),
      one_mul, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr lb.ne_zero),
      mul_one, neg_sub]
  rw [eq]
  simp only [Fintype.card_fin] at pa ib
  exact ⟨la.ne_zero, pa.mono (by penfee []),
    ((pa.matMul gap).matMul ib).neg.mono (by penfee [])⟩

omit [ArcTheory] in
theorem single_price (j : Fin 4) : Price 0 (Pi.single j 1 : K4) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact .one
  · exact .zero

theorem breezes {g : MF} (h : p.IllumAt k r Ω)
    (we : p.Weather k g) (sym : ∀ x, (g x).IsSymm) (reg : ∃ v, UniformZ v g)
    {z} (hz : z ∈ Ω) (hx : z.1 ∈ p.area) :
    BreezeAt k p z (vReal (Score.Q g) z) 1 ∧ BreezeAt k p z (vImag (Score.Q g) z) 0 := by
  have hb := h.aligned.entry
  have nom := h.rich.nominal
  have lb : Low (k.w 0) (cmat (p.nom z.1)).det := by
    rw [← KC.c_det]
    exact (nom.det_low _).ofK.mono hb
  obtain ⟨ne, inv, gap⟩ :=
    inv_gap ((nom.price z.1).cmat.mono (neg_le_neg hb)) lb (we.value _ hx)
  have mom := (h.price z hz).cvec
  have dp (j) : Price (-k.w 5) (OpticK.dp (Score.Q g) z j) := by
    rw [Qdp _ _ (sym _)]
    exact ((show Price 0 (2:KC) from by penprice []).mul (inv.mulVec mom j)).mono
      (by penfee [])
  have dx (j) : Price (-k.w 5) (OpticK.dx (Score.Q g) z j) := by
    have dnom := (((h.rich.pen false).metric_reg.hol z.1).cmat.price_difZ_disc
      (fun x _ => (nom.price x).cmat) mem_disc_self (single_price j))
    have dg : Price (-k.w 1) (Snap.partialMetric j g z.1) := by
      rw [← sub_add_cancel (Snap.partialMetric j g z.1) (Snap.partialMetric j p.nominal z.1)]
      exact ((we.first _ hx j).mono (by penfee [])).add (dnom.mono (by penfee [hb]))
    obtain ⟨_, hu⟩ := reg
    rw [Qdx _ _ ⟨_, hu.hol _⟩ ne]
    exact (mom.dotZ (((inv.matMul dg).matMul inv).neg.mulVec mom)).mono (by penfee [])
  have drift (j) : Price (k.w 690000)
      (OpticK.dp (Score.Q g) z j - ((2 * ray p z j : K) : KC)) := by
    rw [Qdp _ _ (sym _), KC.ofK_mul, KC.ofK_ofNat, ← mul_sub, ← KC.cvec_apply,
      ray, KC.cvec_mulVec, KC.cmat_inv, ← Pi.sub_apply, ← sub_mulVec]
    exact ((show Price 0 (2:KC) from by penprice []).mul (gap.mulVec mom j)).mono
      (by penfee [])
  refine ⟨⟨.one, ?_, (fun j => (dp j).re), (fun j => (dx j).re.neg)⟩,
    ⟨.zero, ?_, (fun j => (dp j).im), (fun j => (dx j).im.neg)⟩⟩
  · rw [mul_one]
    intro j
    simpa only [KC.sub_re, KC.ofK_re] using! (drift j).re
  · rw [mul_zero, zero_smul, sub_zero]
    intro j
    simpa only [KC.sub_im, KC.ofK_im, sub_zero] using! (drift j).im

end

section Speeds

def lens (kind : Which) (e : Bool) : Glass.Ix :=
  if kind = .tile then none else some e

omit [ArcTheory] in
theorem cut_lens (e : Bool) :
    p.cut kind = fun z => (p.glass.χ (lens kind e) z : KC) := by
  unfold Snap.cut lens; split <;> rfl

omit [ArcTheory] in
theorem fare_lens (e : Bool) :
    p.fare kind e = fun z => (p.glass.I (lens kind e) z : KC) := by
  unfold Snap.fare lens; split <;> rfl

private theorem smooth_V (h : Stave.Rich r p.nom p.stave) (i : Glass.Ix) (x) :
    HolAt (Glass.V p.mill.τ p.nom p.stave i) x := by
  cases i with
  | none =>
    exact ⟨_, ((h.pen false).metric_inv_reg.hol x).mulVecZ
      ((Hol.const _).smul (h.freq.hol x))⟩
  | some e =>
    rw [Glass.V]
    change HolAt (fun y => Glass.velocity _ _ _ _ (some e) y) x
    simp only [Glass.velocity]
    have s := (h.pen e).smooth
    have d (a) : HolAt (p.stave.wing e).chart.pos a := ⟨_, s.chart_pos.hol a⟩
    refine (HolAt.sum fun j _ => HolAt.smul ⟨_, (s.chart_share j).hol _⟩ ?_).neg
    exact ((d _).holAt_difZ_const _).comp ⟨_, (s.chart_back j).hol _⟩

/-- In the zone, if the gate is high, the reciprocal law
holds even if the cutoff itself vanishes right here. -/
theorem reciprocal (h : p.IllumAt k r Ω)
    {z} (hz : z ∈ Ω) (active : z ∈ (p.iris k kind).zone)
    (e : Bool) (hg : 1/3 ≤ Glass.Gate p.stave (lens kind e) z.1) :
    let i := lens kind e
    p.glass.I i z * Glass.speed p.mill.τ p.nom p.stave i z.1 z.2 =
      Glass.factor p.mill.τ i := by
  intro i
  let gate (x) := Glass.Gate p.stave i x
  let error (z : Phase 4) :=
    p.glass.I i z * Glass.speed p.mill.τ p.nom p.stave i z.1 z.2 - Glass.factor p.mill.τ i
  have hg' : HolAt gate z.1 := by
    unfold gate
    cases i with
    | none => exact ⟨_, h.rich.flag.hol _⟩
    | some e => exact ⟨_, (h.rich.pen e).smooth.chart_pad.hol _⟩
  have hi : HolAt (p.glass.I i) z := by
    have f := h.fare kind e z hz
    rw [fare_lens] at f
    refine ⟨k.w 10, fun _ ha hm => ?_⟩
    have := (f ha hm).1
    simpa only [KC.ofK_re] using this
  have he : HolAt error z := (hi.mul ((HolAt.id.snd).dotZ
    ((smooth_V h.rich i _).comp HolAt.id.fst))).sub (.const _)
  by_contra hn
  obtain ⟨l, hl⟩ := exists_exact (show error z ≠ 0 from sub_ne_zero.mpr hn)
  obtain ⟨u, hu⟩ := he.contAtZ l
  obtain ⟨v, hv⟩ := hg'.contAtZ 0
  refine active ⟨max r.b (max u v), fun y hy => ?_⟩
  have low : Low r.b y.2 := by
    rw [← add_sub_cancel z.2 y.2]
    exact (h.low z hz).add (High.snd (disc_anti (le_max_left ..) hy))
  have err : Low l (error y) := by
    rw [← add_sub_cancel (error z) (error y)]
    exact hl.low.add (hu (disc_anti ((le_max_left ..).trans (le_max_right ..)) hy))
  have gg : 1/4 ≤ gate y.1 := by
    have diff : High 0 (gate y.1 - gate z.1) :=
      hv (High.fst (disc_anti ((le_max_right ..).trans (le_max_right ..)) hy))
    have d := diff.abs_lt (show Low 0 (1/12 : K) from by penprice [])
    rw [abs_of_pos (by norm_num : (0 : K) < 1/12), abs_lt] at d
    change 1/3 ≤ gate z.1 at hg
    linarith only [hg, d.1]
  change p.cut kind y = 0
  rw [cut_lens e, KC.ofK_eq_zero]
  by_contra hn
  exact err.ne_zero (sub_eq_zero.mpr (h.test.reciprocal i y.1 y.2 low hn gg))

end Speeds

section Ruling

open Wing Stave.Glimmer

omit [ArcTheory] in
private theorem core_ruling {g : K4 → M4} {f : Wing K}
    (w : f.Rich r g) {a} (ha : f.Lit a) :
    difZ f.chart.pos a (0, 1) = (f.frame 0 0 a)ᵀ 3 := by
  funext i
  rw [transpose_apply, (w.posed (zero_in w.valid) ha).frame_last]
  have dir : f.direction a 3 = (0, 0, 1) := by
    unfold direction
    rw [show unit 3 = ((0, 1) : Coord K) from ?_]
    · simp
    · refine Prod.ext ?_ rfl
      funext j; fin_cases j <;> rfl
  unfold jac
  rw [of_apply, dir]
  apply congrFun _ i
  exact difZ_congr_line (Filter.Eventually.of_forall fun _ => by
    rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    simp only [smul_zero, zero_add, hit, w.diagram.enter_zero])

omit [ArcTheory] in
theorem coord0 {m F : M4} (h : m.det ≠ 0) (hf : F.det ≠ 0)
    (rosen : ∀ j, (Fᵀ * m * F) 3 j = if j = 0 then -1 else 0) (u : K4) :
    (F⁻¹ *ᵥ (m⁻¹ *ᵥ u)) 0 = u ⬝ᵥ (-(Fᵀ 3)) := by
  let v := F⁻¹ *ᵥ (m⁻¹ *ᵥ u)
  have hh : ((Fᵀ * m * F) *ᵥ v) 3 = -v 0 := by
    simp [mulVec, dotProduct, rosen]
  have hv : m *ᵥ (F *ᵥ v) = u := by
    rw [show v = _ from rfl, mulVec_mulVec _ F,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf), one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hv] at hh
  rw [dotProduct_neg, dotProduct_comm]
  change _ = -((Fᵀ *ᵥ u) 3)
  rw [hh, neg_neg]

variable {ct : K} {z : Phase 4} {e : Bool} {lam : K} {a : Coord K}

theorem speed_ruling (h : p.IllumAt k r Ω)
    (hz : z ∈ Ω)
    (pl : (p.stave.wing e).Places e ct z.1 lam a)
    (band : lam ∈ r.band (-1) 1) :
    let F := (p.stave.wing e).frame 0 lam a
    Price (k.w 19000)
      ((F⁻¹ *ᵥ ray p z) 0 - Glass.speed p.mill.τ p.nom p.stave (some e) z.1 z.2) := by
  intro F
  have hb := h.aligned.entry
  have hp := h.aligned.pitch
  have pen := h.rich.pen e
  have atPose := pen.posed band pl.lit
  have ros (j) : (Fᵀ * p.nom z.1 * F) 3 j = if j = 0 then -1 else 0 := by
    rw [← pl.hit]
    exact atPose.rosen j
  let f := p.stave.wing e
  let a' := f.enter lam a
  have x' : (p.stave.wing e).chart.pos a' = z.1 := pl.hit
  have lit : (p.stave.wing e).Lit a' := (pen.lit_enter lam a).mpr pl.lit
  rw [ray, coord0 (pen.nominal.det_low z.1).ne_zero atPose.frame_low.ne_zero ros,
    Glass.speed, ← dotProduct_sub, ← x', Glass.V_pos pen.chart lit.pos, core_ruling pen lit]
  have move : a' ∈ disc (k.w 19998) a := by
    change High _ ((a + _)-a)
    rw [add_sub_cancel_left]
    exact (pen.diagram.skew lam a).high (by penfee [hb, hp])

  have small : Price (k.w 19900) (F - f.frame 0 0 a) :=
    atPose.frame_small.mono (by penfee [hb, hp])
  have cmp : Price (k.w 19900) (f.frame 0 0 a' - f.frame 0 0 a) :=
    (core_move pen pl.lit (by penfee [hb]) move).price.mono (by penfee [hb])
  refine ((h.price z hz).dotZ (q := k.w 19900) ?_).mono (by penfee [])
  rw [neg_sub_neg, ← sub_sub_sub_cancel_right _ _ ((f.frame 0 0 a)ᵀ 3)]
  exact Price.sub (fun j => cmp j 3) (fun j => small j 3)

end Ruling

/-! ### Charges in the ordinary chamber -/

variable {ε : ℝ} {z v : Phase 4} {t : K}

section

omit [ArcTheory]

private theorem bright {x : K} (h : 1/3 ≤ x) : Stave.Bright x :=
  ⟨1/3, by norm_num, by rwa [map_div₀, map_one, map_ofNat]⟩

private theorem line_trip {b c : ℝ} (wide : Avg.Wide b Ω) (hz : z ∈ Ω)
    (le : b ≤ c) {d : K} (hp : Price b (d • v.2)) :
    Trip (Ω ∩ disc b z) z v c d := by
  intro x _ _ _ maps
  refine ⟨fun t => z.2 + t • (d • v.2), .line _ _, by simp, ?_, ?_⟩
  · rw [difZ_line (f := fun x => x)]
    exact HasDifZ.id.difZ
  · intro t ht
    have hx := disc_anti le (maps ht)
    have hm := mapsTo_line_disc z.2 hp ht
    exact ⟨wide z hz (High.pair hx hm), High.pair hx hm⟩

private theorem square_scale {L d : K} (h : ExactPrice (size k) L)
    {q : ℝ} (hd : Price q (d * L^2)) : Price q d := by
  have low := scaleSq_low h
  have h0 := hd.div low
  rwa [sub_zero, mul_div_cancel_right₀ _ low.ne_zero] at h0

end

section Wing

variable {ct : K} {e : Bool} {lam : K} {a : Coord K}

omit [ArcTheory] in
private theorem paid_ih (h : p.IllumAt k r Ω) (e : Bool) (hz : z ∈ Ω) :
    Price (-k.w 1) (p.glass.ih e z) :=
  (h.test.paid (some e) _ _ (h.low z hz)).mono
    (by rw [Glass.fee]; penfee [h.aligned.entry])

private theorem vector (h : p.IllumAt k r Ω) (hm : kind ≠ .tile)
    (wide : Avg.Wide (kind.width k) Ω) (he : ε ≤ k.w 0)
    (hz : z ∈ Ω)
    (pl : (p.stave.wing e).Places e ct z.1 lam a)
    (band : lam ∈ p.flashBand)
    (pad : 1/3 ≤ (p.stave.wing e).chart.pad z.1)
    (hv : BreezeAt k p z v t)
    (active : z ∈ (p.iris k kind).zone) :
    ∃ n, VectorFare k p.scale ((p.stave.wing e).frame 0 lam a)
      (Ω ∩ (p.iris k kind).through z) z v t (p.glass.ih e z) ε n := by
  rw [p.flashBand_eq h.rich.tiled h.rich.port] at band
  have b := Stave.Glimmer.band_mono h.rich.valid
    (L := -1) (H := 1) (by norm_num) (by norm_num) band
  have pose := (h.rich.pen e).posed b pl.lit
  let i := p.glass.ih e z
  let sp := Glass.speed p.mill.τ p.nom p.stave (some e) z.1 z.2
  have hrec : i * sp = 1 := by
    have hh := reciprocal h hz active e
    rw [lens, ite_eq_right hm] at hh
    exact hh pad
  let F := (p.stave.wing e).frame 0 lam a
  let V := F⁻¹ *ᵥ v.1
  have hi : Price (-k.w 1) i := paid_ih h e hz
  have sc := scale_exact h.aligned.fine
  have two : ExactPrice 0 (2 : K) := by penprice []
  have slow (j) : Low 0 (S p.scale j) := by
    unfold S
    split
    · exact ExactPrice.one.low
    split
    · exact scaleSq_low sc
    · exact sc.low.mono (by unfold size; penfee [])
  refine ⟨fun j => V j / 2 / S p.scale j, ?_, ?_, ?_, ?_, ?_⟩
  · have eq : (fun j => 2 * S p.scale j * (V j / 2 / S p.scale j)) = V := by
      funext j
      have := (slow j).ne_zero
      field_simp
    rw [eq, show V = F⁻¹ *ᵥ v.1 from rfl, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr pose.frame_low.ne_zero), one_mulVec]
  · intro j
    exact (hi.mul ((((pose.frame_inv.mulVec hv.price.1) j).div two.low).div (slow j))).mono
      (by penfee [h.aligned.entry])
  · rw [S, ite_eq_left rfl, div_one]
    let y := (F⁻¹ *ᵥ ray p z) 0
    have d : Price (k.w 689000) (V 0 / 2 - t * y) := by
      have h0 := pose.frame_inv.mulVec hv.drift
      rw [mulVec_sub, mulVec_smul] at h0
      have h1 : Price _ (V 0 - 2 * t * y) := h0 0
      rw [show V 0 / 2 - t * y = (V 0 - 2 * t * y) / 2 by ring]
      exact (h1.div two.low).mono (by penfee [h.aligned.entry])
    have ys : Price (k.w 19000) (y - sp) := speed_ruling h hz pl b
    have eq : t - i * (V 0 / 2) = -(i * t * (y - sp) + i * (V 0 / 2 - t * y)) := by
      linear_combination -t * hrec
    rw [eq]
    exact ((((hi.mul hv.factor).mul ys).mono (by penfee [he])).add
      ((hi.mul d).mono (by penfee [he]))).neg
  · intro j h0 h3
    rw [S, ite_eq_right h0, ite_eq_right h3]
    exact (hi.mul ((((pose.frame_inv.mulVec hv.price.1) j).div two.low).div sc.low)).mono
      (by unfold size; penfee [he, h.aligned.entry])
  · intro d hd
    exact line_trip wide hz (by rw [Which.width, ite_eq_right hm]; penfee [])
      (((square_scale sc hd).smul hv.price.2).mono (by rw [Which.width, ite_eq_right hm]; penfee []))

end Wing

namespace TileFlash

variable {w : Axis.Window} {y : K4} {u : Bool → KC}

omit [ArcTheory] in
private theorem paid (h : p.IllumAt k r Ω) (hz : z ∈ Ω) :
    Price (k.w 19000) (p.glass.it z) :=
  (h.test.paid none _ _ (h.low z hz)).mono
    (by rw [Glass.fee]; penfee [h.aligned.entry, h.aligned.pitch])

private theorem mismatch (hf : TileFlash k p z.1 u w y)
    (h : p.IllumAt k r Ω) (he : ε ≤ k.w 0)
    (hz : z ∈ Ω) (active : z ∈ (p.iris k .tile).zone)
    (hv : BreezeAt k p z v t) :
    Price ε ((t : KC) - ((p.glass.it z : KC) * u false) * beat w y v.1) := by
  let i := p.glass.it z
  let ξ := p.stave.sail.freq z.1
  have law : i * (ξ ⬝ᵥ ray p z) = 1 := by
    have eq : i * (z.2 ⬝ᵥ ((p.nom z.1)⁻¹ *ᵥ (p.mill.τ • ξ))) = p.mill.τ :=
      reciprocal h hz active false hf.flag
    rw [mulVec_smul, dotProduct_smul, pair_swap (h.rich.nominal.symm _).inv, smul_eq_mul,
      mul_left_comm] at eq
    exact mul_left_cancel₀ h.aligned.fine.dials.τ.1.low.ne_zero
      (eq.trans (mul_one _).symm)
  have coef : 2 * (u false * beat w y v.1) = ((ξ ⬝ᵥ v.1 : K) : KC) := by
    rw [← mul_assoc, beat, Finset.mul_sum, dotProduct, KC.ofK_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm _ (tone _ _ _), ← mul_assoc, hf.direction, KC.ofK_mul]
  let D := ξ ⬝ᵥ (v.1 - (2 * t) • ray p z)
  have e : t - i * ((ξ ⬝ᵥ v.1) / 2) = -(i * (D / 2)) := by
    unfold D
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linear_combination -t * law
  have two : Low 0 (2 : K) := by penprice []
  have hp : Price ε (-(i * (D / 2))) :=
    ((paid h hz).mul (((h.rich.sail.freq (bright hf.flag)).dotZ hv.drift).div two)).neg.mono
      (by penfee [he, h.aligned.pitch, h.aligned.entry])
  rw [← e] at hp
  have hc := hp.ofK
  rw [KC.ofK_sub, KC.ofK_mul, KC.ofK_div, KC.ofK_ofNat, ← coef,
    mul_div_cancel_left₀ _ (by norm_num : (2 : KC) ≠ 0)] at hc
  rw [mul_assoc]
  exact hc

omit [ArcTheory] in
private theorem weight (hf : TileFlash k p z.1 u w y)
    (h : p.IllumAt k r Ω) (hz : z ∈ Ω) :
    Price (k.w 18000) ((p.glass.it z : KC) * u false) :=
  ((paid h hz).ofK.mul hf.coeff).mono (by penfee [])

private theorem ticket (hf : TileFlash k p z.1 u w y) (center : w.chart y = z.1)
    (h : p.IllumAt k r Ω) (he : ε ≤ k.w 0) (wide : Avg.Wide (k.w 10) Ω)
    (hz : z ∈ Ω) (hv : BreezeAt k p z v t)
    (active : z ∈ (p.iris k .tile).zone) :
    Ticket Ω ((p.iris k .tile).through z) z w y ((p.glass.it z : KC) * u false) ε v t := by
  refine ⟨v.1, by rw [hf.chart]; exact HasDifZ.id.difZ,
    hf.mismatch h he hz active hv, fun ne d fee => ?_⟩
  have cheap : Price (k.w 10000) (d • v) := by
    have dd := fee.mul (hf.weight h hz)
    rw [div_mul_cancel₀ _ ne] at dd
    exact ((price_ofK_iff.mp dd).smul hv.price).mono (by penfee [he])
  refine ⟨cheap.1.mono hf.rate, ?_⟩
  rw [hf.chart, id_eq] at center
  rw [hf.chart, center]
  have small := cheap.mono (q := k.w 10) (by penfee [])
  refine line_trip wide hz le_rfl small.2 _ (.line _ _) (by simp) ?_
    (mapsTo_line_disc _ small.1)
  exact difZ_line.trans HasDifZ.id.difZ

end TileFlash

theorem sharp_ordinary {i : Type} [Finite i] {f : Focus i} {ct : K} {w : ℝ} {g : MF}
    (hw : k.w 900000 ≤ w) (pos : 0 < ε) (he : ε ≤ k.w 0)
    (h : p.Illum k Ω)
    (wide : Avg.Wide (kind.width k) Ω)
    (we : p.Weather k g) (sym : ∀ x, (g x).IsSymm) (reg : ∃ v, UniformZ v g)
    (align : f.Align k p kind ct) :
    f.Sharp p kind (p.iris k kind) Ω (Score.Q g) w ε := by
  obtain ⟨r, h⟩ := h
  have le : kind.width k ≤ w := by unfold Which.width; split <;> penfee [hw]
  refine sharp_of_charge pos (by penfee [hw]) align
    (fun _ hz => (disc_anti le).trans (wide _ hz))
    (fun x => (h.rich.nominal.price x).mono (by penfee [h.aligned.entry, hw])) ?_
    (fun z hz => (h.cut kind z hz).mono (disc_anti (by penfee [hw]))) ?_
  · intro z _
    change Price 0 (p.cut kind z)
    rw [cut_lens false]
    have hp := h.test.cutoff (lens kind false) z.1 z.2
    exact (Price.one.of_le hp.1 hp.2).ofK
  intro z hz u w' y flash
  by_cases tile : kind = .tile
  · subst kind
    have hf := flash.tile rfl
    have hv := breezes h we sym reg hz (.inr (bright hf.flag))
    rw [sum_pair u _ false hf.other]
    exact ⟨(hf.weight h hz).mono (k.pos _).le,
      hf.ticket flash.center h he wide hz hv.1,
      hf.ticket flash.center h he wide hz hv.2⟩
  · obtain ⟨e, _, _, _, hf⟩ := flash.hm tile
    have hv := breezes h we sym reg hz (.inl ⟨e, bright hf.pad⟩)
    refine hf.charge flash h.aligned.fine he ?_
      ((paid_ih h e hz).mono (by penfee []))
      (vector h tile wide he hz hf.place hf.band hf.pad hv.1)
      (vector h tile wide he hz hf.place hf.band hf.pad hv.2)
    change p.fare kind e z = _
    rw [fare_lens, lens, ite_eq_right tile]
    rfl

omit [ArcTheory] in
theorem illum [Stave.Theory] {m : Mill s K}
    {ρ : Type} [Finite ρ] {p : (ρ → K) → Snap s K} {M : (ρ → K) → Mast}
    (hg : Good r p M) (ha : Aligned k r m) (hm : ∀ v, (p v).mill = m)
    (d : Glass.Deserves r m.τ (fun v => (p v).nom)
      (fun v => (p v).stave) (fun v => (p v).glass))
    (v : ρ → K) (Ω : Port)
    (hp : ∀ z ∈ Ω, Price (-k.w 0) z.2)
    (hl : ∀ z ∈ Ω, Low r.b z.2) :
    (p v).IllumAt k r Ω := by
  have loc {f : (ρ → K) → Phase 4 → K} (h : Glass.Coated r f)
      (z) (hz : z ∈ Ω) :
      Hol (fun x => (f v x : KC)) (disc (k.w 10) z) :=
    fun _ arc maps =>
      (h.hol v _ _ (hl z hz) ((Arc.const v).pair arc)
        (fun _ ht => High.pair mem_disc_self (disc_anti (by penfee [ha.entry]) (maps ht)))).ofK
  refine ⟨by rwa [hm], Stave.Theory.rich hg.stave v, ⟨_, hg.mast.legal v⟩, ?_, hp, hl, ?_, ?_⟩
  · rw [hm]
    exact d.test v
  · intro kind
    rw [cut_lens false]
    exact (loc (d.χ (lens kind false)) : _)
  · intro kind e
    rw [fare_lens]
    exact (loc (d.I (lens kind e)) : _)

theorem axis [ClockTheory] [LucidTheory] [ScopeTheory]
    {t : Tune} {σ β ρ : Type} [Finite ρ]
    {D : Set (MI σ)} {G : Score.Gr t σ β ρ} {a : t.Note}
    {p : Panel β ρ → Snap s K}
    {A : Ether β ρ} {Ω : Panel β ρ → Port} {w : ℝ}
    {f} {g : Panel β ρ → MF}
    (hw : k.w 900000 ≤ w) (pos : 0 < ε) (he : ε ≤ k.w 0)
    (stock : Stock D G a p) (fl : A.Fluid) (au : Aura k p A Ω)
    (tint : Tint D G a f) (align : ∀ b θ, ∃ ct, (f b θ).Align k (p b) kind ct)
    (we : ∀ b, (p b).Weather k (g b))
    (sym : ∀ b x, (g b x).IsSymm)
    (reg : ∀ b, ∃ v, UniformZ v (g b)) :
    (frame A D G Ω w ε).At a
      (fun b θ => (f b θ).device k (p b) kind)
      (fun b θ => (f b θ).guard k (p b) kind (Ω b))
      (fun b => Score.Q (g b)) := by
  refine axis_of_sharp stock fl ?_ ?_ ?_ tint align ?_ ?_
  · simp only [Snap.iris, Snap.cut]
    split
    · exact au.χT
    · exact au.χH
  · intro e
    simp only [Snap.iris, Snap.fare]
    split
    · exact au.it
    · exact au.ih e
  · exact fun c hc b z hz => (au.covers c hc b z hz).mono (disc_anti (kind.le_width k))
  · exact fun b _ hz => (disc_anti (by penfee [hw])).trans (au.wide b _ hz)
  · exact fun b θ => sharp_ordinary hw pos he (au.illum b) (kind.wide (au.wide b))
      (we b) (sym b) (reg b) (align b θ).choose_spec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Focus
