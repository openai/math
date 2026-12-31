module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tariff
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Book.Links
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.TileShiftProof
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger

/-!
# Melting cables into tiles

The generic result `mold` uses the SDK backend to replace an executable
cable spec by a tile with firing guarantees and signal estimates.

We apply it for the three low instructions: the dial (level and gain
setter), dark links and spark (multiplication). Also set up storage
around a spark. Final section: helpers for reasoning at scalar cuts,
in particular encoding payloads for tile play.
-/

open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Book
open Set Metric
open scoped Finance

variable {ι κ σ : Type}

/-- Resources used for compiling and proving auxiliary semantics. -/
class License (c : Caps) : Prop extends c.Funds where
  reg : c.reg.Good c.N
  kit : c.Library

theorem license [Wash.API] [BackendTheory] : ForReels fun c _ => License c :=
  (((ForReels.of_caps @forCaps_funds).and
    (ForReels.of_caps (@BackendTheory.library _))).and washRent).mono
    fun _ _ ⟨⟨_, k⟩, h⟩ => ⟨h.toGood, k⟩

/-- Melted cable contract. The guarantee is for all prospective tile
inputs x and marks α satisfying coarse budgets as well as a
compatibility test:

* the cable spec must accept the input with both the marked and
  passenger inks;
* it must promise the desired passenger ink on each output, and
  profile near the claimed signal (Effect).

In particular passenger analysis doesn't require uniform nonzero
inks on the marked inputs. -/
structure Formed (c : Caps) (E : ℝ) (W : WireSpec ι κ) (T : Tile ι κ σ) : Prop where
  ready : T.Ready c
  fire {e f α} {v : κ → ℂ} {δ δ' : ℝ} :
    c.Spring ∅ E T.score.I e → T.A.Has f → (∀ i, SupLe (f i) (c.u 1000)) →
    (∀ χ : σ → ℂ, (∀ b, ‖χ b‖ ≤ 1) →
      W.wp (T.inquiry f α χ) (fun y => Effect (c.cell E) c.reg y
        (fun b j => (if b then χ else α) (T.dst j) * T.B.fee j) v δ)) →
    (c.j 8400)⁻¹ + δ ≤ δ' →
    T.Fires c e f α E ∧ ∀ j, Near c.reg (T.out c e f α j) (v j) δ'

variable {c : Caps} {E : ℝ} {W : WireSpec ι κ} {T : Tile ι κ σ}

section
variable [c.Funds]

theorem box_canister : c.box ≤ c.canister := by
  unfold Caps.box Caps.canister
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> finance

theorem spot_small (a b : σ) : ‖Tile.spot a b‖ ≤ 1 := by
  unfold Tile.spot Tile.select
  split <;> simp

theorem formed_here [Fintype ι] [Fintype κ] (h : c.Smelter)
    (he : c.Allows E) (hT : T.Ready c)
    (hr : ∀ j, c.N ^ (0.09 : ℝ) ≤ 1 / 2 * T.B.rad j)
    {P R} {M : Cable ι κ} (hs : M.score = T.score)
    (hw : M.Works (c.cell E) P R c.box T.A.port T.B.port W.pre)
    (hg : ∀ e x, e.Allowed (c.cell E) M.score.I →
      W.pre x → W.post x (M.out e x)) :
    Formed c E W T where
  ready := hT
  fire {e f α v δ δ'} hb hf hc hv hδ := by
    have ha : e.Allowed (c.cell E) M.score.I := hs ▸ hb.allowed he
    have post χ hχ := (hv χ hχ).2 _ (hg e _ ha (hv χ hχ).1)
    have hm : T.Melted c e f α E M :=
      h.simple he hT hb hf hc hs hw box_canister fun χ hχ =>
        ⟨(hv χ hχ).1, fun j => ((post χ hχ).packet j).mono (hr j), (post χ hχ).ink true⟩
    exact ⟨hm.fires, fun j =>
      ((hm.close j).trans ((post _ (spot_small _)).near j)).mono hδ⟩

theorem Formed.shifted [KernelTheory] [Chamber.ViscousTheory] [Finite ι] [Finite κ]
    (h : Formed c E W T) (he : c.Allows E) {z}
    (ha : ∀ i, ‖z + (T.A.port i).center‖ ≤ c.L / 8)
    (hb : ∀ j, ‖z + (T.B.port j).center‖ ≤ c.L / 8) :
    Formed c E W (T.shifted z) where
  ready := h.ready.shifted ha hb
  fire {e f α v δ δ'} hw hf hc hv hδ := by
    have hw' : c.Spring ∅ E T.score.I (e.shifted (-z)) :=
      hw.shifted (fun _ hz => hz.elim)
    obtain ⟨hu, hy⟩ := h.fire hw' hf hc hv hδ
    obtain ⟨hFire, eq⟩ := hu.shifted h.ready.grade (hw.calm he)
    exact ⟨hFire, eq.symm ▸ hy⟩

end

variable {l : Reel} {D : Bay}

abbrev ShortBuild (c : Caps) (l : Reel) (D : Bay) (E : ℝ) [Fintype ι] [Fintype κ]
    (x : ι → R3) (y : κ → R3) (W : WireSpec ι κ) :=
  ∀ [(c.cell E).Knob] [Gate.Cash (c.cell E)], Wide c E ∅ →
    Gate.BuildWithin (c.cell E) (l.rig c D.z D.R) (c.cell E).chargeCap x y W

section
variable [money : License c]

/-- Board material centered in a fixture of radius R. -/
structure Rim (c : Caps) (E R : ℝ) [Fintype ι] (x : ι → R3) (u r : ℝ) : Prop where
  bank : Bank (c.cell E) R x
  fee : u ∈ Icc (c.Q ^ (-2 : ℝ)) c.V
  rad : r ∈ Icc 1 (c.N ^ (0.9 : ℝ))

variable {R : ℝ} {z : R3} [Fintype ι]

theorem rim_fit (hl : l.Good c) (hf : l.Fits c z R) :
    ‖z‖ + R ≤ c.L / 8 := by
  have h : R ≤ l.seat R := by finance [hl.margin.1, hf.1]
  exact (add_le_add_right h _).trans (hf.2.le.trans (by pay))

variable {x : ι → R3} {u r : ℝ}

omit money in
theorem Rim.center (h : Rim c E R x u r) (hz : ‖z‖ + R ≤ c.L / 8) (i) :
    ‖z + x i‖ ≤ c.L / 8 :=
  (norm_add_le _ _).trans ((add_le_add_right (h.bank.inside _) _).trans hz)

theorem Rim.board (h : Rim c E R x u r) (he : c.Allows E) (hz : ‖z‖ + R ≤ c.L / 8) :
    let A := (c.cell E).board (fun i => z + x i) u r
    A.OK c ∧ A.Apart :=
  Book.board he h.bank.seated (h.center hz) h.fee h.rad

theorem Rim.here (h : Rim c E R x u r) (he : c.Allows E)
    (hz : ‖z‖ + R ≤ c.L / 8) :
    let A := (c.cell E).board x u r
    A.OK c ∧ A.Apart := by
  have h0 : ‖(0 : R3)‖ + R ≤ c.L / 8 :=
    le_trans (by rw [norm_zero]; gcongr; exact norm_nonneg _) hz
  simpa only [zero_add] using h.board he h0

/-- From short local cable program at a bay to global tile. -/
theorem mold [KernelTheory] [Chamber.ViscousTheory] [Fintype κ] [Fintype σ]
    (H : Cranes c l) (bay : D.valid c l E)
    {y : κ → R3} {v s} {src : ι → σ} (dst : κ → σ)
    (ha : Rim c E D.R x u r) (hb : Rim c E D.R y v s)
    (hs : c.N ^ (0.09 : ℝ) ≤ 1 / 2 * s) (hall : Function.Surjective src)
    {a b} (hd : b - a ∈ Dial.times c)
    (h : ShortBuild c l D E x y W) :
    ∃ S, Paid c (D.Area l) a b S ∧ Formed c E W {
      A := (c.cell E).board (D.abs x) u r
      B := (c.cell E).board (D.abs y) v s
      src := src
      dst := dst
      score := S } := by
  have he := bay.allows
  have : Gate.Cash (c.cell E) := Book.cash he
  let : (c.cell E).Knob := knob
  have w : Wide c E ∅ := rfl
  obtain ⟨M, rfl, rfl, hw, hg⟩ := w.exec hd (h w)
  have hp := H.good.shift bay.fits hw.performs
  refine ⟨M.score.shifted D.z, ⟨rfl, rfl, hp⟩, ?_⟩
  let T : Tile ι κ σ := {
    A := (c.cell E).board x u r
    B := (c.cell E).board y v s
    src := src
    dst := dst
    score := M.score }
  have hfit := rim_fit H.good bay.fits
  have hA := (ha.here he hfit).1
  obtain ⟨hB, hB'⟩ := hb.here he hfit
  have ht : T.Ready c := by
    refine ⟨Grade.of_shifted (hp.grade ⟨(le_trans ?_ hd.1), hd.2⟩), hA, hB, hB', ?_⟩
    · pay
    · have : Nat.card σ ≤ Nat.card ι := Nat.card_le_card_of_surjective src hall
      exact ((Nat.cast_le.mpr this).trans hA.card).trans (by pay)
  have hm := formed_here money.kit.toSmelter he ht (fun _ => hs) rfl hw hg
  exact hm.shifted he (ha.center hfit) (hb.center hfit)

end

/-! ## The dial

Paid firing with variable entry radius, fee change and gain.
Read each packet, multiply by the gain and put result
approximately on the canonical profile. Use this for scalar
cut reset (`Renew`), with palette prices up to quite bright
mark (`tint`). -/

open scoped Fees

namespace Reset

abbrev dust (E : ℝ) := E ^ (-2.91 : ℝ)
abbrev bezel (c : Caps) := c.N ^ 3
abbrev tint (c : Caps) := c.Q * c.V ^ (-1000 : ℝ)

/-- Domain for dial and reset palettes. -/
structure Domain (c : Caps) (E : ℝ) (S : MotionSchedule) (r B : ℝ)
    (e : Env) (f : ι → VF) (z : ℂ) : Prop where
  weather : c.Spring ∅ E S.I e
  packet (i) : IsPacket r (f i)
  sup (i) : SupLe (f i) B
  mark : ‖z‖ ≤ tint c

end Reset

namespace Dial

open Reset

variable {x : ι → R3} {u v r g : ℝ}

theorem transfer (hu : u ≠ 0) (v : ℝ) (a : ℂ) :
    (↑(v / u) : ℂ) * (a * u) = a * v := by
  rw [mul_left_comm, ← Complex.ofReal_mul, div_mul_cancel₀ _ hu]

def tile (c : Caps) (E : ℝ) (x : ι → R3) (u v r : ℝ) (S : MotionSchedule) : Tile ι ι ι where
  A := (c.cell E).board x u r
  B := (c.cell E).board x v (c.cell E).regRad
  src := id
  dst := id
  score := S

abbrev contract (c : Caps) (E u v g : ℝ) : WireSpec ι ι :=
  Gate.setter (c.cell E) c.reg (fun _ => v / u) (fun _ => g)

theorem played [c.Funds] {S} (he : c.Allows E) (hu : u ∈ c.Duties) (hv : v ∈ c.Duties)
    (hr : r ≤ c.N ^ (0.5 : ℝ))
    (h : Formed c E (contract c E u v g) (tile c E x u v r S))
    {e f z} (hd : Domain c E S r (bezel c) e f z) :
    let T := tile c E x u v r S
    let α := fun _ : ι => z
    T.Fires c e f α E ∧ ∀ i, Near c.reg (T.out c e f α i) (g * c.reg.read (f i)) (dust E) := by
  intro _ α
  have hu0 : u ≠ 0 := by pay [hu.1]
  refine h.fire (δ := E ^ (-2.916 : ℝ)) hd.weather hd.packet
    (fun i => (hd.sup i).mono (by finance)) ?_ (by finance [he])
  intro χ hχ
  have price {a} (ha : a ∈ c.Duties) (b : Bool) (i) :
      ‖(if b then χ else α) i * a‖ ≤ E ^ (1e-10 : ℝ) * (c.cell E).unit := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by pay [ha.1])]
    unfold α
    split
    · finance [hχ i, he, ha.1, ha.2]
    · pay [hd.mark, he, ha.1, ha.2]
  refine ⟨⟨?_, ?_⟩, fun _ hy => ?_⟩
  · exact ⟨fun i => (hd.packet i).mono hr, fun i => (hd.sup i).mono (by pay [he]), price hu⟩
  · intro b i
    change ‖(↑(v / u) : ℂ) * ((if b then χ else α) i * u)‖ ≤ _
    rw [transfer hu0]
    exact price hv b i
  · exact ⟨hy.packet, fun b i => (hy.ink b i).trans (transfer hu0 v _), hy.near⟩

theorem supply [License c] [Fintype ι] [KernelTheory] [Chamber.ViscousTheory]
    (H : Cranes c l) (hd : D.valid c l E) (hx : D.bank c E x)
    (hu : u ∈ c.Duties) (hv : v ∈ c.Duties)
    (hr : r ∈ Icc 1 (c.N ^ (0.5 : ℝ))) (hg : |g| ≤ c.N) {a b} (ht : b - a ∈ times c) :
    ∃ S, Paid c (D.Area l) a b S ∧
      Formed c E (contract c E u v g) (tile c E (D.abs x) u v r S) := by
  have fee : c.Duties ⊆ Icc (c.Q ^ (-2 : ℝ)) c.V :=
    Icc_subset_Icc (by finance) (by finance)
  have hA : Rim c E D.R x u r := ⟨hx, fee hu, ⟨hr.1, hr.2.trans (by pay)⟩⟩
  have hB : Rim c E D.R x v (c.cell E).regRad := ⟨hx, fee hv, ⟨by pay, by pay⟩⟩
  have ht' : v / u ∈ rangeQ c := by constructor <;> finance [hu.1, hu.2, hv.1, hv.2]
  exact mold H hd id hA hB (by pay) Function.surjective_id ht fun w =>
    ⟨3 * ((c.cell E).rungs + 1), ⟨by omega, Nat.mul_le_mul_right _ (by decide)⟩,
      w.setter (H.parts hd) hd.allows hx ht' hg⟩

end Dial

/-!
## Low tile shapes

The two basic instructions (here not including any resets) use the
same input/output scales. These are (i) the little dark linear
instruction and (ii) the arithmetic interaction in its booth. In
both cases we can fire on any mark s through Q/high for dark inputs
(fee boost; bright tx in the interaction always physical).
-/

abbrev bufferRad (c : Caps) (E : ℝ) := 4 * (c.cell E).regRad
abbrev buffer (c : Caps) (E : ℝ) (y : κ → R3) := (c.cut E y).grow 4

def shape (c : Caps) (E : ℝ) (x : ι → R3) (y : κ → R3)
    (src : ι → σ) (dst : κ → σ) (S : MotionSchedule) : Tile ι κ σ :=
  ⟨c.cut E x, buffer c E y, src, dst, S⟩

/-- Light input range (lowered, not boosted). -/
abbrev fuel (E : ℝ) := E ^ (1e-15 : ℝ)
abbrev wick (c : Caps) := c.Q / c.high

structure Fueled (c : Caps) (E : ℝ) (f : ι → VF) : Prop where
  packet (i) : IsPacket (c.cell E).regRad (f i)
  sup (i) : SupLe (f i) (fuel E)

variable {x : ι → R3} {y : κ → R3} {src : ι → σ} {a b : ℝ} {S : MotionSchedule}

theorem rims [Fintype ι] [License c] (hd : D.valid c l E) (hx : D.bank c E x) :
    Rim c E D.R x (c.fee E) (c.cell E).regRad ∧ Rim c E D.R x (c.fee E) (bufferRad c E) := by
  have he := hd.allows
  have fee : c.fee E ∈ Icc (c.Q ^ (-2 : ℝ)) c.V := by constructor <;> finance [he]
  exact ⟨⟨hx, fee, by constructor <;> pay⟩, ⟨hx, fee, by constructor <;> pay⟩⟩

theorem shape_mold [License c] [KernelTheory] [Chamber.ViscousTheory]
    [Fintype ι] [Fintype κ] [Fintype σ]
    (H : Cranes c l) (hd : D.valid c l E)
    (hx : D.bank c E x) (hy : D.bank c E y)
    (hall : Function.Surjective src) (dst : κ → σ)
    (ht : b - a ∈ Dial.times c)
    (h : ShortBuild c l D E x y W) :
    ∃ S, Paid c (D.Area l) a b S ∧
      Formed c E W (shape c E (D.abs x) (D.abs y) src dst S) :=
  mold H hd dst (rims hd hx).1 (rims hd hy).2 (by pay) hall ht h

theorem Fueled.comp {f : ι → VF} (h : Fueled c E f) (g : κ → ι) :
    Fueled c E (f ∘ g) :=
  ⟨fun _ => h.packet _, fun _ => h.sup _⟩

theorem Fueled.has {f} (hf : Fueled c E f) : (c.cut E x).Has f :=
  hf.packet

theorem Fueled.cap [c.Funds] {f : ι → VF} (hf : Fueled c E f)
    (he : c.Allows E) (i) : SupLe (f i) (c.u 1000) :=
  (hf.sup i).mono (by finance [he])

section
variable [c.Funds] {f : ι → VF} {α χ : σ → ℂ} {dst : κ → σ}

private theorem inquiries (he : c.Allows E)
    (ha : ∀ j, ‖α j‖ ≤ wick c) (hχ : ∀ j, ‖χ j‖ ≤ 1)
    (b : Bool) (i) :
    ‖((shape c E x y src dst S).inquiry f α χ).ink b i‖ ≤ c.V ^ (-1e9 : ℝ) := by
  change ‖(if b then χ else α) (src i) * c.fee E‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by finance [he])]
  split
  · finance [he, hχ (src i)]
  · finance [he, ha (src i)]

private theorem Fueled.valid (hf : Fueled c E f) (he : c.Allows E)
    (ha : ∀ j, ‖α j‖ ≤ wick c) (hχ : ∀ j, ‖χ j‖ ≤ 1)
    {R} (hh : fuel E ≤ R) :
    Gate.Valid (c.cell E) R ((shape c E x y src dst S).inquiry f α χ) where
  packet i := (hf.packet i).mono (by pay)
  sup i := (hf.sup i).mono hh
  coeff b i := (inquiries he ha hχ b i).trans (by pay [he, hh])

end

/-! ## The dark link -/

namespace Links

abbrev tile (L : Links ι κ σ) (c : Caps) (E : ℝ) (x y) :=
  shape c E x y L.src L.dst

variable [Fintype ι]

structure Runs (L : Links ι κ σ) (c : Caps) (E : ℝ) (x y) (S : MotionSchedule) : Prop
    extends Formed c E (L.spec (c.cell E) c.reg) (L.tile c E x y S), L.Valid where
  allows : c.Allows E

variable {L : Links ι κ σ}

theorem Runs.played [c.Funds] (h : L.Runs c E x y S) {e f α}
    (hw : c.Spring ∅ E S.I e) (hf : Fueled c E f) (ha : ∀ j, ‖α j‖ ≤ wick c) :
    (L.tile c E x y S).Fires c e f α E ∧ ∀ j,
      Near c.reg ((L.tile c E x y S).out c e f α j) (L.act (fun i => c.reg.read (f i)) j)
        (E ^ (-0.024 : ℝ)) := by
  have he := h.allows
  refine h.fire (δ := err (c.cell E)) hw hf.has (hf.cap he) ?_ (by finance [he])
  intro χ hχ
  let wt (b : Bool) (k) := (if b then χ else α) k * c.fee E
  exact ⟨⟨hf.valid he ha hχ (by pay [he]),
    inquiries he ha hχ false, fun b _ _ eq => congrArg (wt b) eq⟩,
    fun _ hy => hy wt (fun _ _ => rfl)⟩

theorem supply [Fintype κ] [Fintype σ] [License c] [KernelTheory] [Chamber.ViscousTheory]
    (H : Cranes c l) (hd : D.valid c l E)
    (hL : L.Loaded (D.base c l E) x y) (ht : b - a ∈ Dial.times c) :
    ∃ S, Paid c (D.Area l) a b S ∧ L.Runs c E (D.abs x) (D.abs y) S := by
  have short : ShortBuild c l D E x y (L.spec (c.cell E) c.reg) := by
    intro _ _ _
    obtain ⟨n, ⟨hn, hn'⟩, build⟩ := hL.wired
    exact ⟨n, ⟨hn, by unfold Cell.chargeCap; omega⟩, build⟩
  obtain ⟨S, hp, hm⟩ := shape_mold H hd hL.inlet hL.outlet hL.all L.dst ht short
  exact ⟨S, hp, hm, hL.toValid, hd.allows⟩

end Links

/-! ## The spark -/

/-- Location in a bay (positions in absolute coordinates). -/
def Bay.Here (D : Bay) (c : Caps) (E : ℝ) [Fintype ι] (x : ι → R3) : Prop :=
  ∃ u, D.bank c E u ∧ D.abs u = x

namespace Bay

variable [License c] [Fintype ι]

theorem Here.valid (hx : D.Here c E x) (hd : D.valid c l E) (hl : l.Good c) :
    (c.cut E x).OK c ∧ (buffer c E x).OK c ∧ (buffer c E x).Apart := by
  obtain ⟨u, hu, rfl⟩ := hx
  have he := hd.allows
  have fit := rim_fit hl hd.fits
  obtain ⟨hi, ho⟩ := rims hd hu
  exact ⟨(hi.board he fit).1, ho.board he fit⟩

theorem Here.within (hx : D.Here c E x) (hd : D.valid c l E) (hl : 2 ≤ l.m) :
    (c.cut E x).Within (D.Area l) := by
  obtain ⟨u, hu, rfl⟩ := hx
  intro i
  change closedBall (D.z + u i) ((c.cell E).regRad * (c.cell E).h) ⊆ _
  apply closedBall_subset_closedBall'
  rw [dist_self_add_left]
  pay [hd.allows, hd.fits.1, hl, hu.inside i]

omit [License c] in
theorem valid.area (hd : D.valid c l E) :
    D.Area l ⊆ closedBall 0 c.outer :=
  closedBall_subset_closedBall' (by rw [dist_zero_right, add_comm]; exact hd.fits.2.le)

end Bay

@[elab_as_elim] theorem Pair.split {p : Pair ι → Prop} (h : ∀ i, p (rx i))
    (k : ∀ i, p (tx i)) (j) : p j := by
  rcases j with ⟨i, b⟩
  fin_cases b
  · exact h _
  exact k _

namespace Spark

abbrev solo (c : Caps) (E : ℝ) (x : Pair ι → R3) (y) :=
  shape c E x y id rx

variable {x : Pair ι → R3} {y : ι → R3} {z : κ → R3}

abbrev full (c : Caps) (E : ℝ) (x : Pair ι → R3) (y) (z : κ → R3) (S) :=
  (solo c E x y S).sleeve (c.cut E z)

theorem full_A : (full c E x y z S).A = c.cut E (Sum.elim x z) := by
  apply Board.ext <;> funext i <;> cases i <;> rfl

theorem full_B : (full c E x y z S).B = buffer c E (Sum.elim y z) := by
  apply Board.ext <;> funext i <;> cases i <;> rfl

/-- Ready also to sleep some registers through the interaction. -/
structure Caged (c : Caps) (E : ℝ) (A : Set R3) (x : Pair ι → R3) (y)
    (z : κ → R3) (S) : Prop
    extends Formed c E (spec (c.cell E) c.Q c.reg) (solo c E x y S) where
  aboard : Sleeve.Aboard c E (solo c E x y S) A (c.cut E z)
  outer : A ⊆ closedBall 0 c.outer
  safe : (full c E x y z S).Ready c

theorem Caged.played [c.Funds] {A} (h : Caged c E A x y z S) {e f α}
    (hw : c.Spring ∅ E S.I e) (hf : Fueled c E f)
    (ha : ∀ j, ‖α j‖ ≤ wick c) (hs : ∀ j, α (tx j) = 1) :
    (solo c E x y S).Fires c e f α E ∧ ∀ j,
      Near c.reg ((solo c E x y S).out c e f α j) (act (fun i => c.reg.read (f i)) j)
        (E ^ (-0.024 : ℝ)) := by
  have he := h.aboard.allows
  refine h.fire (δ := err (c.cell E)) hw hf.has (hf.cap he) ?_ (by finance [he])
  intro χ hχ
  let w := (solo c E x y S).inquiry f α χ
  have hv : Gate.Valid (c.cell E) (Gate.Product.cap (c.cell E)) w :=
    hf.valid he ha hχ (by pay [he])
  have txval (b : Bool) (i) :
      (c.Q : ℂ) * w.ink b (tx i) = (if b then χ (tx i) else 1) * (c.cell E).unit := by
    change (c.Q : ℂ) * ((if b then χ else α) (tx i) * c.fee E) = _
    rw [mul_left_comm, ← Complex.ofReal_mul, Caps.fee, ← mul_assoc,
      mul_inv_cancel₀ (by pay), one_mul]
    split
    · rfl
    · rw [hs]
  refine ⟨⟨hv, ?_, ?_⟩, fun _ hy => hy⟩
  · intro b i
    change ‖(c.Q : ℂ) * w.ink b (tx i)‖ ≤ _
    have hh : ‖(if b then χ (tx i) else 1)‖ ≤ 1 := by
      split
      · exact hχ _
      · rw [norm_one]
    rw [txval, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by pay [he])]
    pay [he, hh]
  · exact fun i => (txval false i).trans (one_mul _)

variable [Fintype ι] [Fintype κ]

/-- Choreography at a multiplication. -/
structure Scene (c : Caps) (l : Reel) (E : ℝ) (D P : Bay)
    (x : Pair ι → R3) (y : ι → R3) (z : κ → R3) : Prop where
  lit : P.valid c l E
  area : P.Area l ⊆ D.Area l
  play : ∃ u v, P.abs u = x ∧ P.abs v = y ∧
    Staging (c.cell E) P.R u v
  input : D.Here c E (Sum.elim x z)
  output : D.Here c E (Sum.elim y z)
  store : D.Here c E z
  clear (j) : ∀ t ∈ P.Area l, 4 ≤ dist (z j) t

variable [License c]

theorem Scene.supply [KernelTheory] [Chamber.ViscousTheory]
    (H : Cranes c l) (hd : D.valid c l E)
    {P} (hx : Scene c l E D P x y z)
    (ht : b - a ∈ Dial.times c) :
    ∃ S, Paid c (D.Area l) a b S ∧ Caged c E (P.Area l) x y z S := by
  obtain ⟨u, v, rfl, rfl, hv⟩ := hx.play
  obtain ⟨S, ⟨ha, hb, hp⟩, hw⟩ :=
    shape_mold H hx.lit hv.inlet hv.outlet Function.surjective_id rx ht fun w =>
      wired (Q := c.Q) (H.parts hx.lit) (w.level (by constructor <;> finance)) hv
  refine ⟨S, ⟨ha, hb, hp.seat c hx.area⟩, hw, ?_, hx.lit.area, ?_⟩
  · have hx' : P.Here c E (P.abs u) := ⟨u, hv.inlet, rfl⟩
    exact {
      allows := hd.allows
      ready := hw.ready
      stage := {
        performs := hp
        seat := hx.lit.area.trans (closedBall_subset_closedBall (by pay))
        duration := hw.ready.grade.length.2 }
      within := hx'.within hx.lit H.two
      ok := (hx.store.valid hd H.good).1
      clear := hx.clear }
  · have hi := (hx.input.valid hd H.good).1
    have ho := (hx.output.valid hd H.good).2
    refine ⟨hw.ready.grade, ?_, ?_, ?_, hi.card.trans (by pay)⟩
    · rw [full_A]; exact hi
    · rw [full_B]; exact ho.1
    · rw [full_B]; exact ho.2

theorem Caged.travel
    {A} (h : Caged c E A x y z S) {e f α}
    (he : c.Cool E S.I e) (hf : Fueled c E f)
    (ha : ∀ i, ‖α i‖ ≤ wick c) (ht : ∀ j, α (.inl (tx j)) = 1) :
    ∃ e', c.Spring ∅ E S.I e' ∧
      Sleeve.Travel c E (solo c E x y S) A (c.cut E z) e e' f α := by
  have heE := h.aboard.allows
  refine License.kit.sleeve.travel h.aboard ⟨he, ?_, ?_, ?_, ?_⟩
  · change (full _ _ _ _ _ _).A.Has f
    rw [full_A]; exact hf.packet
  · exact fun _ => (hf.sup _).mono (by finance [heE])
  · left; intro i
    refine ((hf.sup _).smul _).mono ?_
    change ‖α _ * (c.fee E : ℂ)‖ * _ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by finance [heE])]
    finance [heE, ha (.inr i)]
  · exact fun hw => (h.played hw (hf.comp _) (fun _ => ha _) ht).1

end Spark

end VorticityPreparation.LocalizedVorticity.Book

namespace VorticityPreparation.LocalizedVorticity.Book
open Set SDK
open scoped Finance Fees

variable {c : Caps} {E : ℝ} {ι κ : Type}

/-! ## Toolkit at scalar cuts

For composing subroutines: split specification of initial data
and disk tests horizontally in time. In particular a subroutine
with a polished tip takes initialized data into initialized data.

Also interface to the tiled dynamics above: see `encode_fueled`.
-/

structure Initialized (c : Caps) (E : ℝ) (S : MotionSchedule) (e : Env) (f : ι → VF) : Prop where
  mild : c.Mild E S.I e
  profiles : c.Profiles E f

structure Testing (c : Caps) (E : ℝ) (S : MotionSchedule) (m : Mode)
    (e : ℂ → Env) (f : ℂ → ι → VF) : Prop where
  env : TestEnv m S.I e
  profile (i) : TestVF m (fun z => f z i)
  point : ∀ z ∈ disk, Initialized c E S (e z) (f z)

def Volume (A : ℝ) (v : ι → ℂ) := ∀ i, ‖v i‖ ≤ A

def Tests (m : Mode) (v : ℂ → ι → ℂ) := ∀ i, Test m (fun z => v z i)

theorem Volume.mono {A B} {v : ι → ℂ} (h : Volume A v) (le : A ≤ B) : Volume B v :=
  fun i => (h i).trans le

variable {S T : MotionSchedule} {m : Mode}
variable {P : Tip κ}

namespace Initialized
variable {e : Env} {f : ι → VF}

theorem mono (h : Initialized c E S e f) (le : T.I ⊆ S.I) : Initialized c E T e f :=
  ⟨h.mild.mono le, h.profiles⟩

theorem left (h : Initialized c E (S.seq T) e f) (le : Consecutive S T) :
    Initialized c E S e f := h.mono le.left_subset

theorem right (h : Initialized c E (P.score.seq T) e f)
    (le : Consecutive P.score T) (k : Polished c E P) :
    Initialized c E T e (P.profile e) :=
  ⟨h.mild.mono le.right_subset, k.profiles (h.left le).mild⟩
end Initialized

namespace Testing
variable {e : ℂ → Env} {f : ℂ → ι → VF}

theorem mild (h : Testing c E S m e f) (z) (hz : z ∈ disk) : c.Mild E S.I (e z) :=
  (h.point z hz).mild

theorem mono (h : Testing c E S m e f) (le : T.I ⊆ S.I) : Testing c E T m e f :=
  ⟨h.env.mono le, h.profile, fun z hz => (h.point z hz).mono le⟩

theorem left (h : Testing c E (S.seq T) m e f) (le : Consecutive S T) :
    Testing c E S m e f := h.mono le.left_subset

theorem right (h : Testing c E (P.score.seq T) m e f)
    (le : Consecutive P.score T) (k : Polished c E P) :
    Testing c E T m e (fun z => P.profile (e z)) :=
  ⟨h.env.mono le.right_subset,
    k.test_profile (h.left le).env (h.left le).mild,
    fun z hz => (h.point z hz).right le k⟩
end Testing

/-- Shadow at encoded scalar cuts. -/
abbrev Models (c : Caps) (E : ℝ) (S : MotionSchedule) (x : ι → R3) (y : κ → R3)
    (e : Env) (f g v w J p q) :=
  Shadow c S (c.cut E x) (c.cut E y) e (encode f v) (encode g w) J p q

/-! ## Scalar encoding and fuel lemmas -/

variable {f : ι → VF} {u : ι → ℂ}

variable (f) in
theorem encode_add (u v : ι → ℂ) :
    encode f (u + v) = encode f u + encode f v :=
  funext fun _ => add_smul ..

variable (f) in
theorem encode_smul (a : ℂ) (u : ι → ℂ) :
    encode f (a • u) = a • encode f u :=
  funext fun _ => mul_smul ..

theorem encode_isPacket (hf : c.Profiles E f) (i) :
    IsPacket ((c.cell E).regRad) (encode f u i) :=
  (hf i).packet.smul _

theorem encode_read (hf : c.Profiles E f) (i) :
    c.reg.read (encode f u i) = u i := by
  rw [encode, map_smul, (hf i).read, smul_eq_mul, mul_one]

theorem encode_test {f : ℂ → ι → VF} {u : ℂ → ι → ℂ}
    (hf : ∀ i, TestVF m (fun z => f z i)) (hu : Tests m u) (i) :
    TestVF m (fun z => encode (f z) (u z) i) :=
  (hf i).smul (hu i)

theorem encode_sup [money : License c] (ha : c.Allows E) (hf : c.Profiles E f)
    (i) : SupLe (encode f u i) (‖u i‖ * 11) :=
  ((hf i).sup ha money.reg).smul _

theorem encode_fueled [License c] (ha : c.Allows E) (hf : c.Profiles E f)
    (hu : Volume 5 u) : Fueled c E (encode f u) where
  packet := encode_isPacket hf
  sup i := (encode_sup ha hf i).mono (by pay [ha, hu i])

variable [money : License c]

theorem Fueled.read (hf : Fueled c E f) (ha : c.Allows E) (i) :
    ‖c.reg.read (f i)‖ ≤ E ^ (1e-10 : ℝ) :=
  (money.reg.read_bd (hf.sup i)).trans (by pay [ha, c.read_fee])

theorem Fueled.safe {σ : Type} {t : Tile ι κ σ} {α : σ → ℂ}
    (hf : Fueled c E f) (ha : c.Allows E) (hx : t.A.Has f)
    {e} (he : c.Spring ∅ E t.score.I e) (hm : ∀ i, ‖α i‖ ≤ wick c)
    (h : t.Fired c e f α (c.Light E)) : t.Safe c e f α :=
  h.safe ha he hx (fun i => (hf.sup i).mono (by finance [ha]))
    (fun i => (hm i).trans (by finance))

end VorticityPreparation.LocalizedVorticity.Book

end

end OAI.MathematicalPhysics.NavierStokes
