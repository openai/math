module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg.RadiationBroadcast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.CabinTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.TurboTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointGate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionStrip

/-!
# Splice problem

ADS (matching the symbol components).
A split-and-glue approach in place of matching log expansions at
the radiation ends. Here we do the whole reduction of the Shuttle
problem to a short solver at each end. Each short solver returns data
for the tail law at that end and a family of solutions. Also, at
the end of this file, we get the center one from Turbo.

Main results:
* `of_post`: splitting and normalization reduce to `FinalHop` (with
  optical input `Tuned` available by `SetUp.harmony`)
* `finalize`: `CenterBackend` and `WallBackend` give `FinalHop`
* `center_solver`: Turbo gives `CenterBackend`.

## Splitting the source

We handle one price-normalized source, to get
* debits on each long leg
* letters (for the short solves) on each dock.

These are taken at a slightly wider buffer than the original packet;
the cutoff for making the split uses this new buffer size. We use the
parcel splitting lemma. Ward price control survives even where hitting
the cutoff (it has slow-scale derivatives, hence the normalized Ward
price effects are small).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

section

open ZoomCalc Wave Wave.Lab Ext Kin
open Echo.Rays (Dir)
open scoped Matrix FastAdd

-- Use assembly lists for internal theorems

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [Tidy] [Solo] [Kiosk.Feedback]

variable {R : Radio} {T : BandSpec}

def Balanced (R : Radio) (T : BandSpec) (f : LabTen) : Prop :=
  ∀ θ u, u ∈ shell gate 1 →
    Price (paid + gem) ((T.weight u / T.fee u) • wardLab R f θ u)

/-- Short part (one end) of the split source, with compatibility. -/
structure Letter (R : Radio) (T : BandSpec) (d : Dock) (f : Burden) : Prop where
  box : Boxed R.stage T f
  size : Size T paid f
  div : Balanced R T f.1
  station : d = .center → R.Compat T (paid + gem) f
  off : d = .wall → f.2 = 0
  support (θ u) (h : 2 * mon (-T.β) ≤ T.short d (angleAt u)) : f.1 θ u = 0
  pit : ∃ h, Close R.stage T d h ∧
    ∀ θ, Set.EqOn (f.1 θ) (pit R.stage T d h θ) (sea R.stage.w T.r)

/-- Combination of two long legs as actual fields. -/
def fleet (R : Radio) (T : BandSpec) (f : Dir → Rail M) : Burden :=
  outside R T .plus (f .plus) + outside R T .minus (f .minus)

/-- Split problem, at the intermediate band T. -/
structure Post (R : Radio) (T : BandSpec) (p : Burden)
    (f : Dir → Rail M) (g : Dock → Burden) : Prop where
  debit (σ) : Debit R T σ (f σ)
  letter (d) : Letter R T d (g d)
  bulk (θ u) (hu : u ∈ shell gate 1) :
    p.1 θ u = (fleet R T f).1 θ u + (g .center).1 θ u + (g .wall).1 θ u
  dial : p.2 = (g .center).2

/-! ## Buffer scales -/

variable {d d' : Dock} {x : K}

/-- Short radius (at a lab point). -/
def range (T : BandSpec) (d : Dock) (y : KV 4) := T.short d (angleAt y)

lemma center (T : BandSpec) (y) :
    range T .center y = T.N * rhoAt y := by
  rw [range, BandSpec.short, rho_angleAt]

lemma range_center (T : BandSpec) (y) : range T .center y = T.sx y := center T y

lemma wall (T : BandSpec) (y) :
    range T .wall y = T.N * depth (angleAt y) := rfl

lemma range_move (T : BandSpec) (d) (y u) {e} (h : High e (y - u)) :
    High (e - T.r) (range T d y - range T d u) := by
  cases d <;> simp only [center, wall, ← mul_sub, depth, sub_sub_sub_cancel_left]
  · zprice [h, pN T, val_rhoAt_sub y u]
  · rw [← neg_sub]; zprice [h, pN T, val_angleAt_sub y u]

lemma Main.range (h : Main x) (T : BandSpec) (d t n) :
    range T d (pt t x n) = T.short d x := by rw [Leg.range, h.ang]

abbrev trimCost : ℝ := s 447

/-- Still easily in short-scale analysis range. -/
def Thin (T : BandSpec) (d : Dock) (x : K) : Prop :=
  Price (-trimCost) (T.short d x)

lemma Thin.center (h : Thin T .center x) (hx : Main x) : Price (T.r - trimCost) x := by
  change Price _ (T.N * rho x) at h
  zprice [pN T, h, val_rho hx.sector]

lemma Thin.wall (h : Thin T .wall x) : Price (T.r - trimCost) (depth x) := by
  change Price _ (T.N * depth x) at h
  zprice [pN T, h]

lemma Thin.unique (h : Thin T d x) (k : Thin T d' x) (ht : T.OK) (hx : Main x) : d = d' := by
  have no (hc : Thin T .center x) (hw : Thin T .wall x) : False := by
    have p := hw.wall
    unfold depth at p
    zprice [hc.center hx, p, ht.high, exactPrice_wallAngle]
  cases d <;> cases d'
  · rfl
  · exact (no h k).elim
  · exact (no k h).elim
  · rfl

lemma of_rim (h : Price (-rim) (T.short d x)) : Thin T d x := h.mono (by price [])

lemma broad_or (ht : T.OK) (hx : Main x) :
    Broad T x ∨ ∃ d, Price (-rim) (T.short d x) := by
  refine or_iff_not_imp_right.mpr fun no => ⟨ht, hx.track, fun d h => no ?_⟩
  exact ⟨d, h.price⟩

/-- Allowed switch radius. -/
structure Spool (T : BandSpec) (X : K) : Prop where
  band : T.OK
  pos : 0 < X
  large : ¬Price (-rim) X
  thin : Price (-trimCost) X

def flag (T : BandSpec) (X : K) (d : Dock) (y : KV 4) :=
  rise X (range T d y)

def hood (T : BandSpec) (X : K) (d : Dock) (y : KV 4) :=
  1 - flag T X d y

namespace Spool
variable {X : K} (h : Spool T X)
include h

omit h in
lemma mon {e : ℝ} (ht : T.OK) (he : rim < e) (hc : e ≤ trimCost) : Spool T (ZoomCalc.mon (-e)) :=
  ⟨ht, mon_pos _, by zprice [he], by zprice [hc]⟩

lemma one : 1 ≤ X := by zprice +sign [h.pos, h.large]

lemma small {r} (p : Price (-rim) r) : r < X := by zprice +sign [h.pos, h.large, p]

lemma low {y} (p : Price (-rim) (range T d y)) : flag T X d y = 0 :=
  rise_zero h.pos (h.small p).le

lemma near (hx : Main x) (p : T.short d x ≤ 2 * X) : Thin T d x := by
  unfold Thin
  zprice +sign [h.thin, hx.short T d, p]

lemma elsewhere (hx : Main x) (hd : Thin T d x) (ne : d ≠ d') : 2 * X < T.short d' x :=
  lt_of_not_ge fun n => ne (hd.unique (h.near hx n) h.band hx)

lemma overlap (hx : Main x) (p : T.short d x ∈ Set.Icc X (2 * X)) : Broad T x := by
  refine (broad_or h.band hx).resolve_right ?_
  rintro ⟨e, he⟩
  obtain rfl := (h.near hx p.2).unique (of_rim he) h.band hx
  exact (h.small he).not_ge p.1

variable {u : KV 4}

private lemma left {r s : K} (lo : r ≤ X) (e : High 0 (s - r)) : rise X s = 0 := by
  by_cases b : s ≤ X
  · exact rise_zero h.pos b
  refine K.smoothTransition.zero_of_small ?_
  rw [div_sub_one h.pos.ne']
  have p : High 0 (s - X) := by
    zprice +sign [e, sub_nonneg.mpr (lt_of_not_ge b).le, sub_le_sub_left lo s]
  zprice +sign [p, h.one]

private lemma right {r s : K} (hi : 2 * X ≤ r) (e : High 0 (s - r)) : rise X s = 1 := by
  by_cases b : 2 * X ≤ s
  · exact rise_one h.pos b
  refine K.smoothTransition.one_of_small ?_
  rw [show 1 - (s / X - 1) = (2 * X - s) / X by field_simp [h.pos.ne']; karith]
  have p : High 0 (2 * X - s) := by
    zprice +sign [e.sub_symm, sub_nonneg.mpr (lt_of_not_ge b).le, sub_le_sub_right hi s]
  zprice +sign [p, h.one]

variable [BoxTheory] [ArcTheory] [KmanTheory] [ElemTheory]

lemma left_disc (lo : range T d u ≤ X) :
    ∀ y ∈ disc T.r u, flag T X d y = 0 :=
  fun _ hy => h.left lo (short_move T d hy)

lemma right_disc (hi : 2 * X ≤ range T d u) :
    ∀ y ∈ disc T.r u, flag T X d y = 1 :=
  fun _ hy => h.right hi (short_move T d hy)

lemma switch (d) (u) :
    (range T d u ≤ 2 * X ∧ ∀ y ∈ disc T.r u, flag T X d y = 0) ∨
    (X ≤ range T d u ∧ ∀ y ∈ disc T.r u, flag T X d y = 1) ∨
    (∀ y ∈ disc T.r u, range T d y ∈ Set.Icc X (2 * X)) := by
  by_cases l : range T d u ≤ X
  · exact .inl ⟨by karith [h.pos, l], h.left_disc l⟩
  by_cases r : 2 * X ≤ range T d u
  · exact .inr (.inl ⟨(lt_of_not_ge l).le, h.right_disc r⟩)
  refine or_iff_not_imp_left.mpr fun n => or_iff_not_imp_left.mpr fun m y hy => ⟨?_, ?_⟩
  · refine le_of_not_gt fun j => n ⟨(lt_of_not_ge r).le, fun z hz => ?_⟩
    exact h.left j.le ((short_move T d hz).sub_trans (short_move T d hy).sub_symm)
  · refine le_of_not_gt fun j => m ⟨(lt_of_not_ge l).le, fun z hz => ?_⟩
    exact h.right j.le ((short_move T d hz).sub_trans (short_move T d hy).sub_symm)

lemma wide (d) (hu : Broad T (angleAt u)) : Hol (flag T X d) (disc (β (angleAt u)) u) := by
  have low : Low (β (angleAt u) - T.r) (range T d u) := by
    have pr := hu.prho
    rw [rho_angleAt] at pr
    cases d <;> simp only [center, wall] <;> zprice [pr, pN T, hu.pd, hu.span]
  by_cases g : Low (β (angleAt u) - T.r) X
  · have p (y) (hy : y ∈ disc (β (angleAt u)) u) :
        ExactPrice (α (angleAt u)) (rhoAt y) := by
      have pr := hu.prho
      rw [rho_angleAt] at pr
      zprice [pr, hy, hu.span, val_rhoAt_sub y u]
    have rg : Hol (range T d) (disc (β (angleAt u)) u) := by
      cases d
      · simp_rw [funext (center T)]
        exact (Hol.const _).mul ((hol_rhoAt _).mono fun _ hy => p _ hy)
      · exact (Hol.const _).mul ((Hol.const _).sub ((hol_angleAt _).mono fun _ hy => p _ hy))
    unfold flag rise
    simp only [div_eq_mul_inv]
    refine (hol_smoothTransition (range T d u * X⁻¹ - 1)).comp
      ((rg.mul (Hol.const _)).sub (Hol.const _)) ?_
    intro y hy; rw [mem_disc, sub_sub_sub_cancel_right, ← sub_mul]
    zprice [range_move T d y u (mem_disc.mp hy), g]
  · refine (Hol.const 1).congr fun y hy => (rise_one h.pos ?_).symm
    have n : 0 ≤ range T d u := hu.main.short ..
    zprice +sign [range_move T d y u (mem_disc.mp hy), g, n, low]

lemma apart (d) (hu : Main (angleAt u)) (hb : ¬Broad T (angleAt u)) :
    ∀ y ∈ disc T.r u, flag T X d y = flag T X d u := by
  intro y hy
  by_cases p : range T d u ≤ X
  · rw [h.left_disc p y hy, h.left_disc p u mem_disc_self]
  have q : 2 * X ≤ range T d u :=
    le_of_not_gt fun q => hb (h.overlap hu ⟨(lt_of_not_ge p).le, q.le⟩)
  rw [h.right_disc q y hy, h.right_disc q u mem_disc_self]

end Spool

/-- Cutoff with derivative control on the long scale in broad region. -/
structure Shade (T : BandSpec) (m : KV 4 → K) : Prop where
  cheap (u) : Price 0 (m u)
  wide (u) (hu : Broad T (angleAt u)) : Hol m (disc (β (angleAt u)) u)
  apart (u) (hu : Main (angleAt u)) (hb : ¬Broad T (angleAt u)) :
    ∀ y ∈ disc T.r u, m y = m u

variable {X : K} {u : KV 4}
variable [BoxTheory] [ArcTheory] [KmanTheory] [ElemTheory]

lemma Spool.hood (h : Spool T X) (d) : Shade T (hood T X d) where
  cheap _ := Price.one.sub (rise_price _ _)
  wide _ hu := (Hol.const _).sub (h.wide d hu)
  apart _ hu hb _ hy := congrArg (1 - ·) (h.apart d hu hb _ hy)

def cover (T : BandSpec) (X : K) (y) := T.keep X (angleAt y)

lemma Spool.cover (h : Spool T X) : Shade T (cover T X) where
  cheap _ := T.keep_price _ _
  wide _ hu := (h.wide .center hu).mul (h.wide .wall hu)
  apart _ hu hb _ hy := congrArg₂ (·*·) (h.apart .center hu hb _ hy) (h.apart .wall hu hb _ hy)

lemma Spool.partition (h : Spool T X) (hu : Main (angleAt u)) :
    Leg.cover T X u + Leg.hood T X .center u + Leg.hood T X .wall u = 1 := by
  change flag T X .center u * flag T X .wall u +
    (1 - flag T X .center u) + (1 - flag T X .wall u) = _
  by_cases c : 2 * X ≤ range T .center u
  · rw [h.right_disc c _ mem_disc_self]; karith
  have w : 2 * X ≤ range T .wall u := (h.elsewhere hu (h.near hu (lt_of_not_ge c).le)
    (by decide : Dock.center ≠ Dock.wall)).le
  rw [h.right_disc w _ mem_disc_self]; karith

/-! ## Divergence under a switch -/

lemma div_scalar {m} {g f : KV 4 → M} (hm : HolAt m u) (hg : HolAt g u) (hf : HolAt f u) :
    WAction.divB kZ g (fun y => (m y : K) • f y) u =
      m u • WAction.divB kZ g f u + (f u)ᵀ *ᵥ (kZ u • grad m u) := by
  have h := div_scale kZ hg (hm.smul hf) 1 1
  have k := div_scale kZ hg hf 1 (m u)
  simp only [one_mul, mul_one, one_smul] at h k
  rw [h, k, ← div_add]
  congr 1
  funext i
  rw [D, hm.difZ_smul hf, smul_add, add_comm, mul_smul,
    ← mul_smul _ _ (f u)]
  rfl

variable [TorusTheory] [GenericTheory] [ParcelTheory] {m : KV 4 → K}

lemma lamp_at {U} {f : LabTen} (hf : SmoothT f U) (ν θ) (hu : u ∈ U) :
    HolAt (stamp ν f θ) u := (hf.patchZ_stamp ν θ).holAt hu

lemma ward_scalar (B : SetUp R T)
    (hm : HolAt m u) {f : LabTen} (hf : SmoothT f (shell gate 1)) (θ)
    (hu : u ∈ shell gate 1) :
    wardLab R (fun θ u => m u • f θ u) θ u =
      m u • wardLab R f θ u + (f θ u)ᵀ *ᵥ (kZ u • grad m u) := by
  have e := div_scalar hm
    (lamp_at B.fit.toSmoothT R.stage.ν (θ - u 0 • R.stage.ν) hu)
    (lamp_at hf R.stage.ν (θ - u 0 • R.stage.ν) hu)
  unfold stamp at e
  rw [sub_add_cancel] at e
  exact e

lemma Shade.hol (h : Shade T m) (hu : Main (angleAt u)) : HolAt m u := by
  by_cases hb : Broad T (angleAt u)
  · exact ⟨_, h.wide u hb⟩
  exact ⟨T.r, (Hol.const _).congr (fun y hy => (h.apart u hu hb y hy).symm)⟩

lemma Shade.grad (h : Shade T m) (hu : Main (angleAt u)) :
    Price gem ((kZ u / T.fee u) • grad m u) := by
  by_cases hb : Broad T (angleAt u)
  · have p : Price (-β (angleAt u)) (Leg.grad m u) :=
      price_pi_iff.mpr fun i =>
        ((h.wide u hb).price_difZ_disc (fun y _ => h.cheap y)
          mem_disc_self (price_dir i)).mono (by simp)
    have z := hb.z (u 0) (dirAt u)
    have f := hb.fee (u 0) (dirAt u)
    rw [pt_at] at z f
    rw [z]
    zprice [p, hb.pcos, f, hb.span]
  · have q : Leg.grad m u = 0 := by
      have e : m =ᶠ[nhdsZ u] fun _ => m u := by
        filter_upwards [disc_mem_nhdsZ T.r] with y hy
        exact h.apart u hu hb y hy
      funext i; exact (difZ_congr e _).trans (difZ_const ..)
    rw [q, smul_zero]; exact Price.zero

lemma Shade.balanced (h : Shade T m) (B : SetUp R T)
    {p} (sz : Size T paid p) (smooth : SmoothT p.1 (shell gate 1))
    (b : Balanced R T p.1) :
    Balanced R T (fun θ u => m u • p.1 θ u) := by
  intro θ u hu
  have hx := main_iff.mpr hu
  rw [ward_scalar B (h.hol hx) smooth θ hu, smul_add, smul_comm _ (m u)]
  refine Price.add ?_ ?_
  · zprice [h.cheap u, b θ u hu]
  · have ph : Price paid (T.weight u • p.1 θ u)ᵀ := fun i j => sz.bulk θ u hu j i
    have e := ph.mulVec (h.grad hx)
    rw [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, ← mul_smul] at e
    rw [Matrix.mulVec_smul, ← mul_smul, div_mul_eq_mul_div, mul_div_assoc]
    exact e

/-- Keep a parcel toward an end. -/
def cap (T : BandSpec) (X : K) (d : Dock) (p : Burden) : Burden :=
  (fun θ u => hood T X d u • p.1 θ u, if d = .center then p.2 else 0)

variable {p : Burden} [BridgeTheory]

lemma Spool.box (h : Spool T X) (B : SetUp R T) (d) (hp : Boxed R.stage T p) :
    Boxed R.stage T (cap T X d p) := by
  have love : Lovely (cap T X d p).1 := by
    intro θ t x hx
    simp only [cap, Leg.hood, flag, hx.range]
    exact (Lovely.boxed hp θ t hx).smul _
  refine B.pack.make ?_ ?_ love.sym love.invt ?_
  · have high := hp.parcel.batch.cut B.hs B.ht d h.one h.thin
    simp only [cap, Leg.hood, sub_smul, one_smul]
    exact hp.parcel.batch.sub high B.hs B.ht
  · cases d
    · exact hp.compact
    · exact B.pack.zero.compact
  · cases d
    · exact hp.neat.evenK
    · exact B.pack.zero.neat.evenK

lemma SetUp.ops (B : SetUp R T) : ChargeOps Kiosk.cycle R.station :=
  charges ((cabin_ops B.seat (by unfold ftn; zprice +sign [])).dome B.test.quiet.neat).1

lemma Spool.inner (h : Spool T X) (B : SetUp R T) (p) :
    Same (innerB ftn R.Q (cap T X .center p)) (innerB ftn R.Q p) := by
  refine ⟨fun u hu => ?_, rfl⟩
  have k := ((transfer B.seat).lab_mem u).mpr hu
  simp only [innerB, innerF, cap, Leg.hood,
    h.left_disc ((B.cabin k).le.trans h.one) _ mem_disc_self,
    sub_zero, one_smul]

/-! ## The split -/

abbrev spoolTo (T : BandSpec) (c) := T.widen T.j c

/-- Original problem with permission to widen the buffer. -/
structure Order (R : Radio) (T : BandSpec) (p : Burden) (c : ℝ) : Prop extends SetUp R T where
  advance : T.β < c
  limit : c ≤ s 446
  box : Boxed R.stage T p
  size : Size T paid p
  compat : R.Compat T (paid + gem) p

lemma loosen (T : BandSpec) {j b} (hj : T.j ≤ j) (hb : T.β ≤ b) :
    T.Loosen (T.widen j b) := ⟨le_rfl, le_rfl, hj, sub_le_sub hb le_rfl, fun e => ⟨e, le_rfl⟩⟩

lemma spool_ok (ht : T.OK) {c : ℝ} (a : T.β ≤ c) (b : c ≤ s 446) :
    (spoolTo T c).OK :=
  { ht with buffer := ⟨ht.buffer.1.trans a, b⟩ }

namespace Order

variable {c : ℝ} (O : Order R T p c)
include O

lemma hi : rim < c := O.ht.buffer.1.trans_lt O.advance

lemma spool : Spool T (mon (-c)) :=
  .mon O.ht O.hi (by price [O.limit])

lemma band : (spoolTo T c).OK := spool_ok O.ht O.advance.le O.limit

lemma letter (d) : Letter R (spoolTo T c) d (cap T (mon (-c)) d p) := by
  have w := (O.spool.hood d).balanced O.toSetUp O.size O.box.neat.smooth O.compat.div
  refine ⟨O.pack.widen le_rfl O.advance.le O.band (O.spool.box O.toSetUp d O.box),
    ⟨?_, ?_⟩, fun θ u hu => w θ u hu, ?_, by rintro rfl; rfl, ?_, ?_⟩
  · intro θ u hu
    change Price paid (T.weight u • hood T (mon (-c)) d u • p.1 θ u)
    rw [smul_comm]
    zprice [(O.spool.hood d).cheap u, O.size.bulk θ u hu]
  · cases d
    · exact O.size.screen
    · change Kiosk.CostK _ (_ • (0 : Dials))
      rw [smul_zero]; exact fun _ => Price.zero
  · rintro rfl
    have e := O.spool.inner O.toSetUp p
    refine ⟨fun θ u hu => w θ u hu, fun t => ?_, fun t => ?_⟩
    · rw [O.ops.time_congr (.refl _) e]; exact O.compat.time t
    · rw [O.ops.axis_congr (.refl _) e]; exact O.compat.axis t
  · intro θ u hu
    have e : flag T (mon (-c)) d u = 1 := rise_one O.spool.pos hu
    simp only [cap, hood, e, sub_self, zero_smul]
  · exact ⟨_, O.box.parcel.split_close O.hs O.ht O.advance O.limit d,
      fun θ u hu => (O.box.parcel.split_close_eq O.hs O.ht O.advance O.limit d θ u hu).symm⟩

def ticket (_ : Order R T p c) := splitLong R.stage T c p.1

lemma wire (σ) : Wire R.stage (spoolTo T c) σ (O.ticket σ) where
  long := by
    have h := (O.box.parcel.split_long O.hs O.ht O.advance O.limit σ).loosen O.hs O.ht
      O.band (loosen T le_rfl O.advance.le)
    simp only [show (spoolTo T c).r = T.r from rfl, sub_self, mon_zero, one_mul] at h; exact h
  fair q θ x hx := by
    change Fair (fun n => O.ticket σ q θ x n)
    simp only [ticket, splitLong]
    by_cases h : Price (-T.β) q
    · simp only [ite_eq_left h]
      exact (Fair.curve (fun t => (Lovely.boxed O.box).on R.stage θ t hx) _
        (fun n => by rw [O.face _ _ hx])).smul _
    · simp only [ite_eq_right h]; exact Fair.zero

lemma load (σ) : Load (spoolTo T c) paid (O.ticket σ) := by
  intro x hx q θ n
  rw [ticket, splitLong]
  split
  · rw [Stage.on, stamp, smul_comm]
    let t := R.stage.G.face σ θ x n + q / T.N
    change Price _ (_ • _ • p.1 _ (pt t _ _))
    have w : ExactPrice ((spoolTo T c).r + 2 * β x) (T.weight (pt t x n)) := hx.weight t n
    have hh (φ) : Price paid (T.keep (mon (-c)) x • key (spoolTo T c) x • p.1 φ (pt t x n)) := by
      zprice [O.size.bulk φ _ (hx.shell t n), w, hx.pkey, T.keep_price (mon (-c)) x]
    exact hh _
  · rw [smul_zero]; exact Price.zero

variable [LinearTheory]

lemma ward (G : Rig R (spoolTo T c)) (σ) :
    Consistent R (spoolTo T c) σ (O.ticket σ) := by
  classical
  intro r
  -- The retrieved leg near this spot is either off or exactly the actual
  -- parcel times the slow splitting cutoff.
  let m := if Price (-T.β) r.q then cover T (mon (-c)) else fun _ => (0 : K)
  have sh : Shade T m := by
    unfold m
    split
    · exact O.spool.cover
    · exact ⟨fun _ => Price.zero, fun _ _ => Hol.const _, fun _ _ _ _ _ => rfl⟩
  let stub : LabTen := fun θ y => m y • p.1 θ y
  let τ y := (spoolTo T c).N * r.phase y
  have ht : HolAt τ r.u := (HolAt.const _).mul (G.eye r).phase
  have eq : r.line (send R (spoolTo T c) σ (O.ticket σ)) =ᶠ[nhdsZ r.u] r.line stub := by
    obtain ⟨v, hv⟩ := ht.contAtZ (-T.β)
    filter_upwards [r.osc (O.wire σ).long (fun _ _ _ => rfl),
      disc_mem_nhdsZ v] with y hy hy'
    have hq := mem_disc.mp (hv hy')
    rw [show τ r.u = _ from r.phase_u] at hq
    have iff : Price (-T.β) (τ y) ↔ Price (-T.β) r.q := by zprice [hq]
    rw [hy, note, ticket, splitLong]
    change _ = m y • p.1 _ _
    dsimp only [m]
    rw [iff]
    split
    · have round :
          R.stage.G.face σ r.θ (angleAt y) (dirAt y) + τ y / T.N = y 0 := by
        change _ + (T.N * (y 0 - _)) / T.N = _
        field_simp [nz T]
        karith
      rw [round, Stage.on, pt_at]; rfl
    · rw [zero_smul]
  obtain ⟨v, hv⟩ := mem_nhdsZ.mp eq
  rw [r.ward_congr v (g := stub) (fun _ hy => hv hy)]
  exact (sh.balanced O.toSetUp O.size O.box.neat.smooth O.compat.div _ _ r.shell).mono (by price [])

lemma mute (σ d) : Mute (spoolTo T c) d (O.ticket σ) := by
  intro x _ hp q θ n
  have z : T.keep (mon (-c)) x = 0 := by
    by_contra k
    exact (O.spool.small hp).not_ge (T.keep_ne O.spool.pos k d).le
  simp only [ticket, splitLong, z, zero_smul, ite_self]

theorem post (G : Rig R (spoolTo T c)) :
    ∃ f g, Post R (spoolTo T c) p f g := by
  refine ⟨O.ticket, _, fun σ => ⟨O.wire σ, O.load σ, O.ward G σ, O.mute σ⟩,
    O.letter, ?_, rfl⟩
  intro θ u hu
  have z := O.box.parcel.split_long_eq O.hs O.ht O.advance O.limit θ u (gate_sub_sea hu)
  change (fleet R (spoolTo T c) O.ticket).1 θ u =
    cover T (mon (-c)) u • p.1 θ u at z
  simp only [z, cap, ← add_smul, O.spool.partition (main_iff.mpr hu), one_smul]

end Order

/-! ## Linearity and normalization -/

variable [LinearTheory] [BraceTheory]
variable {h k : Burden}

namespace SetUp
variable (B : SetUp R T)
include B

open Kiosk

lemma db (hh : Boxed R.stage T h) : DBraceAt R.q cycle R.station (here R.Q h) :=
  (BraceTheory.ops B.ok.enabled.worthy.toGood.toShape
    (div_pos K.pi_pos Wrap.mass_pos)).lin B.test.reliable (B.pack.wide hh)

lemma bare_dial (hh : Boxed R.stage T h) (hk : Boxed R.stage T k) (e : h.2 = k.2)
    (f : ∀ u, u ∈ cabinShell ftn → h.1 0 u = k.1 0 u) :
    (R.bare h).2 = (R.bare k).2 :=
  ((B.db hh).congr B.test.reliable (B.pack.wide hk) (.refl _) (B.hold e f)).2

omit B in
lemma here_smul (Q) (h : Burden) (m : K) :
    here Q (m • h) = m • here Q h := by
  refine Prod.ext (funext fun u => ?_) rfl
  simp only [here, dome, Kin.inner, Prod.smul_fst, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  rw [smul_comm]

omit B in
lemma inner_smul (Q) (h : Burden) (m : K) :
    innerB ftn Q (m • h) = m • innerB ftn Q h := by
  refine Prod.ext (funext fun u => ?_) rfl
  simp only [innerB, innerF, Prod.smul_fst, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  rw [smul_comm]

lemma bare_smul (hh : Boxed R.stage T h) (m : K) :
    SameB ftn (R.bare (m • h)) (m • R.bare h) := by
  refine ⟨fun θ u hu => (linRes_linear B.fit θ hu).smul hh.neat.smooth m, ?_⟩
  change (dBrace R.q R.station (here R.Q (m • h))).2 = _
  rw [here_smul, (B.db hh).smul]
  rfl

lemma fixed_smul [CollarTheory] (hh : R.Fixed h) (m : K) : R.Fixed (m • h) := by
  refine ⟨(CollarTheory.ledger B.test.quiet.toInside).tangent_smul hh.tangent m, ?_, ?_, ?_⟩
  · intro θ u hu
    rw [FG.RadialVar, Prod.smul_fst, Pi.smul_apply, Pi.smul_apply, Matrix.smul_mulVec,
        hh.radial θ u hu, smul_zero]
  · rw [Prod.smul_fst, (dmom_linear _ _).smul hh.tangent.fit.wall_smooth, hh.mom, smul_zero]
  · rw [Prod.smul_fst, dDrive_smul, hh.drive, smul_zero]

lemma comp_smul (hb : Boxed R.stage T h) {v x y} (hh : R.Compat T x h) {m : K}
    (hm : Price v m) (e : y ≤ v + x) : R.Compat T y (m • h) := by
  have n := ((cabin_ops B.seat (by unfold ftn; zprice +sign [])).inward hb.neat).1
  refine ⟨?_, ?_, ?_⟩
  · intro θ u hu
    rw [Prod.smul_fst, (divB_linear _ _ θ hu).smul hb.neat.smooth, smul_comm]
    exact (hm.smul (hh.div θ u hu)).mono e
  · intro t
    rw [inner_smul, B.ops.time_smul n, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    exact (hm.mul (hh.time t)).mono e
  · intro t
    rw [inner_smul, B.ops.axis_smul n, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    exact (hm.mul (hh.axis t)).mono e

end SetUp

lemma size_scale {v x y} (hh : Size T x h) {m : K}
    (hm : Price v m) (e : y ≤ v + x) (r : SameB ftn k (m • h)) : Size T y k := by
  constructor
  · intro θ u hu
    rw [r.1 θ u hu, Prod.smul_fst, Pi.smul_apply, Pi.smul_apply, smul_comm]
    exact (hm.smul (hh.bulk θ u hu)).mono e
  · rw [r.2, Prod.smul_snd, smul_comm]
    exact fun t => (hm.smul (hh.screen t)).mono e

lemma weak_scale {v x y} (hh : Weak x h) {m : K}
    (hm : Price v m) (e : y ≤ v + x) : Weak y (m • h) :=
  ⟨fun θ u hu => (hm.smul (hh.bulk θ u hu)).mono e,
    fun t => (hm.smul (hh.screen t)).mono e⟩

/-! ## Reduction to post problems -/

/-- Widening settings (including splice depth). -/
structure RangeOut where
  j : ℝ
  β : ℝ
  d : ℝ

abbrev out (T : BandSpec) (w : RangeOut) := T.widen w.j w.β

def sw (w : RangeOut) := mon (-w.d)

/-- Set up for a post problem. -/
structure Hop (R : Radio) (T : BandSpec) (w : RangeOut) : Prop extends Harmony R T where
  next : (out T w).OK
  neck : T.j < w.j
  room : T.β < w.d
  after : w.d < w.β

variable {w : RangeOut}

namespace Hop
variable (H : Hop R T w)
include H

lemma far : T.β < w.β := H.room.trans H.after
lemma limit : w.β ≤ s 446 := H.next.buffer.2

lemma later : SetUp R (out T w) := ⟨H.ok, H.next, H.lower⟩

lemma spool : Spool T (sw w) :=
  .mon H.ht (H.ht.buffer.1.trans_lt H.room) (by price [H.after, H.limit])

lemma spool' : Spool (out T w) (sw w) :=
  ⟨H.next, H.spool.pos, H.spool.large, H.spool.thin⟩

lemma over : 2 * mon (-T.β) < sw w := by
  unfold sw; zprice +sign [H.room]

lemma widen (hh : Boxed R.stage T h) : Boxed R.stage (out T w) h :=
  H.pack.widen H.neck.le H.far.le H.next hh

end Hop

def Done (R : Radio) (U : BandSpec) (v : ℝ) (p : Burden) :=
  ∃ h, R.Fixed h ∧ Boxed R.stage U h ∧ Weak (v - 10 * life) h ∧
    Size U (v + s 440) (R.bare h - p)

def FinalHop :=
  ∀ {R T w p f g}, Hop R T w → Post R T p f g → Done R (out T w) paid p

def Tuned :=
  ∀ {R T}, SetUp R T → Harmony R T

theorem post_paid (tune : Tuned) (finish : FinalHop)
    (B : SetUp R T) (hb : Boxed R.stage T p) (hs : Size T paid p)
    (hc : R.Compat T (paid + gem) p)
    {j b : ℝ} (hj : T.j < j) (hβ : T.β < b) (ht : (T.widen j b).OK) :
    Done R (T.widen j b) paid p := by
  obtain ⟨c, a, v⟩ := exists_between hβ
  obtain ⟨d, k, m⟩ := exists_between v
  have o : Order R T p c := ⟨B, a, v.le.trans ht.buffer.2, hb, hs, hc⟩
  have h : Hop R (spoolTo T c) ⟨j, b, d⟩ :=
    ⟨tune ⟨B.ok, o.band, B.lower⟩, ht, hj, k, m⟩
  obtain ⟨f, g, q⟩ := o.post h.toRig
  exact finish h q

variable [CollarTheory]

theorem of_post (tune : Tuned) (finish : FinalHop) : Shuttle where
  solve := by
    intro R T v p ho ht lo hb hs hc j b hj hβ hw
    have B : SetUp R T := ⟨ho, ht, lo⟩
    let m := mon (paid - v)
    have hm : Price (paid - v) m := .mon _
    have z := (mon_pos (paid - v)).ne'
    obtain ⟨k, a, c, d, e⟩ := post_paid tune finish B (B.pack.smul hb m)
      (size_scale hs hm (by price []) ⟨fun _ _ _ => rfl, rfl⟩)
      (B.comp_smul hb hc hm (by price [])) hj hβ hw
    have hi : Price (v - paid) m⁻¹ := by unfold m; zprice []
    have W : SetUp R (T.widen j b) := ⟨ho, hw, lo⟩
    refine ⟨_, W.fixed_smul a m⁻¹, W.pack.smul c _, weak_scale d hi (by price []), ?_⟩
    have e' : Size T (paid + s 440) (R.bare k - m • p) := ⟨e.bulk, e.screen⟩
    refine size_scale e' hi (by price []) ?_
    rw [smul_sub, inv_smul_smul₀ z]
    obtain ⟨l, r⟩ := W.bare_smul c m⁻¹
    exact ⟨fun θ u hu => congrArg (· - p.1 θ u) (l θ u hu),
      congrArg (· - p.2) r⟩

end

/-!
# Splicing the short solutions to the long legs

The only gluing is on two switch apertures, broad but in the short buffers.

First, the commutator. If the fields match to price e (in natural field
units) across a disc around a switch point, then the commutator costs
at most e in the output (source) units. The ordinarily crudest
second-order cost on the natural scale would miss by a factor like
the switch radius in short units. Here we freeze the switch at the
test point before taking a crude estimate. Its variation gains just
that factor.
-/

section

open ZoomCalc Wave Wave.Lab Ext Kin
open Echo.Rays (Dir)
open scoped Matrix FastAdd

-- Use assembly lists for internal theorems

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [Tidy] [Solo] [Kiosk.Feedback]

variable {R : Radio} {T : BandSpec}
variable [BoxTheory] [ArcTheory] [KmanTheory] [ElemTheory] [ParcelTheory]
variable {u : KV 4}
variable [TorusTheory]

namespace Broad
variable (h : Broad T (angleAt u))
include h

lemma site : u ∈ Lab.shell gate 1 := main_iff.mp h.main
lemma pρ : ExactPrice (α (angleAt u)) (rhoAt u) := rho_angleAt u ▸ h.prho

lemma pz : ExactPrice (ζ (angleAt u)) (kZ u) := by
  have e := h.z (u 0) (dirAt u)
  rw [pt_at] at e; rw [e]; exact h.pcos

lemma pw : ExactPrice (T.r + 2 * β (angleAt u)) (T.weight u) := by
  have e := h.weight (u 0) (dirAt u)
  rwa [pt_at] at e

lemma st {y} (hy : y ∈ disc T.r u) :
    Broad T (angleAt y) ∧ valZ (F (angleAt y)) = valZ (F (angleAt u)) := by
  obtain ⟨b, a, c⟩ := h.slide (y := angleAt y) (by zprice [hy, val_angleAt_sub y u, h.span])
  exact ⟨b, by zprice [h.pF, b.pF, a, c]⟩

lemma low_w (B : SetUp R T) : Low (T.r - R.stage.w) (rhoAt u) := by
  zprice [h.pρ, h.span, B.hs.good.width.2]

lemma parcel (B : SetUp R T) {f : LabTen} (hf : Parcel R.stage T f) (θ) :
    Hol (stamp R.stage.ν f θ) (disc T.r u) :=
  (hf.hol_stamp B.hs B.ht θ _ (gate_sub_sea h.site) le_rfl (h.low_w B)).comp
    (f := fun y : KV 4 => (θ, y))
    ((Hol.const θ).pair Hol.id) (fun _ hy => mem_kBall_prod.mpr ⟨mem_kBall, hy⟩)

omit h in
lemma stamp_hol {f : LabTen} {ν θ : Phase} {r} (hv : Price 0 ν)
    (hf : Hol (Function.uncurry f) (disc r (θ + u 0 • ν) ×ˢ disc r u)) :
    Hol (stamp ν f θ) (disc r u) := by
  intro Y ha hy
  have hb : Arc (fun t => θ + Y t 0 • ν) := Phase.arc_iff.mpr fun i =>
    (Arc.const (θ i)).add ((ha.apply 0).smul (Arc.const (ν i)))
  refine @hf (fun t => (θ + Y t 0 • ν, Y t)) (hb.pair ha) ?_
  intro t ht; refine ⟨?_, hy ht⟩
  rw [mem_disc, add_sub_add_left_eq_sub, ← sub_smul]
  exact (((high_pi_iff.mp (mem_disc.mp (hy ht))) 0).smul_price hv).mono (by simp)

lemma slow (B : SetUp R T) (θ) : Lens T.r 0 u (stamp R.stage.ν R.g θ) := by
  refine ⟨?_, fun y hy => B.test.full.price (θ + y 0 • R.stage.ν) _
    (HearWork.field_ftn.symm ▸ (h.st hy).1.site)⟩
  have le : 2 * R.range.k ≤ T.r := by change 2 * R.k ≤ _; price [B.ok.ceiling, h.band.high]
  have p : Price (R.range.w - T.r) (rhoDisk u)⁻¹ := by
    change Price (R.stage.w - T.r) (rhoAt u)⁻¹
    zprice [h.low_w B]
  exact stamp_hol B.hs.rate (HearWork.germ B.test.valid B.test.full
    (HearWork.field_thru _ _ (HearWork.field_ftn.symm ▸ h.site)) le p (θ + u 0 • R.stage.ν))

lemma near {f} (hf : Lens T.r 0 u f) {w : K} (p : Price (T.r - ζ (angleAt u)) w) :
    Near 1 w (weighted kZ f u) (weighted kZ f u) := by
  have p₀ : Price 0 w := p.mono (by price [h.span])
  have p₁ : Price T.r (w * kZ u) := by zprice [p, h.pz]
  exact (lens_z h.site).weighted p₀ (hf.near p₁ le_rfl (by simp))

open WAction

/-- Crude second-order residual estimate. -/
lemma crude (B : SetUp R T) {f : LabTen} {v : ℝ}
    (hf : ∀ θ, Lens T.r
      (v + T.r - 2 * α (angleAt u)) u (stamp R.stage.ν f θ)) (θ) :
    Price v (T.weight u • reply R f θ u) := by
  let m : K := mon (-(v + T.r - 2 * α (angleAt u)))
  let w : K := mon (T.r - ζ (angleAt u))
  let s := θ - u 0 • R.stage.ν
  let a := stamp R.stage.ν R.g s
  let b := stamp R.stage.ν f s
  have p : Price (T.r - ζ (angleAt u)) w := .mon _
  have l : Lens T.r 0 u (m • b) :=
    ⟨(Hol.const m).smul (hf s).hol,
      fun y hy => ((Price.mon _).smul ((hf s).2 y hy)).mono (by price [])⟩
  have det : Low 0 (a u).det := (B.test.det _ u h.site).low
  have slow : Lens T.r 0 u a := h.slow B s
  have core := ((beside zero_lt_one (h.near slow p) det).bound
    (p.mono (by price [h.span])) (h.near l p)).left
  have hb : HolAt b u := (hf s).germ
  rw [weighted_cmul _ hb, (linear _).map_smul] at core
  change Price v (T.weight u • FG.dres (EE.Spot.vol a) a b u)
  rw [FG.dres, FG.stripM_of_ne h.pz.ne_zero]
  change Price v (T.weight u • (kZ u ^ 4)⁻¹ • Raw.dS (data kZ _ a u) (wjet kZ b u))
  rw [scene_eq _ slow.germ, wjet_def _ hb]
  unfold w m at core
  zprice [core, h.pz, h.pw]

end Broad

variable [GenericTheory] [BridgeTheory]
variable [LinearTheory] {v : ℝ} {p f g : Burden}

/-- Price goal for the field f, targeting p at one spatial point. -/
def Gets (R : Radio) (T : BandSpec) (v : ℝ) (u : KV 4) (f p : Burden) : Prop :=
  ∀ θ, Price v (T.weight u • (reply R f.1 θ u - p.1 θ u))

namespace Gets

lemma congr (hf : Gets R T v u f p) {f' p'}
    (e : ∀ θ y, y ∈ disc T.r u → f.1 θ y = f'.1 θ y)
    (t : ∀ θ, p.1 θ u = p'.1 θ u) : Gets R T v u f' p' := by
  intro θ
  rw [← reply_congr R θ u T.r e, ← t]
  exact hf θ

lemma target (hf : Gets R T v u f p) {p'} (t : ∀ θ, p.1 θ u = p'.1 θ u) :
    Gets R T v u f p' :=
  hf.congr (fun _ _ _ => rfl) t

lemma localize (hf : Gets R T v u f p) {f'}
    (e : ∀ θ y, y ∈ disc T.r u → f.1 θ y = f'.1 θ y) : Gets R T v u f' p :=
  hf.congr e (fun _ => rfl)

lemma mono (hf : Gets R T v u f p) {w} (e : w ≤ v) : Gets R T w u f p :=
  fun θ => (hf θ).mono e

variable {q : Burden}
  (B : SetUp R T) (hu : u ∈ shell gate 1)
include B hu

lemma add (bf : Boxed R.stage T f) (bg : Boxed R.stage T g)
    (hf : Gets R T v u f p) (hg : Gets R T v u g q) :
    Gets R T v u (f + g) (p + q) := by
  intro θ
  unfold reply
  rw [Prod.fst_add, Prod.fst_add, Pi.add_apply, Pi.add_apply,
    (linRes_linear B.fit θ hu).add bf.neat.smooth bg.neat.smooth,
    add_sub_add_comm, smul_add]
  exact (hf θ).add (hg θ)

lemma diff (bf : Boxed R.stage T f) (bg : Boxed R.stage T g)
    (hf : Gets R T v u f p) (hg : Gets R T v u g p) :
    Gets R T v u (f - g) 0 := by
  intro θ
  unfold reply
  rw [Prod.fst_sub, (linRes_linear B.fit θ hu).sub bf.neat.smooth bg.neat.smooth,
    show (0 : Burden).1 θ u = 0 from rfl, sub_zero,
    ← sub_sub_sub_cancel_right _ _ (p.1 θ u), smul_sub]
  exact (hf θ).sub (hg θ)

end Gets

/-- Localized cutoff of a solution of the homogeneous equation. -/
lemma Spool.hom {X} (s : Spool T X) (B : SetUp R T)
    (b : Broad T (angleAt u))
    (bf : Boxed R.stage T f) (hf : Gets R T v u f 0)
    (small : ∀ θ y, y ∈ disc T.r u → Price v (F (angleAt y) • f.1 θ y))
    (d : Dock) :
    Gets R T v u (cap T X d f) 0 := by
  let m := Leg.hood T X d
  let k := cap T X d f - m u • f
  have le : β (angleAt u) ≤ T.r := by price [b.span]
  have err (θ) : Price v (T.weight u • reply R k.1 θ u) := by
    refine b.crude B ?_ θ
    intro θ
    have bm := (s.hood d).wide u b
    have bk : Boxed R.stage T k := B.pack.sub (s.box B d bf) (B.pack.smul bf _)
    refine ⟨b.parcel B bk.parcel θ, ?_⟩
    intro y hy
    have priceM : Price (0 + T.r - β (angleAt u)) (m y - m u) :=
      bm.price_sub_disc (fun y _ => (s.hood d).cheap y)
        (disc_anti le hy) mem_disc_self (mem_disc.mp hy).price
    change Price _ (m y • f.1 _ y - m u • f.1 _ y)
    rw [← sub_smul]
    zprice [priceM, small (θ + y 0 • R.stage.ν) y hy, b.pF, (b.st hy).2]
  intro θ
  simp only [Prod.fst_zero, Pi.zero_apply, sub_zero]
  have e := err θ
  unfold k reply at e
  rw [Prod.fst_sub,
    (linRes_linear B.fit θ b.site).sub (s.box B d bf).neat.smooth (B.pack.smul bf _).neat.smooth,
    Prod.smul_fst, (linRes_linear B.fit θ b.site).smul bf.neat.smooth,
    smul_sub, smul_comm _ (m u)] at e
  have p := hf θ
  simp only [Prod.fst_zero, Pi.zero_apply, sub_zero] at p
  have n : Price 0 (m u) := (s.hood d).cheap u
  simpa only [sub_add_cancel] using e.add ((n.smul p).mono (by simp))

/-! ## Sewing -/

abbrev tiny : ℝ := paid - 10 * life
abbrev finish : ℝ := paid + s 440

/-- Field estimate and residual estimate at one point. -/
structure Hit (R : Radio) (T : BandSpec) (u : KV 4) (f p : Burden) : Prop where
  gets : Gets R T finish u f p
  weak (θ) : Price tiny (f.1 θ u)

/-- Control at the dial. -/
structure Cuff (R : Radio) (T : BandSpec) (f p : Burden) : Prop where
  fits : R.Fits f
  weak : Kiosk.CostK tiny f.2
  good : Kiosk.CostK finish (T.N⁻¹ • (R.bare f - p).2)

structure Away (R : Radio) (f : Burden) : Prop where
  fixed : R.Fixed f
  zero : f.2 = 0
  cabin (u : KV 4) : u ∈ cabinShell ftn → f.1 0 u = 0

structure Fringe (R : Radio) (T : BandSpec) (d : Dock) (f p : Burden) : Prop where
  cuff : d = .center → Cuff R T f p
  away : d = .wall → Away R f

/-- End tile. -/
structure Trim (R : Radio) (T : BandSpec) (X : K) (d : Dock) (f p : Burden)
    : Prop extends Fringe R T d f p where
  box : Boxed R.stage T f
  hit (u : KV 4) : u ∈ shell gate 1 → range T d u ≤ 2 * X → Hit R T u f p

variable [WidthTheory] [BraceTheory]
variable {q : Burden} {X : K}

lemma Hit.localize (hf : Hit R T u f p)
    (e : ∀ θ y, y ∈ disc T.r u → f.1 θ y = g.1 θ y) : Hit R T u g p :=
  ⟨hf.gets.localize e, fun θ => by rw [← e θ u mem_disc_self]; exact hf.weak θ⟩

lemma Hit.target (hf : Hit R T u f p)
    (e : ∀ θ, p.1 θ u = q.1 θ u) : Hit R T u f q :=
  ⟨hf.gets.target e, hf.weak⟩

lemma Hit.add (B : SetUp R T) (hu : u ∈ shell gate 1)
    (bf : Boxed R.stage T f) (bg : Boxed R.stage T g)
    (hf : Hit R T u f p) (hg : Hit R T u g q) : Hit R T u (f + g) (p + q) :=
  ⟨hf.gets.add B hu bf bg hg.gets, fun θ => (hf.weak θ).add (hg.weak θ)⟩

lemma Cuff.congr (B : SetUp R T) (bf : Boxed R.stage T f) (bg : Boxed R.stage T g)
    (hf : Cuff R T f p)
    (e : f.2 = g.2) (h : ∀ u, u ∈ cabinShell ftn → f.1 0 u = g.1 0 u)
    (t : p.2 = q.2) : Cuff R T g q := by
  refine ⟨SetUp.fits hf.fits (B.hold e.symm (fun u hu => (h u hu).symm)),
    e ▸ hf.weak, ?_⟩
  rw [Prod.snd_sub, ← B.bare_dial bf bg e h, ← t]
  exact hf.good

lemma Away.add (B : SetUp R T) (hf : Away R f) (hg : Away R g) : Away R (f + g) :=
  ⟨B.test.fixed_add hf.fixed hg.fixed, by simp [hf.zero, hg.zero], fun u hu => by
    simp [hf.cabin u hu, hg.cabin u hu]⟩

lemma Fringe.prepend (B : SetUp R T) {d}
    (bf : Boxed R.stage T f) (bg : Boxed R.stage T g)
    (hf : Away R f) (hg : Fringe R T d g q) (e : d = .center → p.2 = q.2) :
    Fringe R T d (f + g) p where
  cuff h := (hg.cuff h).congr B bg (B.pack.add bf bg) (by simp [hf.zero])
    (fun u hu => by simp [hf.cabin u hu]) (e h).symm
  away h := hf.add B (hg.away h)

lemma Cuff.done (B : SetUp R T)
    (bf : Boxed R.stage T f) (bg : Boxed R.stage T g)
    (hf : Cuff R T f p) (hg : Away R g)
    (h : ∀ θ u, u ∈ shell SetUp.edge 1 → f.1 θ u = g.1 θ u)
    (hit : ∀ u, u ∈ shell gate 1 → Hit R T u f p) : Done R T paid p := by
  have fit : R.Fits (f - g) :=
    SetUp.fits hf.fits (B.hold (by simp [hg.zero]) (fun u hu => by simp [hg.cabin u hu]))
  have fix := B.fixed_off (B.pack.sub bf bg) fit (fun θ u hu => by simp [h θ u hu])
  exact ⟨f, by simpa using B.test.fixed_add fix hg.fixed, bf,
    ⟨fun θ u hu => (hit u hu).weak θ, hf.weak⟩,
    fun θ u hu => (hit u hu).gets θ, hf.good⟩

def join (T : BandSpec) (X : K) (f : Burden) (s : Dock → Burden) :=
  f + cap T X .center (s .center - f) + cap T X .wall (s .wall - f)

def MatchAt (u : KV 4) (f g : Burden) :=
  ∀ θ, Price finish (F (angleAt u) • (f.1 θ u - g.1 θ u))

/-- Ready to glue: same goal on all three tiles, value match on both switch apertures. -/
structure Mosaic (R : Radio) (T : BandSpec) (X : K)
    (f : Burden) (s : Dock → Burden) (p : Burden) : Prop extends SetUp R T where
  spool : Spool T X
  box : Boxed R.stage T f
  mid (u : KV 4) : u ∈ shell gate 1 → (∀ d, X ≤ range T d u) → Hit R T u f p
  trim (d) : Trim R T X d (s d) p
  align (d) (u : KV 4) : u ∈ shell gate 1 → range T d u ∈ Set.Icc X (2 * X) → MatchAt u (s d) f

namespace Mosaic

variable {s : Dock → Burden} (M : Mosaic R T X f s p)
include M

lemma step (d) : Boxed R.stage T (cap T X d (s d - f)) :=
  M.spool.box M.toSetUp d (M.pack.sub (M.trim d).box M.box)

lemma joined : Boxed R.stage T (join T X f s) :=
  M.pack.add (M.pack.add M.box (M.step _)) (M.step _)

lemma center (θ) (hu : u ∈ cabinShell ftn) : (join T X f s).1 θ u = (s .center).1 θ u := by
  have a : range T .center u ≤ X := (M.cabin hu).le.trans M.spool.one
  have b := main_iff.mpr (Wrap.Cup.sub hu)
  have c : 2 * X ≤ range T .wall u :=
    (M.spool.elsewhere b (M.spool.near b (show range T .center u ≤ 2 * X by karith [a, M.spool.pos]))
      (by decide : Dock.center ≠ Dock.wall)).le
  simp [join, cap, hood, M.spool.left_disc a u mem_disc_self, M.spool.right_disc c u mem_disc_self]

lemma edge (θ) (hu : u ∈ shell SetUp.edge 1) : (join T X f s).1 θ u = (s .wall).1 θ u := by
  have a : range T .wall u ≤ X := (M.edge_short hu).le.trans M.spool.one
  have b := main_iff.mpr (SetUp.tip hu).1
  have c : 2 * X ≤ range T .center u :=
    (M.spool.elsewhere b (M.spool.near b (show range T .wall u ≤ 2 * X by karith [a, M.spool.pos]))
      (by decide : Dock.wall ≠ Dock.center)).le
  simp [join, cap, hood, M.spool.left_disc a u mem_disc_self, M.spool.right_disc c u mem_disc_self]

lemma pair (hu : u ∈ shell gate 1) :
    ∃ d, ∀ i, d ≠ i → 2 * X ≤ range T i u := by
  by_cases r : ∀ i, 2 * X ≤ range T i u
  · exact ⟨.wall, fun i _ => r i⟩
  obtain ⟨d, a⟩ := not_forall.mp r
  have b := main_iff.mpr hu
  exact ⟨d, fun i e => (M.spool.elsewhere b (M.spool.near b (lt_of_not_ge a).le) e).le⟩

lemma hit (u : KV 4) (hu : u ∈ shell gate 1) : Hit R T u (join T X f s) p := by
  obtain ⟨d, k⟩ := M.pair hu
  suffices h : Hit R T u (f + cap T X d (s d - f)) p by
    refine h.localize (fun θ y hy => ?_)
    cases d
    · simp [join, cap, hood, M.spool.right_disc (k .wall (by decide)) y hy]
    · simp [join, cap, hood, M.spool.right_disc (k .center (by decide)) y hy]
  have mid (lo : X ≤ range T d u) := M.mid u hu (fun i => by
    by_cases z : d = i
    · exact z ▸ lo
    · exact LE.le.trans (by karith [M.spool.pos]) (k i z))
  have tip := (M.trim d).hit u hu
  rcases M.spool.switch d u with ⟨v, e⟩|⟨v, e⟩|e
  · exact (tip v).localize fun θ y hy => by simp [cap, hood, e y hy]
  · exact (mid v).localize fun θ y hy => by simp [cap, hood, e y hy]
  · have a := e u mem_disc_self
    have b := M.spool.overlap (main_iff.mpr hu) a
    have m := mid a.1
    have t := tip a.2
    have g := t.gets.diff M.toSetUp hu (M.trim d).box M.box m.gets
    have j : Hit R T u (cap T X d (s d - f)) 0 :=
      ⟨M.spool.hom M.toSetUp b (M.pack.sub (M.trim d).box M.box) g
        (fun θ y hy => M.align d y (b.st hy).1.site (e y hy) θ) d,
        fun θ => (((M.spool.hood d).cheap u).smul ((t.weak θ).sub (m.weak θ))).mono (by simp)⟩
    simpa using m.add M.toSetUp hu M.box (M.step d) j

theorem done : Done R T paid p :=
  let c : Cuff R T (join T X f s) p :=
    ((M.trim _).cuff rfl).congr M.toSetUp (M.trim _).box M.joined
      (by simp [join, cap]) (fun _ hu => (M.center 0 hu).symm) rfl
  c.done M.toSetUp M.joined (M.trim _).box ((M.trim _).away rfl) (fun θ _ => M.edge θ) M.hit

end Mosaic

end

/-! ## Deploy the fleet -/

open ZoomCalc Wave Wave.Lab Ext Kin
open Echo.Rays (Dir)
open scoped Matrix FastAdd

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [Tidy] [Solo] [Kiosk.Feedback]
variable [BoxTheory] [ArcTheory] [KmanTheory] [ElemTheory] [IntegrationTheory]
  [GenericTheory] [TimeTheory] [Channel.Theory] [ParcelTheory]
  [WidthTheory] [Kin.BridgeTheory] [Portal] [HearTheory] [PayloadTheory]
  [DetuneTheory] [LinearTheory] [SW.Theory]
variable [TorusTheory] [BraceTheory]

variable {R : Radio} {T : BandSpec} {u : KV 4} {σ : Dir}

namespace Pass
variable {f h : Rail M}

lemma broad (p : Pass R T σ f h) (B : SetUp R T)
    (hu : Broad T (angleAt u)) :
    Hit R T u (outside R T σ h) (outside R T σ f) where
  gets θ := by
    rw [← neg_sub, smul_neg]
    exact ((Holds.lab B p.wire p.solves θ u hu).mono (by price [])).neg
  weak θ := by
    have w : Price coin (F (angleAt u) • (outside R T σ h).1 θ u) :=
      p.amp hu _ _ _
    zprice [w, hu.pF, hu.span, margin B.ht]

lemma muted (d : Dock) (B : SetUp R T)
    (m : Mute T d h) (k : Mute T d f)
    (hu : u ∈ shell gate 1) (r : Price (-rim) (range T d u)) :
    Hit R T u (outside R T σ h) (outside R T σ f) := by
  have hx := main_iff.mpr hu
  constructor
  · intro θ
    simp [outside, m.reply B σ θ hu r, k.sent R σ θ hx.track r]
  · intro θ
    simp [outside, m.sent R σ θ hx.track r]

end Pass

variable {w : RangeOut} {d : Dock}
variable {p : Burden} {f : Dir → Rail M} {g : Dock → Burden}

namespace Post

variable (P : Post R T p f g) (B : Hop R T w)
include P B

lemma off (lo : sw w ≤ range T d u) (θ) : (g d).1 θ u = 0 :=
  (P.letter d).support _ _ (B.over.le.trans lo)

lemma middle (hu : u ∈ shell gate 1) (lo : ∀ d, sw w ≤ range T d u) :
    Broad T (angleAt u) ∧ ∀ θ, p.1 θ u = (fleet R T f).1 θ u := by
  refine ⟨(broad_or B.ht (main_iff.mpr hu)).resolve_right ?_, fun θ => ?_⟩
  · rintro ⟨d, r⟩
    exact (B.spool.small r).not_ge (lo d)
  · rw [P.bulk θ u hu, P.off B (lo _), P.off B (lo _), add_zero, add_zero]

lemma tip (hu : u ∈ shell gate 1) (hi : range T d u ≤ 2 * sw w) :
    (Broad T (angleAt u) ∨ Price (-rim) (range T d u)) ∧
    ∀ θ, p.1 θ u = (fleet R T f).1 θ u + (g d).1 θ u := by
  have hx := main_iff.mpr hu
  have t := B.spool.near hx hi
  constructor
  · rcases broad_or B.ht hx with a|⟨i, r⟩
    · exact .inl a
    obtain rfl := t.unique (of_rim r) B.ht hx
    exact .inr r
  · intro θ
    have z (i) (ne : d ≠ i) : (g i).1 θ u = 0 :=
      P.off B ((show sw w ≤ 2 * sw w by karith [B.spool.pos]).trans (B.spool.elsewhere hx t ne).le) θ
    rw [P.bulk θ u hu]
    cases d
    · rw [z .wall (by decide), add_zero]
    · rw [z .center (by decide), add_zero]

end Post

lemma Wire.away {h} (a : Wire R.stage T σ h) (B : SetUp R T) :
    Away R (outside R T σ h) :=
  ⟨a.fix B, rfl, a.cabin B 0⟩

namespace Hop

variable (B : Hop R T w) (P : Post R T p f g)
  {h : Dir → Rail M} (pass : ∀ σ, Pass R T σ (f σ) (h σ))
include B pass

lemma boxed : Boxed R.stage (out T w) (fleet R T h) :=
  B.widen (B.pack.add ((pass _).wire.boxed B.toSetUp) ((pass _).wire.boxed B.toSetUp))

lemma away : Away R (fleet R T h) :=
  Away.add B.toSetUp ((pass _).wire.away B.toSetUp) ((pass _).wire.away B.toSetUp)

lemma hit (hu : u ∈ shell gate 1)
    (a : ∀ σ, Hit R T u (outside R T σ (h σ)) (outside R T σ (f σ))) :
    Hit R (out T w) u (fleet R T h) (fleet R T f) :=
  let r := Hit.add B.toSetUp hu ((pass .plus).wire.boxed B.toSetUp)
    ((pass .minus).wire.boxed B.toSetUp) (a _) (a _)
  ⟨r.gets, r.weak⟩

include P

lemma midHit (u : KV 4) (hu : u ∈ shell gate 1) (lo : ∀ d, sw w ≤ range T d u) :
    Hit R (out T w) u (fleet R T h) p :=
  let a := P.middle B hu lo
  (B.hit pass hu (fun σ => (pass σ).broad B.toSetUp a.1)).target fun θ => (a.2 θ).symm

lemma trim (m : ∀ σ, Mute T d (h σ))
    {s} (tip : Trim R (out T w) (sw w) d s (g d)) :
    Trim R (out T w) (sw w) d (fleet R T h + s) p where
  box := B.later.pack.add (B.boxed pass) tip.box
  toFringe := tip.toFringe.prepend B.later (B.boxed pass) tip.box (B.away pass)
    (by rintro rfl; exact P.dial)
  hit u hu hi := by
    obtain ⟨v, e⟩ := P.tip B hu hi
    refine (Hit.add B.later hu (B.boxed pass) tip.box (B.hit pass hu (fun σ => ?_))
      (tip.hit _ hu hi)).target (fun θ => (e θ).symm)
    exact v.elim ((pass σ).broad B.toSetUp)
      (Pass.muted d B.toSetUp (m σ) ((P.debit σ).mute d) hu)

end Hop

/-! ## Comparing tails -/

/-- A knot in a switch aperture. Local time representative at the endpoint. -/
structure Knot (R : Radio) (T : BandSpec) (w : RangeOut) (d : Dock) where
  θ : Phase
  t : K
  x : K
  n : KS2
  span : Broad T x
  radius : T.short d x ∈ Set.Icc (sw w) (2 * sw w)
  brief : |t - R.stage.event d n| ≤ 2

def drift : Dock → Dir → K
  | .center, σ => -σ.val
  | .wall, σ => σ.val

def loopback : Dock → Dir → K
  | .wall, .minus => 1
  | _, _ => 0

lemma price_drift (d σ) : Price 0 (drift d σ) := by
  cases d
  · exact σ.price_val.neg
  · exact σ.price_val

lemma int_loopback (d σ) : IntK (loopback d σ) := by
  cases d <;> cases σ <;> first | exact .zero | exact .one

namespace Knot

variable (k : Knot R T w d)

def r := T.short d k.x
def tau := T.N * (k.t - R.stage.event d k.n)
def ray (σ) := k.tau + drift d σ * k.r

def phase (σ) := R.stage.turnPhase k.θ (loopback d σ)
def tick (σ) := k.t - K.pi * loopback d σ
def screen (σ) := R.stage.G.face σ (k.phase σ) k.x k.n
def fast (σ) := T.N * (k.tick σ - k.screen σ)

def read (p : Burden) := R.stage.on p.1 k.θ k.t k.x k.n

def port (σ) (t : Tail) := a k.x ^ 2 • shore (t (k.ray σ) k.n)

def welcomes (t : Dir → Tail) (p : Burden) :=
  Price finish (F k.x • k.read p - (k.port .plus (t .plus) + k.port .minus (t .minus)))

variable (B : Hop R T w)
include B

lemma thin : Thin T d k.x := B.spool.near k.span.main k.radius.2
lemma short : Price (-trimCost) k.r := k.thin B

lemma offset (σ) :
    Price (s 459)
      (T.N * (k.screen σ - R.stage.event d k.n + K.pi * loopback d σ)
        + drift d σ * k.r) := by
  cases d with
  | center =>
    simp only [loopback, mul_zero, add_zero, drift, neg_mul, ← sub_eq_add_neg]
    exact face_center B.hs B.ht σ _ k.x k.span.track (k.short B) k.n
  | wall =>
    have e :
        k.screen σ - R.stage.event .wall k.n + K.pi * loopback .wall σ =
        k.screen σ - R.stage.G.face σ (k.phase σ) wallAngle k.n := by
      rw [Stage.event]
      cases σ
      · simp [B.hs.plus, loopback]
      · rw [B.hs.minus, B.hs.cut, loopback]; karith
    rw [e]
    exact face_wall B.hs B.ht σ _ k.x k.span.track (k.short B) k.n

/-- Agreement of short and long tail arguments to price. -/
lemma timing (σ) : Price (s 459) (k.ray σ - k.fast σ) := by
  convert k.offset B σ using 1
  unfold ray tau fast tick
  karith

lemma here (σ) : |k.tick σ - σ.val * k.x| ≤ 3 := by
  have p : Price (-trimCost) (T.N * (k.screen σ - R.stage.event d k.n + K.pi * loopback d σ)) := by
    simpa using ((k.offset B σ).mono (by price [] : -trimCost ≤ s 459)).sub
      (((price_drift d σ).mul (k.short B)).mono (by price []))
  have a : |k.screen σ - R.stage.event d k.n + K.pi * loopback d σ| ≤ 1 / 2 := by
    zprice +sign [p, pN T, B.ht.high]
  have b : |k.screen σ - σ.val * k.x| ≤ 1 / 2 := by
    have e : Price (s 570) (k.screen σ - σ.val * k.x) :=
      B.hs.price _ _ _ _ k.span.main.track
    zprice +sign [e]
  unfold tick
  rw [abs_le] at a b ⊢
  constructor <;> karith [a, b, abs_le.mp k.brief]

lemma outside {h} (a : Wire R.stage T σ h) :
    k.read (outside R T σ h) = h (k.fast σ) (k.phase σ) k.x k.n := by
  have l := (a.boxed B.toSetUp).neat
  rw [read, Stage.on_shift l.smooth.toPerT l.deck _ _ _ _
    (fun t => k.span.shell _ _) (int_loopback d σ)]
  exact a.long.lay_eq B.hs B.ht (k.phase σ) (k.tick σ) k.x k.span.voy (k.here B σ) k.n

lemma sync {t} (a : Ring R T t) (σ) :
    Price finish (Leg.a k.x ^ 2 • shore (t (k.fast σ) k.n) - k.port σ t) := by
  rw [port, ← smul_sub, ← linear_shore.map_sub]
  have h := ((a.band k.n).band.hol (k.ray σ)).mono
    (disc_anti (sub_nonpos.mpr B.ht.freq))
  have e := (k.timing B σ).sub_symm
  have u := h.price_sub_disc (fun q _ => a.price q k.n)
    (e.high (by price [])) mem_disc_self e
  zprice [price_shore u, k.span.pa]

lemma amount {f tiles tails}
    (a : Traverses R T σ f tails tiles) (r : Ring R T (tails d)) :
    Price finish (F k.x •
      (k.read (Leg.outside R T σ tiles.mid) - k.read (Leg.outside R T σ (tiles.ankle d)))
      - k.port σ (tails d)) := by
  rw [k.outside B a.mid.wire, k.outside B (a.ankle d).wire]
  have c := a.gap d k.span (k.fast σ) (k.phase σ) k.n
  simp only [Pi.sub_apply] at c
  rw [smul_sub, bare_note k.span] at c
  exact (c.mono (by price [])).sub_trans (k.sync B r σ)

end Knot

/-- A short solution matching given tails. -/
structure Sleeve (R : Radio) (T : BandSpec) (w : RangeOut) (d : Dock)
    (s p : Burden) (t : Dir → Tail) : Prop extends Trim R (out T w) (sw w) d s p where
  attach (k : Knot R T w d) : k.welcomes t s

namespace Hop

variable (B : Hop R T w)
include B

/-- Match testing only local time representatives, using periodicity. -/
lemma by_knot {f g : Burden} (a : Boxed R.stage (out T w) f)
    (b : Boxed R.stage (out T w) g)
    (hu : u ∈ shell gate 1) (e : range T d u ∈ Set.Icc (sw w) (2 * sw w))
    (h : ∀ k : Knot R T w d, Price finish (F k.x • (k.read f - k.read g))) :
    MatchAt u f g := by
  intro θ
  have z := B.spool.overlap (main_iff.mpr hu) e
  obtain ⟨j, hj, t⟩ := Gate.exists_turn _ (u 0 - R.stage.event d (dirAt u)) K.pi_pos
  let φ := θ - u 0 • R.stage.ν
  let k : Knot R T w d :=
    ⟨R.stage.turnPhase φ j, u 0 - K.pi * j, angleAt u, dirAt u, z, e, by
      rw [sub_right_comm]; exact t.trans (by karith [pi_bounds])⟩
  have eval {p} (hp : Boxed R.stage (out T w) p) :
      p.1 θ u = k.read p := by
    have r := Stage.on_shift (S := R.stage) hp.neat.smooth.toPerT hp.neat.deck
      φ (u 0) (angleAt u) (dirAt u) (fun _ => z.shell ..) hj
    rw [Stage.on, pt_at, stamp, show φ = _ from rfl, sub_add_cancel] at r
    exact r
  rw [eval a, eval b]
  exact h k

/-- Splice long tiles and short solutions with agreed tails. -/
theorem cross (P : Post R T p f g)
    {tiles : Dir → Tiles} {tails : Dir → Dock → Tail}
    (a : ∀ σ, Traverses R T σ (f σ) (tails σ) (tiles σ))
    (r : ∀ σ d, Ring R T (tails σ d))
    {s : Dock → Burden}
    (c : ∀ d, Sleeve R T w d (s d) (g d) (tails · d)) :
    Done R (out T w) paid p := by
  have m := fun σ => (a σ).mid
  have t (d) := B.trim P (fun σ => (a σ).ankle d) (fun σ => (a σ).mute d) (c d).toTrim
  exact Mosaic.done (X := sw w) {
    toSetUp := B.later
    spool := B.spool'
    box := B.boxed m
    mid := B.midHit P m
    trim := t
    align d u hu e := B.by_knot (t d).box (B.boxed m) hu e (fun k => by
      have plus := k.amount B (a .plus) (r _ _)
      have minus := k.amount B (a .minus) (r _ _)
      have fleet_cost :
          Price finish (F k.x • (k.read (fleet R T (fun σ => (tiles σ).mid)) -
            k.read (fleet R T (fun σ => (tiles σ).ankle d))) -
            (k.port .plus (tails .plus d) + k.port .minus (tails .minus d))) := by
        have pp := plus.add minus
        rw [← add_sub_add_comm, ← smul_add, ← add_sub_add_comm] at pp
        exact pp
      have h := Price.sub_trans ((c d).attach k) fleet_cost.sub_symm
      rw [← smul_sub, sub_sub_eq_add_sub, add_comm] at h
      exact h)
  }

end Hop

/-- Incoming, outgoing. -/
def centerPorts (J B : Tail) : Dir → Tail
  | .minus => B
  | .plus => J - B

def wallPorts (J B : Tail) : Dir → Tail
  | .plus => B
  | .minus => B + J

/-- Short center solver, with the reflection law. -/
def CenterBackend :=
  ∀ {R T w p}, Hop R T w → Letter R T .center p →
    ∃ J, Ring R T J ∧
      ∀ i, Ring R T i → ∃ s, Sleeve R T w .center s p (centerPorts J i)

/-- Short wall solver, with the reflection law. -/
def WallBackend :=
  ∀ {R T w p}, Hop R T w → Letter R T .wall p →
    ∃ J, Ring R T J ∧
      ∀ j, Ring R T j → ∃ s, Sleeve R T w .wall s p (wallPorts J j)

theorem finalize (c : CenterBackend) (v : WallBackend) : FinalHop := by
  intro R T w p f g B P
  obtain ⟨l, rl, u⟩ := c B (P.letter _)
  obtain ⟨m, rm, v⟩ := v B (P.letter _)
  obtain ⟨i, j, ri, rj, tiles, a⟩ := B.broadcast P.debit rl rm
  have docks (d) : ∃ s, Sleeve R T w d s (g d) (ports l m i j · d) := by
    cases d with
    | center =>
      rw [show (ports l m i j · .center) = centerPorts l i by funext σ; cases σ <;> rfl]
      exact u i ri
    | wall =>
      rw [show (ports l m i j · .wall) = wallPorts m j by funext σ; cases σ <;> rfl]
      exact v j rj
  choose s k using docks
  exact B.cross P a (B.port rl rm ri rj) k

/-! ## Center sleeve -/

lemma again {J} (h : Ringing R.P.p T (paid - s 438) J) : Ring R T J :=
  { h with price := fun _ _ => (h.price _ _).mono (by price []) }

lemma accept {i} (h : Ring R T i) : Ringing R.P.p T (paid - s 441) i :=
  { h with price := fun _ _ => (h.price _ _).mono (by price []) }

namespace Knot

lemma tune_factor {k : Knot R T w d} {t : Dir → Tail} (r : ∀ σ, Ring R T (t σ))
    {p : Burden} {c m j : K} (e : c * j = F k.x) (pc : Price 0 c)
    (small : Price finish (c * m - a k.x ^ 2))
    (v : Price finish (j • k.read p -
      m • shore (t .plus (k.ray .plus) k.n + t .minus (k.ray .minus) k.n))) :
    k.welcomes t p := by
  have u := (pc.smul v).mono (zero_add _).ge
  rw [smul_sub, smul_smul, e, smul_smul] at u
  unfold welcomes port
  rw [← smul_add, ← linear_shore.map_add]
  refine u.sub_trans ?_
  rw [← sub_smul]
  zprice [small, price_shore (((r .plus).price (k.ray .plus) k.n).add
    ((r .minus).price (k.ray .minus) k.n))]

lemma center {J i} (B : Hop R T w) (c : Ring R T J) (a' : Ring R T i)
    {s} (m : Spinup R T (out T w) paid (sw w) p J i s)
    (k : Knot R T w .center) :
    k.welcomes (centerPorts J i) s := by
  have h := k.span
  have ratio : k.r / T.N = rho k.x := by rw [r, BandSpec.short, mul_div_cancel_left₀ _ (nz T)]
  have big : finish ≤ α k.x := by
    zprice [(k.thin B).center h.main, h.px, B.ht.high]
  have z : ζ k.x = 0 := by
    have p := h.pd
    unfold depth at p
    zprice [p, h.px, big, exactPrice_wallAngle]
  have small : Price finish (1 - K.cos k.x) := by
    have e : (1 - K.cos k.x) * a k.x = K.sin k.x ^ 2 := by
      unfold a; karith [K.sin_sq_add_cos_sq k.x]
    zprice [e, h.pa, h.psin, big]
  refine tune_factor (c := a k.x / (2 * K.cos k.x)) (m := 4) (j := rho k.x) ?_ ?_ ?_ ?_ ?_
  · intro σ; cases σ
    · exact B.ring_sub c a'
    · exact a'
  · rw [show rho k.x = 2 * (K.sin k.x / a k.x) by
      unfold a; karith [rho_half_eq h.sector], F]
    field_simp [h.live.aa]
  · zprice [h.pa, h.pcos, z]
  · rw [show _ * 4 - a k.x ^ 2 = a k.x * (1 - K.cos k.x) * (2 + K.cos k.x) / K.cos k.x
      from ?_]
    · zprice [h.pa, h.pcos, z, small]
    · field_simp [h.live.cs]; unfold a; karith
  · have v := m.matching (k.θ + k.t • R.stage.ν) k.t k.brief k.r k.radius k.n
    rw [ratio] at v
    rw [add_comm (centerPorts _ _ _ _ _), show k.ray .minus = k.tau + k.r by
      change k.tau + - -1 * k.r = _; karith,
      show k.ray .plus = k.tau - k.r by change k.tau + -1 * k.r = _; karith]
    exact v.mono (by price [])

end Knot

variable [Turbo]

theorem center_solver : CenterBackend := by
  intro R T w p B h
  obtain ⟨_, a, b⟩ := h.pit
  obtain ⟨J, c, d⟩ := Turbo.spin B.ok B.ht B.lower h.box h.size (h.station rfl)
    a b B.next rfl B.neck B.room B.after
  refine ⟨J, again c, fun i r => ?_⟩
  obtain ⟨s, m⟩ := d i (accept r)
  have v := m.error.mono (by price [] : finish ≤ paid + _)
  have z := m.weak.mono (by price [] : tiny ≤ paid - 5 * life)
  exact ⟨s, {
    cuff := fun _ => ⟨m.fits, z.screen, v.screen⟩
    away := by simp
    box := m.boxed
    hit := fun u hu hi => ⟨fun θ => v.bulk θ u ⟨hu, (range_center T u) ▸ hi⟩,
      fun θ => z.bulk θ u hu⟩
    attach := Knot.center B (again c) r m }⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Leg
