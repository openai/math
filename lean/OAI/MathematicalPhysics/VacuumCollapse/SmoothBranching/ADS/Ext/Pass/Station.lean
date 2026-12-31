module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Modulate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ORibbonField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# A calculus for the corrections

In preparing a physical assignment we'll need to do calculations
with fields in patch coordinates (at fixed offset), in particular
integrate along rulings with control of support, price, sharp width
and deck invariance. We set up for this here:

* `Silk` and its operations
* ruling primitive with a cutoff
* the region `Clear`, where the cutoff doesn't matter (also where
  we'll check the divergence corrections)
* coordinate conventions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal to the preparation construction; keep contract parameters uniform in blocks.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open ZoomCalc Credit DSL
open Rotate (Iso RM)
open Cover (Z)
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

variable [Stave.Theory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory]
  [TransferTheory] [FilterTheory] [Ribbon.CoreTheory]

open scoped KArith
open Stave (Bright)
open SlotAperture
variable (s : Station)

variable {q q' : Q}

/-! ## Support -/

def Strong (q) := ∀ q' ∈ disc s.hold q, s.key q' ≠ 0

/-- Extra launch-only support condition. -/
def Firm (q) := ∀ l ∈ disc s.hold (launch q), 0.98 ≤ s.glow l

def Fits (cargo : Bool) (q : Q) := s.Strong q ∧ (cargo = true → s.Firm q)

def Clear (q) := ∀ q' ∈ disc s.hold q, s.cut q' = 1

theorem strong_key (h : s.Strong q) : s.key q ≠ 0 := h _ mem_disc_self

theorem strong_flash (h : s.Strong q) : s.Flash q := s.key_flash (s.strong_key h)
theorem strong_lit (h : s.Strong q) : s.Lit q := s.lit_flash (s.strong_flash h)

theorem fits_near {c} (h : s.Fits c q) (d : High s.hold (q'-q)) : s.Fits c q' :=
  ⟨fun _ g => h.1 _ (High.sub_trans g d),
   fun e _ g => h.2 e _ (High.sub_trans g (launch_high d))⟩

theorem clear_near (h : s.Clear q) (d : High s.hold (q'-q)) : s.Clear q' :=
  fun _ g => h _ (High.sub_trans g d)

theorem clear_cut (h : s.Clear q) : s.cut q = 1 := h _ mem_disc_self

theorem key_drift (d : High s.hold (q'-q)) :
    -1/1000 < s.key q' - s.key q ∧ s.key q' - s.key q < 1/1000 :=
  s.key_ok.drift (d.mono (by karith [s.lit_box]))

theorem cut_strong (n : s.cut q ≠ 0) : s.Strong q := by
  intro _ d
  karith [s.cut_key n, s.key_drift d]

theorem clear_lit (h : s.Clear q) : s.Lit q :=
  s.strong_lit (s.cut_strong (ne_zero_of_eq_one (s.clear_cut h)))

theorem key_clear (g : s.key q = 1) : s.Clear q :=
  fun _ d => s.cut_one (by karith [g, s.key_drift d])

theorem thru_clear (l : s.Lit q) (h : s.Y q ∈ s.set.thru s.w) : s.Clear q :=
  s.key_clear (s.key_thru l h)

theorem thru_firm (l : s.Lit q) (h : s.Y q ∈ s.set.thru s.w) : s.Firm q := by
  intro _ d
  have k : s.litFee ≤ s.hold := by karith [s.lit_box]
  karith [(s.through_Y l h).1, s.glow_ok.drift (High.mono d k)]

theorem fits_clear (h : s.Fits true q) (w : s.r.waste (s.Y q) < 0.92) : s.Clear q := by
  have k := s.strong_key h.1
  have f := s.manifest.apron s.w s.z_band
    (le_trans (by karith []) (s.key_shine k)) (le_trans (by karith []) (s.key_on k).2)
  exact s.key_clear (s.key_one (h.2 rfl _ mem_disc_self)
    (le_trans (by karith []) (f.clean w)))

/-! ## The fields -/

variable {r p r' p' : ℝ}

def Jumps {A : Type} (F : Q → A) :=
  ∀ ⦃v v' t z⦄, s.e.group.Jump v v' t z →
    ∀ ⦃a a'⦄, Latch (s.f v) (s.f v') (Iso.az t z) a a' → F (v', a') = F (v, a)

variable {A A' : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A A']
  [AddCommGroup A'] [Module ℝ A'] [RepsCart A A']

/-- Regularity, price and support for the constructions below. Two
flags: `fixed` for invariance (only on latches); `cargo` if support
is also on firm launches. We'll obtain the second flag on terms
built starting with the physical source itself and can use it for
clearance. The first flag can be used if the fields are in patch
coordinates (or are scalars) and we'll use it through the ODE
constructions before returning to ambient coordinates. -/
structure Silk (fixed cargo : Bool) (r p : ℝ) (F : Q → A) : Prop extends s.Fine r F where
  price : Price p F
  jumps : fixed = true → s.Jumps F
  fits {q : Q} : F q ≠ 0 → s.Fits cargo q

variable {f c f' c' : Bool} {F G : Q → A}

namespace Silk
variable {s}

theorem strong (h : s.Silk f c r p F) (n : F q ≠ 0) : s.Strong q := (h.fits n).1

theorem flash (h : s.Silk f c r p F) (n : F q ≠ 0) : s.Flash q :=
  s.strong_flash (h.strong n)

theorem lit (h : s.Silk f c r p F) (n : F q ≠ 0) : s.Lit q :=
  s.lit_flash (h.flash n)

theorem width (h : s.Silk f c r p F) (e : s.Range r) : UniformZ (2*r) F :=
  h.toFine.width e (fun _ => h.lit)

theorem atPoint (h : s.Silk f c r p F) (e : s.Range r) (x) : HolAt F x :=
  (h.width e).holAt x

theorem quiet (h : s.Silk f c r p F) (d : ¬ s.Fits c q) : NearZ q {x | F x = 0} :=
  ⟨s.hold, fun _ g => by_contra fun n => d (s.fits_near (h.fits n) (High.sub_symm g))⟩

theorem wider (h : s.Silk f c r p F) (e : r ≤ r') : s.Silk f c r' p F where
  toFine := h.toFine.mono e
  price := h.price
  jumps := h.jumps
  fits := h.fits

theorem pay (h : s.Silk f c r p F) (e : p' ≤ p) : s.Silk f c r p' F :=
  ⟨h.toFine, h.price.mono e, h.jumps, h.fits⟩

theorem fixFlag (h : s.Silk f c r p F) (g : s.Jumps F) : s.Silk true c r p F :=
  ⟨h.toFine, h.price, fun _ => g, h.fits⟩

theorem add (h : s.Silk f c r p F) (g : s.Silk f c r p G) :
    s.Silk f c r p (fun q => F q + G q) where
  lifts := h.lifts.add g.lifts
  hol q l := (h.hol q l).add (g.hol q l)
  price := h.price.add g.price
  jumps := fun e _ _ _ _ j _ _ l => congrArg₂ (· + ·) (h.jumps e j l) (g.jumps e j l)
  fits {q} n := by
    by_cases e : F q = 0
    · exact g.fits (by rwa [e, zero_add] at n)
    · exact h.fits e

theorem zero : s.Silk f c r p (fun _ => (0 : A)) where
  lifts := LiftsOn.const _
  hol _ _ := Hol.const _
  price _ := Price.zero
  jumps := fun _ _ _ _ _ _ _ _ _ => rfl
  fits n := (n rfl).elim

theorem neg (h : s.Silk f c r p F) : s.Silk f c r p (fun q => -F q) where
  lifts := h.lifts.neg
  hol q l := (h.hol q l).neg
  price := h.price.neg
  jumps := fun e _ _ _ _ j _ _ l => congrArg Neg.neg (h.jumps e j l)
  fits n := h.fits (neg_ne_zero.mp n)

theorem sum {ι : Type} (S : Finset ι) {F : ι → Q → A}
    (h : ∀ i, s.Silk f c r p (F i)) :
    s.Silk f c r p (fun q => ∑ i ∈ S, F i q) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i S n ih =>
    simp_rw [Finset.sum_insert n]
    exact (h i).add ih

theorem smul {g : Q → K} (h : s.Silk f c r p g) (k : s.Silk f' c' r p' F) :
    s.Silk (f && f') (c || c') r (p+p') (fun q => g q • F q) where
  lifts := h.lifts.smul k.lifts
  hol q l := (h.hol q l).smul (k.hol q l)
  price q := (h.price q).smul (k.price q)
  jumps := fun e _ _ _ _ j _ _ l =>
    have ⟨a, b⟩ := Bool.and_eq_true_iff.mp e
    congrArg₂ (· • ·) (h.jumps a j l) (k.jumps b j l)
  fits {q} n := by
    have x : g q ≠ 0 := fun z => n (by rw [z, zero_smul])
    have y : F q ≠ 0 := fun z => n (by rw [z, smul_zero])
    exact ⟨h.strong x, fun e => (Bool.or_eq_true_iff.mp e).elim (h.fits x).2 (k.fits y).2⟩

variable {u v : Q → K4} {M N : Q → RM}

theorem vec (h : ∀ i, s.Silk f c r p (fun q => u q i)) : s.Silk f c r p u where
  lifts := LiftsOn.pi (fun i => (h i).lifts)
  hol q l _ a b i := (h i).hol q l a b
  price q i := (h i).price q
  jumps := fun e _ _ _ _ j _ _ l => funext fun i => (h i).jumps e j l
  fits n := by_contra fun g => n (funext fun i => by_contra fun k => g ((h i).fits k))

theorem component (h : s.Silk f c r p u) (i) :
    s.Silk f c r p (fun q => u q i) where
  lifts := h.lifts.apply i
  hol q l := (h.hol q l).apply i
  price q := h.price q i
  jumps := fun e _ _ _ _ j _ _ l => congrFun (h.jumps e j l) i
  fits n := h.fits (fun k => n (congrFun k i))

theorem mat (h : ∀ i j, s.Silk f c r p (fun q => M q i j)) : s.Silk f c r p M where
  lifts := LiftsOn.matrix (fun i j => (h i j).lifts)
  hol q l _ a b i j := (h i j).hol q l a b
  price q i j := (h i j).price q
  jumps := fun e _ _ _ _ a _ _ l => Matrix.ext fun i j => (h i j).jumps e a l
  fits n := by_contra fun g => n (Matrix.ext fun i j => by_contra fun k => g ((h i j).fits k))

theorem entry (h : s.Silk f c r p M) (i j) :
    s.Silk f c r p (fun q => M q i j) where
  lifts := h.lifts.entry i j
  hol q l _ a b := h.hol q l a b i j
  price q := h.price q i j
  jumps := fun e _ _ _ _ a _ _ l => Matrix.ext_iff.mpr (h.jumps e a l) i j
  fits n := h.fits (fun k => n (Matrix.ext_iff.mpr k i j))

theorem dot (h : s.Silk f c r p u) (g : s.Silk f' c' r p' v) :
    s.Silk (f && f') (c || c') r (p+p') (fun q => u q ⬝ᵥ v q) :=
  sum Finset.univ fun i => (h.component i).smul (g.component i)

theorem transpose (h : s.Silk f c r p M) : s.Silk f c r p (fun q => (M q)ᵀ) :=
  mat fun i j => h.entry j i

theorem mv (h : s.Silk f c r p M) (g : s.Silk f' c' r p' v) :
    s.Silk (f && f') (c || c') r (p+p') (fun q => M q *ᵥ v q) :=
  vec fun i => sum Finset.univ fun j => (h.entry i j).smul (g.component j)

theorem mm (h : s.Silk f c r p M) (g : s.Silk f' c' r p' N) :
    s.Silk (f && f') (c || c') r (p+p') (fun q => M q * N q) :=
  mat fun i j => sum Finset.univ fun k => (h.entry i k).smul (g.entry k j)

end Silk

/-! ## Coordinates

Use vector coordinates `K4` for manipulations of fields, and of
their local identities, holding the spectator fixed. `row` forms a
function of these coordinates.
-/

def splitQ : K4 →ₗ[K] Coord K where
  toFun x := (fun i => x i.castSucc, x 3)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_unit (i) : splitQ (e₄ i) = Wing.unit i := by
  refine Prod.ext (funext (fun j => Pi.single_apply ..)) (Pi.single_apply ..)

theorem split_e : splitQ (e₄ 3) = (0, 1) := (split_unit 3).trans unit3

def pairQ : Coord K →ₗ[K] K4 where
  toFun x := Fin.snoc x.1 x.2
  map_add' x y := by
    funext i
    cases i using Fin.lastCases
    · rfl
    · simp
  map_smul' a x := by
    funext i
    cases i using Fin.lastCases
    · rfl
    · simp

theorem pair_cast (x) (i : Fin 3) : pairQ x i.castSucc = x.1 i := by
  simp [pairQ]

theorem split_pair (x) : splitQ (pairQ x) = x :=
  Prod.ext (funext (pair_cast x)) rfl

theorem pair_split (x) : pairQ (splitQ x) = x := by
  funext i
  cases i using Fin.lastCases
  · rfl
  · rw [pair_cast]; rfl

theorem split_price {x} (h : Price p x) : Price p (splitQ x) :=
  ⟨fun _ => h _, h _⟩

theorem split_high {x y} (h : High p (x-y)) : High p (splitQ x - splitQ y) := by
  obtain ⟨t, a, b⟩ := h
  rw [← map_sub]
  exact ⟨t, a, split_price b⟩

theorem pair_price {x} (h : Price p x) : Price p (pairQ x) := by
  intro i
  cases i using Fin.lastCases with
  | last => exact h.snd
  | cast j =>
    rw [pair_cast]
    exact h.fst _

abbrev atRow (v : K) (x : K4) : Q := (v, splitQ x)
abbrev row (F : Q → A) (v : K) (x : K4) := F (atRow v x)
abbrev tangent (x : K4) := atRow 0 x

theorem at_pair (q) : atRow q.1 (pairQ q.2) = q :=
  Prod.ext rfl (split_pair _)

variable {v v' t z : K} {x y : K4}

theorem at_near (d : High p (y-x)) : High p (atRow v y - atRow v x) :=
  (highSelf _).pair (split_high d)

theorem at_hol (v) {U} : Hol (atRow v) U := (Hol.const _).pair (Hol.id.linear splitQ)

theorem at_holAt (v x) : HolAt (atRow v) x :=
  (HolAt.const v).pair (HolAt.id.linear splitQ)

theorem row_at (h : HolAt F (atRow v x)) : HolAt (row F v) x :=
  h.comp (at_holAt v x)

theorem at_line (v x) (t : K) (w) :
    atRow v (x + t • w) = atRow v x + t • tangent w := by
  refine Prod.ext ?_ ?_
  · change v = v + t • (0 : K)
    rw [smul_zero, add_zero]
  · change splitQ _ = _
    rw [map_add, map_smul]; rfl

/-! ## Differentiation -/

def D (i) (F : Q → A) (q) := difZ F q (tangent (e₄ i))

theorem D_row (F : Q → A) (v x i) :
    D i F (atRow v x) = difZ (row F v) x (e₄ i) :=
  difZ_congr_line (Filter.Eventually.of_forall fun _ => congrArg F (at_line ..).symm)

theorem tangent_price (i) : Price 0 (tangent (e₄ i)) :=
  ⟨Price.zero, split_price (unit_price i)⟩

variable {a a' : Coord K}

theorem D_match {F G : Q → A} (r)
    (h : ∀ u : Coord K, High r u → F (v', a'+u) = G (v, a+u)) (i) :
    D i F (v', a') = D i G (v, a) := by
  refine difZ_congr_line ⟨r, ?_⟩
  intro k d
  change High r (k-0) at d
  rw [sub_zero] at d
  change F (v'+k • 0, a'+k • _) = G (v+k • 0, a+k • _)
  rw [smul_zero, add_zero, add_zero]
  exact h _ ((d.smul_price (split_price (unit_price i))).mono (by karith))

namespace Silk
variable {s}

private theorem shift_eq (h : s.Silk true c r p F) (j : s.e.group.Jump v v' t z)
    (l : Latch (s.f v) (s.f v') (Iso.az t z) a a') {u} (d : High s.P u) :
    F (v', a'+u) = F (v, a+u) := by
  by_cases b : F (v', a'+u) = 0 ∧ F (v, a+u) = 0
  · rw [b.1, b.2]
  · exact h.jumps rfl j ((s.latch j).slide l d
      ((not_and_or.mp b).symm.imp (fun n => h.flash n) (fun n => h.flash n)))

private theorem D_jumps (h : s.Silk true c r p F) (i) : s.Jumps (D i F) := by
  intro v v' t z j a a' l
  exact D_match s.P (fun _ d => h.shift_eq j l d) i

theorem dif (h : s.Silk f c r p F) (e : s.Range r) (i) :
    s.Silk f c r (p-2*r) (D i F) where
  lifts := (derivative_width (h.width e) _).lifts
  hol q l := (h.hol q l).hol_difZ_const (s.pocket_wide e l) _
  price := ((h.width e).price_difZ h.price (tangent_price i)).mono (by karith)
  jumps g := by subst f; exact h.D_jumps i
  fits n := by
    by_contra g
    exact n ((difZ_congr (g := fun _ => 0) (h.quiet g) _).trans (difZ_const ..))

end Silk

/-! ## Primitive along the ruling -/

abbrev extend (F : Q → A) (p : Ribbon.Pos) := F (flat p)
abbrev embed (q : Q) : Ribbon.Pos := (q.1, 0, q.2)

def thread (F : Q → A) (l : L) (t : K) := F (point l t)
def start := -(Ribbon.far s.b)
def primitive (F : Q → A) (q : Q) :=
  integralZ (boxZ s.start q.2.2) (thread F (launch q))

def hem (F : Q → A) (q : Q) := s.cut q • s.primitive F q

theorem thread_lifts (h : Lifts F) (l) : Lifts (thread F l) :=
  h.comp ((LiftsOn.const _).pair ((LiftsOn.const _).pair LiftsOn.id)) (fun _ _ => trivial)

theorem primitive_D (h : Lifts F) (q) : D 3 (s.primitive F) q = F q := by
  have g := hasDifZ_primitive (a := s.start) (b := q.2.2) (thread_lifts h (launch q))
    (Set.subset_univ _) ⟨0, Set.subset_univ _⟩
  refine (difZ_congr_line ?_).trans g.difZ
  refine Filter.Eventually.of_forall fun t => ?_
  have e : q + t • tangent (e₄ 3) = point (launch q) (q.2.2 + t • 1) := by
    ext <;> simp [tangent, atRow, split_e]
  rw [e]; rfl

theorem hem_D (h : Lifts F) (b : s.Clear q) : D 3 (s.hem F) q = F q := by
  refine (difZ_congr ⟨s.hold, ?_⟩ _).trans (s.primitive_D h q)
  intro y d
  change s.hem F y = _
  rw [hem, b y d, one_smul]

theorem probe_embed {γ : K → Q} (a : Arc γ) (h : Set.MapsTo γ delta (s.pocket r q)) :
    Ribbon.Probe s.f r s.u (fun t => embed (γ t)) where
  arc := a.fst.pair ((Arc.const _).pair a.snd)
  v _ d := (h d).2.fst.sub_trans (h zero_mem_delta).2.fst.sub_symm
  lam _ _ := highSelf _
  a _ d := (h d).1.snd.sub_trans (h zero_mem_delta).1.snd.sub_symm
  x _ d := (h d).2.snd.sub_trans (h zero_mem_delta).2.snd.sub_symm

namespace Silk
variable {s}

theorem hol_any (h : s.Silk f c r p F) (e : s.Range r) (q) : Hol F (s.pocket r q) := by
  by_cases l : s.Lit q
  · exact h.hol q l
  refine (Hol.const 0).congr (fun y d => Eq.symm (by_contra fun n => l ?_))
  exact s.pocket_lit e (h.lit n) ⟨d.1.sub_symm, d.2.sub_symm⟩

theorem woven (h : s.Silk f c r p F) (e : s.Range r) :
    Ribbon.Woven s.f r s.u (extend F) where
  lifts := h.lifts.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (fun _ _ => trivial)
  arc γ g := (h.hol_any e (flat (γ 0))) (g.arc.fst.pair g.arc.snd.snd)
    (fun _ d => s.flat_pocket e (g.near d))

private theorem jumps_primitive (h : s.Silk true c r p F) : s.Jumps (s.primitive F) := by
  intro v v' t z j a a' l
  rw [primitive, primitive]
  dsimp only
  rw [((s.latch j).patch l).ruling]
  refine integralZ_congr fun y _ => ?_
  change F (v', a'.1, y) = F (v, a.1, y)
  by_cases b : F (v, a.1, y) = 0 ∧ F (v', a'.1, y) = 0
  · rw [b.1, b.2]
  · exact h.jumps rfl j ((s.latch j).along l
      ((not_and_or.mp b).imp (fun n => h.flash n) (fun n => h.flash n)))

private theorem price_primitive (h : s.Silk f c r p F) (l : s.Lit q) :
    Price (-2*s.b+p) (s.primitive F q) := by
  refine price_integralZ_finite ?_ ((thread_lifts h.lifts _).mono (Set.subset_univ _))
    (fun _ _ => h.price _)
  rw [boxZ_mass_k]
  exact (((s.rich _).aperture.extent l).mono (by karith [s.b_pos])).sub (Price.mon _).neg

private theorem firm_primitive (h : s.Silk f true r p F) (n : s.primitive F q ≠ 0) :
    s.Firm q := by
  by_contra g
  have k : thread F (launch q) = fun _ => 0 :=
    funext fun _ => by_contra fun n => g ((h.fits n).2 rfl)
  exact n (by rw [primitive, k, integralZ_zero])

end Silk

def Band (r : ℝ) := s.R ≤ r ∧ r ≤ 2*s.R

namespace Band
variable {s}

theorem range (e : s.Band r) : s.Range r :=
  ⟨by karith [s.wide, e.1], by karith [s.wide, e.2]⟩

theorem eight (e : s.Band r) : 8*s.b ≤ r := by karith [s.wide, e.1]

theorem lit (e : s.Band r) : s.litFee ≤ r/2 := by unfold litFee; karith [s.wide, e.1]

end Band

namespace Silk
variable {s}

private theorem fine_primitive (h : s.Silk f c r p F) (e : s.Band r)
    (e' : s.Band r') (fee : r + 3*s.g.η ≤ r') :
    s.Fine r' (s.primitive F) := by
  have b := ((s.ok.sharp s.w).bounds e.eight (h.woven e.range)
    (fun _ n => h.lit n)).1
  have g : s.primitive F = fun q => Ribbon.lower s.b (extend F) (embed q) := rfl
  rw [g]
  have l : Lifts embed := LiftsOn.id.fst.pair ((LiftsOn.const _).pair LiftsOn.id.snd)
  refine ⟨b.lifts.comp l (fun _ _ => trivial), ?_⟩
  intro q k γ a d
  refine b.arc ⟨s.probe_embed (q := q) a ?_, 0, zero_mem_delta, s.pocket_lit e'.range k (d zero_mem_delta)⟩
  exact fun _ t => ⟨(d t).1.mono (by karith [fee]), (d t).2.mono fee⟩

theorem stitch (h : s.Silk f c r p F) (e : s.Band r)
    (e' : s.Band r') (fee : r + 3*s.g.η ≤ r') :
    s.Silk f c r' (p-2*s.b) (s.hem F) := by
  have u := h.fine_primitive e e' fee
  have k := s.fine_of_width s.cut_ok.toUniformZ e'.lit
  refine ⟨⟨k.lifts.smul u.lifts, fun q l => (k.hol q l).smul (u.hol q l)⟩, ?_, ?_, ?_⟩
  · intro q
    by_cases n : s.cut q = 0
    · rw [hem, n, zero_smul]; exact Price.zero
    · exact ((s.cut_ok.price _).smul
        (h.price_primitive (s.strong_lit (s.cut_strong n)))).mono (by karith)
  · intro d v v' t z j a a' l
    subst f
    rw [hem, hem, s.cut_jump j l, h.jumps_primitive j l]
  · intro q n
    refine ⟨s.cut_strong (fun g => n (by rw [hem, g, zero_smul])), ?_⟩
    intro d
    subst c
    exact h.firm_primitive (fun g => n (by rw [hem, g, smul_zero]))

end Silk

/-! ## Applying the cutoff -/

def trim (F : Q → A) (q) := s.cut q • F q

theorem trim_clear (g : s.Clear q) (F : Q → A) : s.trim F q = F q := by
  rw [trim, s.clear_cut g, one_smul]

theorem trim_cut (n : s.trim F q ≠ 0) : s.cut q ≠ 0 :=
  fun k => n (by rw [trim, k, zero_smul])

theorem trim_on (n : s.trim F q ≠ 0) : F q ≠ 0 :=
  fun k => n (by rw [trim, k, smul_zero])

theorem trim_lifts (g : Lifts F) : Lifts (s.trim F) := s.cut_ok.lifts.smul g

theorem trim_silk (e : s.Band r) (g : Lifts (s.trim F))
    (w : ∀ q, s.Lit q → Hol F (s.pocket r q))
    (k : ∀ q, s.Lit q → Price p (F q)) :
    s.Silk false false r p (s.trim F) where
  lifts := g
  hol q l := ((s.fine_of_width s.cut_ok.toUniformZ e.lit).hol q l).smul (w q l)
  price q := by
    by_cases n : s.trim F q = 0
    · rw [n]; exact Price.zero
    have l : s.Lit q := s.lit_flash (s.cut_flash (s.trim_cut n))
    exact ((s.cut_ok.price _).smul (k q l)).mono (by karith)
  jumps e := by cases e
  fits n := ⟨s.cut_strong (s.trim_cut n), by intro h; cases h⟩

theorem stock (e : s.Band r) (w : UniformZ s.b F) (k : ∀ q, s.Lit q → Price p (F q)) :
    s.Silk false false r p (s.trim F) :=
  s.trim_silk e (s.trim_lifts w.lifts)
    (s.fine_of_width w (by karith [e.eight, s.b_pos])).hol k

/-! ## Frames and their volume factors -/

structure Frame (M : Q → RM) : Prop extends UniformZ s.b M where
  price (q : Q) : s.Lit q → Price (-s.B) (M q)
  regular (q : Q) : s.Lit q → (M q).det ≠ 0
  inverse (q : Q) : s.Lit q → Price (-s.B) (M q)⁻¹

namespace Frame
variable {s} {M : Q → RM}

private theorem det_price_aux {N : RM} (k : Price p N) : Price (4*p) N.det := by
  simpa using k.detZ

theorem det_price (h : s.Frame M) (l : s.Lit q) :
    Price (-(4*s.B)) (M q).det :=
  (det_price_aux (h.price _ l)).mono (by karith)

theorem det_inv_price (h : s.Frame M) (l : s.Lit q) :
    Price (-(4*s.B)) (M q).det⁻¹ :=
  by simpa using (det_price_aux (h.inverse _ l)).mono (show -(4*s.B) ≤ _ by karith)

theorem det_low (h : s.Frame M) (l : s.Lit q) : Low (4*s.B) (M q).det := by
  intro d
  have k := (h.det_inv_price l).mul_high d
  rw [inv_mul_cancel₀ (h.regular _ l), neg_add_cancel] at k
  exact ExactPrice.one.low k

private theorem det_reg (h : s.Frame M) : UniformZ s.b (fun q => (M q).det) :=
  ⟨h.lifts.post Hol.id.detZ.lifts_univ, fun q => (h.hol q).detZ⟩

private theorem hol_det_inv (h : s.Frame M) (e : s.Band r) (q) (l : s.Lit q) :
    Hol (fun q => (M q).det⁻¹) (s.pocket r q) := by
  obtain ⟨t, k⟩ := exists_exact (h.regular _ l)
  have bound : t ≤ 4*s.B := le_of_not_gt (fun g => h.det_low l (k.price.high g))
  have w := h.det_reg.hol q
  have b : s.b ≤ r/2 := by karith [e.eight, s.b_pos]
  refine (w.mono (fun _ d => d.1.mono b)).inv (p := t) ?_
  intro y d
  have g := w.high_sub_disc (fun _ d => h.det_price (s.light_stays l d))
    mem_disc_self (d.1.mono b) d.1.sub_symm
  simpa only [sub_sub_cancel] using k.sub (g.mono (by karith [bound, s.wide, e.1]))

private theorem lift_inv (h : s.Frame M) :
    Lifts (s.trim (fun q => (M q).det⁻¹)) := by
  let δ := mon (5*s.B)
  have pos : 0 < δ := mon_pos _
  have f := h.det_reg.lifts
  have u : Lifts (fun q => clipInv δ (M q).det) := by
    unfold clipInv
    simp only [sq]
    exact f.div ((f.mul f).max (LiftsOn.const _)) (fun _ _ =>
      (lt_of_lt_of_le (mul_pos pos pos) (le_max_right _ _)).ne')
  refine (s.trim_lifts u).congr ?_
  intro q _
  unfold trim
  by_cases n : s.cut q = 0
  · rw [n, zero_smul, zero_smul]
  · have d : High (4*s.B) δ := (Price.mon _).high (by karith [s.B_pos])
    have l := s.lit_flash (s.cut_flash n)
    dsimp only
    rw [clipInv_of_le (d.abs_lt (h.det_low l)).le]

theorem trim (h : s.Frame M) (e : s.Band r) :
    s.Silk false false r (-s.B) (s.trim M) :=
  s.stock e h.toUniformZ h.price

theorem det (h : s.Frame M) (e : s.Band r) :
    s.Silk false false r (-(4*s.B)) (s.trim (fun q => (M q).det)) :=
  s.stock e h.det_reg (fun _ => h.det_price)

theorem detInv (h : s.Frame M) (e : s.Band r) :
    s.Silk false false r (-(4*s.B)) (s.trim (fun q => (M q).det⁻¹)) :=
  s.trim_silk e h.lift_inv (h.hol_det_inv e) (fun _ => h.det_inv_price)

theorem inv (h : s.Frame M) (e : s.Band r) :
    s.Silk false false r (-s.B) (s.trim (fun q => (M q)⁻¹)) := by
  refine s.trim_silk e ?_ ?_ h.inverse
  · refine (h.lift_inv.smul (h.lifts.post Hol.id.adjugateZ.lifts_univ)).congr ?_
    intro q _
    dsimp only [Station.trim]
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_assoc]
  · intro q l
    refine Hol.matrix_inv_of_holZ ?_ (h.hol_det_inv e q l)
    exact (s.fine_of_width h.toUniformZ (by karith [e.eight, s.b_pos])).hol q l

end Frame

/-! ## Two Jacobians

`J` is for the fixed-offset chart; `LJ` is for the leaf, varying
offset with the pose. Both use vector patch coordinates
(with the ruling coordinate last).
-/

abbrev LJ (q : Q) := (s.f q.1).jac s.z q.2

theorem posed (l : s.Lit q) : (s.f q.1).Posed s.g (s.nom q.1) s.z q.2 :=
  (s.rich _).posed s.z_band l

theorem LJ_frame : s.Frame s.LJ where
  toUniformZ := s.freeze (mild_spec.prodLeft.pre_strip s.b_pos.le s.varies.jac) s.z
  price _ l := (s.posed l).jac.mono (by karith [s.coarse])
  regular _ l := (s.posed l).jac_low.ne_zero
  inverse _ l := (s.posed l).jac_inv.mono (by karith [s.coarse])

abbrev scene (q : Q) := (s.Y q).2

def J (q : Q) : RM := Matrix.of fun i j => D j s.scene q i

theorem scene_width : UniformZ s.b s.scene := s.Y_width.snd

theorem J_col (q j) : (s.J q).col j = D j s.scene q := rfl

theorem J_width : UniformZ s.b s.J := by
  have w (j) : UniformZ s.b (D j s.scene) := derivative_width s.scene_width _
  exact ⟨LiftsOn.matrix (fun i j => (w j).lifts.apply i),
    fun q _ a d i j => (w j).hol q a d i⟩

private theorem oscillation {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {F : X → A} {x} (h : Hol F (disc r x))
    (k : ∀ y ∈ disc r x, Price p (F y - F x)) {w} (b : Price 0 w) :
    Price (p-r) (difZ F x w) := by
  have m := (h.sub (Hol.const (F x))).price_difZ_disc k mem_disc_self b
  have t := h.atZ ⟨_, Set.Subset.rfl⟩
  rwa [t.difZ_sub (HolAt.const _), difZ_const, sub_zero, add_zero] at m

theorem J_price (l : s.Lit q) : Price (-s.B) (s.J q) := by
  intro i j
  have k (y) (d : y ∈ disc s.b q) := (s.Y_high l le_rfl d).snd.price
  exact ((oscillation (s.scene_width.hol q) k (tangent_price j)).mono
    (show -s.B ≤ _ by karith [s.coarse])) i

abbrev map (v) := row s.scene v

theorem map_at (v x) : HolAt (s.map v) x := row_at (s.scene_width.holAt _)

theorem map_dif (v x w) : difZ (s.map v) x w = s.J (atRow v x) *ᵥ w := by
  let m := (s.map_at v x).difZLinear
  have e : s.J (atRow v x) = LinearMap.toMatrix' m := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (D_row s.scene v x j) i
  rw [e, LinearMap.toMatrix'_mulVec]; rfl

variable {j : Branch}

private theorem section_J (g : s.Sees j (v, x)) :
    (s.J (s.pull j (v, x))).det ≠ 0 ∧ Price (-s.B) (s.J (s.pull j (v, x)))⁻¹ := by
  let F (y) := pairQ (s.pull j (v, y)).2
  have k (y) : atRow v (F y) = s.pull j (v, y) := at_pair (s.pull j (v, y))
  have h : Hol F (disc (2*s.b) x) :=
    ((s.pull_hol g le_rfl).comp ((Hol.const _).pair Hol.id)
      (fun _ d => (highSelf _).pair d)).snd.linear _
  have eq : (fun y => s.map v (F y)) =ᶠ[nhdsZ x] (fun y => y) :=
    ⟨s.b, fun y d => by
      have m := s.sees_disc (x' := (v, y)) g ((highSelf _).pair d)
      change s.scene (atRow v (F y)) = y
      rw [k]
      exact congrArg Prod.snd (s.sees_inverse m).2⟩
  have t : HolAt F x := h.atZ ⟨_, Set.Subset.rfl⟩
  let N := LinearMap.toMatrix' t.difZLinear
  have inv : s.J (s.pull j (v, x)) * N = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, t.difZLinear_apply,
      ← k, ← s.map_dif, ← (s.map_at _ _).difZ_comp t, difZ_congr eq, difZ_id, Matrix.one_mulVec]
  refine ⟨Matrix.det_ne_zero_of_right_inverse inv, ?_⟩
  rw [Matrix.inv_eq_right_inv inv]
  have oscill (y) (d : y ∈ disc (2*s.b) x) : Price (2*s.b - s.b) (F y - F x) := by
    unfold F
    rw [← map_sub]
    exact pair_price (s.pull_high (x' := (v, y)) g le_rfl ((highSelf _).pair d)).snd.price
  intro i j
  unfold N
  rw [LinearMap.toMatrix'_apply]
  exact ((oscillation h oscill (unit_price j)).mono
    (show -s.B ≤ _ by karith [s.coarse])) i

private theorem J_mate (m : (s.f v).Mate a a') : s.J (v, a) = s.J (v, a') := by
  have near (u : Coord K) (d : High s.b u) :
      s.scene (v, a+u) = s.scene (v, a'+u) :=
    ((s.rich v).twins (((s.rich v).twins m).mate_shift d)).hit
      (show IntK (s.z-s.z) by rw [sub_self]; exact IntK.zero)
  exact Matrix.ext fun i j => congrFun (D_match s.b near j) i

private theorem J_good (l : s.Lit q) : (s.J q).det ≠ 0 ∧ Price (-s.B) (s.J q)⁻¹ := by
  obtain ⟨j, g⟩ := s.sees (s.Y_bright l)
  have ⟨m, k⟩ := s.sees_inverse g
  have e : s.J q = s.J (s.pull j (s.Y q)) :=
    s.J_mate (v := q.1) (a := q.2) (a' := (s.pull j (s.Y q)).2)
      (s.Y_mate l m (congrArg Prod.snd k.symm))
  rw [e]
  exact s.section_J (x := s.scene q) (v := q.1) g

theorem J_frame : s.Frame s.J :=
  ⟨s.J_width, fun _ => s.J_price, fun _ l => (s.J_good l).1, fun _ l => (s.J_good l).2⟩

/-! ## Angle gradient -/

abbrev phase (q : Q) := s.theta (launch q)
def grad (q : Q) : K4 := fun i => D i s.phase q

theorem phase_width : UniformZ s.b s.phase :=
  s.theta_width.comp (UniformZ.id.fst.pair UniformZ.id.snd.fst) (fun _ _ => launch_high)

theorem grad_width : UniformZ s.b s.grad :=
  UniformZ.pi fun _ => derivative_width s.phase_width _

theorem grad_price (l : s.Lit q) : Price (-(2*s.P)) (s.grad q) := by
  intro i
  have k (y) (d : y ∈ disc s.b q) := (s.motion l le_rfl d).2.2.price
  exact (oscillation (s.phase_width.hol q) k (tangent_price i)).mono (by karith [s.wide])

theorem grad_eq (q i) :
    s.grad q i = difZ (s.f q.1).theta q.2.1 (Wing.unit i).1 := by
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  change (s.f (q.1 + t • 0)).theta (q.2.1 + t • (splitQ (e₄ i)).1) = _
  rw [smul_zero, add_zero, split_unit]

theorem grad_last (q) : s.grad q 3 = 0 := by
  rw [s.grad_eq, unit3]
  exact difZ_dir_zero ..

theorem grad_jumps : s.Jumps s.grad := by
  intro v v' t z j a a' l
  let k := s.phase (v', a') - s.phase (v, a)
  have g (u : Coord K) (d : High s.P u) :
      s.phase (v', a'+u) = s.phase (v, a+u) + k := by
    have b := ((s.latch j).paired l).theta_shift d.fst
    change s.phase (v', a'+u) - s.phase (v', a') = s.phase (v, a+u) - s.phase (v, a) at b
    unfold k
    karith [b]
  funext i
  refine (D_match (G := fun x => s.phase x + k) s.P g i).trans ?_
  rw [D, (s.phase_width.holAt _).difZ_add (HolAt.const k), difZ_const, add_zero]
  rfl

theorem grad_silk (e : s.Band r) :
    s.Silk true false r (-(2*s.P)) (s.trim s.grad) := by
  refine (s.stock e s.grad_width (fun _ => s.grad_price)).fixFlag ?_
  intro v v' t z j a a' l
  rw [trim, trim, s.cut_jump j l, s.grad_jumps j l]

/-! ## Frame action -/

theorem az_det (t z) : (Iso.az t z).m.det = 1 := by
  have e := congrArg Matrix.det (Iso.az t (z/2)).orth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, Iso.m_az] at e
  rw [Iso.m_az, show z = z/2 + z/2 by karith, Iso.azMat_add, Matrix.det_mul, e]

def Carried (M : Q → RM) :=
  ∀ ⦃v v' t z⦄, s.e.group.Jump v v' t z →
    ∀ ⦃a a'⦄, Latch (s.f v) (s.f v') (Iso.az t z) a a' →
      M (v', a') = (Iso.az t z).m * M (v, a)

namespace Carried
variable {s} {M : Q → RM}

theorem trim (h : s.Carried M) : s.Carried (s.trim M) := by
  intro v v' t z j a a' l
  rw [Station.trim, Station.trim, s.cut_jump j l, h j l, Matrix.mul_smul]

theorem det (h : s.Carried M) : s.Jumps (fun q => (M q).det) := by
  intro v v' t z j a a' l
  dsimp only
  rw [h j l, Matrix.det_mul, az_det, one_mul]

theorem inv (h : s.Carried M) (j : s.e.group.Jump v v' t z)
    (l : Latch (s.f v) (s.f v') (Iso.az t z) a a') :
    (M (v', a'))⁻¹ = (M (v, a))⁻¹ * (Iso.az t z).mᵀ := by
  rw [h j l, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv (Iso.az t z).orth]

end Carried

theorem scene_jump (j : s.e.group.Jump v v' t z)
    (l : Latch (s.f v) (s.f v') (Iso.az t z) a a') :
    s.scene (v', a') = (Iso.az t z).pos (s.scene (v, a)) :=
  ((s.latch j).patch l).hit _

theorem J_carried : s.Carried s.J := by
  intro v v' t z j a a' l
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
    J_col, J_col]
  refine (D_match (G := fun x => (Iso.az t z).pos (s.scene x)) s.P
    (fun u d => (((s.latch j).paired l).halo d).hit s.z) i).trans ?_
  rw [D, (pos_at ..).difZ_comp (s.scene_width.holAt _), pos_dif]
  rfl

abbrev direction (v) := (s.f v).direction
abbrev tap (v) (x : K × Coord K) := (s.f v).hit x.1 x.2

theorem direction_jump (j : s.e.group.Jump v v' t z)
    (l : Latch (s.f v) (s.f v') (Iso.az t z) a a') (i) :
    s.direction v' a' i = s.direction v a i := by
  have g (v a) : s.direction v a i = (s.grad (v, a) i, Wing.unit i) := by rw [s.grad_eq]; rfl
  rw [g, g, s.grad_jumps j l]

theorem tap_at (v x) : HolAt (s.tap v) x := (s.rich v).smooth.hit.holAt _

theorem LJ_carried : s.Carried s.LJ := by
  intro v v' t z j a a' l
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  change difZ (s.tap v') (s.z, a') (s.direction v' a' i) =
    (Iso.az t z).m *ᵥ difZ (s.tap v) (s.z, a) (s.direction v a i)
  rw [s.direction_jump j l]
  have g := (pos_at (Iso.az t z) _).difZ_comp (s.tap_at v (s.z, a)) (s.direction v a i)
  rw [pos_dif] at g
  refine (difZ_congr_line ⟨s.P, ?_⟩).trans g
  intro k d
  change High s.P (k-0) at d
  rw [sub_zero] at d
  have e : High s.P (k • Wing.unit i) := by
    rw [← split_unit]
    exact (d.smul_price (split_price (unit_price i))).mono (by karith)
  exact (((s.latch j).paired l).halo e).hit _

/-! ## Ambient fields and change-of-frame multiplication -/

/-- Ambient-frame rotation rule for a rank two tensor. -/
def Turns (F : Q → RM) :=
  ∀ ⦃v v' t z⦄, s.e.group.Jump v v' t z →
    ∀ ⦃a a'⦄, Latch (s.f v) (s.f v') (Iso.az t z) a a' →
      F (v', a') = (Iso.az t z).m * F (v, a) * (Iso.az t z).mᵀ

theorem Turns.trim {s : Station} {F} (h : s.Turns F) : s.Turns (s.trim F) := by
  intro v v' t z j a a' l
  rw [Station.trim, Station.trim, h j l, s.cut_jump j l, Matrix.mul_smul, Matrix.smul_mul]

theorem Turns.inv {s : Station} {F} (h : s.Turns F) : s.Turns (fun q => (F q)⁻¹) := by
  intro v v' t z j a a' l
  dsimp only
  rw [h j l, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv (Iso.az t z).orth',
    Matrix.inv_eq_left_inv (Iso.az t z).orth, mul_assoc]

theorem turns_reach {F : Z → RM} (h : Film.Turns s.e.group (Function.curry F)) :
    s.Turns (fun q => F (s.Y q)) := by
  intro v v' t z j a a' l
  change F (v', s.scene _) = _
  rw [s.scene_jump j l]
  exact h j _

namespace Carried
variable {s} {M N : Q → RM}

theorem dot (h : s.Carried M) (g : s.Carried N) :
    s.Jumps (fun q => (M q)ᵀ * N q) := by
  intro v v' t z j a a' l
  dsimp only
  rw [h j l, g j l, Matrix.transpose_mul, mul_assoc,
    ← mul_assoc _ (Iso.az t z).m, (Iso.az t z).orth, one_mul]

theorem acted (h : s.Carried M) (g : s.Turns N) :
    s.Carried (fun q => N q * M q) := by
  intro v v' t z j a a' l
  dsimp only
  rw [h j l, g j l, mul_assoc, ← mul_assoc _ (Iso.az t z).m, (Iso.az t z).orth, one_mul, mul_assoc]

theorem sandwich (h : s.Carried M) (g : s.Turns N) :
    s.Jumps (fun q => (M q)ᵀ * N q * M q) := by
  simp only [mul_assoc]
  exact h.dot (h.acted g)

/-- A cutoff times the reciprocal frame, transposed. -/
theorem reciprocal (h : s.Carried M) :
    s.Carried (fun q => (s.trim (fun p => (M p)⁻¹) q)ᵀ) := by
  intro v v' t z j a a' l
  dsimp only [Station.trim]
  rw [h.inv j l, s.cut_jump j l, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_smul]

abbrev invTrim (s : Station) (M : Q → RM) := s.trim (fun p => (M p)⁻¹)

theorem sandwich_inv (h : s.Carried M) (g : s.Turns N) :
    s.Jumps (fun q => invTrim s M q * N q * (invTrim s M q)ᵀ) := by
  simpa only [Matrix.transpose_transpose] using h.reciprocal.sandwich g

theorem dot_inv (h : s.Carried M) (g : s.Carried N) :
    s.Jumps (fun q => invTrim s M q * N q) := by
  simpa only [Matrix.transpose_transpose] using h.reciprocal.dot g

theorem push (h : s.Carried M) (g : s.Jumps N) :
    s.Turns (fun q => M q * N q * (M q)ᵀ) := by
  intro v v' t z j a a' l
  dsimp only
  rw [h j l, g j l, Matrix.transpose_mul]
  simp only [mul_assoc]

end Carried

theorem silk_reach {F : Z → A} (e : s.Band r) (w : UniformZ r F) (k : Price p F) :
    s.Silk false false r p (s.trim (fun q => F (s.Y q))) := by
  have g := w.lifts.comp s.Y_width.lifts (fun _ _ => trivial)
  refine s.trim_silk e (s.trim_lifts g) ?_ (fun _ _ => k _)
  intro q l
  have f := s.fine_of_width s.Y_width (show s.b ≤ r/2 by karith [e.eight, s.b_pos])
  exact (w.hol (s.Y q)).comp (f.hol q l) (fun _ d => s.pocket_Y e.range l d)

abbrev site (q : Q) := s.nom q.1 (s.scene q)
abbrev siteInv (q : Q) := (s.site q)⁻¹

theorem site_silk (e : s.Band r) : s.Silk false false r 0 (s.trim s.site) :=
  s.silk_reach e (s.nom_width.mono' (by karith [s.wide, e.1]))
    (fun q => (s.ok.nom.healthy q.1 q.2).price)

theorem siteInv_silk (e : s.Band r) : s.Silk false false r 0 (s.trim s.siteInv) :=
  s.silk_reach e ((restrictV s.cell.quality.nominal_inv).mono'
    (by karith [e.eight, s.b_pos]))
    (fun q => (s.ok.nom.healthy q.1 q.2).inv_price)

theorem site_turns : s.Turns s.site :=
  s.turns_reach (F := Function.uncurry s.nom) s.ok.nom.turns

/-! ## ODE coefficients -/

abbrev jacCut := s.trim s.J
abbrev jacBack := s.trim (fun q => (s.J q)⁻¹)
abbrev leafCut := s.trim s.LJ
abbrev leafBack := s.trim (fun q => (s.LJ q)⁻¹)

def uMat (q) := s.jacBack q * s.leafCut q
def uInv (q) := s.leafBack q * s.jacCut q
def mMat (q) := (s.leafCut q)ᵀ * s.trim s.site q * s.leafCut q
def mInv (q) := s.leafBack q * s.trim s.siteInv q * (s.leafBack q)ᵀ

theorem uMat_silk (e : s.Band r) : s.Silk true false r (-(2*s.B)) s.uMat :=
  (((s.J_frame.inv e).mm (s.LJ_frame.trim e)).pay (by karith)).fixFlag
    (s.J_carried.dot_inv s.LJ_carried.trim)

theorem uInv_silk (e : s.Band r) : s.Silk true false r (-(2*s.B)) s.uInv :=
  (((s.LJ_frame.inv e).mm (s.J_frame.trim e)).pay (by karith)).fixFlag
    (s.LJ_carried.dot_inv s.J_carried.trim)

theorem mMat_silk (e : s.Band r) : s.Silk true false r (-(2*s.B)) s.mMat :=
  have g := s.LJ_frame.trim e
  (((g.transpose.mm (s.site_silk e)).mm g).pay (by karith)).fixFlag
    (s.LJ_carried.trim.sandwich s.site_turns.trim)

theorem mInv_silk (e : s.Band r) : s.Silk true false r (-(2*s.B)) s.mInv :=
  have g := s.LJ_frame.inv e
  (((g.mm (s.siteInv_silk e)).mm g.transpose).pay (by karith)).fixFlag
    (s.LJ_carried.sandwich_inv s.site_turns.inv.trim)

theorem uMat_clear (g : s.Clear q) : s.uMat q = (s.J q)⁻¹ * s.LJ q := by
  rw [uMat, jacBack, leafCut, s.trim_clear g, s.trim_clear g]

theorem mMat_clear (g : s.Clear q) : s.mMat q = (s.LJ q)ᵀ * s.site q * s.LJ q := by
  rw [mMat, leafCut, s.trim_clear g, s.trim_clear g]

theorem uInv_clear (g : s.Clear q) : s.uInv q = (s.uMat q)⁻¹ := by
  rw [s.uMat_clear g, uInv, leafBack, jacCut, s.trim_clear g, s.trim_clear g,
    Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _
      (s.J_frame.regular q (s.clear_lit g)).isUnit]

theorem mInv_clear (g : s.Clear q) : s.mInv q = (s.mMat q)⁻¹ := by
  rw [s.mMat_clear g, mInv, leafBack, s.trim_clear g, s.trim_clear g,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, mul_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Station
