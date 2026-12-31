module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Slice

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsAir
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.InstalledAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorUpper

/-!
# Capture: coercivity in full prefix energies

For the two wave operators at our approximate orbit, test an unknown u
moderate through level n on a past prefix, with negligible forcing through
level n−1. Allow a negligible change of principal coefficients, controlled
only through level n on slices. At sufficiently high fixed n we show u is
itself negligible through level n. We work first with smooth fields (no
bounds above the indicated levels).

Key is the Rule II reconstruction of a capped field v from u, retaining
its data through level n modulo negligible terms. Then the local equations
recover all mixed derivatives modulo negligible terms, and the FIR part
sees negligible change: v solves the same full problem modulo Null, now
with a cap and with a collar (both the equation and v itself through
that collar). This puts v under prefix kernel exclusion.

See `Hold` for the statement; `holds` at the end. Besides coercivity
it includes a solvability input, a wave medium we can use for the local
part of the equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false
noncomputable section
open scoped Accelerate FastAdditive SpaceMemo SpaceCache

section
open scoped Epoch Price

open ER Wave Set Filter Topology Slab Fourth

epoch_bundle Vault where
  std := Ultra.std_eq
  recov := Ultra.reconstructs
  aux := Ep.aux_frozen

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fill lower triangle by symmetry. -/
public def symTop : WP →L[ℝ] WP :=
  Mat.mirror.prodMap (.id ..)

@[expose] public section

/-- Required principal symmetry. -/
def EvenPart (p : WP) := ∀ i j, p.c i j = p.c j i

lemma EvenPart.add {p q : WP} (hp : EvenPart p) (hq : EvenPart q) : EvenPart (p+q) :=
  fun i j => congrArg₂ (· + ·) (hp i j) (hq i j)

lemma EvenPart.sub {p q : WP} (hp : EvenPart p) (hq : EvenPart q) : EvenPart (p-q) :=
  fun i j => congrArg₂ (· - ·) (hp i j) (hq i j)

lemma symTop_even (p : WP) : EvenPart (symTop p) := Mat.mirror_symm _

lemma EvenPart.fixed {p : WP} (hp : EvenPart p) : symTop p = p :=
  Prod.ext (Mat.mirror_eq hp) rfl

variable [Epoch]

/-- Ambient regularity on work. -/
def Nice (s : ℋ ℝ) (k : ℕ∞) (u : ℋ (Field E)) :=
  Ev (COn k u (work s))

variable {u : ℋ (Field E)} {s : ℋ ℝ} {k k' : ℕ∞}

namespace Nice

lemma ev (h : Nice s k u) : Ev (COn k u (work s)) := h

lemma lower (h : Nice s k u) (hk : k' ≤ k) : Nice s k' u :=
  h.ev.mono fun h _ hx => (h _ hx).lower hk

lemma weak {m n : ℕ} (h : Nice s n u) (hm : m ≤ n) : Nice s m u :=
  h.lower (by exact_mod_cast hm)

lemma level (h : Nice s ⊤ u) (k : ℕ∞) : Nice s k u := h.lower le_top

lemma torus {u : ℋ (St E)} : Nice s k u.val :=
  Ev.all (fun _ _ => CAt.lower u.smooth.contDiffAt le_top)

variable {v : ℋ (Field E)}

lemma zero : Nice s k (0 : ℋ (Field E)) :=
  Ev.all fun _ _ => contDiffAt_const

lemma add (h : Nice s k u) (g : Nice s k v) : Nice s k (u+v) :=
  (h.ev.and g.ev).mono fun h _ hx => (h.1 _ hx).add (h.2 _ hx)

lemma sub (h : Nice s k u) (g : Nice s k v) : Nice s k (u-v) :=
  (h.ev.and g.ev).mono fun h _ hx => (h.1 _ hx).sub (h.2 _ hx)

lemma neg (h : Nice s k u) : Nice s k (-u) :=
  h.ev.mono fun h _ hx => (h _ hx).neg

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Nice s k u) (L : E →L[ℝ] F) : Nice s k (fun x => L (u x)) :=
  h.ev.mono fun h _ hx => (h _ hx).clm L

lemma scale (h : Nice s k u) (a : ℋ ℝ) : Nice s k (a • u) :=
  h.ev.mono fun h _ hx => (h _ hx).const_smul a

lemma patch [Desk] (h : Nice s k u) (hs : Width s) : Ev (COn k u readPatch) :=
  (h.ev.and hs.read).mono fun h _ hx => h.1 _ (h.2 hx)

end Nice

lemma Budget.nice [Desk] {p : Purse} {n : ℕ} (h : Overall p n u) : Nice 20 n u :=
  Ev.forall_imp.mpr fun _ hx => (h.through _).cAt ⟨hx, Ev.all le_rfl⟩

/-- Acceptable principal perturbation at level n. -/
structure Fleck [Desk] (n : ℕ) (a : ℋ (Field WP)) : Prop where
  even : Ev (∀ x ∈ work 20, EvenPart (a x))
  tiny : Overall negligible n a

/-- High-level control at a smooth approximate orbit. -/
structure Hold [Desk] (G : ℋ TenF) (n : ℕ) : Prop extends Base G where
  high : 10 ≤ n
  /-- A medium for the local part. -/
  medium (e : Job) {a : ℋ (Field WP)} (ha : Fleck n a) (ca : Nice 20 ⊤ a) :
    ∃ P : ℋ (Ultra.Medium e.I), Ev (Ultra.IsWave P) ∧
      Ev (EqOn P.val (augment (coefAt e G) a) (work 20))
  /-- Smooth test for coercivity. -/
  capture {e : Job} {a : ℋ (Field WP)} {u : ℋ e.Field} {t : ℋ ℝ}
    (ha : Fleck n a) (ca : Nice 20 ⊤ a)
    (cu : Nice 20 ⊤ u) (hu : Through t moderate n u)
    (hf : Through t negligible (n-1) (pert e G a u)) :
    Through t negligible n u

namespace Base

variable [Desk] [Ladder] {G : ℋ TenF} {e : Job}

lemma near (h : Base G) (hs : Width s) : Near s G :=
  (entry h.toOuterInput).restrict hs hs.small

omit [Desk] [Ladder] in
lemma nice (h : Base G) : Nice s k G :=
  h.smooth.mono fun h _ _ => CAt.lower h.contDiffAt le_top

lemma spot (h : Base G) (hs : Width s) (k : ℕ∞) :
    Ev (∀ x ∈ work s, Spot k G x) := by
  evt [laws, (h.near hs).temp, hs.tube, h.nice (s := s) (k := k+2) |>.ev] with law ht hs hc
  exact fun x hx => ⟨ht _ hx, inn_reg (hs hx) (hc x hx)⟩

lemma coef_reg (h : Base G) (hs : Width s) (e) : Nice s k (coefAt e G) :=
  (h.spot hs k).mono fun h _ hx => (h _ hx).coef e

lemma tail_reg (h : Base G) (hs : Width s) (e) (u : ℋ e.Field) : Nice s k (tail e G u) :=
  (laws.and (h.spot hs k)).mono fun ⟨_, h⟩ _ hx => (h _ hx).tail _ _

lemma pert_reg (h : Base G) (hs : Width s) {u : ℋ e.Field} {a : ℋ (Field WP)}
    (ca : Nice s k a) (cu : Nice s (k+2) u) : Nice s k (pert e G a u) := by
  unfold Nice
  evt [laws, h.spot hs k, ca.ev, cu.ev] with law hs ca cu
  exact fun _ hx => (hs _ hx).pert (ca _ hx) (cu _ hx)

end Base

lemma Near.even [Desk] [Ladder] {G : ℋ TenF} (hg : Near s G) (e : Job) :
    Ev (∀ x ∈ work s, EvenPart (coefAt e G x).p) :=
  hg.temp.mono fun h x hx => by
    rw [coefAt, Function.comp_apply, coef_p]
    exact (wp_good (h _ hx)).1

end

/-! ## From and to the torus -/

variable {p : Purse} {n : ℕ} {s t r : ℋ ℝ}

section

variable [FiniteDimensional ℝ E]

lemma to_H {f : ℋ (Sp E)} (h : (whole t).H p n f.val) : p.covers (Slab.H n f) :=
  h.cost.less (h.reg.mono fun h => ⟨hNorm_nonneg ..,
    h.mem.norm_mono (Torus.cube_subset_ball 3)⟩)

lemma to_slice {u : ℋ (St E)} (h : (whole t).Z p n u.val) :
    p.covers (Slab.H n (Slab.slice t u)) :=
  to_H h.surface

lemma to_Y {u : ℋ (St E)} (h : (whole t).Z p n u.val) (hn : 1 ≤ n) :
    p.covers (Ultra.Y n (Ultra.data t u)) := by
  apply Purse.covers.add (to_slice h)
  exact to_H (h.trace 1 (by omega))

lemma from_H {l : Leaf} (hd : Ev (l.D ⊆ Torus.cube 3)) {f : ℋ (Sp E)}
    (h : p.covers (Slab.H n f)) : l.H p n f.val := by
  have hc : Ev (HOn n f.val (Torus.cube 3)) :=
    Ev.all (COn.hOn (s := cell) (fun _ _ => CAt.lower f.smooth.contDiffAt le_top)
      (isCompact_closedBall ..) |>.mono (Torus.cube_subset_ball 3))
  exact ⟨(hc.and hd).mono fun g => g.1.mono g.2,
    h.less ((hc.and hd).mono fun g => ⟨hNorm_nonneg .., g.1.mem.norm_mono g.2⟩)⟩

lemma from_Y {l : Leaf} (hd : Ev (l.D ⊆ Torus.cube 3))
    {v : ℋ (Field E)} {d : ℋ (Ultra.Data E)} (h : p.covers (Ultra.Y n d))
    (he : Ev (∀ y ∈ l.D,
      Ultra.atPt y d = (v (X.cons l.t y), pd 0 v (X.cons l.t y)))) :
    l.H p n (v ∘ X.cons l.t) ∧ l.H p (n-1) (pd 0 v ∘ X.cons l.t) := by
  have h1 : p.covers (Slab.H n d.1) :=
    h.less (Ev.all ⟨hNorm_nonneg .., le_add_of_nonneg_right (hNorm_nonneg ..)⟩)
  have h2 : p.covers (Slab.H (n-1) d.2) :=
    h.less (Ev.all ⟨hNorm_nonneg .., le_add_of_nonneg_left (hNorm_nonneg ..)⟩)
  exact ⟨(from_H hd h1).congr (he.mono fun h _ hy => congrArg Prod.fst (h _ hy)),
    (from_H hd h2).congr (he.mono fun h _ hy => congrArg Prod.snd (h _ hy))⟩

lemma whole_cost {u : ℋ (St E)} {x : ℋ (X 4)}
    (h : (whole (x 0)).Z p n u.val) (w : List (Fin 4)) (hw : w.length+2 ≤ n) :
    p.Pays (pds w u x) := by
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp (Ev.all (Torus.existsUnique_cube (X.tail x)).exists)
  refine ((h.higher w (m := 2) (by omega)).eval le_rfl _
    (hk.mono fun h => Torus.cube_subset_ball 3 h)).congr ?_
  evt []
  rw [← SM.derivs_val]
  exact (Slab.Sp.periodic (Slab.slice (x 0) (SM.derivs w u)) (X.tail x) k).trans
    (congrArg _ (X.cons_tail x))

end

variable [Epoch]

lemma row_cube [Cur] (s t : ℝ) : row s t ⊆ Torus.cube 3 := by
  intro y hy
  have a : ‖X.tail (X.cons t y)‖ ≤ 1 := (norm_le_len _).trans hy.1
  rw [X.tail_cons] at a
  exact Torus.mem_cube_of_lt (lt_of_le_of_lt a (lt_of_lt_of_le (by norm_num) Real.two_le_pi))

public lemma span_work : (span s t).Sub (workV s) :=
  fun _ hx => ⟨hx.1, .refl⟩

variable [Desk]

lemma Width.inner_ev (hs : Width s) : Ev (work 20 ⊆ work s) :=
  Ev.forall_imp.mpr fun x hx => (hs.big x hx).1

/-- Extension respecting mixed norms on every slice. -/
structure Lift (hs : Width s) (u : ℋ (Field E)) (v : ℋ (St E)) : Prop where
  source : Nice s ⊤ u
  same : Ev (EqOn v.val u (work s))
  cost {t : ℋ ℝ} {p n} : (hs.leaf t).Z p n u → (whole t).Z p n v.val

lemma Nice.lift [FiniteDimensional ℝ E] [Wings]
    {u : ℋ (Field E)} (hu : Nice s ⊤ u) (hs : Width s) :
    ∃ v : ℋ (St E), Lift hs u v := by
  obtain ⟨L, hL⟩ := Wings.got E _ hs
  exact ⟨L u, hu, (hL.spec.and hu.ev).mono (fun h => h.1.eqOn h.2),
    fun h => .of_cost (Ev.all fun _ _ => CAt.lower (L u).smooth.contDiffAt le_top)
      (h.cost.trans (hL.cost _ _ hu.ev))⟩

namespace Lift

variable {hs : Width s} {u : ℋ (Field E)} {v : ℋ (St E)} (h : Lift hs u v)
include h

variable [FiniteDimensional ℝ E] {c : ℝ}

lemma low (hu : (span s t).Low (n+2) c u) :
    (Ultra.untilTime t).Low n c v.val :=
  .intro (fun _ _ _ _ => Ev.all (CAt.lower v.smooth.contDiffAt le_top))
    (fun w hw _ hx =>
      (Purse.Pays.bid_iff.mp (whole_cost (h.cost (hs.leaf_low hu hx)) w
        (Nat.add_le_add_right hw 2))).congr_right (Ev.all (one_mul _).symm))

lemma band (hu : (span s t).Band 0 1 c u) :
    (Ultra.untilTime t).Band 0 1 (c+2) v.val :=
  fun _ => (h.low (hu _)).grow (by price only)

lemma band_all (hu : (workV s).Band 0 1 c u) :
    (View.all K _).Band 0 1 (c+2) v.val :=
  fun n x _ => h.band (t := x 0) (hu.restrict span_work) n x (Ev.all (show x 0 ≤ x 0 from le_rfl))

end Lift

/-! ## Comparing coefficients with the canonical medium -/

variable {G : ℋ TenF} {e : Job}

omit [Desk] in
/-- Interior standard medium uses nominal and the region's frozen data.
In particular, compared with the nominal-law input, its jet lacks
a feedback term; the discrepancy on work is negligible. -/
def stdJet [Cur] : Field (Inp ℝ) := Region.interior.frozen.input gStar

omit [Desk] in
lemma stdJet_sub [Cur] [h : Laws] {x : X 4}
    (he : Region.interior.aux =ᶠ[𝓝 x] frozenStar.a) :
    stdJet x - inn gStar x = injectIC (frozenStar.f x) := by
  funext i
  cases i with
  | g | p | q => exact sub_self _
  | data i =>
    cases i with
    | a i => exact sub_eq_zero.mpr (congrFun he.self_of_nhds i)
    | da k i => exact sub_eq_zero.mpr (congrFun (pd_congr k he) i)
    | lam => exact sub_eq_zero.mpr (congrFun (h.freeze_lam gStar) x).symm
    | f i => exact zero_sub _

variable [Vault]

omit [Desk] in
lemma stdJet_eq (e : Job) :
    Ev ((Ultra.std .interior e.shape).val = coef e ∘ stdJet) :=
  Vault.std.mono fun h => (h _ _).trans (by cases e <;> rfl)

lemma stdJet_near (hs : Width s) : (workV s).Null (stdJet - inn gStar) := by
  refine ((Desk.tuned.f.map injectIC).restrict View.of_sub_all).germ fun x hx => ?_
  obtain ⟨_, _, hp⟩ := hs.props
  change Ev (x ∈ work s) at hx
  evt [laws, Vault.aux, hp, hx] with hs he hp hx
  have h : x ∈ interior (Cyl.tube 1) := by
    rw [Cyl.tube_interior]
    exact lt_of_le_of_lt (Cyl.tube_mem.mp (hp.small hx)) (by norm_num)
  have h' := he.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp h)
  exact h'.eventuallyEq_nhds.mono fun _ he => (stdJet_sub he).symm

lemma std_even (e : Job) : Ev (∀ x, EvenPart (Ultra.std .interior e.shape x).p) := by
  evt [stdJet_eq e, Desk.nom.actual.temporal] with he ht
  intro x
  rw [he, Function.comp_apply, coef_p]
  exact (wp_good (ht x)).1

lemma Near.std_band [Ladder] (h : Near s G) (e : Job) :
    (workV s).Band 0 1 (-0.09*b) (coefAt e G - (Ultra.std .interior e.shape).val) := by
  have d : (workV s).Band 0 1 (-0.1*b+3) (stdJet - inn G) :=
    ((stdJet_near h.width).band.sub h.jet).congr (Ev.all (funext fun _ => sub_sub_sub_cancel_right ..))
  refine (((Desk.coef e).diff h.ready d (by price only)).neg.grow (by price only)).congr ?_
  evt [stdJet_eq e] with he
  rw [he]
  exact funext fun _ => neg_sub ..

variable [Ladder]

/-! ## Reference medium for capture -/

/-- The medium before adding any `Fleck`. Need agreement on the cylinder
through a collar; can obtain it as an adjustment of the standard medium,
using the band version of `Lift` (and projecting for symmetry). -/
structure Reference (e : Job) (G : ℋ TenF) (M : ℋ (Ultra.Medium e.I)) : Prop where
  same : Ev (EqOn M.val (coefAt e G) (work hem))
  close : Ultra.Close e.shape M

lemma Base.reference [Wings] (h : Base G) (e : Job) :
    ∃ M : ℋ (Ultra.Medium e.I), Reference e G M := by
  let S : ℋ (Ultra.Medium e.I) := Ultra.std .interior e.shape
  obtain ⟨B, hB⟩ := ((h.coef_reg hem_width e).sub (Nice.torus (u := S))).lift hem_width
  let L : Coeff e.I →L[ℝ] Coeff e.I := symTop.prodMap (.id ..)
  let M : ℋ (Ultra.Medium e.I) := S + SM.compL L B
  have hg := h.near hem_width
  refine ⟨M, ?_, ?_, ?_⟩
  · evt [std_even e, hg.even e, hB.same] with he hg heq
    intro x hx
    change S x + L (B x) = _
    rw [heq hx, Pi.sub_apply]
    refine Eq.trans ?_ (add_sub_cancel (S x) _)
    exact congrArg (S x + ·) (Prod.ext ((hg x hx).sub (he x)).fixed rfl)
  · exact (std_even e).mono fun he x => EvenPart.add (he x) (symTop_even _)
  · refine (((hB.band_all (hg.std_band e)).map L).mono le_rfl (by norm_num) (by price only)).congr ?_
    evt []
    dsimp only [M, S]
    rw [add_sub_cancel_left]
    rfl

variable {M : ℋ (Ultra.Medium e.I)}

omit [Ladder] in
lemma Reference.cv (h : Reference e G M) (x : ℋ (X 4)) :
    ∃ p : WP, Cv (M x).p p ∧ p.Good := by
  obtain ⟨_, hc, ht⟩ := star_cv x
  have hd : K.Bd (-Epoch.big 1000000)
      ((M x).p - (Ultra.std .interior e.shape x).p) :=
    .of_dom ((h.close.band.fst.bd x trivial).congr_right (Ev.all (one_mul _)))
  refine ⟨_, ((hc.post (wp_cAt ht).continuousAt).congr_ev ?_).perturb_bd
    hd (neg_lt_zero.mpr (Epoch.big_pos _)), wp_good ht⟩
  evt [stdJet_eq e] with he
  rw [he, Function.comp_apply, coef_p]
  rfl

/-! ## Installing the negligible principal perturbation -/

variable {a : ℋ (Field WP)}

section
omit [Ladder]

/-- Admissibility for Rule II. The difference is negligible in slice Z;
we have the few pointwise derivatives needed at the threshold. -/
lemma Reference.admissible (h : Reference e G M) {d : ℕ} (hn : d+2 ≤ n)
    {P : ℋ (Ultra.Medium e.I)}
    (he : Ev (∀ x, EvenPart (P x).p)) (hl : Ev (∀ x, (P x).low = (M x).low))
    (tiny : ∀ r : ℋ ℝ, (whole r).Z negligible n (P.val - M.val))
    (times : ℋ (Set ℝ)) (c : ℝ) : Ultra.Admissible K n d c M times P := by
  have low (x : ℋ (X 4)) (w : List (Fin 4)) (hw : w.length ≤ d) :
      K.Negl (pds w (P.val - M.val) x) :=
    Purse.Pays.negl.mp (whole_cost (u := P-M) (tiny _) w (by omega))

  refine {
    wave := ?_
    level := .inl (by omega)
    lower := hl
    low w x hw _ := low x w hw _
    high t _ := to_slice (u := P-M) (n := n-1) ((tiny t).lower (by omega)) _
  }
  refine Ev.forall_iff.mpr fun x => ?_
  obtain ⟨p, hc, hp⟩ := h.cv x
  have hd : K.Bd (-1) ((P x).p - (M x).p) :=
    fun _ hc => (low x [] (by simp) (-1) _ hc).mono fun g => (le_max_left ..).trans g
  exact (he.mono fun he => he x).and
    ((hc.perturb_bd hd (by norm_num)).ev (WP.quad_open.mem_nhds hp.2))

lemma Reference.insert [Wings] (h : Reference e G M) {d : ℕ} (hn : d+2 ≤ n)
    (ha : Fleck n a) (ca : Nice 20 ⊤ a) :
    ∃ P : ℋ (Ultra.Medium e.I),
      Ev (EqOn P.val (augment (coefAt e G) a) (work 20)) ∧
      ∀ (times : ℋ (Set ℝ)) (c : ℝ), Ultra.Admissible K n d c M times P := by
  obtain ⟨A, hA⟩ := ca.lift width20
  let L := (inject e.I).comp symTop
  refine ⟨M + SM.compL L A, ?_, h.admissible hn ?_ ?_ (fun r => ?_)⟩
  · evt [h.same, hA.same, ha.even, hem_width.inner_ev] with he hae hev hi
    intro x hx
    change M x + inject _ (symTop (A x)) = _
    rw [he (hi hx), hae hx, (hev _ hx).fixed]
    rfl
  · exact h.close.symm.mono fun he x => EvenPart.add (he x) (symTop_even _)
  · exact Ev.all fun _ => add_zero _
  · exact ((hA.cost (ha.tiny r (Ev.all trivial))).clm L).congr
      (Ev.all (funext fun _ => (add_sub_cancel_left ..).symm))

end

/-! ## Capture -/

section
omit [Vault] [Ladder]

lemma Width.null_congr (hs : Width s) {u v : ℋ (Field E)} (hu : (span s t).Null u)
    (cv : Nice s ⊤ v) (he : Ev (EqOn u v (work s))) :
    (span s t).Null v := by
  intro n c
  refine .intro (fun _ hx k _ =>
    (((cv.level k).ev).and hx.1).mono fun h => h.1 _ h.2) fun w hw x hx =>
      ((hu n c).jet w hw x hx).congr ?_
  evt [hx.1, he, hs.dense, cv.ev, (hu w.length c).uc x hx _ le_rfl] with hx he hd cv cu
  exact pds_eq_boundary (hd hx) he.eventuallyEq_nhdsWithin
    _ cu ((cv _ hx).lower le_top)

omit [Desk] in
public lemma Nice.wave_reg {ι : Type} [Fintype ι] {A : ℋ (LinearEq ι)}
    {u : ℋ (Field (V ι))} {k : ℕ∞}
    (h : Nice s k A) (cu : Nice s (k+2) u) : Nice s k (wave A u) :=
  (h.ev.and cu.ev).mono fun h _ hx => Outer.wave_reg _ (h.1 _ hx) (h.2 _ hx)

omit [Desk] in
lemma until_sub : (span s t).Sub (Ultra.untilTime t) := fun _ hx => ⟨hx.2, .refl⟩

omit [Desk] in
lemma collar_sub : (span hem t).Sub (Ultra.onCollar t) :=
  fun _ hx => ⟨hx.1.and hx.2, .refl⟩

end

variable {u : ℋ e.Field}

omit [Vault] in
public lemma Near.from_moderate (hg : Near s G)
    (hu : Through t moderate 3 u) : (span s t).Cap 1 (tail e G u) := by
  obtain ⟨_, hl⟩ := (hu.low_jet (by decide : 2 < 3)).low_exists (m := 0) le_rfl
  exact (hg.cost_tail (d := span s t) span_work
    (width20.area_span.enlarge hg.width.big) (samples20 s t) hl).cap

omit [Vault] in
public lemma Near.from_negligible (hg : Near s G)
    (hu : Through t negligible 3 u) : (span s t).Null (tail e G u) :=
  hg.tail_null span_work (width20.area_span.enlarge hg.width.big) (samples20 s t)
    ((hu.low_jet (by decide : 2 < 3)).low_all le_rfl)

omit [Vault] in
public lemma Near.spot_patch (hg : Near s G) :
    Ev (∀ x ∈ readPatch, Spot 0 G x) :=
  ((hg.spot 0).and hg.width.read).mono fun h _ hx => h.1 _ (h.2 hx)

omit [Vault] in
public lemma Near.tail_sub_ev (hg : Near s G)
    {v : ℋ e.Field} (cu : Nice 20 1 u) (cv : Nice 20 1 v) :
    Ev (tail e G (u-v) = tail e G u - tail e G v) := by
  evt [laws, hg.spot_patch, cu.patch width20, cv.patch width20] with hl hs cu cv
  exact tail_sub hs cu cv

/-- Inputs to capture: see `Hold`. -/
structure Experiment (e : Job) (G : ℋ TenF) (n : ℕ) (a : ℋ (Field WP))
    (u : ℋ e.Field) (t : ℋ ℝ) : Prop where
  base : Base G
  high : 10 ≤ n
  coeff : Fleck n a
  ca : Nice 20 ⊤ a
  cu : Nice 20 ⊤ u
  bound : Through t moderate n u
  residual : Through t negligible (n-1) (pert e G a u)

/-- Reconstructed local solution with tail fixed on the forcing side,
on a collar, with negligible data discrepancy. -/
structure Match (e : Job) (G : ℋ TenF) (n : ℕ) (u : ℋ e.Field) (t : ℋ ℝ)
    (v : ℋ e.Field) : Prop where
  smooth : Nice 20 ⊤ v
  band : (span hem t).Cap cap v
  local_eq : (span hem t).Null (wave (coefAt e G) v + tail e G u)
  close (r : ℋ ℝ) (hr : Ev (r ≤ t)) :
    (width20.leaf r).H negligible n ((u-v) ∘ X.cons r) ∧
    (width20.leaf r).H negligible (n-1) (pd 0 (u-v) ∘ X.cons r)

namespace Experiment

/-! ### How matching closes the estimate -/

section
omit [Vault]
variable (h : Experiment e G n a u t)
    {v : ℋ e.Field} (k : Match e G n u t v)
include h k

lemma recover : Through t negligible n (u-v) := by
  have hn : 2 ≤ n := le_trans (by decide) h.high
  have cb := h.base.coef_reg (k := ⊤) width20 e
  have hb := ((h.base.near width20).cost (Desk.coef e)).cap.restrict (span_work (t := t))
  have hf : Through t negligible (n-2) (wave (coefAt e G) (u-v)) := by
    have hs := (h.coeff.tiny.through t).top_action (k := n-2) h.bound (by omega) (by omega) hn
    have loc := Budget.of_null (k.local_eq.restrict hem_width.span_big) (n-2)
    refine (((h.residual.lower (by omega)).add (hs.grow Purse.negligible_mul.le)).sub loc).eqOn
      ((cb.wave_reg (h.cu.sub k.smooth)).level _).ev ?_
    evt [(h.cu.level 2).ev, (k.smooth.level 2).ev] with cu cv
    intro x hx
    rw [pert_eq, sub_add_cancel, op, add_sub_add_right_eq_sub]
    exact (wave_sub _ (cu _ hx) (cv _ hx)).symm
  intro r hr
  exact Leaf.Mixed.recover hn (Budget.of_cap hb n r hr)
    (width20.leaf_reg ((h.cu.sub k.smooth).level _).ev)
    (k.close r hr).1 (k.close r hr).2 (hf r hr)
    Purse.moderate_negligible.le

lemma conclude : Through t negligible n u := by
  have hg := h.base.near hem_width
  have hd := h.recover k
  have ht := (hg.from_negligible (hd.lower (le_trans (by decide) h.high))).congr
    (hg.tail_sub_ev (h.cu.level _) (k.smooth.level _))
  have hop : (span hem t).Null (op e G v) := by
    refine (k.local_eq.sub ht).congr (Ev.all (funext fun _ => ?_))
    simp only [op, Pi.add_apply, Pi.sub_apply]
    abel
  have hv := past_kernel h.base.toOuterInput k.band hop
  exact (hd.add (Budget.of_null hv n)).congr (Ev.all (sub_add_cancel ..))

end

/-! ### Setting up the reconstruction -/

section

omit [Ladder] [Vault]

variable {P : ℋ (Ultra.Medium e.I)} {w f g : ℋ (St e.Val)}

/-- Equation to be fed into Rule II for this job; everything lifted to
the torus. On the forcing side `f` will be capped and `g` negligible at
spatial level n−1. -/
lemma wave_eq (hp : Ev (EqOn P.val (augment (coefAt e G) a) (work 20)))
    (hw : Lift width20 u w)
    (hf : Lift hem_width (-tail e G u) f)
    (hg : Lift width20 (pert e G a u) g) :
    Ev (∀ x ∈ work 20, Ultra.op P w x = f x + g x) := by
  evt [hp, hw.same, hf.same, hg.same, hem_width.inner_ev, width20.dense] with hp hw hf hg inc hd
  have hi : EqOn (wave P.val w.val) (fun x => f x + g x) (interior (work 20)) := by
    intro x hx
    have hw := hw.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hx)
    have hx := interior_subset hx
    dsimp only
    rw [hf (inc hx), hg hx, wave_congr _ hw]
    simp [wave, accelField, hp hx, pert]
  have hc : Continuous (wave P.val w.val) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (Outer.wave_reg _ (k := ⊤) P.smooth.contDiffAt w.smooth.contDiffAt).continuousAt
  exact fun _ hx => hi.closure hc (f.smooth.continuous.add g.smooth.continuous) (hd hx)

lemma data_close {v : ℋ (St e.Val)} {q : ℋ (Ultra.Data e.Val)}
    (hw : Lift width20 u w) (hq : K.Negl (Ultra.Y n q))
    (he : Ev (∀ y, X.cons r y ∈ work 20 →
      Ultra.atPt y (Ultra.data r w - Ultra.data r v) = Ultra.atPt y q)) :
    (width20.leaf r).H negligible n ((u-v.val) ∘ X.cons r) ∧
    (width20.leaf r).H negligible (n-1) (pd 0 (u-v.val) ∘ X.cons r) := by
  refine from_Y (l := width20.leaf r) (v := u-v.val) (Ev.all fun hy => row_cube 20 r hy) hq ?_
  evt [(hw.source.level 1).ev, hw.same, he, width20.dense] with cu hw he hd
  intro y hy
  rw [← he y hy, ← map_sub]
  have he : EqOn (w-v).val (u-v.val) (work 20) := fun _ hx => congrArg (· - _) (hw hx)
  exact Prod.ext (he hy) (pd_eq_boundary (hd hy) he.eventuallyEq_nhdsWithin _
    (CAt.lower (w-v).smooth.contDiffAt le_top)
    ((cu _ hy).sub (CAt.lower v.smooth.contDiffAt le_top)))

end

omit [Vault] in
lemma local_eq (hb : Base G) (hm : Reference e G M)
    {v f : ℋ (St e.Val)} (hf : Lift hem_width (-tail e G u) f)
    (hv : (Ultra.onCollar t).Null (fun x => Ultra.op M v x - f x)) :
    (span hem t).Null (wave (coefAt e G) v.val + tail e G u) := by
  refine hem_width.null_congr (hv.restrict collar_sub)
    (((hb.coef_reg hem_width e).wave_reg .torus).add (hb.tail_reg hem_width e u)) ?_
  evt [hm.same, hf.same] with hm hf
  intro x hx
  dsimp only
  rw [hf hx, Ultra.op, hm hx, Pi.neg_apply, sub_neg_eq_add]
  rfl

lemma capture [Wings] {d : ℕ}
    (h : Experiment e G n a u t)
    (hm : Reference e G M) (hr : Ultra.Reconstructs M n d cap)
    (hn : d + 2 ≤ n) : Through t negligible n u := by
  obtain ⟨P, hp, hi⟩ := hm.insert hn h.coeff h.ca
  obtain ⟨w, hw⟩ := h.cu.lift width20
  obtain ⟨f, hf⟩ := (h.base.tail_reg hem_width e u).neg.lift hem_width
  obtain ⟨g, hg⟩ := (h.base.pert_reg width20 h.ca h.cu).lift width20
  obtain ⟨_, hc⟩ := ((h.base.near hem_width).from_moderate
    (h.bound.lower (le_trans (by decide) h.high))).neg
  obtain ⟨v, band, loc, close⟩ := hr (t := t) (u := w) (f := f) (g := g)
    (hi _)
    ((wave_eq hp hw hf hg).mono fun h x hx _ => h x hx)
    (fun _ hl => to_Y (hw.cost (h.bound _ hl)) (by omega))
    ((hf.band hc).cap.mono cap_ok.1)
    (fun _ hl => to_slice (hg.cost (h.residual _ hl)))
  refine h.conclude (v := v.val) ⟨.torus, band.restrict until_sub,
    local_eq h.base hm hf loc, fun _ hl => ?_⟩
  obtain ⟨_, hq, he⟩ := close _ hl
  exact data_close hw hq he

end Experiment

lemma Base.holds [Wings] (h : Base G) :
    ∃ n₀, ∀ n ≥ n₀, Hold G n := by
  obtain ⟨n₀, hr⟩ := Vault.recov
  refine ⟨max n₀ (max 10 (Ultra.threshold+2)), fun n hn => ⟨h, by omega, ?_, ?_⟩⟩
  · intro e a ha ca
    obtain ⟨_, hm⟩ := h.reference e
    obtain ⟨_, hp, hi⟩ := hm.insert (d := 0) (by omega) ha ca
    exact ⟨_, (hi univ 0).wave, hp⟩
  · intro e a u t ha ca cu hu hf
    obtain ⟨_, hm⟩ := h.reference e
    exact Experiment.capture ⟨h, by omega, ha, ca, cu, hu, hf⟩ hm
      (hr n (by omega) _ _ hm.close cap le_rfl) (by omega)

end

open scoped Tactic.Generic

/-- At high fixed levels, coercivity without loss for smooth tests. -/
public theorem holds : Usually (∀ [Desk] [Wings] (G : ℋ ER.TenF),
    Base G → ∃ n₀, ∀ n ≥ n₀, Hold G n) := by
  generic e =>
    have : Ladder := demand% ladder
    have : Vault := demand% Vault.usually
    exact fun _ _ _ => Base.holds

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
