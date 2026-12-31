module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveThaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Packing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.TaylorField
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Sheath.GasChart

/-!
# Compactness calculus

We use pointwise convergence throughout. `Chart`: uniformly bounded at a
Sobolev level, varying continuously pointwise. `Band`: bounded and continuous
in the same norm. Here we record some convenience lemmas for working
with these notions, in particular for local differential operators.

`Band` here has nothing to do with band limiting. Think “bounded and …”, or
a band playing together. It's convenient in closed-graph arguments:
apply to some quantities throughout a candidate set for the graph, then
cut out equalities. As opposed to our quantitative estimates, these are
fixed-trial qualitative arguments. So we work internally (notably:
`[Trial]`, not `[Run]`), without tracking the size of bounds.

Outline:

* `Box`, `Chart`, `Band` API. `Band` implies chart at sufficiently high
  regularity; conversely for fields into a finite-dimensional target,
  with epsilon loss (Rellich).
* Composition and differentiation rules for `Band`. Through Taylor jets
  this gives high-regularity continuity of Einstein and its Taylor terms
  (with exactly two derivatives of loss; see especially `Stable.band_L`).
  Through Christoffels we get continuity of other local operators needed
  in the reduction.

Some formulas are estimated again for other norms, e.g. in `Close.Local`
we work outside algebra regularity and ask for subpower bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear
attribute [local instance 950] FiniteDimensional.rclike_to_real -- faster synthesis

public section
noncomputable section

open scoped StableAttractors.Price

open scoped Topology
open Filter

variable [Trial]

/-- Uniformly bounded. -/
@[expose]
def Box {Y : Type} [Gear Y] {T : Type} (s : ℝ) (f : T → Y) (A : Set T) :=
  ∃ C, ∀ x ∈ A, Gear.Bd per s (f x) C

structure Band {Y : Type} [Gear Y] [Sub Y] {T : Type} [TopologicalSpace T]
    (s : ℝ) (f : T → Y) (A : Set T) : Prop where
  box : Box s f A
  gear : Gear.ContinuousOn per s f A

section
variable {Y Z : Type} [Gear Y] [Gear Z] {s t : ℝ}
variable {T W : Type} {A : Set T} {B : Set W} {f g : T → Y}

namespace Box

theorem has (h : Box s f A) : ∀ x ∈ A, Gear.Has per s (f x) :=
  let ⟨_, b⟩ := h; fun x hx => (b x hx).1

theorem const {y : Y} (h : Gear.Has per s y) : Box s (fun _ => y) A :=
  ⟨_, fun _ _ => h.bd⟩

theorem comp (h : Box s f A) {u : W → T} (hu : Set.MapsTo u B A) :
    Box s (fun x => f (u x)) B :=
  let ⟨_, b⟩ := h; ⟨_, fun _ hx => b _ (hu hx)⟩

theorem congr (h : Box s f A) (e : Set.EqOn f g A) : Box s g A :=
  let ⟨_, b⟩ := h; ⟨_, fun x hx => (e hx) ▸ b x hx⟩

theorem prod (h : Box s f A) {u : T → Z} (k : Box s u A) :
    Box s (fun x => (f x, u x)) A := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, k⟩ := k
  exact ⟨max a b, fun x hx =>
    ((h x hx).mono (le_max_left ..)).prod ((k x hx).mono (le_max_right ..))⟩

theorem fst {p : T → Y × Z} (h : Box s p A) : Box s (fun x => (p x).1) A :=
  let ⟨_, b⟩ := h; ⟨_, fun x hx => (b x hx).fst⟩

theorem snd {p : T → Y × Z} (h : Box s p A) : Box s (fun x => (p x).2) A :=
  let ⟨_, b⟩ := h; ⟨_, fun x hx => (b x hx).snd⟩

variable [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y]

theorem lower (h : Box s f A) (le : t ≤ s) : Box t f A :=
  let ⟨_, b⟩ := h; ⟨_, fun x hx => (b x hx).lower le⟩

theorem add (h : Box s f A) (k : Box s g A) : Box s (fun x => f x + g x) A :=
  let ⟨_, b⟩ := h; let ⟨_, c⟩ := k; ⟨_, fun x hx => (b x hx).add (c x hx)⟩

theorem neg (h : Box s f A) : Box s (fun x => -f x) A :=
  let ⟨_, b⟩ := h; ⟨_, fun x hx => (b x hx).neg⟩

end Box

variable [TopologicalSpace T] [TopologicalSpace W]

namespace Chart

variable [TopologicalSpace Y] [TopologicalSpace Z]

theorem box (h : Chart s f A) : Box s f A := h.bound

theorem prod (h : Chart s f A) {u : T → Z} (k : Chart s u A) :
    Chart s (fun x => (f x, u x)) A :=
  ⟨h.cont.prodMk k.cont, h.box.prod k.box⟩

theorem fst {p : T → Y × Z} (h : Chart s p A) : Chart s (fun x => (p x).1) A :=
  ⟨h.cont.fst, h.box.fst⟩

theorem snd {p : T → Y × Z} (h : Chart s p A) : Chart s (fun x => (p x).2) A :=
  ⟨h.cont.snd, h.box.snd⟩

variable [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y]

theorem lower (h : Chart s f A) (le : t ≤ s) : Chart t f A :=
  ⟨h.cont, h.box.lower le⟩

end Chart

namespace Band

section
variable [Sub Y]

theorem has (h : Band s f A) : ∀ x ∈ A, Gear.Has per s (f x) := h.box.has

theorem comp (h : Band s f A) {u : W → T}
    (hc : ContinuousOn u B) (hu : Set.MapsTo u B A) :
    Band s (fun x => f (u x)) B :=
  ⟨h.box.comp hu, fun x hx =>
    (h.gear _ (hu hx)).comp ((hc x hx).tendsto_nhdsWithin hu)⟩

theorem mono (h : Band s f A) {D : Set T} (m : D ⊆ A) : Band s f D :=
  h.comp continuousOn_id m

theorem congr (h : Band s f A) (e : Set.EqOn f g A) : Band s g A := by
  refine ⟨h.box.congr e, fun x hx => (h.gear x hx).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [e hx, e hy]

end

variable [AddCommGroup Y] [AddCommGroup Z]

theorem prod (h : Band s f A) {u : T → Z} (k : Band s u A) :
    Band s (fun x => (f x, u x)) A :=
  ⟨h.box.prod k.box, h.gear.prod k.gear⟩

variable [Module ℝ Y] [Gear.Lawful Y]

theorem fst {p : T → Y × Z} (h : Band s p A) : Band s (fun x => (p x).1) A :=
  ⟨h.box.fst, h.gear.fst⟩

theorem snd {p : T → Z × Y} (h : Band s p A) : Band s (fun x => (p x).2) A :=
  ⟨h.box.snd, h.gear.snd⟩

theorem lower (h : Band s f A) (le : t ≤ s) : Band t f A :=
  ⟨h.box.lower le, h.gear.lower h.has le⟩

theorem const {y : Y} (h : Gear.Has per s y) : Band s (fun _ => y) A := by
  refine ⟨.const h, fun _ _ => ?_⟩
  simp only [sub_self, Gear.norm_zero]
  exact tendsto_const_nhds

theorem zero : Band s (fun _ => (0:Y)) A := const Gear.has_zero

theorem add (h : Band s f A) (k : Band s g A) : Band s (fun x => f x + g x) A := by
  refine ⟨h.box.add k.box, fun x hx => ?_⟩
  have m := (h.gear x hx).add (k.gear x hx)
  rw [add_zero] at m
  apply squeeze_zero' (.of_forall fun _ => Gear.norm_nonneg ..) _ m
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [add_sub_add_comm]
  exact ((h.has y hy).sub (h.has x hx)).norm_add ((k.has y hy).sub (k.has x hx))

theorem neg (h : Band s f A) : Band s (fun x => -f x) A := by
  refine ⟨h.box.neg, fun x hx => (h.gear x hx).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [neg_sub_neg]
  exact (h.has y hy).norm_sub_rev (h.has x hx)

theorem sub (h : Band s f A) (k : Band s g A) : Band s (fun x => f x - g x) A := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type} {b : Finset ι} {u : ι → T → Y}
    (h : ∀ i ∈ b, Band s (u i) A) :
    Band s (fun x => ∑ i ∈ b, u i x) A := by
  classical
  induction b using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i b hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem norm (h : Band s f A) :
    ContinuousOn (fun x => Gear.norm per s (f x)) A := by
  intro x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ (h.gear x hx)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have X := h.has x hx
  have Y := h.has y hy
  rw [Real.dist_eq]
  have a := (X.sub Y).norm_add Y
  have b := (Y.sub X).norm_add X
  rw [sub_add_cancel, X.norm_sub_rev Y] at a
  rw [sub_add_cancel] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [Module ℝ Z] [Gear.Lawful Z]

omit [Module ℝ Y] [Gear.Lawful Y] in
theorem push (h : Band s f A) {u : T → Z} (b : Box t u A)
    (C : ℝ) (m : ∀ x ∈ A, ∀ y ∈ A,
      Gear.norm per t (u y - u x) ≤ C * Gear.norm per s (f y - f x)) :
    Band t u A := by
  refine ⟨b, fun x hx => ?_⟩
  have ht := (h.gear x hx).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero' (.of_forall fun _ => Gear.norm_nonneg ..)
    (eventually_mem_nhdsWithin.mono (m x hx)) ht

theorem via (h : Band s f A) (p : Y → Z)
    (b : ∃ C : ℝ, ∀ ⦃y r⦄, Gear.Bd per s y r → Gear.Bd per t (p y) (C*r))
    (lin : ∀ ⦃y z⦄, Gear.Has per s y → Gear.Has per s z → p (y-z) = p y - p z) :
    Band t (fun x => p (f x)) A := by
  obtain ⟨C, b⟩ := b
  obtain ⟨_, k⟩ := h.box
  apply h.push ⟨_, fun x hx => b (k x hx)⟩ C
  intro x hx y hy
  have X := h.has x hx
  have Y := h.has y hy
  rw [← lin Y X]
  exact (b (Y.sub X).bd).le

/-- Apply a uniformly bounded, strongly continuous operator family
on a common domain. -/
theorem varying (h : Band s f A) (p : T → Y →ₗ[ℝ] Z)
    {P : Y → Prop} (hf : ∀ x ∈ A, P (f x))
    (sub : ∀ ⦃y z⦄, P y → P z → P (y-z))
    {C : ℝ} (b : ∀ x ∈ A, ∀ ⦃y r⦄, P y → Gear.Bd per s y r →
      Gear.Bd per t (p x y) (C*r))
    (k : ∀ ⦃y⦄, P y → Gear.Has per s y →
      Gear.ContinuousOn per t (fun x => p x y) A) :
    Band t (fun x => p x (f x)) A := by
  obtain ⟨_, m⟩ := h.box
  refine ⟨⟨_, fun x hx => b x hx (hf x hx) (m x hx)⟩, fun x hx => ?_⟩
  have l := ((h.gear x hx).const_mul C).add (k (hf x hx) (h.has x hx) x hx)
  rw [mul_zero, add_zero] at l
  apply squeeze_zero' (.of_forall fun _ => Gear.norm_nonneg ..) _ l
  filter_upwards [self_mem_nhdsWithin] with y hy
  have a := b y hy (sub (hf y hy) (hf x hx)) ((h.has y hy).sub (h.has x hx)).bd
  have e := ((b y hy (hf x hx) (m x hx)).has.sub (b x hx (hf x hx) (m x hx)).has).bd
  simpa only [map_sub, sub_add_sub_cancel] using (a.add e).le

end Band

end

/-! ## Compactness -/

variable {T : Type} [TopologicalSpace T] {A : Set T} {s t : ℝ}

variable {E G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

section
variable {d : ℕ} {f : T → X d → E} {u : X d → E} {r : ℝ}

theorem dss (h : Gear.Bd per s u r) : DSS.Bd per s u r :=
  (Gear.field_bd.mp h).2

theorem metrizable_bd (hs : (d:ℝ)/2 < s) (r : ℝ) :
    TopologicalSpace.MetrizableSpace {u : X d → E | Gear.Bd per s u r} := by
  rw [show {u : X d → E | Gear.Bd per s u r} =
    {u | u 0 = 0 ∧ DSS.Bd per s u r} from Set.ext fun _ => Gear.field_bd]
  exact DSS.metrizable_bd per_pos hs _

theorem Chart.band (h : Chart s f A) (hs : (d:ℝ)/2 < s) (ht : t < s) :
    Band t f A := by
  obtain ⟨_, b⟩ := h.box
  exact ⟨h.box.lower ht.le, fun x hx => DSS.tendsto_of_pointwise per_pos hs ht
    (eventually_mem_nhdsWithin.mono fun y hy => dss (b y hy))
    (fun z _ => tendsto_pi_nhds.mp (h.cont x hx) z)⟩

private theorem embeds (hs : (d:ℝ)/2 < s) :
    ∃ C : ℝ, ∀ ⦃g : X d → E⦄ ⦃r⦄, Gear.Bd per s g r → ∀ z, ‖g z‖ ≤ C*r := by
  obtain ⟨C, hC, h⟩ := DSS.ub_eval d E s hs
  refine ⟨C, fun g r b z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [(Gear.field_bd.mp b).1, norm_zero]
    exact mul_nonneg hC.le b.nonneg
  exact h ((dss b).ub per_pos) hz

theorem Band.cont (h : Band s f A) (hs : (d:ℝ)/2 < s) :
    ContinuousOn f A := by
  obtain ⟨C, b⟩ := embeds (E := E) hs
  apply continuousOn_pi.mpr
  intro z x hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have l := (h.gear x hx).const_mul C
  rw [mul_zero] at l
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ l
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [dist_eq_norm]
  exact b ((h.has y hy).sub (h.has x hx)).bd z

theorem Band.chart (h : Band s f A) (hs : (d:ℝ)/2 < s) :
    Chart s f A :=
  ⟨h.cont hs, h.box⟩

/-! ## Local calculus -/

namespace Band

/-- Smooth postcomposition; `S` is a constraint where `p` is smooth
as needed for nonzero inputs to the field (we use a separate `hz` at zero). The actual range away
from the basepoint lies in a compact part of `S` by embedding. -/
theorem post_on (h : Band s f A) (hs : (d:ℝ)/2 < s)
    {S : Set E} (hc : IsClosed S) (hf : ∀ x ∈ A, ∀ z, z ≠ 0 → f x z ∈ S)
    (p : E → G) (hp : COn ⊤ p S) (hz : p 0 = 0) :
    Band s (fun x z => p (f x z)) A := by
  obtain ⟨C, b⟩ := embeds (E := E) hs
  obtain ⟨r, l⟩ := h.box
  have hK := (isCompact_closedBall 0 (C*r)).inter_right hc
  have mem x hx z hz := And.intro (mem_closedBall_zero_iff.mpr (b (l x hx) z)) (hf x hx z hz)
  obtain ⟨n, hn⟩ := exists_nat_gt (s+1)
  have sp : 0 < s := lt_of_le_of_lt (by positivity) hs
  obtain ⟨_, _, a⟩ := DSS.bd_post d s sp n hn hK (fun x hx => (hp x hx.2).lower le_top)
  obtain ⟨D, _, e⟩ := DSS.bd_post_sub d s s (by rw [abs_of_pos sp]) hs n hn hK
    (fun x hx => (hp x hx.2).lower le_top)
  refine h.push ⟨_, fun x hx => Gear.field_bd.mpr ⟨?_, (a (dss (l x hx)) (mem x hx)).1⟩⟩ (D*(1+r)) ?_
  · exact (congrArg p (l x hx).1.1).trans hz
  · intro x hx y hy
    have X := dss (l x hx)
    have Y := dss (l y hy)
    exact (e Y.has.per (Y.ub per_pos) (X.ub per_pos) (mem y hy) (mem x hx)
      (dss (((l y hy).has.sub (l x hx).has).bd))).2

theorem post (h : Band s f A) (hs : (d:ℝ)/2 < s)
    (p : E → G) (hp : ∀ x, CAt ⊤ p x) (hz : p 0 = 0) :
    Band s (fun x z => p (f x z)) A :=
  h.post_on hs isClosed_univ (by simp) p (fun x _ => hp x) hz

theorem clm (h : Band s f A) (L : E →L[ℝ] G) :
    Band s (fun x z => L (f x z)) A := by
  refine h.via (fun u z => L (u z)) ⟨_, fun u r b =>
    Gear.field_bd.mpr ⟨(congrArg L b.1.1).trans (map_zero L), (dss b).clm L⟩⟩ ?_
  exact fun _ _ _ _ => funext fun _ => map_sub L ..

open ContinuousLinearMap

theorem pair (h : Band s f A) {g : T → X d → G} (k : Band s g A) :
    Band s (fun x z => (f x z, g x z)) A := by
  refine ((h.clm (inl ℝ E G)).add (k.clm (inr ℝ E G))).congr ?_
  intro x _
  ext <;> simp

theorem pi {ι : Type} [Fintype ι] {f : T → X d → ι → E}
    (h : ∀ i, Band s (fun x z => f x z i) A) : Band s f A := by
  classical
  refine (Band.sum (b := Finset.univ)
    (fun i _ => (h i).clm (single ℝ (fun _ => E) i))).congr ?_
  intro x _
  ext z i
  simp [Finset.sum_apply, Pi.single_apply]

theorem smul {v : T → X d → ℝ} (hv : Band s v A) (h : Band s f A) (hs : (d:ℝ)/2 < s) :
    Band s (fun x z => v x z • f x z) A :=
  (hv.pair h).post hs (fun z => z.1 • z.2)
    (fun _ => by unfold CAt; fun_prop) (by simp)

theorem mul {v w : T → X d → ℝ} (hv : Band s v A) (hw : Band s w A) (hs : (d:ℝ)/2 < s) :
    Band s (fun x z => v x z * w x z) A :=
  hv.smul hw hs

end Band
end

theorem Band.rpd {f : T → X 4 → E} (h : Band (s+1) f A)
    (hs : 5 ≤ s) (i : Fin 4) :
    Band s (fun x => DSS.rpd i (f x)) A := by
  have c {y : X 4 → E} (m : Gear.Has per (s+1) y) : COn 1 y {0}ᶜ :=
    (m.c (n := 1) (by price only [hs])).2
  obtain ⟨_, _, b⟩ := DSS.bd_rpd 4 E (s+1)
  simp only [add_sub_cancel_right] at b
  refine h.via _ ⟨_, fun y r b' =>
    Gear.field_bd.mpr ⟨DSS.rpd_zero .., b (dss b') (c b'.has) i⟩⟩ ?_
  intro y z hy hz
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp [DSS.rpd_zero]
  · rw [Pi.sub_apply]
    exact (congrArg (len x • ·)
      (pd_sub i (c hy x hx).diff1 (c hz x hx).diff1)).trans (smul_sub ..)

theorem Band.direction (i : Fin 4) : Band s (fun _ x => x i / len x) A := by
  apply Band.const
  apply Gear.C.has_top
  · refine ⟨by simp, fun x hx =>
      ContDiffAt.div (by fun_prop) (contDiffAt_len hx) (len_pos.mpr hx).ne'⟩
  · funext x
    change (((2:ℝ)^per • x) i / len (_ • x)) = _
    have hp : 0 < (2:ℝ)^per := by positivity
    rw [Pi.smul_apply, len_smul, abs_of_pos hp, smul_eq_mul, mul_div_mul_left _ _ hp.ne']

section
open Tay

theorem Band.atx {f : T → Met} (h : Band (s+2) f A) (hs : 5 ≤ s) :
    Band s (fun x => atx (f x)) A := by
  apply Band.pi
  rintro ⟨d, i, j⟩
  have row : Band s (fun x z => len z ^ d.word.length • pds d.word (f x) z) A := by
    cases d with
    | val =>
      simp only [Dr.word, pds_nil, List.length_nil, pow_zero, one_smul]
      exact h.lower (by price)
    | one i =>
      simp only [Dr.word, List.length_singleton, pow_one]
      exact (h.lower (by price)).rpd hs i
    | two i j =>
      have w := (h.lower (by price : s+1+1 ≤ s+2)).rpd (by price only [hs]) j
      refine ((w.rpd hs i).sub ((Band.direction i).smul (w.lower (by price))
        (by price only [hs]))).congr ?_
      exact fun x hx => funext fun z => (DSS.pds_two_eq
        ((h.has x hx).c (n := 2) (by price only [hs])).2 i j z).symm
  exact (row.clm (.proj i)).clm (.proj j)

/-- Uniform temporality of a metric family. -/
@[expose] def Stable (g : T → Met) (A : Set T) :=
  ∃ K, ∀ x ∈ A, ∀ z, z ≠ 0 → Temporal (g x z) ∧ temporalSize (g x z) ≤ K

variable {g v : T → Met}

omit [Trial] [TopologicalSpace T] in
theorem Stable.comp {W : Type} {B : Set W}
    (h : Stable g A) {u : W → T} (m : Set.MapsTo u B A) :
    Stable (fun x => g (u x)) B :=
  let ⟨_, k⟩ := h; ⟨_, fun _ hx => k _ (m hx)⟩

private theorem Stable.taylor (h : Stable g A) (hs : 5 ≤ s)
    (hg : Band (s+2) g A) (hv : Band (s+2) v A) (p : Jt ℝ × Jt ℝ → G)
    (hp : ∀ z, (met z.1).det ≠ 0 → CAt ⊤ p z) (hz : p 0 = 0) :
    Band s (fun x z => p (atx (g x) z, atx (v x) z)) A := by
  obtain ⟨K, h⟩ := h
  refine ((hg.atx hs).pair (hv.atx hs)).post_on (by price only [hs])
    ((isCompact_temporal 3 K).isClosed.preimage (met_cont.comp continuous_fst))
    ?_ p (fun z hz => hp _ hz.1.lorentz.det) hz
  intro x hx z hz
  have t := h x hx z hz
  change Temporal (met (atx (g x) z)) ∧ temporalSize (met (atx (g x) z)) ≤ K
  rwa [atx_met t.1.lorentz.symm]

theorem Stable.band_L (h : Stable g A) (hs : 5 ≤ s)
    (hg : Band (s+2) g A) (hv : Band (s+2) v A) :
    Band s (fun x => L (g x) (g x) (v x)) A := by
  refine h.taylor hs hg hv (fun z => lin z.1 z.1 z.2) ?_ (by simp [lin])
  intro z hz
  simp only [lin, cx_real]
  have hc := (l_smooth hz hz).chain (x := z) (f := fun y => (y.1, y.1)) (by unfold CAt; fun_prop)
  unfold CAt at hc ⊢
  fun_prop

theorem Stable.band_Q (h : Stable g A) (hs : 5 ≤ s)
    (hg : Band (s+2) g A) (hv : Band (s+2) v A) :
    Band s (fun x => Q (g x) (v x) (v x)) A := by
  refine h.taylor hs hg hv (fun z => quad z.1 z.2 z.2) ?_ (by simp [quad])
  intro z hz
  simp only [quad, cx_real]
  have hc := q_smooth hz
  unfold CAt at hc ⊢
  fun_prop

theorem Stable.band_T (h : Stable g A) (hs : 5 ≤ s)
    (hg : Band (s+2) g A) (hv : Band (s+2) v A) :
    Band s (fun x => Tay.T (g x) (v x) (v x) (v x)) A := by
  refine h.taylor hs hg hv (fun z => cub z.1 z.2 z.2 z.2) ?_ (by simp [cub])
  intro z hz
  simp only [cub, cx_real]
  have hc := t_smooth hz
  unfold CAt at hc ⊢
  fun_prop

end

/-! ## Command fields -/

namespace Band
open Red

private theorem packed {f : T → GasDir} (h : Band s f A) :
    Band s (fun x => pack (f x)) A := by
  refine h.via pack ⟨1, fun y r b => ?_⟩ ?_
  · rw [one_mul]
    exact ⟨⟨(congrArg (_ * ·) (b.1.1.zeroX _)).trans (mul_zero _), b.1.2⟩, b.2⟩
  · exact fun _ _ _ _ => funext fun _ => mul_sub ..

open Red.Sheath in
/-- Recover pointwise continuity from continuity after packing:
evaluate at a momentum scaled into the window and use homogeneity. -/
theorem chart_gas {f : T → GasDir} (h : Band s f A) (hs : 3 < s) :
    Chart s f A := by
  refine ⟨continuousOn_pi.mpr fun y => continuousOn_pi.mpr fun p => ?_, h.box⟩
  obtain ⟨a, ha, hw⟩ := exists_window
  have c : ContinuousOn (fun x => unpackAt 2 a (pack (f x)) y p) A := by
    by_cases h0 : y = 0 ∨ p = 0
    · simp only [unpackAt, ite_eq_left h0]; exact continuousOn_const
    simp only [unpackAt, ite_eq_right h0]
    exact continuousOn_const.mul (continuousOn_pi.mp (h.packed.cont (by price only [hs])) _)
  apply (c.div_const (window a)).congr
  intro x hx
  dsimp only
  rw [unpackAt_pack (h.has x hx).1 (zero_lt_one.trans ha), Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, mul_div_cancel_left₀ _ hw]

theorem chart_cmd {f : T → Cmd} (h : Band s f A) (hs : 3 < s) :
    Chart s f A :=
  (h.fst.chart_gas hs).prod ((h.snd.fst.chart (by price only [hs])).prod
    (h.snd.snd.chart (by price only [hs])))

theorem chart_cell {f : T → Cell} (h : Band s f A) (hs : 3 < s) :
    Chart s f A :=
  (h.fst.chart (by price only [hs])).prod (h.snd.chart_cmd hs)

end Band

/-! ## Local reduction operators -/

section

variable {g h v : T → Met}
open Red

private theorem Band.reg {f : T → X 4 → E} (b : Band s f A)
    {n : ℕ} (l : (n:ℝ)+4 < s) {x : T} (hx : x ∈ A) :
    COn n (f x) {0}ᶜ :=
  ((b.has x hx).c (by price only [l])).2

private theorem Stable.metric (q : Stable g A) (b : Band s g A)
    {n : ℕ} (l : (n:ℝ)+4 < s) {x : T} (hx : x ∈ A)
    (z) (hz : z ≠ 0) : MetricAt n (g x) z :=
  let ⟨_, k⟩ := q
  ⟨b.reg l hx z hz,
    (eventually_ne_nhds hz).mono fun z hz => (k x hx z hz).1.lorentz.symm,
    (k x hx z hz).1.lorentz.det⟩

theorem Stable.ein (q : Stable g A) (hs : 5 ≤ s)
    (b : Band (s+2) g A) :
    Band s (fun x => Red.E (g x)) A := by
  refine (q.taylor hs b b (fun z => Tay.E z.1) ?_ ?_).congr ?_
  · intro z hz
    exact (Tay.E_smooth hz).chain (f := Prod.fst) (by unfold CAt; fun_prop)
  · simpa only [Tay.base_linear.map_zero] using! Tay.E_base 0
  · intro x hx
    exact funext fun z => (E_atx (q.metric b (n := 2) (by price only [hs]) hx z)).symm

theorem Stable.inverse (q : Stable g A) (hs : 5 ≤ s) (b : Band s g A) :
    Band s (fun x z => (g x z).inv) A :=
  let ⟨_, k⟩ := q
  b.post_on (by price only [hs]) (isCompact_temporal 3 _).isClosed k Mat.inv
    (fun _ hx => Mat.smoothAt_inv hx.1.lorentz.det) Mat.inv_zero

theorem Band.entry (b : Band s g A) (i j : Fin 4) :
    Band s (fun x z => g x z i j) A :=
  (b.clm (.proj i)).clm (.proj j)

private theorem Band.total {f : Fin 4 → T → X 4 → ℝ} (b : ∀ i, Band s (f i) A) :
    Band s (fun x z => ∑ i, f i x z) A := by
  simpa only [← Finset.sum_apply] using! (Band.sum (b := Finset.univ) fun i _ => b i)

private theorem Band.scale {f : T → X 4 → ℝ} (b : Band s f A) (c : ℝ) :
    Band s (fun x z => c * f x z) A :=
  b.clm (ContinuousLinearMap.mul ℝ ℝ c)

theorem Band.C (b : Band (s+1) g A) (hs : 5 ≤ s) :
    Band s (fun x => C (g x)) A := by
  refine Band.pi fun i => (Band.total fun j => ((b.rpd hs j).entry j i)).congr ?_
  intro x _
  ext
  simp [Red.C, DSS.rpd, Finset.mul_sum]

private theorem Band.half (b : Band (s+1) g A) (hs : 5 ≤ s)
    (j k l : Fin 4) :
    Band s (fun x z => len z *
      (pd j (g x) z k l + pd k (g x) z j l - pd l (g x) z j k) / 2) A := by
  let w i := b.rpd hs i
  refine (((((w j).entry k l).add ((w k).entry j l)).sub
    ((w l).entry j k)).scale 2⁻¹).congr ?_
  intro x _
  ext z
  simp only [Pi.sub_apply, Pi.add_apply, DSS.rpd, Pi.smul_apply, smul_eq_mul]
  ring

private theorem Stable.gamma (q : Stable g A) (hs : 5 ≤ s)
    (b : Band (s+1) g A) (i j k : Fin 4) :
    Band s (fun x z => Γ (g x) z i j k) A := by
  have w := q.inverse hs (b.lower (by price))
  refine (Band.total fun l => (w.entry i l).mul (b.half hs j k l) (by price only [hs])).congr ?_
  intro x _
  ext z
  simp only [Γ, christ, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

namespace Stable

theorem divergence (q : Stable g A) (hs : 5 ≤ s)
    (b : Band (s+1) g A) (c : Band (s+1) v A) :
    Band s (fun x => D (g x) (v x)) A := by
  have m : ((4:ℕ):ℝ) / 2 < s := by price only [hs]
  have w : Band s v A := c.lower (by price)
  refine Band.pi fun i => ((((c.C hs).clm (.proj i)).sub
    (Band.total fun j => ((Band.direction j).scale 2).mul (w.entry j i) m)).add
      (Band.total fun j => Band.total fun k =>
        (q.gamma hs b i j k).mul (w.entry j k) m)).congr ?_
  intro x hx
  ext z
  exact (D_eq (c.reg (n := 1) (by price only [hs]) hx z) i).symm

theorem ddiv (q : Stable g A) (hs : 5 ≤ s)
    (b : Band (s+1) g A) (w : Band (s+1) h A) (c : Band s v A) :
    Band s (fun x => dD (g x) (h x) (v x)) A := by
  have m : ((4:ℕ):ℝ) / 2 < s := by price only [hs]
  have i := q.inverse hs (b.lower (by price))
  have d (j k l : Fin 4) : Band s (fun x z => dΓ (g x) (h x) z j k l) A := by
    refine (Band.total fun p => (i.entry j p).mul ((w.half hs k l p).sub
      (Band.total fun r => ((w.lower (by price)).entry p r).mul (q.gamma hs b r k l) m)) m).congr ?_
    intro x hx
    ext z
    exact (dΓ_eq (q.metric b (n := 1) (by price only [hs]) hx z)
      (w.reg (n := 1) (by price only [hs]) hx z) j k l).symm
  refine Band.pi fun j => (Band.total fun k => Band.total fun l =>
    (d j k l).mul (c.entry k l) m).congr ?_
  intro x _
  ext z
  exact (dD_eq j).symm

variable {f : T → Vec}

theorem weight (q : Stable g A) (hs : 5 ≤ s)
    (b : Band s g A) (cv : Band s v A) (cf : Band s f A) :
    Band s (fun x z => ((g x z).inv.mm (v x z)).mv (f x z)) A := by
  have m : ((4:ℕ):ℝ) / 2 < s := by price only [hs]
  exact Band.pi fun i => Band.total fun j =>
    (Band.total fun k => ((q.inverse hs b).entry i k).mul (cv.entry k j) m).mul
      (cf.clm (.proj j)) m

end Stable
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
