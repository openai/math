module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.EstimatesAndMoods
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Impulse.Tile
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Relations

/-! # Classes for synchronized evolving fields -/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Impulse
open Analysis.AsymptoticField Set Filter Topology TrigonometricField
open scoped FastPack

/-!
## Time axis and seams

A pair of fields will be required to agree before `start`. This is
a closed algebra condition. It behaves well with differentiation;
also the endpoint follows by continuity.
-/

section

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}
variable {p : Axis a}

/-- Agreement on a time region. -/
def Meets (p : Axis a) (s : Set 𝓡) (f g : TrigonometricField a) : Prop :=
  ∀ x ∈ a.dom, p.coord x ∈ s → f x = g x

namespace Meets

variable {f g u v : TrigonometricField a} {s : Set 𝓡}

lemma refl : Meets p s f f := fun _ _ _ => rfl

lemma add (hf : Meets p s f g) (hu : Meets p s u v) : Meets p s (f + u) (g + v) :=
  fun x hx ht => by simp only [TrigonometricField.add_apply, hf x hx ht, hu x hx ht]

lemma mul (hf : Meets p s f g) (hu : Meets p s u v) : Meets p s (f * u) (g * v) :=
  fun x hx ht => by simp only [TrigonometricField.mul_apply, hf x hx ht, hu x hx ht]

lemma pd (hf : Meets p s f g) (hs : IsOpen s) (v : X) :
    Meets p s (pd v f) (pd v g) := by
  intro x hx ht
  apply TrigonometricField.pd_congr hx hx
  filter_upwards [a.isOpen.mem_nhds hx, (p.coord.continuous.tendsto x)
    (hs.mem_nhds ht)] with y hy hy'
  exact hf _ hy hy'

lemma prim (hf : Meets p s f g) (hs : s.OrdConnected) {t : 𝓡}
    (ht : t ∈ p.span) (hts : t ∈ s) : Meets p s (p.prim t f) (p.prim t g) := by
  intro x hx hx'
  rw [p.prim_apply ht _ hx, p.prim_apply ht _ hx]
  refine intervalIntegral_congr (fun u hu => ?_)
  exact hf _ (p.set_mem hx (p.ordConnected.uIcc_subset ht (p.coord_mem hx) hu))
    (by rw [Axis.coord_set]; exact hs.uIcc_subset hts hx' hu)

lemma closed (p : Axis a) (s : Set 𝓡) :
    IsClosed {fg : TrigonometricField a × TrigonometricField a | Meets p s fg.1 fg.2} := by
  simp_rw [Meets, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq ((TrigonometricField.continuous_apply _).comp continuous_fst)
      ((TrigonometricField.continuous_apply _).comp continuous_snd)

end Meets

lemma Meets.iic {q : Axis a} {t : 𝓡} {f g : TrigonometricField a}
    (h : Meets q (Iio t) f g) : Meets q (Iic t) f g := by
  intro x hx ht
  rcases lt_or_eq_of_le ht with ht | ht
  · exact h x hx ht
  subst t
  have ht := q.coord_mem hx
  have he : (fun s => f (q.set x s)) =ᶠ[𝓝[<] (q.coord x)] fun s => g (q.set x s) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (q.isOpen.mem_nhds ht), self_mem_nhdsWithin]
      with s hs hs'
    exact h _ (q.set_mem hx hs) (by rwa [Axis.coord_set])
  simpa only [Axis.set_coord] using tendsto_nhds_unique_of_eventuallyEq
    (q.hasDerivAt_set f hx ht).continuousAt.continuousWithinAt
    (q.hasDerivAt_set g hx ht).continuousAt.continuousWithinAt he

variable [Params] [FarApart]

lemma length {t} (ht : t ∈ clock.dom) : ∀ s ∈ clock.dom, ‖s - t‖ ≤ duration := by
  intro s hs
  rw [← sub_add_sub_cancel s start]
  exact (IsUltrametricDist.norm_add_le_max ..).trans
    ((max_le (norm_sub_le hs) (by rw [norm_sub_rev]; exact norm_sub_le ht)).trans width_le)

/-- Time axis. -/
def watch := Axis.base clock clock_ord ⟨_, fun _ ht => norm_clock ht⟩
  (fun _ hv _ ht => um_smul_left ht hv)

abbrev axis := (watch.left physAxis).left physAxis

end

/-!
## The macro algebra and field classes

`Cloth` adds geometry (two directions and periods) to a time axis.
It has an associated macro algebra, but will also carry other field
classes `Weave` giving rise to moods.
-/

section

variable [Scale] [Params] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {b : Tile Y}

/-- For taking time primitives, and tracking two horizontal directions and periods. -/
structure Cloth (a : Tile X) where
  time : Axis a
  span : time.span = clock.dom
  dir : Bool → X
  lap : Bool → X
  cross : ∀ i, time.coord (dir i) = 0
  across : ∀ i, time.coord (lap i) = 0
  step : ∀ i, ∀ ⦃x⦄, x ∈ a.dom → ∀ t : 𝓡, x + t • dir i ∈ a.dom

namespace Cloth

variable (c : Cloth a)

def left (b : Tile Y) : Cloth (a.prod b) where
  time := c.time.left b
  span := c.span
  dir i := (c.dir i, 0)
  lap i := (c.lap i, 0)
  cross := c.cross
  across := c.across
  step i _ hx t := ⟨c.step i hx.1 t, by simpa using hx.2⟩

/-- Macro rate. -/
def Mild (f : TrigonometricField a) := ∀ i, Rate (c.dir i) (fun _ => ‖K‖) f

def Turns (f : TrigonometricField a) := ∀ i, Periodic (c.lap i) f

lemma ok (i) : a.RateOK (c.dir i) (fun _ => ‖K‖) where
  pos _ _ := norm_K_pos
  step _ hx := ⟨K⁻¹, norm_inv K, fun _ _ =>
    ⟨c.step i hx _, le_rfl⟩⟩
  stable _ _ _ _ _ _ := le_rfl

lemma closed : IsClosed {f | c.Mild f} := by
  simp only [Mild, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_rate (c.ok i)

lemma closed_turns : IsClosed {f | c.Turns f} := by
  simp only [Turns, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_periodic _ _

/-- Time derivative rates appropriate to the current slot. -/
abbrev Quick (f : TrigonometricField a) :=
  Rate c.time.dir (fun x => rate (c.time.coord x)) f

lemma mem_start : start ∈ c.time.span := c.span.symm ▸ start_mem

variable {c} {f g : TrigonometricField a}

/-
Unlike horizontal rates these may jump. Thus one-sided versions of the
`RateOK` arguments in Pack.Rate. Always interpolate pointing to
earlier (or equal) time.
-/
namespace Quick

variable [FarApart]

lemma promoted (h : c.Quick f) {x} (hx : x ∈ a.dom) :
    RateAt c.time.dir (rate (c.time.coord x)) f x ‖f‖ := by
  obtain ⟨A, hA⟩ := h
  let t := c.time.coord x
  let r := (rate t)⁻¹
  have hr := inv_pos.mpr (rate_pos t)
  let d := -cpowN (Real.log r)
  have hd : ‖d‖ = r := by rw [norm_neg, norm_cpowN_log hr]
  refine promote_segment (B := A) (rate_pos _) hd (fun s hs hs' => ?_)
  have ht : t + s * d ∈ c.time.span := by
    rw [c.span]
    apply clock_shift (c.span ▸ c.time.coord_mem hx)
    rw [add_sub_cancel_left, norm_mul, hd]
    exact (mul_lt_of_lt_one_left hr hs').trans_le
      ((inv_le_comm₀ (rate_pos _) width_pos).mpr (le_max_left ..))
  have hy : x + (s * d) • c.time.dir ∈ a.dom := by simpa [t] using c.time.dom hx ht
  refine ⟨hy, (hA _ hy).mono (rate_pos _).le (rate_mono ?_) le_rfl, norm_apply_le ..⟩
  have := mul_nonpos_of_nonneg_of_nonpos hs (show d ≤ 0 from neg_nonpos.mpr (cpowN_pos _).le)
  simpa

lemma closed (c : Cloth a) : IsClosed {f | c.Quick f} := by
  have e : ∀ f, c.Quick f ↔ ∀ x ∈ a.dom,
      RateAt c.time.dir (rate (c.time.coord x)) f x ‖f‖ :=
    fun _ => ⟨fun h _ => h.promoted, fun h => ⟨_, h⟩⟩
  simp_rw [e, RateAt, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iInter fun n =>
    isClosed_le (((continuous_apply x).comp (pdn c.time.dir n).continuous).norm)
      (continuous_norm.mul continuous_const)

lemma pd (h : c.Quick f) (v : X) : c.Quick (pd v f) := by
  obtain ⟨b, hb, hw⟩ := a.exists_cap v
  let w := b • v
  suffices Rate c.time.dir (fun x => rate (c.time.coord x)) (TrigonometricField.pd w f) from by
    have e := this.smul (algebraMap 𝓡 𝓒 b⁻¹)
    rwa [algebraMap_smul, pd_smul_dir, inv_smul_smul₀ hb] at e
  obtain ⟨s, hs, hs'⟩ : ∃ s, ‖s‖ = 1 ∧ s * c.time.coord w ≤ 0 :=
    (le_total (c.time.coord w) 0).elim
      (fun k => ⟨1, norm_one, by rwa [one_mul]⟩)
      (fun k => ⟨-1, by simp, by simpa⟩)
  refine ⟨‖f‖, fun x hx n => ?_⟩
  rw [pdn_pd]
  let g := pdn c.time.dir n f
  suffices RateAt w 1 g x (‖f‖ * rate (c.time.coord x) ^ n) by
    simpa using this.pd.val
  refine promote_segment (B := ‖g‖) one_pos (hs.trans (inv_one (G := ℝ)).symm) fun t ht ht' => ?_
  have hy : x + (t * s) • w ∈ a.dom :=
    a.step hx hw (by simpa [norm_mul, hs] using ht'.le)
  refine ⟨hy, .of_cap hw _ _, ((h.promoted hy).mono (rate_pos _).le (rate_mono ?_) le_rfl) n⟩
  rw [map_add, map_smul, smul_eq_mul, mul_assoc]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hs')

end Quick

namespace Mild

lemma add (h : c.Mild f) (k : c.Mild g) : c.Mild (f + g) := fun i => (h i).add (k i)

lemma mul (h : c.Mild f) (k : c.Mild g) : c.Mild (f * g) := fun i => (h i).mul (k i)

lemma of_zero (h : ∀ i, pd (c.dir i) f = 0) : c.Mild f :=
  fun i => Rate.of_pd_eq_zero (fun _ _ => (norm_nonneg _)) (h i)

lemma const (z : 𝓒) : c.Mild (const z) := of_zero (fun _ => pd_const _ _)

lemma map {d : Cloth b} (h : c.Mild f) (L : TrigonometricField a →L[𝓒] TrigonometricField b)
    (e : ∀ i g, pd (d.dir i) (L g) = L (pd (c.dir i) g)) :
    d.Mild (L f) := fun i => (h i).map_const L _ (e i)

lemma fst (h : c.Mild f) : (c.left b).Mild (fst f) :=
  h.map _ (fun _ _ => pd_fst _ _)

lemma slice {f : TrigonometricField (a.prod b)}
    (h : (c.left b).Mild f) (y : Y) : c.Mild (slice y f) :=
  h.map _ (fun _ _ => pd_slice _ _ _)

lemma prim (h : c.Mild f) {t} (ht : t ∈ c.time.span) : c.Mild (c.time.prim t f) :=
  h.map _ (fun i _ => c.time.pd_prim_perp ht _ (c.cross i))

lemma bound (h : c.Mild f) (i) : ‖pd (c.dir i) f‖ ≤ ‖K‖ * ‖f‖ := by
  apply norm_le
  intro x hx
  rw [mul_comm]
  simpa only [pdn_one, pow_one] using (h i).rateAt (c.ok i) hx 1

lemma pd (h : c.Mild f) (v : X) : c.Mild (pd v f) :=
  h.map _ (fun _ => pd_comm _ _)

end Mild

namespace Turns

lemma prim (h : c.Turns f) {t} (ht : t ∈ c.time.span) : c.Turns (c.time.prim t f) := by
  intro i x hx hx'
  have e : c.time.coord (x + c.lap i) = c.time.coord x := by simp [c.across]
  rw [c.time.prim_apply ht _ hx', c.time.prim_apply ht _ hx, e]
  refine intervalIntegral_congr fun s hs => ?_
  have hm := c.time.ordConnected.uIcc_subset ht (c.time.coord_mem hx) hs
  have k : c.time.set (x + c.lap i) s = c.time.set x s + c.lap i := by
    rw [Axis.set, Axis.set, e]; abel
  rw [k]
  exact h i (c.time.set_mem hx hm) (k ▸ c.time.set_mem hx' hm)

lemma fst (h : c.Turns f) : (c.left b).Turns (fst f) := fun i => (h i).fst _

lemma slice {f : TrigonometricField (a.prod b)}
    (h : (c.left b).Turns f) (y : Y) : c.Turns (slice y f) :=
  fun i => Periodic.slice (h i) y

end Turns
end Cloth

variable {c : Cloth a} {f g : TrigonometricField a}

/-- Flexible class such as macro, or one built from a moving-coordinate algebra. -/
structure Weave (c : Cloth a) where
  alg : Subalgebra 𝓒 (TrigonometricField a)
  closed : IsClosed (alg : Set (TrigonometricField a))
  pd : ∀ {f}, f ∈ alg → ∀ v, pd v f ∈ alg
  prim : ∀ {f}, f ∈ alg → ∀ {t}, t ∈ c.time.span → c.time.prim t f ∈ alg

open Cloth

def Cloth.major (c : Cloth a) : Weave c where
  alg := {
    carrier := {f | c.Mild f}
    algebraMap_mem' := Mild.const
    add_mem' := Mild.add
    mul_mem' := Mild.mul
  }
  closed := c.closed
  pd := Mild.pd
  prim h := Mild.prim h

namespace Weave

structure Fits (A : Weave c) (f : TrigonometricField a) : Prop where
  mem : f ∈ A.alg
  turns : c.Turns f
  real : star f = f
  pace : c.Quick f

/-- Synchronized pair for this class (also with other constraints including time rate). -/
structure Pair (A : Weave c) (f : Bool → TrigonometricField a) : Prop where
  fits : ∀ i, A.Fits (f i)
  seam : Meets c.time (Iio start) (f false) (f true)

variable {A : Weave c} {f g : Bool → TrigonometricField a}

lemma Pair.add (h : A.Pair f) (k : A.Pair g) : A.Pair (fun i => f i + g i) :=
  ⟨fun i =>
    have u := h.fits i
    have v := k.fits i
    ⟨A.alg.add_mem u.mem v.mem, fun j => (u.turns j).add (v.turns j),
      by rw [star_add, u.real, v.real], u.pace.add v.pace⟩,
    h.seam.add k.seam⟩

lemma Pair.mul (h : A.Pair f) (k : A.Pair g) : A.Pair (fun i => f i * g i) :=
  ⟨fun i =>
    have u := h.fits i
    have v := k.fits i
    ⟨A.alg.mul_mem u.mem v.mem, fun j => (u.turns j).mul (v.turns j),
      by rw [star_mul, u.real, v.real, mul_comm], u.pace.mul v.pace⟩,
    h.seam.mul k.seam⟩

lemma Fits.pair {f} (h : A.Fits f) : A.Pair (fun _ => f) :=
  ⟨fun _ => h, Meets.refl⟩

variable [FarApart]

def mood (A : Weave c) : Mood (TrigonometricField a) where
  alg := {
    carrier := {f | A.Pair f}
    add_mem' := Pair.add
    mul_mem' := Pair.mul
    algebraMap_mem' := fun z => Fits.pair
      ⟨A.alg.algebraMap_mem (algebraMap 𝓡 𝓒 z), fun _ => Periodic.const _, by
        change star (algebraMap 𝓡 (TrigonometricField a) z) = _
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, star_trivial]
        exact (Algebra.algebraMap_eq_smul_one _).symm,
        Rate.const (fun _ _ => (rate_pos _).le) _⟩
  }
  closed := by
    change IsClosed {f | A.Pair f}
    rw [isClosed_iff_forall_filter]
    intro f l _ hm ht
    have hm' : ∀ᶠ x in l, A.Pair x := le_principal_iff.mp hm
    have hi := tendsto_pi_nhds.mp (tendsto_id'.mpr ht)
    refine ⟨fun i => ?_,
      (Meets.closed _ _).mem_of_tendsto ((hi false).prodMk_nhds (hi true))
        (hm'.mono fun _ h => h.seam)⟩
    exact ⟨A.closed.mem_of_tendsto (hi i) (hm'.mono fun _ h => (h.fits i).mem),
      c.closed_turns.mem_of_tendsto (hi i) (hm'.mono fun _ h => (h.fits i).turns),
      tendsto_nhds_unique_of_eventuallyEq (hi i).star (hi i)
        (hm'.mono fun _ h => (h.fits i).real),
      (Quick.closed c).mem_of_tendsto (hi i) (hm'.mono fun _ h => (h.fits i).pace)⟩

lemma pair (h : f ∈ A.mood.alg) : A.Pair f :=
  h

lemma Pair.mem (h : A.Pair f) : f ∈ A.mood.alg :=
  h

lemma Fits.good {f r} (h : A.Fits f) (hn : ‖f‖ ≤ r) : Good A.mood (fun _ => f) r :=
  Good.const _ h.pair.mem hn

end Weave

end

/-!
## Operations on woven fields
-/

section

variable [Scale] [Params] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}
  {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {b : Tile Y} {c : Cloth a} {d : Cloth b}

namespace Weave

variable
  {A : Weave c} {B : Weave d} {f : Bool → TrigonometricField a}

lemma Pair.pull (hf : A.Pair f) {φ : Y → X} (m : b.Maps a φ)
    (comm : ∀ g, TrigonometricField.pd d.time.dir (pull m g) =
      pull m (TrigonometricField.pd c.time.dir g))
    (coord : ∀ y ∈ b.dom, c.time.coord (φ y) = d.time.coord y)
    (mem : ∀ i, pull m (f i) ∈ B.alg)
    (turns : ∀ i, d.Turns (pull m (f i))) :
    B.Pair (fun i => pull m (f i)) := by
  refine ⟨fun i => ⟨mem i, turns i, by rw [← pull_star, (hf.fits i).real], ?_⟩, ?_⟩
  · exact (hf.fits i).pace.carry _ comm (fun y hy =>
      ⟨_, m.mapsTo hy, congrArg rate (coord y hy).symm, fun _ => pull_apply _ _ hy⟩)
  · intro y hy ht
    rw [pull_apply _ _ hy, pull_apply _ _ hy]
    exact hf.seam _ (m.mapsTo hy) (by rwa [coord y hy])

variable {B : Weave (c.left b)}

lemma Pair.fst (hf : A.Pair f) (mem : ∀ i, fst (f i) ∈ B.alg) :
    B.Pair (fun i => fst (f i)) :=
  hf.pull .fst (fun _ => pd_fst ..) (fun _ _ => rfl) mem (fun i => (hf.fits i).turns.fst)

lemma Pair.slice {f : Bool → TrigonometricField (a.prod b)} (hf : B.Pair f)
    (y : Y) (mem : ∀ i, slice y (f i) ∈ A.alg) : A.Pair (fun i => slice y (f i)) :=
  hf.pull _ (fun _ => pd_slice ..) (fun _ _ => rfl) mem (fun i => (hf.fits i).turns.slice y)

lemma Pair.ret (hf : A.Pair f) : A.Pair (fun i => c.time.prim start (f i)) := by
  have ho := c.mem_start
  refine ⟨fun i => ?_, fun x hx ht =>
    hf.seam.iic.prim ordConnected_Iic ho le_rfl x hx (le_of_lt ht)⟩
  have h := hf.fits i
  refine ⟨A.prim h.mem ho, h.turns.prim ho, by rw [← c.time.prim_star ho, h.real], ?_⟩
  apply Rate.of_pd (inv_pos.mpr width_pos) (fun _ _ => le_max_left ..)
  rw [c.time.pd_prim ho]
  exact h.pace

lemma pair_fst (hf : c.major.Pair f) :
    (c.left b).major.Pair (fun i => fst (f i)) :=
  hf.fst fun i => Cloth.Mild.fst (hf.fits i).mem

variable [FarApart]

lemma Pair.pd (h : A.Pair f) (v : X) : A.Pair (fun i => TrigonometricField.pd v (f i)) :=
  ⟨fun i =>
    have u := h.fits i
    ⟨A.pd u.mem _, fun j => (u.turns j).pd _, by rw [← pd_star, u.real], u.pace.pd _⟩,
    h.seam.pd isOpen_Iio _⟩

lemma pd_works (A : Weave c) (v : X) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ g ∈ A.alg, ‖TrigonometricField.pd v g‖ ≤ C * ‖g‖) :
    Works A.mood A.mood (TrigonometricField.pd v) C :=
  Works.clm ((TrigonometricField.pd v).restrictScalars 𝓡)
    (fun _ h => (pair h).pd v)
    (fun _ h i => hb _ ((pair h).fits i).mem) hc

lemma ret (A : Weave c) : Works A.mood A.mood (c.time.prim start) duration :=
  Works.clm ((c.time.prim start).restrictScalars 𝓡)
    (fun _ h => (pair h).ret)
    (fun _ _ _ => c.time.norm_prim_le c.mem_start _ (by rw [c.span]; exact length start_mem))
    (Real.exp_pos _).le

lemma fresh (h : f ∈ A.mood.alg) :
    c.time.prim start (TrigonometricField.pd c.time.dir (f true - f false)) = f true - f false := by
  rw [c.time.prim_pd c.mem_start]
  refine sub_eq_self.mpr (TrigonometricField.ext fun _ hx => ?_)
  rw [pull_apply _ _ hx, TrigonometricField.sub_apply,
    (pair h).seam.iic _ (c.time.set_mem hx c.mem_start) (by rw [Axis.coord_set]; exact le_rfl),
    sub_self]
  rfl

lemma slice_works (c : Cloth a) (y : Y) :
    Works (c.left b).major.mood c.major.mood (slice y) 1 :=
  Works.clm ((slice y).restrictScalars 𝓡)
    (fun _ h => ((pair h).slice (A := c.major) y
      (fun i => Cloth.Mild.slice ((pair h).fits i).mem _)).mem)
    (fun _ _ _ => (norm_slice_le ..).trans_eq (one_mul _).symm) zero_le_one

lemma horizontal (c : Cloth a) (i) :
    Works c.major.mood c.major.mood (TrigonometricField.pd (c.dir i)) ‖K‖ :=
  c.major.pd_works _ (norm_nonneg _) (fun _ h => Cloth.Mild.bound h _)

end Weave

end

/-!
## Mixed estimates

In addition to any collection of cheap global directions,
fit one more direction (time) at the local rate.
-/

section

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {a : Tile X}

/-- Derivative contractive on members of a family. -/
def Free (P : TrigonometricField a → Prop) (v : X) := ∀ ⦃f⦄, P f → ‖pd v f‖ ≤ ‖f‖

namespace Free

variable {P Q : TrigonometricField a → Prop} {v w : X}

lemma smaller (h : Free P v) (k : ∀ ⦃f⦄, Q f → P f) : Free Q v :=
  fun _ f => h (k f)

lemma cap (h : v ∈ a.cap) : Free P v := fun _ _ => pd_bound h _

lemma add (h : Free P v) (k : Free P w) : Free P (v + w) := by
  intro f hf
  rw [pd_add_dir]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h hf) (k hf))

variable (closed : ∀ ⦃f⦄, P f → ∀ v, P (pd v f))
  {x : X} (hx : x ∈ a.dom)
include closed hx

lemma jet_plus (t : X) {r : ℝ} (hr : 0 < r)
    (rate : ∀ ⦃f⦄, P f → RateAt t r f x ‖f‖)
    {D : Set X} (split : ∀ u ∈ D, ∃ s : 𝓡, ‖s‖ ≤ r⁻¹ ∧ Free P (u - s • t))
    {f} (hf : P f) : JetBound D f x ‖f‖ := by
  refine ⟨(f.jet hx).reg, fun l hl => ?_⟩
  rw [← pds_apply _ _ hx]
  suffices RateAt t r (pds l f) x ‖f‖ from this.val
  induction l generalizing f with
  | nil => exact rate hf
  | cons u l ih =>
    obtain ⟨s, hs, k⟩ := split u (hl _ List.mem_cons_self)
    have hd : ∀ v ∈ l, v ∈ D := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    change RateAt _ _ (pd u (pds l f)) _ _
    rw [← sub_add_cancel u (s • t), pd_add_dir, pd_smul_dir, pd_through]
    refine RateAt.add ((ih (closed hf _) hd).mono_amp hr.le (k hf)) ?_
    have h := ((ih hf hd).pd).smul (algebraMap 𝓡 𝓒 s)
    rw [algebraMap_smul, norm_algebraMap', mul_left_comm] at h
    exact h.mono_amp hr.le
      (mul_le_of_le_one_right (norm_nonneg _) ((le_inv_mul_iff₀' hr).mp (by simpa using hs)))

end Free

variable [Params] {c : Cloth a} {f : TrigonometricField a} {x : X} {D : Set X}

lemma Free.horizontal (c : Cloth a) (i) {s : 𝓡} (hs : ‖s‖ ≤ ‖K‖⁻¹) :
    Free c.Mild (s • c.dir i) := by
  intro g hg
  rw [pd_smul_dir, norm_smul]
  exact (mul_le_mul hs (hg.bound i) (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))).trans
    (inv_mul_cancel_left₀ norm_K_pos.ne' _).le

variable [FarApart]

lemma Cloth.Quick.jet (h : c.Quick f) (hx : x ∈ a.dom)
    (k : ∀ u ∈ D, ∃ s : 𝓡, ‖s‖ ≤ (rate (c.time.coord x))⁻¹ ∧ u - s • c.time.dir ∈ a.cap) :
    JetBound D f x ‖f‖ :=
  Free.jet_plus (P := c.Quick) (fun _ hg => hg.pd) hx _ (rate_pos _)
    (fun _ hg => hg.promoted hx) (fun u hu => (k u hu).imp fun _ => And.imp_right Free.cap) h

omit [Params] [FarApart] in
lemma rate_of_jet {r : X → ℝ} (pos : ∀ x ∈ a.dom, 0 < r x) {D : X → Set X} {A : ℝ}
    (h : ∀ x ∈ a.dom, JetBound (D x) f x A)
    {v} (dir : ∀ x ∈ a.dom, ∀ s : 𝓡, ‖s‖ ≤ (r x)⁻¹ → s • v ∈ D x) :
    Rate v r f := by
  exact ⟨A, fun x hx => rateAt_of_jet hx (pos x hx) (h x hx) (dir x hx)⟩

end

end HarmonicTransfer.Impulse

end

end OAI.MathematicalPhysics.NavierStokes
