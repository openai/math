module

public import OAI.Analysis.AsymptoticField.GaugeSpace.FirstVariation
public import OAI.Analysis.AsymptoticField.NI
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.UltrametricContinuousFunctions

/-!
# Ribbon algebra

A ribbon is a pair of nearly internal histories (indexed by side, a
boolean), with dual-number values and sup norm. `ev` evaluates on a
side at a time in `tape`; we also make it total outside the tape, for
convenience, but don't prescribe values there.

Thus each ribbon bundles nominal values and test variations,
for the retarded and advanced rules. This algebra has
a Rota–Baxter primitive operator, integrating variations
from side-specific endpoints (`pump`).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.NormEstimates

namespace OAI.Analysis

/-! ## Dual numbers -/

@[expose] public noncomputable section
namespace AsymptoticField.RibbonResponse
open AsymptoticField FirstVariation Set
open scoped FastCol

variable [Scale]

abbrev Duet := Tgt 𝓡

scoped instance : NormedAlgebra 𝓡 Duet where
  __ : Algebra 𝓡 Duet := inferInstanceAs (Algebra 𝓡 (DualNumber 𝓡))
  norm_smul_le r x := (fun x : 𝓡 × 𝓡 => norm_smul_le r x) x

scoped instance : Model Duet (fun _ => ℝ × ℝ) :=
  inferInstanceAs (Model (𝓡 × 𝓡) _)

scoped instance : ModelVectorSpace Duet (fun _ => ℝ × ℝ) :=
  inferInstanceAs (ModelVectorSpace (𝓡 × 𝓡) _)

scoped instance : Inv Duet := ⟨fun x => both (base x)⁻¹ (-((base x)⁻¹^2) * var x)⟩

fast_space 𝓡 Duet
fast_instances Duet [CommRing, Ring, Semiring, One, Mul]
scoped instance (priority := high) : IsUltrametricDist Duet := inferInstance
scoped instance (priority := high) : CompleteSpace Duet := inferInstance

@[simp] theorem base_in (r : 𝓡) : base (algebraMap 𝓡 Duet r) = r := rfl
@[simp] theorem var_in (r : 𝓡) : var (algebraMap 𝓡 Duet r) = 0 := rfl

@[simp] theorem base_smul (r : 𝓡) (x : Duet) : base (r • x) = r * base x := rfl
@[simp] theorem var_smul (r : 𝓡) (x : Duet) : var (r • x) = r * var x := rfl

@[simp] theorem base_inv (x : Duet) : base x⁻¹ = (base x)⁻¹ := rfl
@[simp] theorem var_inv (x : Duet) : var x⁻¹ = -((base x)⁻¹^2) * var x := rfl

theorem duet_mul_inv {x : Duet} (hx : base x ≠ 0) : x * x⁻¹ = 1 := by
  refine stereo_ext (by simp [hx]) ?_
  simp
  field_simp
  ring

end AsymptoticField.RibbonResponse

namespace AsymptoticField
open AsymptoticField FirstVariation RibbonResponse Set
open scoped FastCol

variable [Scale]

section

variable {A : Type} {A₀ : ℕ → Type} [Model A A₀] {s : Set A} {f g : A → Duet}

theorem NearlyInternalOn.dbase (h : NearlyInternalOn f s) :
    NearlyInternalOn (fun a => base (f a)) s :=
  NearlyInternalOn.fst (Y := 𝓡) (Z := 𝓡) h

theorem NearlyInternalOn.dvar (h : NearlyInternalOn f s) : NearlyInternalOn (fun a => var (f a)) s :=
  NearlyInternalOn.snd (Y := 𝓡) (Z := 𝓡) h

theorem NearlyInternalOn.dboth {f g : A → 𝓡} (h : NearlyInternalOn f s) (k : NearlyInternalOn g s) :
    NearlyInternalOn (fun a => bothS (f a) (g a)) s :=
  h.prod k

theorem NearlyInternalOn.dmul (h : NearlyInternalOn f s)
    (k : NearlyInternalOn g s) : NearlyInternalOn (fun a => f a * g a) s :=
  (h.dbase.mul k.dbase).dboth ((h.dbase.mul k.dvar).add (h.dvar.mul k.dbase))

theorem NearlyInternalOn.dinv (h : NearlyInternalOn f s) (ne : ∀ a ∈ s, base (f a) ≠ 0) :
    NearlyInternalOn (fun a => (f a)⁻¹) s :=
  (h.dbase.inv ne).dboth (((h.dbase.inv ne).pow 2).neg.mul h.dvar)

end

section

variable {f : 𝓡 → Duet}

theorem Disc.dbase (h : Disc f) : Disc (fun a => base (f a)) :=
  h.map (ContinuousLinearMap.fst 𝓡 𝓡 𝓡)
theorem Disc.dvar (h : Disc f) : Disc (fun a => var (f a)) :=
  h.map (ContinuousLinearMap.snd 𝓡 𝓡 𝓡)

theorem Disc.dboth {f g : 𝓡 → 𝓡} (h : Disc f) (k : Disc g) :
    Disc (fun a => bothS (f a) (g a)) :=
  h.prodMk k

theorem Disc.dinv (h : Disc f) (bd : ∀ z, ‖z‖ < 1 → ‖base (f z)‖ ≤ ‖base (f 0)‖) :
    Disc (fun z => (f z)⁻¹) :=
  let a := (Disc.dbase h).inv_of_norm_le bd
  (Disc.dboth a) (((a.pow 2).neg).mul (Disc.dvar h))

end
end AsymptoticField

end

/-! ## Ribbon algebra -/

noncomputable section
namespace AsymptoticField.RibbonResponse
open AsymptoticField FirstVariation Set Filter
open scoped FastCol
open BoundedContinuousFunction

variable [Scale]

/-- Unit-cost time interval. -/
public class Blade where
  a : 𝓡
  b : 𝓡
  ab : a < b
  bd : ∀ t ∈ Icc a b, ‖t‖ ≤ 1

variable [Blade]
public abbrev tape := Icc Blade.a Blade.b

public theorem tape_left : Blade.a ∈ tape := left_mem_Icc.mpr Blade.ab.le
public theorem tape_right : Blade.b ∈ tape := right_mem_Icc.mpr Blade.ab.le

structure Mark where
  side : Bool
  t : 𝓡
  ht : t ∈ tape

instance : TopologicalSpace Mark := ⊥
instance : DiscreteTopology Mark := ⟨rfl⟩
instance : Nonempty Mark := ⟨false, _, tape_left⟩

def atTime (s : Bool) (t : 𝓡) : Mark :=
  if h : t ∈ tape then ⟨s, t, h⟩ else ⟨s, _, tape_left⟩

abbrev Raw := Mark →ᵇ Duet

def space : Subalgebra 𝓡 Raw where
  carrier := {f | ∀ s, NearlyInternalOn (fun t => f (atTime s t)) tape}
  add_mem' h k s := (h s).add (k s)
  mul_mem' h k s := (h s).dmul (k s)
  algebraMap_mem' _ _ := NearlyInternalOn.const _

/-- Paired dual-number-valued NI histories. -/
@[implicit_reducible] public def Ribbon := ↥space

@[no_expose] public instance : NormedCommRing Ribbon :=
  show NormedCommRing ↥space from inferInstance
@[no_expose] public instance : NormedAlgebra 𝓡 Ribbon :=
  show NormedAlgebra 𝓡 ↥space from inferInstance

/-- Evaluation on a side, at a time. -/
public def ev (s : Bool) (t : 𝓡) (x : Ribbon) : Duet := x.val (atTime s t)

public theorem ni_ev (x : Ribbon) (s : Bool) : NearlyInternalOn (fun t => ev s t x) tape :=
  x.property s

public theorem norm_ev_le (s : Bool) (t : 𝓡) (x : Ribbon) : ‖ev s t x‖ ≤ ‖x‖ :=
  norm_coe_le_norm x.val _

public theorem ribbon_norm_le {x : Ribbon} {C : ℝ}
    (h : ∀ s, ∀ t ∈ tape, ‖ev s t x‖ ≤ C) : ‖x‖ ≤ C := by
  refine (norm_le_of_nonempty (f := x.val)).mpr ?_
  rintro ⟨s, t, ht⟩
  have b : ‖x.val (atTime s t)‖ ≤ C := h s t ht
  rw [atTime, dite_eq_left ht] at b
  exact b

theorem closed : IsClosed (space : Set Raw) := by
  apply IsSeqClosed.isClosed
  intro x y hx hy s
  refine niOn_of_tendstoUniformlyOn (fun n => hx n s)
    (Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_)
  exact (Metric.tendsto_nhds.mp hy ε hε).mono fun _ h t _ =>
    (dist_coe_le_dist _).trans_lt ((dist_comm ..).trans_lt h)

public instance : CompleteSpace Ribbon := @IsClosed.completeSpace_coe _ _ _ _ closed

omit [Blade] in
/-- Uniform bound for NI Duet pairs. -/
theorem pair_bounded {A : Type} {A₀ : ℕ → Type} [Model A A₀]
    {X : Set A} (hX : KSet X) {f : Bool → A → Duet} (h : ∀ s, NearlyInternalOn (f s) X) :
    ∃ C, ∀ s, ∀ a ∈ X, ‖f s a‖ ≤ C := by
  obtain ⟨c, -, ha⟩ := hX.exists_bound (h false)
  obtain ⟨d, -, hb⟩ := hX.exists_bound (h true)
  refine ⟨max c d, ?_⟩
  rintro (_ | _) t ht
  · exact le_max_of_le_left (ha t ht)
  · exact le_max_of_le_right (hb t ht)

public theorem ribbon_exists {f : Bool → 𝓡 → Duet} (h : ∀ s, NearlyInternalOn (f s) tape) :
    ∃ x, ∀ s, ∀ t ∈ tape, ev s t x = f s t := by
  obtain ⟨C, hC⟩ := pair_bounded kSet_Icc h
  let y : Raw := ofNormedAddCommGroup (fun m => f m.side m.t)
    continuous_of_discreteTopology C (fun m => hC _ _ m.ht)
  have he (s t) (ht : t ∈ tape) : y (atTime s t) = f s t := by
    rw [atTime, dite_eq_left ht]; rfl
  exact ⟨⟨y, fun s => (h s).congr (fun {_} => he s _)⟩, he⟩

end AsymptoticField.RibbonResponse

end

/-!
## Calculus on ribbon families

We use the natural model on ribbons (representatives that work at
all times and on both sides). NI families are exactly those jointly
NI in the parameter and time. A disc in ribbon space may be tested
via evaluations.
-/

@[expose] public noncomputable section
namespace AsymptoticField.RibbonResponse
open AsymptoticField FirstVariation Set
open scoped FastCol

variable [Scale] [Blade]

fast_space 𝓡 Ribbon
fast_instances Ribbon [CommRing, Ring, Semiring, One, Mul, Algebra 𝓡]

section

variable (s : Bool) (t : 𝓡) (x y : Ribbon)

theorem ev_zero : ev s t 0 = 0 := Eq.refl _
theorem ev_one : ev s t 1 = 1 := Eq.refl _
theorem ev_add : ev s t (x + y) = ev s t x + ev s t y := Eq.refl _
theorem ev_sub : ev s t (x - y) = ev s t x - ev s t y := Eq.refl _
theorem ev_neg : ev s t (-x) = -ev s t x := Eq.refl _
theorem ev_mul : ev s t (x * y) = ev s t x * ev s t y := Eq.refl _
theorem ev_smul (r : 𝓡) : ev s t (r • x) = r • ev s t x := Eq.refl _
theorem ev_sq : ev s t (x^2) = ev s t x ^ 2 := by rw [sq, sq, ev_mul]

end

theorem ribbon_ext {x y : Ribbon} (h : ∀ s, ∀ t ∈ tape, ev s t x = ev s t y) : x = y := by
  apply sub_eq_zero.mp
  exact norm_le_zero_iff.mp (ribbon_norm_le (fun s t ht => by
    rw [ev_sub, h s t ht, sub_self, norm_zero]))

instance : IsUltrametricDist Ribbon := inferInstanceAs (IsUltrametricDist ↥space)

def evL (s : Bool) (t : 𝓡) : Ribbon →L[𝓡] Duet :=
  let l : Ribbon →ₗ[𝓡] Duet := ⟨⟨ev s t, ev_add s t⟩, fun _ _ => ev_smul ..⟩
  l.mkContinuous 1 fun x =>
    (norm_ev_le ..).trans (one_mul ‖x‖).symm.le

@[simp] theorem evL_apply (s : Bool) (t : 𝓡) (x : Ribbon) : evL s t x = ev s t x := rfl

open Classical in
/-- Pack a pair of histories into a ribbon (or zero if impossible). -/
def pack (f : Bool → 𝓡 → Duet) : Ribbon :=
  if h : ∀ s, NearlyInternalOn (f s) tape then (ribbon_exists h).choose else 0

theorem ev_pack {f : Bool → 𝓡 → Duet} (h : ∀ s, NearlyInternalOn (f s) tape)
    (s : Bool) {t : 𝓡} (ht : t ∈ tape) : ev s t (pack f) = f s t := by
  rw [pack, dite_eq_left h]
  exact (ribbon_exists h).choose_spec _ _ ht

instance : Model Ribbon (fun _ => Bool → ℝ → ℝ × ℝ) where
  rel v x := ∀ s, RepOn (fun i => v i s) (fun t => ev s t x) tape
  sound' h k := ribbon_ext fun s t ht =>
    (h s ht (represents_reprSeq t)).eq (k s ht (represents_reprSeq t))
  exists' x := ⟨fun i s => (ni_ev x s).choose i, fun s => (ni_ev x s).choose_spec⟩

section

variable {A : Type} {A₀ : ℕ → Type} [Model A A₀] {S : Set A} {f g : A → Ribbon}

theorem _root_.OAI.Analysis.AsymptoticField.NearlyInternalOn.ribbon_ev
    (h : NearlyInternalOn f S) (s : Bool) :
    NearlyInternalOn (fun p => ev s p.2 (f p.1)) (S ×ˢ tape) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨fun i p => v i p.1 s p.2, fun _ _ hp hr => hv hp.1 hr.1 s hp.2 hr.2⟩

theorem ribbon_ni (h : ∀ s, NearlyInternalOn (fun p => ev s p.2 (f p.1)) (S ×ˢ tape)) :
    NearlyInternalOn f S := by
  refine ⟨fun i a s t => (h s).choose i (a, t), ?_⟩
  intro a b hb hr s t u hu ht
  exact (h s).choose_spec (x := fun i => (a i, t i)) (z := (b, u)) ⟨hb, hu⟩ ⟨hr, ht⟩

theorem ribbon_bounded (hS : KSet S) (h : NearlyInternalOn f S) :
    ∃ C, ∀ a ∈ S, ‖f a‖ ≤ C := by
  obtain ⟨C, hC⟩ := pair_bounded (hS.prod kSet_Icc) h.ribbon_ev
  exact ⟨C, fun a ha => ribbon_norm_le fun s t ht => hC s (a, t) ⟨ha, ht⟩⟩

end

theorem _root_.OAI.Analysis.AsymptoticField.Disc.ribbon_ev {f : 𝓡 → Ribbon}
    (h : Disc f) (s : Bool) (t : 𝓡) : Disc (fun z => ev s t (f z)) :=
  h.map (evL s t)

theorem ribbon_disc {f : 𝓡 → Ribbon}
    (h : ∀ s, ∀ t ∈ tape, Disc (fun z => ev s t (f z))) : Disc f :=
  (disc_iff_family (fun p : Bool × tape => evL p.1 p.2) (fun _ _ =>
    ⟨fun h _ => (norm_ev_le ..).trans h,
      fun h => ribbon_norm_le fun s t ht => h (s, ⟨t, ht⟩)⟩)).mpr fun p => h _ _ p.2.property

open Filter Topology in
/-- A pointwise derivative lifts if it varies nearly internally. -/
theorem ribbon_deriv {f g : 𝓡 → Ribbon} (hf : NearlyInternal f) (hg : NearlyInternal g)
    (d : ∀ s, ∀ t ∈ tape, ∀ z, HasDerivAt (fun z => ev s t (f z)) (ev s t (g z)) z) :
    HasDerivAt f (g 0) 0 := by
  refine hasDerivAt_iff_isLittleO_nhds_zero.mpr (.of_bound fun ε he => ?_)
  refine (eventually_all.mpr ?_).mono fun z h => ribbon_norm_le h
  intro s
  obtain ⟨δ, hd, close⟩ := (hg.ribbon_ev s).kuniform
    ((kSet_singleton (y := 0)).prod kSet_Icc) (prod_mono (subset_univ _) Subset.rfl) he
  filter_upwards [Metric.ball_mem_nhds (0 : 𝓡) hd] with z hz t ht
  rw [ev_sub, ev_sub, ev_smul, mul_comm ε]
  have h := ((hf.ribbon_ev s).holdRight ht).dc_segment (x := 0) (v := 1)
    (fun _ _ => (d s t ht _).hasFDerivAt.hasFDerivWithinAt) (fun _ _ => mem_univ _)
    (w := ev s t (g 0)) (A := ε) (t := z)
  simp at h ⊢
  apply h
  intro r hr
  rw [← dist_eq_norm]
  have hdz : ‖z‖ < δ := by simpa [Metric.mem_ball] using hz
  exact (close (0, t) ⟨rfl, ht⟩ (r, t) ⟨mem_univ _, ht⟩
    (by simpa [Prod.dist_eq, hd] using (dc_norm_step hr).trans_lt hdz)).le

/-- Nominal never vanishes, so we can invert. -/
def Clear (x : Ribbon) := ∀ s, ∀ t ∈ tape, base (ev s t x) ≠ 0

instance : Inv Ribbon := ⟨fun x => pack fun s t => (ev s t x)⁻¹⟩

theorem ev_inv {x : Ribbon} (hx : Clear x) (s : Bool) {t : 𝓡} (ht : t ∈ tape) :
    ev s t x⁻¹ = (ev s t x)⁻¹ :=
  ev_pack (fun s => (ni_ev x s).dinv (hx s)) s ht

theorem Clear.mul_inv {x : Ribbon} (hx : Clear x) : x * x⁻¹ = 1 :=
  ribbon_ext fun s t ht => by rw [ev_mul, ev_inv hx s ht, ev_one, duet_mul_inv (hx s t ht)]

end AsymptoticField.RibbonResponse

namespace AsymptoticField
open RibbonResponse FirstVariation Set
open scoped FastCol

variable [Scale] [Blade]

section
variable {A : Type} {A₀ : ℕ → Type} [Model A A₀] {S : Set A} {f g : A → Ribbon}

theorem NearlyInternalOn.hadd (h : NearlyInternalOn f S)
    (k : NearlyInternalOn g S) : NearlyInternalOn (fun a => f a + g a) S :=
  ribbon_ni fun s => ((h.ribbon_ev s).add (k.ribbon_ev s)).congr fun _ _ => ev_add ..

theorem NearlyInternalOn.hsub (h : NearlyInternalOn f S)
    (k : NearlyInternalOn g S) : NearlyInternalOn (fun a => f a - g a) S :=
  ribbon_ni fun s => ((h.ribbon_ev s).sub (k.ribbon_ev s)).congr fun _ _ => ev_sub ..

theorem NearlyInternalOn.hmul (h : NearlyInternalOn f S)
    (k : NearlyInternalOn g S) : NearlyInternalOn (fun a => f a * g a) S :=
  ribbon_ni fun s => ((h.ribbon_ev s).dmul (k.ribbon_ev s)).congr fun _ _ => ev_mul ..

theorem NearlyInternalOn.hsmul {c : A → 𝓡} (hc : NearlyInternalOn c S) (h : NearlyInternalOn f S) :
    NearlyInternalOn (fun a => c a • f a) S :=
  ribbon_ni fun s => (hc.liftLeft.smul (h.ribbon_ev s)).congr fun _ _ => ev_smul ..

theorem NearlyInternalOn.hsq (h : NearlyInternalOn f S) : NearlyInternalOn (fun a => (f a)^2) S := by
  simp only [sq]
  exact h.hmul h

theorem NearlyInternalOn.hinv (h : NearlyInternalOn f S) (clear : ∀ a ∈ S, Clear (f a)) :
    NearlyInternalOn (fun a => (f a)⁻¹) S :=
  ribbon_ni fun s => ((h.ribbon_ev s).dinv (fun _ hp => clear _ hp.1 s _ hp.2)).congr
    fun _ hp => ev_inv (clear _ hp.1) s hp.2

end

theorem Disc.hinv {f : 𝓡 → Ribbon} (h : Disc f)
    (clear : ∀ z, ‖z‖ < 1 → Clear (f z))
    (bd : ∀ z, ‖z‖ < 1 → ∀ s, ∀ t ∈ tape,
      ‖base (ev s t (f z))‖ ≤ ‖base (ev s t (f 0))‖) :
    Disc (fun z => (f z)⁻¹) :=
  ribbon_disc fun s t ht => (Disc.dinv (Disc.ribbon_ev h s t) (fun z hz => bd z hz s t ht)).congr
    fun z hz => (ev_inv (clear z hz) s ht).symm

end AsymptoticField

/-! ## Notation for components, positivity and constants -/

namespace AsymptoticField.RibbonResponse
open AsymptoticField FirstVariation Set
open scoped FastCol

variable [Scale] [Blade]

namespace Ribbon

/-- Nominal value. -/
def n (x : Ribbon) (s : Bool) (t : 𝓡) := base (ev s t x)

/-- Variation. -/
def v (x : Ribbon) (s : Bool) (t : 𝓡) := var (ev s t x)

theorem ext {x y : Ribbon}
    (hn : ∀ s, ∀ t ∈ tape, x.n s t = y.n s t)
    (hv : ∀ s, ∀ t ∈ tape, x.v s t = y.v s t) : x = y :=
  ribbon_ext fun s t ht => stereo_ext (hn s t ht) (hv s t ht)

variable (x y : Ribbon) (s : Bool) (t r : 𝓡)

theorem n_ni : NearlyInternalOn (x.n s) tape := (ni_ev x s).dbase
theorem v_ni : NearlyInternalOn (x.v s) tape := (ni_ev x s).dvar
theorem n_le : ‖x.n s t‖ ≤ ‖x‖ := (norm_base_le _).trans (norm_ev_le ..)
theorem v_le : ‖x.v s t‖ ≤ ‖x‖ := (norm_var_le _).trans (norm_ev_le ..)

@[simp] theorem n_zero : n (0) s t = 0 := Eq.refl _
@[simp] theorem n_one : n (1) s t = 1 := Eq.refl _
@[simp] theorem n_add : n (x + y) s t = x.n s t + y.n s t := Eq.refl _
@[simp] theorem n_sub : n (x - y) s t = x.n s t - y.n s t := Eq.refl _
@[simp] theorem n_neg : n (-x) s t = -x.n s t := Eq.refl _

@[simp] theorem n_mul : n (x * y) s t = x.n s t * y.n s t := Eq.refl _
@[simp] theorem n_smul : n (r • x) s t = r * x.n s t := Eq.refl _

@[simp] theorem v_zero : v (0) s t = 0 := Eq.refl _
@[simp] theorem v_one : v (1) s t = 0 := Eq.refl _
@[simp] theorem v_add : v (x + y) s t = x.v s t + y.v s t := Eq.refl _
@[simp] theorem v_sub : v (x - y) s t = x.v s t - y.v s t := Eq.refl _
@[simp] theorem v_neg : v (-x) s t = -x.v s t := Eq.refl _

@[simp] theorem v_mul : v (x * y) s t = x.v s t * y.n s t + x.n s t * y.v s t := by
  unfold v n
  rw [ev_mul, var_mul]
@[simp] theorem v_smul : v (r • x) s t = r * x.v s t := Eq.refl _
@[simp] theorem n_sq : n (x^2) s t = x.n s t ^ 2 := by rw [sq, sq, n_mul]

end Ribbon

theorem Clear.n_inv {x : Ribbon} (hx : Clear x) (s : Bool) {t} (ht : t ∈ tape) :
    (x⁻¹).n s t = (x.n s t)⁻¹ := by
  unfold Ribbon.n
  rw [ev_inv hx s ht, base_inv]

/-- Inclusion of a constant. -/
def note (r : 𝓡) : Ribbon := algebraMap 𝓡 Ribbon r

theorem ev_note (s : Bool) (t r : 𝓡) : ev s t (note r) = algebraMap 𝓡 Duet r := Eq.refl _

theorem note_mul (r : 𝓡) (x : Ribbon) : note r * x = r • x :=
  (Algebra.smul_def ..).symm

@[simp] theorem note_zero : note 0 = 0 := map_zero _
@[simp] theorem note_one : note 1 = 1 := map_one _

@[simp] theorem note_n (s : Bool) (t r : 𝓡) : (note r).n s t = r := by
  rw [Ribbon.n, ev_note, base_in]
@[simp] theorem note_v (s : Bool) (t r : 𝓡) : (note r).v s t = 0 := by
  rw [Ribbon.v, ev_note, var_in]

theorem _root_.OAI.Analysis.AsymptoticField.NearlyInternalOn.note
    {A : Type} {A₀ : ℕ → Type} [Model A A₀] {S : Set A} {f : A → 𝓡} (h : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => note (f x)) S :=
  (h.hsmul (NearlyInternalOn.const 1)).congr fun _ _ => by dsimp only; rw [← note_mul, mul_one]

/-- Nominal positive. -/
def Bright (x : Ribbon) : Prop := ∀ s, ∀ t ∈ tape, 0 < x.n s t

theorem Bright.clear {x : Ribbon} (h : Bright x) : Clear x := fun s t ht => (h s t ht).ne'

/-- Sum of squares (common denominator in shear formulas). -/
def tone (u v : Ribbon) := u^2 + v^2

@[simp] theorem tone_n (s : Bool) (t : 𝓡) (u v : Ribbon) :
    (tone u v).n s t = u.n s t ^ 2 + v.n s t ^ 2 := by simp [tone]

theorem Bright.tone {v : Ribbon} (hv : Bright v) (u : Ribbon) : Bright (tone u v) := by
  intro s t ht
  rw [tone_n]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hv s t ht) 2)

/-! ## Taking primitives -/

theorem subtape {a b : 𝓡} (ha : a ∈ tape) (hb : b ∈ tape) : uIcc a b ⊆ tape :=
  ordConnected_Icc.uIcc_subset ha hb

theorem tape_le {t : 𝓡} (ht : t ∈ tape) : ‖t‖ ≤ 1 := Blade.bd t ht

theorem tape_intervalIntegral_le {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f tape)
    {C : ℝ} (hb : ∀ t ∈ tape, ‖f t‖ ≤ C)
    {a b} (ha : a ∈ tape) (he : b ∈ tape) :
    ‖intervalIntegral a b f‖ ≤ C := by
  refine norm_intervalIntegral_le_short (hf.mono (subtape ha he)) ?_
    (fun t ht => hb t (subtape ha he ht))
  exact um_sub (tape_le he) (tape_le ha)

/-- Starting point for variation primitives (`false`: retarded; `true`: advanced). -/
def tip (s : Bool) : 𝓡 := if s then Blade.b else Blade.a

theorem tip_mem (s : Bool) : tip s ∈ tape := by
  cases s
  · exact tape_left
  · exact tape_right

private def spool (x : Ribbon) : Ribbon :=
  pack fun s t => both (intervalIntegral Blade.a t (x.n s)) (intervalIntegral (tip s) t (x.v s))

theorem tape_intervalIntegral_ni {f : 𝓡 → 𝓡} (hf : NearlyInternalOn f tape) {a} (ha : a ∈ tape) :
    NearlyInternalOn (fun t => intervalIntegral a t f) tape :=
  hf.intervalIntegral_right ordConnected_Icc ha

section
variable (s : Bool) {t : 𝓡} (ht : t ∈ tape) (x : Ribbon)
include ht

private theorem spool_ev : ev s t (spool x) =
    both (intervalIntegral Blade.a t (x.n s)) (intervalIntegral (tip s) t (x.v s)) :=
  ev_pack (fun _ => (tape_intervalIntegral_ni (x.n_ni _) tape_left).dboth
    (tape_intervalIntegral_ni (x.v_ni _) (tip_mem _))) s ht

private theorem spool_n : (spool x).n s t = intervalIntegral Blade.a t (x.n s) :=
  congrArg base (spool_ev s ht x)

private theorem spool_v : (spool x).v s t = intervalIntegral (tip s) t (x.v s) :=
  congrArg var (spool_ev s ht x)
end

private theorem spool_le (x : Ribbon) : ‖spool x‖ ≤ ‖x‖ :=
  ribbon_norm_le fun s t ht => by
    rw [spool_ev s ht, norm_tgt, base_both, var_both]
    exact max_le
      (tape_intervalIntegral_le (x.n_ni _) (fun _ _ => x.n_le ..) tape_left ht)
      (tape_intervalIntegral_le (x.v_ni _) (fun _ _ => x.v_le ..) (tip_mem _) ht)

private theorem spool_add (x y : Ribbon) : spool (x + y) = spool x + spool y := by
  apply Ribbon.ext <;> intro s t ht
  · rw [Ribbon.n_add, spool_n s ht, spool_n s ht, spool_n s ht,
      funext (x.n_add y s)]
    exact intervalIntegral_add ((x.n_ni s).mono (subtape tape_left ht))
      ((y.n_ni s).mono (subtape tape_left ht))
  · rw [Ribbon.v_add, spool_v s ht, spool_v s ht, spool_v s ht,
      funext (x.v_add y s)]
    exact intervalIntegral_add ((x.v_ni s).mono (subtape (tip_mem _) ht))
      ((y.v_ni s).mono (subtape (tip_mem _) ht))

private theorem spool_smul (r : 𝓡) (x : Ribbon) : spool (r • x) = r • spool x := by
  apply Ribbon.ext <;> intro s t ht
  · rw [Ribbon.n_smul, spool_n s ht, spool_n s ht,
      funext (fun u => x.n_smul s u r)]
    exact intervalIntegral_smul ((x.n_ni s).mono (subtape tape_left ht)) r
  · rw [Ribbon.v_smul, spool_v s ht, spool_v s ht,
      funext (fun u => x.v_smul s u r)]
    exact intervalIntegral_smul ((x.v_ni s).mono (subtape (tip_mem _) ht)) r

/-- Rota–Baxter operator: primitive for the two test rules. -/
@[no_expose] def pump : Ribbon →L[𝓡] Ribbon :=
  let l : Ribbon →ₗ[𝓡] Ribbon := ⟨⟨spool, spool_add⟩, spool_smul⟩
  l.mkContinuous 1 fun x => (spool_le x).trans (one_mul _).symm.le

theorem pump_n (s : Bool) {t} (ht : t ∈ tape) (x : Ribbon) :
    (pump x).n s t = intervalIntegral Blade.a t (x.n s) := spool_n s ht x

theorem pump_v (s : Bool) {t} (ht : t ∈ tape) (x : Ribbon) :
    (pump x).v s t = intervalIntegral (tip s) t (x.v s) := spool_v s ht x

section
variable {A : Type} {A₀ : ℕ → Type} [Model A A₀] {S : Set A}

theorem _root_.OAI.Analysis.AsymptoticField.NearlyInternalOn.pump
    {f : A → Ribbon} (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun a => pump (f a)) S := by
  refine ribbon_ni fun s => ?_
  have h := hf.ribbon_ev s
  exact ((h.dbase.intervalIntegral_joint ordConnected_Icc tape_left).dboth
    (h.dvar.intervalIntegral_joint ordConnected_Icc (tip_mem s))).congr
      fun p hp => spool_ev s hp.2 (f p.1)
end

@[simp] theorem pump_n_left (x : Ribbon) (s : Bool) : (pump x).n s Blade.a = 0 := by
  rw [pump_n s tape_left, intervalIntegral_same]

@[simp] theorem pump_v_tip (x : Ribbon) (s : Bool) : (pump x).v s (tip s) = 0 := by
  rw [pump_v s (tip_mem _), intervalIntegral_same]

theorem derivative_n (x : Ribbon) (s : Bool) {t} (ht : t ∈ tape) :
    HasDerivWithinAt ((pump x).n s) (x.n s t) tape t :=
  (hasDerivWithinAt_intervalIntegral ordConnected_Icc (x.n_ni s) tape_left ht).congr_of_mem
    (fun _ h => pump_n s h x) ht

theorem derivative_v (x : Ribbon) (s : Bool) {t} (ht : t ∈ tape) :
    HasDerivWithinAt ((pump x).v s) (x.v s t) tape t :=
  (hasDerivWithinAt_intervalIntegral ordConnected_Icc (x.v_ni s) (tip_mem s) ht).congr_of_mem
    (fun _ h => pump_v s h x) ht

private theorem tape_intervalIntegral_primitive {f F : 𝓡 → 𝓡}
    (hF : NearlyInternalOn F tape) {a b} (ha : a ∈ tape) (hb : b ∈ tape)
    (h0 : F a = 0) (hd : ∀ t ∈ tape, HasDerivWithinAt F (f t) tape t) :
    F b = intervalIntegral a b f := by
  rw [intervalIntegral_eq_sub_of_derivWithin ordConnected_Icc hF hd ha hb, h0, sub_zero]

/-- Integration by parts, including the test variations. -/
theorem pump_rb (x y : Ribbon) : pump x * pump y = pump (pump x * y) + pump (pump y * x) := by
  rw [← map_add]
  apply Ribbon.ext <;> intro s t ht
  · rw [pump_n s ht (pump x * y + pump y * x)]
    refine tape_intervalIntegral_primitive (Ribbon.n_ni ..) tape_left ht (by simp) ?_
    intro u hu
    rw [funext ((pump x).n_mul (pump y) s), Ribbon.n_add, Ribbon.n_mul, Ribbon.n_mul]
    exact ((derivative_n x s hu).mul (derivative_n y s hu)).congr_deriv (by ring)
  · rw [pump_v s ht (pump x * y + pump y * x)]
    refine tape_intervalIntegral_primitive (Ribbon.v_ni ..) (tip_mem s) ht (by simp) ?_
    intro u hu
    rw [funext ((pump x).v_mul (pump y) s), Ribbon.v_add, Ribbon.v_mul, Ribbon.v_mul]
    exact (((derivative_v x s hu).mul (derivative_n y s hu)).add
      ((derivative_n x s hu).mul (derivative_v y s hu))).congr_deriv (by ring)

end AsymptoticField.RibbonResponse

end

end OAI.Analysis
