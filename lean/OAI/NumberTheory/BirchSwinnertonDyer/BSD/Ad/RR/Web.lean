module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR.Bundle
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# A gluing obstruction in a Banach space

For an open cover Uᵢ, let B be bounded patch data bᵢ, and A its subspace of
data trivial modulo holomorphic functions on each patch and a common
function independent of the patch. A is closed by compactness and Liouville.

The quotient Q can hold a linear obstruction to realizing locally
specified singularities globally. Here we define the representative relation.
We also record a vector power series helper.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
open RS Set Filter Topology Metric

open scoped ENNReal

/-- Patch web. For convenience, always index by points of the base. -/
structure Web (X : Type) [TopologicalSpace X] where
  U : X → Set X
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, x ∈ U x

namespace Web

/-- Entries are b(i,x), indexed everywhere (unused outside patches). -/
abbrev B (X : Type) : Type := lp (fun _ : X × X => ℂ) ∞

variable {X : Type} [TopologicalSpace X] [Surface X]

def row (b : B X) (i : X) (x : X) : ℂ := b (i,x)

private lemma hadd {f g : X → ℂ} {x : X} (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (f + g) x := by
  obtain ⟨c,hc⟩ := exists_chart x
  rw [holAt_chart_symm c hc] at *
  exact hf.add hg

variable (w : Web X)

/-- b represents model m, after adjustment by f. -/
def Has (b : B X) (m : X → X → ℂ) (f : X → ℂ) : Prop :=
  ∀ i, ∀ x ∈ w.U i, HolAt (row b i + f - m x) x

namespace Has
variable {w} {b c : B X} {m n : X → X → ℂ} {f g : X → ℂ}

lemma add (h : w.Has b m f) (h' : w.Has c n g) : w.Has (b+c) (m+n) (f+g) := by
  intro i x hx
  change HolAt (row b i + row c i + _ - (m x + n x)) x
  convert hadd (h i x hx) (h' i x hx) using 1
  abel

lemma smul (h : w.Has b m f) (t : ℂ) : w.Has (t • b) (t • m) (t • f) := by
  intro i x hx
  change HolAt (t • row b i + t • f - t • m x) x
  rw [← smul_add, ← smul_sub]
  exact regularGauge_hol.smul (h i x hx) t

lemma neg (h : w.Has b m f) : w.Has (-b) (-m) (-f) := by simpa using h.smul (-1)

lemma sub (h : w.Has b m f) (h' : w.Has c n g) : w.Has (b-c) (m-n) (f-g) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

lemma no_data : w.Has 0 m f ↔ ∀ x, HolAt (f - m x) x := by
  simp only [Has, show row (0:B X) = 0 from rfl, Pi.zero_apply, zero_add]
  exact ⟨fun h x => h _ x (w.cover x), fun h _ x _ => h x⟩

lemma const (a : ℂ) : w.Has 0 0 (fun _ => a) :=
  no_data.mpr (by simp)

lemma fits (h : w.Has b 0 f) : RegularGauge.Fits HolAt w.U f ‖b‖ := by
  intro i
  refine ⟨row b i + f, fun x hx => by simpa using h i x hx, ?_⟩
  intro x _
  rw [Pi.add_apply, add_comm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
  exact lp.norm_apply_le_norm (by simp) b _

end Has

def A : Submodule ℂ (B X) where
  carrier := {b | ∃ f, w.Has b 0 f}
  zero_mem' := ⟨_, Has.const 0⟩
  add_mem' := by
    rintro _ _ ⟨f,h⟩ ⟨g,h'⟩; exact ⟨f+g, by simpa using h.add h'⟩
  smul_mem' := by
    rintro t _ ⟨f,h⟩; exact ⟨t • f, by simpa using h.smul t⟩

lemma normal {b} (hb : b ∈ w.A) (x : X) : ∃ f, w.Has b 0 f ∧ f x = 0 := by
  obtain ⟨f,h⟩ := hb
  exact ⟨f - fun _ => f x, by simpa using h.sub (Has.const (f x)), sub_self _⟩

section
variable [CompactSpace X] [ConnectedSpace X]

lemma isClosed_A : IsClosed (w.A : Set (B X)) := by
  apply IsSeqClosed.isClosed
  intro b b₀ hb ht
  let x : X := Classical.arbitrary X
  choose f hf hx using fun n => w.normal (hb n) x
  obtain ⟨C,hC,hest⟩ := regularGauge_hol.estimate (U := w.U)
    (fun y => ⟨y,(w.isOpen y).mem_nhds (w.cover y)⟩) {x}
    (fun f hf hz y => (hol_constant hf y x).trans (hz _ rfl))
  obtain ⟨D,hD⟩ := ht.norm.bddAbove_range
  have hbnd n y : ‖f n y‖ ≤ C*D := (hest _ _ (hf n).fits
    (by rintro _ rfl; exact hx _) y).trans (mul_le_mul_of_nonneg_left (hD ⟨n,rfl⟩) hC.le)
  let l := Ultrafilter.of (atTop (α := ℕ))
  have hlim y : ∃ a, Tendsto (fun n => f n y) (l : Filter ℕ) (𝓝 a) := by
    obtain ⟨a,_,ha⟩ := (isCompact_closedBall (0:ℂ) (C*D)).ultrafilter_le_nhds
      (l.map (fun n => f n y))
      (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall fun n => by simpa using hbnd n y)))
    exact ⟨a,ha⟩
  choose f₀ hlim using hlim
  refine ⟨f₀, ?_⟩
  intro i y hy
  rw [Pi.zero_apply, sub_zero]
  have hm := montel ((w.isOpen i).mem_nhds hy)
    (f := fun n => row (b n) i + f n) (g := row b₀ i + f₀)
    (C := D + C * D) (l := (l : Filter ℕ)) (fun n z hz => by simpa using hf n i z hz)
  refine (hm ?_ ?_).1
  · intro n z _
    exact (norm_add_le ..).trans (add_le_add
      ((lp.norm_apply_le_norm (by simp) (b n) _).trans (hD ⟨n,rfl⟩)) (hbnd n z))
  · intro z _
    exact (((lp.evalCLM ℂ (fun _ => ℂ) ∞ (i,z)).continuous.tendsto b₀).comp
      (ht.mono_left (Ultrafilter.of_le _))).add (hlim z)

attribute [instance] isClosed_A

end

/-- Obstruction space. -/
abbrev Q : Type := (B X) ⧸ (w.A)

def proj : B X →L[ℂ] w.Q :=
  w.A.mkQ.mkContinuous 1 (fun x => (one_mul ‖x‖).symm ▸ Submodule.Quotient.norm_mk_le _ x)

lemma norm_proj_le (b : B X) : ‖w.proj b‖ ≤ ‖b‖ := Submodule.Quotient.norm_mk_le _ _

lemma proj_eq_zero (b : B X) : w.proj b = 0 ↔ ∃ f, w.Has b 0 f :=
  Submodule.Quotient.mk_eq_zero _

/-- Model m represented by q, via some bounded patch data. -/
def Rep (m : X → X → ℂ) (q : w.Q) : Prop :=
  ∃ b f, w.Has b m f ∧ w.proj b = q

namespace Rep

variable {w} {m n : X → X → ℂ} {q r : w.Q}

lemma add (h : w.Rep m q) (h' : w.Rep n r) : w.Rep (m+n) (q+r) := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,h',rfl⟩ := h'
  exact ⟨_,_,h.add h',map_add ..⟩

lemma sub (h : w.Rep m q) (h' : w.Rep n r) : w.Rep (m-n) (q-r) := by
  obtain ⟨_,_,h,rfl⟩ := h
  obtain ⟨_,_,h',rfl⟩ := h'
  exact ⟨_,_,h.sub h',map_sub ..⟩

lemma smul (h : w.Rep m q) (c : ℂ) : w.Rep (c • m) (c • q) := by
  obtain ⟨_,_,h,rfl⟩ := h
  exact ⟨_,_,h.smul c,map_smul ..⟩

lemma zero (w : Web X) : w.Rep 0 0 := ⟨_,_,Has.const 0,map_zero ..⟩

lemma unique (h : w.Rep m q) (h' : w.Rep m r) : q = r := by
  obtain ⟨b,f,hf,he⟩ : w.Rep 0 (q-r) := by simpa using h.sub h'
  exact sub_eq_zero.mp (he.symm.trans ((w.proj_eq_zero b).mpr ⟨f,hf⟩))

lemma zero_iff : w.Rep m 0 ↔ ∃ f, ∀ x, HolAt (f - m x) x := by
  constructor
  · rintro ⟨b,f,hf,hq⟩
    obtain ⟨g,hg⟩ := (w.proj_eq_zero b).mp hq
    exact ⟨f-g, Has.no_data (w:=w) |>.mp (by simpa using hf.sub hg)⟩
  · rintro ⟨_,hf⟩; exact ⟨0,_,Has.no_data.mpr hf,map_zero ..⟩

end Rep

end Web

/-- Power series on a disk, with coefficient bound. -/
structure Wheel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (r : ℝ) where
  c : ℕ → E
  pos : 0 < r
  bound : ∃ C : ℝ, ∀ n, ‖c n‖ * r^n ≤ C

namespace Wheel

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F] {r : ℝ} (p : Wheel E r)

def series : FormalMultilinearSeries ℂ ℂ E := fun n =>
  (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ).smulRight (p.c n)

def fn : ℂ → E := p.series.sum

lemma series_apply (n : ℕ) (z : ℂ) : p.series n (fun _ => z) = z^n • p.c n := by
  simp [series]

lemma radius_ge : ENNReal.ofReal r ≤ p.series.radius := by
  obtain ⟨C,h⟩ := p.bound
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro n
  simpa [series, p.pos.le] using h n

variable [CompleteSpace E]
lemma has : HasFPowerSeriesOnBall p.fn p.series 0 (.ofReal r) :=
  let h := ENNReal.ofReal_pos.mpr p.pos
  (p.series.hasFPowerSeriesOnBall (h.trans_le p.radius_ge)).mono h p.radius_ge

lemma hasSum {z : ℂ} (hz : ‖z‖ < r) :
    HasSum (fun n => z^n • p.c n) (p.fn z) := by
  have : z ∈ eball 0 (ENNReal.ofReal r) := by simpa
  simpa only [series_apply, zero_add] using p.has.hasSum this

lemma analyticAt {z : ℂ} (hz : ‖z‖ < r) : AnalyticAt ℂ p.fn z :=
  p.has.analyticOnNhd z (by simpa)

lemma c_eq_zero (h : p.fn =ᶠ[𝓝 0] 0) (n : ℕ) : p.c n = 0 := by
  have he := p.has.hasFPowerSeriesAt.eq_zero_of_eventually h
  have h' := p.series_apply n 1
  rw [he] at h'
  simpa using h'.symm

def map (L : E →L[ℂ] F) : Wheel F r where
  c n := L (p.c n)
  pos := p.pos
  bound := by
    obtain ⟨C,h⟩ := p.bound
    refine ⟨‖L‖ * C, fun n => ?_⟩
    apply (mul_le_mul_of_nonneg_right (L.le_opNorm _) (pow_nonneg p.pos.le _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)

lemma fn_map [CompleteSpace F] (L : E →L[ℂ] F) {z : ℂ} (hz : ‖z‖ < r) :
    (p.map L).fn z = L (p.fn z) := by
  apply ((p.map L).hasSum hz).unique
  simpa [map] using L.hasSum (p.hasSum hz)

end Wheel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def residual (V : Submodule ℂ E) : E →L[ℂ] E ⧸ V :=
  V.mkQ.mkContinuous 1 (fun x => (one_mul ‖x‖).symm ▸ Submodule.Quotient.norm_mk_le _ x)

lemma residual_eq_zero (V : Submodule ℂ E) (x : E) : residual V x = 0 ↔ x ∈ V :=
  Submodule.Quotient.mk_eq_zero _

lemma norm_residual (V : Submodule ℂ E) (x : E) : ‖residual V x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le _ _

lemma Wheel.c_mem [CompleteSpace E] {r : ℝ} (p : Wheel E r) (V : Submodule ℂ E)
    (hV : IsClosed (V : Set E)) (h : ∀ᶠ z in 𝓝 0, p.fn z ∈ V) (n : ℕ) : p.c n ∈ V := by
  apply (residual_eq_zero V _).mp
  apply (p.map (residual V)).c_eq_zero _ n
  filter_upwards [h, ball_mem_nhds (0:ℂ) p.pos] with z hz hr
  exact (p.fn_map _ (by simpa using hr)).trans ((residual_eq_zero V _).mpr hz)

lemma Wheel.fn_mem [CompleteSpace E] {r : ℝ} (p : Wheel E r) (V : Submodule ℂ E)
    (hV : IsClosed (V : Set E)) (h : ∀ n, p.c n ∈ V) {z : ℂ} (hz : ‖z‖ < r) : p.fn z ∈ V :=
  hV.mem_of_tendsto (p.hasSum hz) (.of_forall (fun _ => V.sum_mem fun _ _ => V.smul_mem _ (h _)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RR
