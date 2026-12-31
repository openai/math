module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# The diagram at the weld

Both effective sides as input (`Setup.Good`), the weld prepared at
the bottom (`Weld.Good`), with a deterministic map `compile` to
the individual slab Cauchy inputs. Compare Rg–Rh, especially Rh2.3.

Variation: one common-annulus weld, as we use the cylinder even on
the full future disk (including the part through the hole with
auxiliary matter).

Finally the API for building these setups and reading a draw after
realization (`Cache`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed
open CEFE Bichar

/-! ## Notation at the seam -/

/-- Temporal current read in cut coordinates. Both tensors are sent
from the cylinder; response stresses include any auxiliary. -/
def Plan.cutCharge (P : Plan) (ℓ : ℝ) (i : Side) (g s : Met) (x : V 3) :=
  current (sliceCoframe (P.cutMetric ℓ i g (tx 0 x)))
    (P.cutMetric ℓ i s (tx 0 x)) 0

namespace Slab

def data (s : Slab) := Coord.sliceData s.g 0

def old (s : Slab) (x : V 3) := (s.u (tx 0 x)).spatial

def baseMom (s : Slab) (x : V 3) := s.Y (tx 0 x) 0

end Slab

/-! ## Effective setup -/

/-- Requirements on one bottom disk. The temporal *auxiliary* current
`baseMom` is identified through the chamber as `cutCharge ... (cylDefect ...)`.
This extends even through the future hole, where the defect may be nonzero;
at guard points the chamber image must avoid auxiliary matter. -/
structure Base (s : Slab) (P : Plan) (ℓ : ℝ) (i : Side)
    (zone : Set (V 4)) (g : Met) (b : Glow) : Prop where
  one {x} : P.ρ x ≤ P.R →
    ∀ᶠ z in 𝓝 (tx 0 x),
      (s.u z).I = ((1, 0, 0) : Tcr) ∧
      Coord.einstein s.g z = s.X z + s.gas z
  canonical {x} : P.ρ x ≤ P.R →
    s.old x = adm 0 s.data x
  dark {x} : P.R / 4 ≤ P.ρ x → ‖x‖ ≤ 0.6 → s.f (tx 0 x) = 0
  gap {x} : P.ρ x ∈ Icc P.D P.R → s.X =ᶠ[𝓝 (tx 0 x)] 0
  chamber {x} : P.ρ x ≤ 4 * P.D →
    s.data x = P.cutData ℓ i g x ∧
    s.f (tx 0 x) = (fun p => b (P.cut ℓ i (tx 0 x)) (P.cutCross ℓ i g (tx 0 x) p)) ∧
    s.baseMom x = P.cutCharge ℓ i g (cylDefect g b) x
  outer {x} : P.ρ x ∈ Icc P.D (4 * P.D) → P.cut ℓ i (tx 0 x) ∈ interior zone
  foot {x} : tx 0 x ∈ s.guard →
    ‖x‖ ≤ 0.6 ∧ (P.ρ x ≤ 4 * P.D → P.cut ℓ i (tx 0 x) ∈ interior zone)

/-- Both effective spaces and a signed square root of the brightness
on the common annulus for fresh waves. -/
structure Setup where
  slab : Side → Slab
  root : V 3 → V 3 → ℝ

namespace Setup

structure Good (S : Setup) (n : ℕ) (P : Plan) (ℓ δ : ℝ)
    (zone : Set (V 4)) (g : Met) (b : Glow) : Prop where
  slabs (i) : (S.slab i).Good n δ
  clean : P.Clean n ℓ g
  room : 20 * P.D + 100 < P.R
  base (i) : Base (S.slab i) P ℓ i zone g b
  common {x} : P.ρ x ∈ Icc P.D P.R →
    (S.slab .future).data x = (S.slab .past).data.flipK x ∧
    ∀ p, (S.slab .future).f (tx 0 x) p = (S.slab .past).f (tx 0 x) (-p)
  rooted {x p} : P.ρ x ∈ Icc (2 * P.D) (P.R / 3) → p ≠ 0 →
    ContDiffAt ℝ n (Function.uncurry S.root) (x, p) ∧
    (S.slab .past).f (tx 0 x) p = S.root x p ^ 2

/-- Effective setups with uniform estimates as we vary seam offset. -/
structure Family (F : ℝ → Setup) (n : ℕ) (P : Plan) (δ : ℝ)
    (zone : Set (V 4)) (g : Met) (b : Glow) : Prop where
  pos : 0 < δ
  good {ℓ} : |ℓ| ≤ δ → (F ℓ).Good n P ℓ δ zone g b
  slabs (i) : Slab.Family (fun ℓ => (F ℓ).slab i) n δ
  cdRoot {ℓ x p} : |ℓ| ≤ δ → P.ρ x ∈ Icc (2 * P.D) (P.R / 3) → p ≠ 0 →
    ContDiffAt ℝ n
      (fun z : ℝ × V 3 × V 3 => (F z.1).root z.2.1 z.2.2) (ℓ, x, p)
  bright : ∃ x p, P.ρ x ∈ Ioo (3 * P.D) (3.5 * P.D) ∧
    ∀ ⦃ℓ⦄, |ℓ| ≤ δ → 0 < ((F ℓ).slab .past).f (tx 0 x) p

end Setup

/-! ## Weld -/

/-- Weld. New data and Lorentz-frame change in the inner region.
Both will be merged to unchanged exterior by the common radius `R/3`. -/
structure Weld where
  d : Side → Data
  L : Side → V 3 → Mat 4 4

namespace Weld

structure Good (w : Weld) (j : ℕ) (P : Plan) (ℓ : ℝ) (S : Setup)
    (zone : Set (V 4)) (g₁ : Met) : Prop where
  clean : P.Clean 3 ℓ g₁
  vacuum {z} : z ≠ 0 → z ∈ zone → Coord.einstein g₁ z = 0
  regular (i) {x} : P.ρ x < P.R / 2 →
    ContDiffAt ℝ j (w.d i) x ∧ (w.d i).ValidAt x ∧
    ContDiffAt ℝ j (w.L i) x ∧ LorentzBoost (w.L i x)
  seam (i) {x} : P.ρ x ≤ 2 * P.D → w.d i =ᶠ[𝓝 x] P.cutData ℓ i g₁
  vac (i) {x} : P.ρ x ∈ Ico (2 * P.D) (P.R / 2) → (w.d i).VacAt x
  common {x} : P.ρ x ∈ Ico (2 * P.D) (P.R / 2) →
    w.d .future x = (w.d .past).flipK x
  outer (i) {x} : P.ρ x ∈ Ioo (P.R / 3) (P.R / 2) →
    w.d i x = (S.slab i).data x ∧ w.L i x = 1

variable (w : Weld) (P : Plan) (S : Setup)

/-- Explicit slab input. The inside expression by boosting the ADM variables
is used through radius .4 R, unchanged outside at bottom. -/
def compile (i : Side) : Slab.Bottom :=
  let s := S.slab i
  {
    sp x :=
      let y := PDE.reduce x
      if P.ρ y < 0.4 * P.R then insertBoost (s.old y) (w.d i) (w.L i) y
      else (s.old y).toSplit
    mom x :=
      let y := PDE.reduce x
      if P.ρ y < 0.4 * P.R then w.L i y *ᵥ charge 0 (w.d i) y
      else s.baseMom y
  }

/-- Successful compilation of the two slab inputs.
In particular, `seam` identifies the auxiliary charge at bottom even
through the hole, this time using the *entire* Einstein tensor. -/
structure Compiled (k : ℕ) (ℓ : ℝ) (g₁ : Met) (i : Side) : Prop where
  initial : (S.slab i).Initial (w.compile P S i) k
  inside {x} : P.ρ x < P.R / 2 →
    (w.compile P S i).sp x = insertBoost ((S.slab i).old x) (w.d i) (w.L i) x
  seam {x} : P.ρ x ≤ 2 * P.D →
    (w.compile P S i).mom x =
      w.L i x *ᵥ P.cutCharge ℓ i g₁ (Coord.einstein g₁) x
  clear {x} : P.ρ x ∈ Icc P.D P.R → (w.compile P S i).mom x = 0
  outside {x} : P.R / 3 < P.ρ x → ‖x‖ ≤ 0.6 →
    (w.compile P S i).sp x = ((S.slab i).old x).toSplit ∧
    (w.compile P S i).mom x = (S.slab i).baseMom x

end Weld

/-! ## Effective closure and readback contract -/

open Geometry.Kernel

/-- Effective closure. Also verifies welding and recovery of the deck
from realization.

The future collar `U` can be chosen *in advance* of the realization
accuracy. The regularity `k` of the recovered draw depends only on
the regularity asked of the realization, not the choice of collar.
See `Draw.Valid` for how accuracy and regularity are used separately
(in particular, no convergence is required at the top order there).
-/
class Cache : Prop where
  compile {n P S ℓ δ zone g b w g₁ j k}
    (h : Setup.Good S n P ℓ δ zone g b)
    (hw : Weld.Good w j P ℓ S zone g₁)
    (hn : k + 8 ≤ n) (hj : k + 8 ≤ j) (i : Side) :
    w.Compiled P S k ℓ g₁ i

  make {n P zone g b} (hn : 80 ≤ n)
    (c : Plan.Under (n + 20) zone g b)
    (h : Plan.Ready P (n + 20) zone g b) :
    ∃ δ F U, Setup.Family F n P δ zone g b ∧ P.Collar U ∧
    ∀ M : ℝ, 2 ≤ M → ∃ τ ∈ Ioc 0 δ,
      ∀ ⦃ℓ w j g₁ k⦄, |ℓ| ≤ τ → 8 ≤ j →
      Weld.Good w j P ℓ (F ℓ) zone g₁ →
      ∀ (r : Side → Scale),
        (r .future).Good 0 →
        (r .future).reach * (r .future).K ^ 2 ≤ τ →
        (∀ i, ∃ u, ((F ℓ).slab i).Back (w.compile P (F ℓ) i) (k + 80) τ (r i) u) →
        ∃ d, Draw.Valid d k P U g₁ M (r .future)

/-! ## Helpers -/

variable {n k : ℕ} {P : Plan} {ℓ δ : ℝ} {zone : Set (V 4)} {g : Met} {b : Glow}
variable {x : V 3} {z : V 4}

namespace Setup

lemma Good.mono {S : Setup} (h : S.Good n P ℓ δ zone g b)
    (hk : k ≤ n) {γ : ℝ} (hγ : 0 < γ) (hle : γ ≤ δ) :
    S.Good k P ℓ γ zone g b :=
  { h with
    slabs := fun i => (h.slabs i).mono hk hγ hle
    clean := h.clean.of_le hk
    rooted := fun hx hp =>
      And.imp_left (·.of_le (by exact_mod_cast hk)) (h.rooted hx hp) }

lemma Family.mono {F : ℝ → Setup} (h : Family F n P δ zone g b)
    (hk : k ≤ n) {γ : ℝ} (hγ : 0 < γ) (hle : γ ≤ δ) :
    Family F k P γ zone g b where
  pos := hγ
  good hℓ := (h.good (hℓ.trans hle)).mono hk hγ hle
  slabs i := (h.slabs i).mono hk hγ hle
  cdRoot hℓ hx hp := (h.cdRoot (hℓ.trans hle) hx hp).of_le (by exact_mod_cast hk)
  bright := by
    obtain ⟨x,p,hx,hp⟩ := h.bright
    exact ⟨x,p,hx,fun _ hℓ => hp (hℓ.trans hle)⟩

end Setup

lemma Weld.Good.of_le {w : Weld} {S : Setup} (h : w.Good n P ℓ S zone g)
    (hk : k ≤ n) : w.Good k P ℓ S zone g :=
  { h with
    regular := by
      intro i x hx
      obtain ⟨hd,hv,hl,hb⟩ := h.regular i hx
      have hle : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
      exact ⟨hd.of_le hle,hv,hl.of_le hle,hb⟩ }

/-- Parametric Christoffel symbols. -/
lemma cdChrist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {k : ℕ∞ω} {x : E} {g : E → V d → Mat d d} {z : E → V d}
    (hg : ContDiffAt ℝ (k+1) (Function.uncurry g) (x, z x))
    (hz : ContDiffAt ℝ k z x) (hd : (g x (z x)).det ≠ 0) :
    ContDiffAt ℝ k (fun p => Coord.christ (g p) (z p)) x := by
  have hm := (hg.of_le le_self_add).comp x (contDiffAt_id.prodMk hz)
  have hc : ContDiffAt ℝ k (fun p i => pd i (g p) (z p)) x :=
    contDiffAt_pi.mpr fun i => (hg.fderiv hz le_rfl).clm_apply
      (contDiffAt_const (c := Pi.single i 1))
  have hj : ContDiffAt ℝ k Coord.christAlg (g x (z x), fun i => pd i (g x) (z x)) :=
    Coord.contDiffAt_christAlg hd
  exact hj.comp x (hm.prodMk hc)

/-- Parametric slice data. -/
lemma cdSliceData [SecondAPI]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {x : E} {g : E → Met} {t : E → ℝ} {y : E → V 3}
    (hg : ContDiffAt ℝ (k+1) (Function.uncurry g) (x, tx (t x) (y x)))
    (ht : ContDiffAt ℝ k t x) (hy : ContDiffAt ℝ k y x)
    (hs : Sliced (g x (tx (t x) (y x)))) :
    ContDiffAt ℝ k (fun p => Coord.sliceData (g p) (t p) (y p)) x := by
  have hz := ht.tx hy
  have hm := (hg.of_le le_self_add).comp x (contDiffAt_id.prodMk hz)
  have hc := cdChrist hg hz hs.det_ne
  simp only [Coord.sliceData, Coord.second, Coord.acc_tx]
  refine hm.sliceMetric.prodMk (contDiffAt_matrix.mpr fun i j => ?_)
  exact (hm.bil (hm.sliceNormal hs) (contDiffAt_pi.mpr fun a =>
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp hc a) _) _)).neg

lemma einstein_pullback [CurvatureAPI] {d : ℕ} {f : V d → V d} {x : V d}
    {g : V d → Mat d d}
    (hg : Coord.IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 3 f x) (hd : (jacmat f x).det ≠ 0) :
    Coord.einstein (Coord.pullback f g) x = Coord.pullback f (Coord.einstein g) x := by
  rw [Coord.einstein, hg.ricci_pullback hf hd, hg.scalar_pullback hf hd]
  simp only [Coord.pullback, Coord.einstein, sub_pull, smul_pull]

namespace Plan

lemma cutCharge_zero {i : Side} (P : Plan) (g : Met) {s : Met}
    (hs : s (P.cut ℓ i (tx 0 x)) = 0) :
    P.cutCharge ℓ i g s x = 0 := by
  simp only [cutCharge, cutMetric, Coord.pullback, hs, zero_pull, current_zero, Pi.zero_apply]

namespace Clean

variable (h : P.Clean n ℓ g)
include h

lemma large : 2 < P.B := by simpa [pat] using h.good.large

lemma D_pos : 0 < P.D := mul_pos (by norm_num) ((by norm_num : (0:ℝ) < 2).trans h.large)

lemma ne (i : Side) (x : V 3) : P.cut ℓ i (tx 0 x) ≠ 0 := cut_ne h.good i x

lemma isMetric (hz : z ≠ 0) : Coord.IsMetricAt n g z :=
  ⟨h.cd hz, (eventually_ne_nhds hz).mono fun _ hy => (h.sliced hy).isSymm,
    (h.sliced hz).det_ne⟩

lemma cutCharge_einstein [InitialAPI] [CurvatureAPI] (hn : 2 ≤ n) (i : Side) (x : V 3) :
    P.cutCharge ℓ i g (Coord.einstein g) x = charge 0 (P.cutData ℓ i g) x := by
  have hk : (2 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have e : Coord.einstein (P.cutMetric ℓ i g) (tx 0 x) =
      P.cutMetric ℓ i (Coord.einstein g) (tx 0 x) :=
    einstein_pullback ((h.isMetric (h.ne i x)).of_le hk)
      ((cd_cut h.good i).of_le (by decide)).contDiffAt
      (det_cut h.good i h.R_pos _)
  rw [cutData, charge_sliceData ((h.metric i x).of_le hk) (h.sliced_cut i x),
    e, mul_zero, zero_smul, sub_zero]
  rfl

lemma cdData [SecondAPI] (hn : k + 1 ≤ n) (i : Side) (x : V 3) :
    ContDiffAt ℝ k (fun p : ℝ × V 3 => P.cutData p.1 i g p.2) (ℓ,x) := by
  refine cdSliceData (x := (ℓ, x)) (t := fun _ => 0) (y := Prod.snd)
    (g := fun p => P.cutMetric p.1 i g) ?_ contDiffAt_const contDiffAt_snd (h.sliced_cut i x)
  have hx := cd_cutMetric h.large (h.cd (h.ne i x))
  exact (hx.of_le (by exact_mod_cast hn : (k : ℕ∞ω)+1 ≤ n)).comp ((ℓ, x), tx 0 x)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma valid [SecondAPI] (hn : 1 ≤ n) (i : Side) (x : V 3) :
    (P.cutData ℓ i g).ValidAt x :=
  ⟨(h.sliced_cut i x).sliceMetric_posDef,
    Coord.second_symm ((h.metric i x).of_le (by exact_mod_cast hn))
      (contDiffAt_const.tx contDiffAt_id) _⟩

lemma cdCharge {s : Met} (hn : k ≤ n) (i : Side) (x : V 3)
    (hs : ContDiffAt ℝ k s (P.cut ℓ i (tx 0 x))) :
    ContDiffAt ℝ k (fun p : ℝ × V 3 => P.cutCharge p.1 i g s p.2) (ℓ,x) := by
  have hm := cd_cutMetric h.large ((h.of_le hn).cd (h.ne i x))
  have he := (h.sliced_cut i x).contDiffAt_sliceCoframe.comp (ℓ, tx 0 x) hm
  have hy := cd_current he (h.sliced_cut i x).det_sliceCoframe_pos.ne'
    (cd_cutMetric h.large hs)
  have hb := hy.comp (ℓ, x)
    (contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).tx contDiffAt_snd))
  exact contDiffAt_pi.mp hb 0

end Clean
end Plan

namespace Slab

variable {s : Slab}

lemma Solves.time (h : s.Solves n z) : TimeFrame (s.e z) :=
  h.cof ▸ timeFrame_sliceCoframe h.sliced

lemma Solves.metric (h : s.Solves n z) : Coord.IsMetricAt n s.g z :=
  ⟨cd_rawmetric h.cd, .of_forall fun _ => (isSymm_eta 4).pull _, h.sliced.det_ne⟩

lemma margin_tx (hδ : 0 ≤ δ) (x : V 3) : tx 0 x ∈ margin δ :=
  slab_subset_margin hδ (by simp [slab])

lemma Good.bottom (h : s.Good n δ) (x : V 3) : s.Solves n (tx 0 x) :=
  h.solves (margin_tx h.pos.le _)

namespace Good

variable (h : s.Good n δ)
include h

lemma cdOld : ContDiff ℝ n s.old :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_cutSp (h.bottom _).cd

lemma cdBaseMom : ContDiff ℝ n s.baseMom := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have v := h.bottom x
  have hy : ContDiffAt ℝ n s.Y (tx 0 x) :=
    cd_current (cd_rawcof v.cd) v.time.det v.cdX
  exact (contDiffAt_pi.mp hy 0).comp x
    ((contDiffAt_const (c := (0 : ℝ))).tx contDiffAt_id)

variable [SecondAPI]

lemma cdData (hk : k + 1 ≤ n) : ContDiff ℝ k s.data := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have v := h.bottom x
  exact cdSliceData (g := fun _ => s.g) (t := fun _ => 0) (y := id)
    ((v.metric.of_le (by exact_mod_cast hk : (k : ℕ∞ω) + 1 ≤ n)).contDiffAt.comp
      (f := Prod.snd) (x,tx 0 x) contDiffAt_snd)
    contDiffAt_const contDiffAt_id v.sliced

lemma valid (hk : 1 ≤ n) (x : V 3) : s.data.ValidAt x :=
  ⟨(h.bottom x).sliced.sliceMetric_posDef,
    Coord.second_symm ((h.bottom x).metric.of_le (by exact_mod_cast hk))
      (contDiffAt_const.tx contDiffAt_id) _⟩

end Good

namespace Family

variable {v : ℝ → Slab} (h : Family v n δ) (hℓ : |ℓ| ≤ δ)
include h hℓ

lemma cdG (hz : z ∈ margin δ) :
    ContDiffAt ℝ n (fun p : ℝ × V 4 => (v p.1).g p.2) (ℓ,z) :=
  cd_rawmetric (h.cd hℓ hz)

lemma cdE (hz : z ∈ margin δ) :
    ContDiffAt ℝ n (fun p : ℝ × V 4 => (v p.1).e p.2) (ℓ,z) :=
  cd_rawcof (h.cd hℓ hz)

lemma cdY (hz : z ∈ margin δ) :
    ContDiffAt ℝ n (fun p : ℝ × V 4 => (v p.1).Y p.2) (ℓ,z) :=
  cd_current (h.cdE hℓ hz) ((h.good hℓ).solves hz).time.det (h.cdX hℓ hz)

lemma cdOld (x : V 3) :
    ContDiffAt ℝ n (fun p : ℝ × V 3 => (v p.1).old p.2) (ℓ,x) := by
  have hy := (h.cd hℓ (margin_tx h.pos.le x)).comp (ℓ,x)
    (contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).tx contDiffAt_snd))
  exact rawSpCL.contDiff.comp_contDiffAt (ℓ,x) hy

lemma cdBaseMom (x : V 3) :
    ContDiffAt ℝ n (fun p : ℝ × V 3 => (v p.1).baseMom p.2) (ℓ,x) :=
  (contDiffAt_pi.mp (h.cdY hℓ (margin_tx h.pos.le x)) 0).comp (ℓ,x)
    (contDiffAt_fst.prodMk ((contDiffAt_const (c := (0 : ℝ))).tx contDiffAt_snd))

lemma cdData [SecondAPI] (hn : k + 1 ≤ n) (x : V 3) :
    ContDiffAt ℝ k (fun p : ℝ × V 3 => (v p.1).data p.2) (ℓ,x) := by
  refine cdSliceData (x := (ℓ, x)) (t := fun _ => 0) (y := Prod.snd)
    (g := fun p => (v p.1).g) ?_ contDiffAt_const contDiffAt_snd ((h.good hℓ).bottom x).sliced
  have hx := h.cdG hℓ (margin_tx h.pos.le x)
  exact (hx.of_le (by exact_mod_cast hn : (k : ℕ∞ω)+1 ≤ n)).comp ((ℓ, x), tx 0 x)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

end Family

lemma baseMom_eq_zero (hx : s.X (tx 0 x) = 0) : s.baseMom x = 0 := by
  simp [baseMom, Y, hx, current_zero]

lemma gas_eq_zero (hz : s.f z = 0) : s.gas z = 0 := by
  simp [gas, hz, Render.Gas.tensor]

end Slab

lemma charge_zero_iff_vac {d : Data} (hd : d.ValidAt x) :
    charge 0 d x = 0 ↔ d.VacAt x := by
  rw [charge_zero_iff hd, mul_zero, Data.vacAtΛ_zero]

namespace Setup.Good

variable {S : Setup} (h : S.Good n P ℓ δ zone g b)
include h

lemma R_pos : 0 < P.R := h.clean.R_pos

lemma D_pos : 0 < P.D := h.clean.D_pos

lemma D_lt : 20 * P.D < P.R := by linarith only [h.room]

lemma baseMom_gap (i : Side) (hx : P.ρ x ∈ Icc P.D P.R) : (S.slab i).baseMom x = 0 :=
  Slab.baseMom_eq_zero ((h.base i).gap hx).eq_of_nhds

lemma gas_dark (i : Side) (hx : P.ρ x ∈ Icc (P.R/4) P.R) :
    (S.slab i).gas (tx 0 x) = 0 :=
  Slab.gas_eq_zero ((h.base i).dark hx.1 ((P.tiny h.R_pos hx.2).le.trans (by norm_num)))

variable [InitialAPI]

lemma charge (hn : 2 ≤ n) (i : Side) (hx : P.ρ x ≤ P.R) :
    charge 0 (S.slab i).data x =
      current ((S.slab i).e (tx 0 x)) ((S.slab i).X (tx 0 x) + (S.slab i).gas (tx 0 x)) 0 := by
  have v := (h.slabs i).bottom x
  rw [Slab.data, charge_sliceData (v.metric.of_le (by exact_mod_cast hn)) v.sliced,
    mul_zero, zero_smul, sub_zero, v.cof, ((h.base i).one hx).self_of_nhds.2]

lemma charge_gap (hn : 2 ≤ n) (i : Side) (hx : P.ρ x ∈ Icc P.D P.R) :
    CEFE.charge 0 (S.slab i).data x = (S.slab i).gasY (tx 0 x) 0 := by
  rw [h.charge hn i hx.2, ((h.base i).gap hx).eq_of_nhds, Pi.zero_apply, zero_add]
  rfl

lemma vac [SecondAPI] (hn : 2 ≤ n) (i : Side) (hx : P.ρ x ∈ Icc (P.R/4) P.R) :
    (S.slab i).data.VacAt x := by
  have hd : P.D ≤ P.R/4 := by linarith only [h.D_lt, h.R_pos]
  apply (charge_zero_iff_vac ((h.slabs i).valid (by omega) x)).mp
  rw [h.charge_gap hn i ⟨hd.trans hx.1,hx.2⟩, Slab.gasY, h.gas_dark i hx, current_zero]
  rfl

end Setup.Good

/-! ## Verification of compilation

First, by periodicity it suffices to check smoothness and equations
of the slice input locally in the centered cube. -/

namespace Slab

open PDE (IsPeriodic latt reduce)

lemma cd_of_per {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {f : V 3 → E} (hp : IsPeriodic f)
    (h : ∀ x, ‖x‖ ≤ 1/2 → ContDiffAt ℝ k f x) :
    ContDiff ℝ k f := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨n, hn⟩ := PDE.exists_reduce x
  have c := h _ (PDE.norm_reduce_le x)
  rw [hn] at c
  have e : f ∘ (· + latt n) = f := funext fun y => hp y n
  exact e ▸ c.comp x (contDiffAt_id.add contDiffAt_const)

lemma per_parts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → E} (hp : IsPeriodic f) : IsPeriodic (parts3 f) := by
  intro x n
  have e : (fun y => f (y + latt n)) = f := funext fun y => hp y n
  have hd : fderiv ℝ f (x + latt n) = fderiv ℝ f x := by
    rw [← fderiv_comp_add_right, e]
  change parts3 f (x + latt n) = _
  funext i
  simp only [parts3, pd, hd]

lemma per_rawSp {u : V 3 → SplitSp} (hp : IsPeriodic u) : IsPeriodic (rawSpAt u) := by
  intro x n
  simp only [rawSpAt, hp x n, per_parts (hp.comp SplitSp.a) x n]

lemma Initial.of_local {s : Slab} {a : Bottom}
    (hp : IsPeriodic a.sp) (hm : IsPeriodic a.mom)
    (h : ∀ x, ‖x‖ ≤ 1/2 → ContDiffAt ℝ k a.sp x ∧ ContDiffAt ℝ k a.mom x ∧
      ExactSp (rawSpAt a.sp) 0 x (a.mom x))
    (hz : ∀ x, tx 0 x ∈ s.guard → a.mom =ᶠ[𝓝 x] 0) :
    s.Initial a k where
  cd := cd_of_per hp (fun x hx => (h x hx).1)
  cdMom := cd_of_per hm (fun x hx => (h x hx).2.1)
  per := hp
  perMom := hm
  norm x := by
    rw [← hp.reduce x]
    exact (h _ (PDE.norm_reduce_le x)).2.2.normEq
  cons x := by
    have v := (h _ (PDE.norm_reduce_le x)).2.2.cons
    have hr := per_rawSp hp
    rwa [SliceCons, hr.reduce, hm.reduce, (per_parts (hr.comp RawSp.I)).reduce,
      (per_parts (hr.comp RawSp.A)).reduce, (per_parts (hr.comp RawSp.r)).reduce] at v
  zero hx := hz _ hx

lemma Good.perOld {s : Slab} (h : s.Good n δ) : IsPeriodic s.old :=
  (show IsPeriodic (fun x => s.u (tx 0 x)) from h.per 0).comp Raw.spatial

lemma Good.perBaseMom {s : Slab} (h : s.Good n δ) : IsPeriodic s.baseMom := by
  have hu : IsPeriodic (fun x => s.u (tx 0 x)) := h.per 0
  exact (hu.prodMk (show IsPeriodic (fun x => s.X (tx 0 x)) from h.perX 0)).comp
    (fun p => current p.1.cof p.2 0)

end Slab

namespace Compile

open PDE (IsPeriodic latt reduce)

/-- Reduction to a tiny ball in the centered cube can't import a shifted
interior patch to the slightly enlarged cube. -/
lemma no_shift {x : V 3} (h : ‖x‖ + ‖reduce x‖ < 1) : reduce x = x := by
  obtain ⟨n, hn⟩ := PDE.exists_reduce x
  have hl : ‖latt n‖ < 1 := by
    rw [show latt n = reduce x - x from by rw [hn, add_sub_cancel_left]]
    exact (norm_sub_le _ _).trans_lt (by rwa [add_comm])
  have he : n = 0 := by
    funext i
    have hi : |(n i : ℝ)| < 1 := (norm_le_pi_norm (latt n) i).trans_lt hl
    have hi' : |n i| < 1 := by exact_mod_cast hi
    change n i = 0
    rw [abs_lt] at hi'
    omega
  rw [hn, he, PDE.latt_zero, add_zero]

variable {S : Setup} {w : Weld} {j : ℕ} {g₁ : Met}

lemma per {i : Side} : IsPeriodic (w.compile P S i).sp := by
  intro x n
  change (w.compile P S i).sp (x + latt n) = _
  simp only [Weld.compile, PDE.reduce_add_latt]

lemma perMom {i : Side} : IsPeriodic (w.compile P S i).mom := by
  intro x n
  change (w.compile P S i).mom (x + latt n) = _
  simp only [Weld.compile, PDE.reduce_add_latt]

variable (h : S.Good n P ℓ δ zone g b)
variable (hw : w.Good j P ℓ S zone g₁)

include hw in
lemma charge_zero (i : Side) (hx : P.ρ x ∈ Ico (2 * P.D) (P.R / 2)) :
    w.L i x *ᵥ charge 0 (w.d i) x = 0 := by
  have v := hw.vac i hx
  rw [(charge_zero_iff_vac v.toValidAt).mpr v, Matrix.mulVec_zero]

include h hw

lemma overlap (i : Side) (hx : P.ρ x ∈ Ioo (P.R / 3) (P.R / 2)) :
    insertBoost ((S.slab i).old x) (w.d i) (w.L i) x = ((S.slab i).old x).toSplit ∧
    w.L i x *ᵥ charge 0 (w.d i) x = (S.slab i).baseMom x := by
  have hlo : 2 * P.D ≤ P.ρ x := by linarith only [h.D_lt, h.R_pos, hx.1]
  have hhi : P.ρ x ≤ P.R := by linarith only [h.R_pos, hx.2]
  have o := ((isOpen_Ioo.preimage P.continuous_ρ).eventually_mem hx).mono
    fun _ hy => hw.outer i hy
  constructor
  · rw [(h.base i).canonical hhi]
    exact (insertBoost_congr rfl (o.mono fun _ v => v.1) (o.mono fun _ v => v.2)).trans
      (insertBoost_one _ _)
  · rw [charge_zero hw i ⟨hlo, hx.2⟩,
      h.baseMom_gap i ⟨(by linarith only [hlo, h.D_pos]), hhi⟩]

lemma inside (i : Side) (hx : P.ρ x < P.R / 2) :
    (w.compile P S i).sp x = insertBoost ((S.slab i).old x) (w.d i) (w.L i) x ∧
    (w.compile P S i).mom x = w.L i x *ᵥ charge 0 (w.d i) x := by
  have ht := P.tiny h.R_pos (hx.le.trans (half_le_self h.R_pos.le))
  simp only [Weld.compile, PDE.reduce_eq (ht.trans (by norm_num))]
  split
  · exact ⟨rfl, rfl⟩
  · rename_i he
    have v := overlap h hw i ⟨(by linarith only [h.R_pos, he]), hx⟩
    exact ⟨v.1.symm, v.2.symm⟩

lemma outside (i : Side) (hx : P.R / 3 < P.ρ x) (hn : ‖x‖ < 0.9) :
    (w.compile P S i).sp x = ((S.slab i).old x).toSplit ∧
    (w.compile P S i).mom x = (S.slab i).baseMom x := by
  simp only [Weld.compile]
  split
  · rename_i he
    have hl : P.ρ (reduce x) < P.R / 2 := by linarith only [he, h.R_pos]
    have ht := P.tiny h.R_pos (hl.le.trans (half_le_self h.R_pos.le))
    rw [no_shift (by linarith only [ht, hn])] at hl ⊢
    exact overlap h hw i ⟨hx, hl⟩
  · rw [(h.slabs i).perOld.reduce, (h.slabs i).perBaseMom.reduce]
    exact ⟨rfl, rfl⟩

lemma raw_outside (i : Side) (hx : P.R / 3 < P.ρ x) (hn : ‖x‖ < 0.9) :
    rawSpAt (w.compile P S i).sp =ᶠ[𝓝 x] (S.slab i).old := by
  have e : (w.compile P S i).sp =ᶠ[𝓝 x] fun y => ((S.slab i).old y).toSplit := by
    filter_upwards [P.continuous_ρ.continuousAt.eventually (lt_mem_nhds hx),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with _ hy hy'
    exact (outside h hw i hy hy').1
  exact e.eventuallyEq_nhds.mono fun _ ey => (rawSpAt_congr ey).trans (rawSpAt_toSplit ..)

section

variable [InitialAPI] [CurvatureAPI] [SecondAPI]

lemma seam (i : Side) (hx : P.ρ x ≤ 2 * P.D) :
    (w.compile P S i).mom x = w.L i x *ᵥ P.cutCharge ℓ i g₁ (Coord.einstein g₁) x := by
  have hx' : P.ρ x < P.R / 2 := by linarith only [h.D_lt, h.R_pos, hx]
  rw [(inside h hw i hx').2, charge_congr (hw.seam i hx), hw.clean.cutCharge_einstein (by decide)]

lemma free (i : Side) (hx : P.ρ x ≤ 2 * P.D) (hz : P.cut ℓ i (tx 0 x) ∈ zone) :
    (w.compile P S i).mom x = 0 := by
  rw [seam h hw i hx, P.cutCharge_zero _ (hw.vacuum (hw.clean.ne i x) hz), Matrix.mulVec_zero]

lemma clear (i : Side) (hx : P.ρ x ∈ Icc P.D P.R) : (w.compile P S i).mom x = 0 := by
  rcases le_total (P.ρ x) (2 * P.D) with hl | hl
  · exact free h hw i hl (interior_subset ((h.base i).outer
      ⟨hx.1, hl.trans (by linarith only [h.D_pos])⟩))
  rcases lt_or_ge (P.ρ x) (P.R / 2) with hi | hi
  · rw [(inside h hw i hi).2, charge_zero hw i ⟨hl, hi⟩]
  · have hr : P.R / 3 < P.ρ x := by linarith only [hi, h.R_pos]
    rw [(outside h hw i hr ((P.tiny h.R_pos hx.2).trans (by norm_num))).2, h.baseMom_gap i hx]

lemma zero (i : Side) (hx : tx 0 x ∈ (S.slab i).guard) :
    (w.compile P S i).mom =ᶠ[𝓝 x] 0 := by
  obtain ⟨hn, hz⟩ := (h.base i).foot hx
  have ct : ContinuousAt (tx 0) x := continuousAt_const.tx continuousAt_id
  rcases le_or_gt (P.ρ x) P.D with hl | hl
  · have hl₂ : P.ρ x < 2 * P.D := by linarith only [hl, h.D_pos]
    have hz' := hz (by linarith only [hl, h.D_pos])
    have c := (Plan.cd_cut hw.clean.good i).continuous.continuousAt.comp ct
    filter_upwards [P.continuous_ρ.continuousAt.eventually (gt_mem_nhds hl₂),
      c.eventually (mem_interior_iff_mem_nhds.mp hz')] with _ hy hy'
    exact free h hw i (le_of_lt hy) hy'
  rcases lt_or_ge (P.ρ x) P.R with hi | hi
  · exact (P.continuous_ρ.continuousAt.eventually (Icc_mem_nhds hl hi)).mono
      fun _ hy => clear h hw i hy
  · have hr : P.R / 3 < P.ρ x := by linarith only [hi, h.R_pos]
    filter_upwards [P.continuous_ρ.continuousAt.eventually (lt_mem_nhds hr),
      continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖x‖ < 0.9 by linarith only [hn])),
      ct.eventually ((h.slabs i).safe hx)] with _ hy hy' he
    exact (outside h hw i hy hy').2.trans (Slab.baseMom_eq_zero he)

end

/-- Local check in the exterior. The current in `Exact` for the old
solution involves both auxiliary and gas, but the latter is absent. -/
lemma exterior (hn : k + 8 ≤ n) (i : Side) (hr : P.R / 3 < P.ρ x) (hx : ‖x‖ ≤ 1/2) :
    ContDiffAt ℝ k (w.compile P S i).sp x ∧ ContDiffAt ℝ k (w.compile P S i).mom x ∧
    ExactSp (rawSpAt (w.compile P S i).sp) 0 x ((w.compile P S i).mom x) := by
  have hl : ‖x‖ < 0.9 := hx.trans_lt (by norm_num)
  have e := ((P.continuous_ρ.continuousAt.eventually (lt_mem_nhds hr)).and
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hl))).mono
      fun _ v => outside h hw i v.1 v.2
  have hk : (k : ℕ∞ω) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  refine ⟨?_, ?_, ?_⟩
  · have cu := ((h.slabs i).cdOld.of_le hk).contDiffAt (x := x)
    have cs : ContDiffAt ℝ k (fun y => ((S.slab i).old y).toSplit) x :=
      cu.fst.prodMk (cu.snd.fst.prodMk (cu.snd.snd.prodMk contDiffAt_const))
    exact cs.congr_of_eventuallyEq (e.mono fun _ v => v.1)
  · exact ((h.slabs i).cdBaseMom.of_le hk).contDiffAt.congr_of_eventuallyEq
      (e.mono fun _ v => v.2)
  · rw [e.self_of_nhds.2]
    refine ExactSp.congr ?_ (raw_outside h hw i hr hl).symm
    have v := (h.slabs i).bottom x
    have dark := (h.base i).dark (by linarith only [hr, h.R_pos]) (hx.trans (by norm_num))
    have field := v.field
    rw [Slab.gasY, Slab.gas_eq_zero dark, current_zero, add_zero] at field
    exact field.cut (v.cd.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega)))

variable [InitialAPI]

lemma cd_inside (hn : k + 8 ≤ n) (hj : k + 8 ≤ j) (i : Side) (hx : P.ρ x < P.R / 2) :
    ContDiffAt ℝ k (w.compile P S i).sp x ∧ ContDiffAt ℝ k (w.compile P S i).mom x := by
  have e := (P.continuous_ρ.continuousAt.eventually (gt_mem_nhds hx)).mono
    fun _ hy => inside h hw i hy
  have hj' : (k : ℕ∞ω) + 2 ≤ j := by exact_mod_cast (show k + 2 ≤ j by omega)
  have hj₁ : (k : ℕ∞ω) + 1 ≤ j := by exact_mod_cast (show k + 1 ≤ j by omega)
  have hn' : (k : ℕ∞ω) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  obtain ⟨cd,hv,cl,hb⟩ := hw.regular i hx
  have cs := cd_insertBoost ((h.slabs i).cdOld.of_le hn').contDiffAt (cd.of_le hj₁)
    hv.pos (cl.of_le hj₁) (by rw [hb.det]; exact one_ne_zero)
  have cm := (cl.of_le (le_self_add.trans hj₁)).matrix_mulVec (cd_charge (cd.of_le hj') hv.pos 0)
  exact ⟨cs.congr_of_eventuallyEq (e.mono fun _ v => v.1),
    cm.congr_of_eventuallyEq (e.mono fun _ v => v.2)⟩

variable [SecondAPI]

/-- In the interior the unsplit spatial fields are exactly those from
the new data by a Lorentz gauge. Here it's important that the old data
were canonical: we want the change of the spin connection to be
inserted in the high slot only. -/
lemma read_inside (hn : 8 ≤ n) (hj : 8 ≤ j) (i : Side) (hx : P.ρ x < P.R / 2) :
    ExactSp (rawSpAt (w.compile P S i).sp) 0 x ((w.compile P S i).mom x) ∧
    selector (rawSpAt (w.compile P S i).sp) x = w.d i x := by
  have nr := P.continuous_ρ.continuousAt.eventually (gt_mem_nhds hx)
  have old (y) : DataAt 4 (S.slab i).data y :=
    ⟨((h.slabs i).cdData (k := 4) (by omega)).contDiffAt,
      .of_forall ((h.slabs i).valid (by omega))⟩
  have data : ∀ᶠ y in 𝓝 x, DataAt 4 (w.d i) y := by
    filter_upwards [nr, nr.eventually_nhds] with _ hy hy'
    exact ⟨(hw.regular i hy).1.of_le (by exact_mod_cast (show 4 ≤ j by omega)),
      hy'.mono fun _ hz => (hw.regular i hz).2.1⟩
  have cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 (w.L i) y :=
    nr.mono fun _ hy => (hw.regular i hy).2.2.1.of_le (by exact_mod_cast (show 3 ≤ j by omega))
  have boost := nr.mono fun _ hy => (hw.regular i hy).2.2.2
  have es : (w.compile P S i).sp =ᶠ[𝓝 x] fun y =>
      insertBoost (adm 0 (S.slab i).data y) (w.d i) (w.L i) y := by
    filter_upwards [nr] with y hy
    rw [(inside h hw i hy).1, (h.base i).canonical
      ((le_of_lt hy).trans (half_le_self h.R_pos.le))]
  let H y := boostGauge (w.L i y)
  have er : rawSpAt (w.compile P S i).sp =ᶠ[𝓝 x] gaugeSp (adm 0 (w.d i)) H := by
    filter_upwards [es.eventuallyEq_nhds, data, cd, boost.eventually_nhds] with _ he hd hc hb
    exact (rawSpAt_congr he).trans (raw_insertBoost (old _) hd hc hb)
  have ch : ContDiffAt ℝ 2 H x :=
    cd_boostGauge.comp_contDiffAt _ (cd.self_of_nhds.of_le (by decide))
  have gh : ∀ᶠ y in 𝓝 x, FutureGauge (H y) :=
    boost.mono fun _ hy => (boostGauge_spec hy).1
  constructor
  · rw [(inside h hw i hx).2, ← (boostGauge_spec boost.self_of_nhds).2]
    exact (exact_admGauge data.self_of_nhds ch (gh.mono fun _ v => v.gauge) 0).congr er.symm
  · exact (selector_congr er).trans (selector_admGauge
      (data.self_of_nhds.of_le (by decide)) ch gh 0).2

end Compile

open Compile in
theorem Setup.Good.compile [InitialAPI] [CurvatureAPI] [SecondAPI]
    {S : Setup} {w : Weld} {g₁ : Met} {j : ℕ}
    (h : S.Good n P ℓ δ zone g b) (hw : w.Good j P ℓ S zone g₁)
    (hn : k + 8 ≤ n) (hj : k + 8 ≤ j) (i : Side) :
    w.Compiled P S k ℓ g₁ i where
  initial := by
    refine Slab.Initial.of_local per perMom ?_ (fun _ => zero h hw i)
    intro x hx
    rcases lt_or_ge (P.ρ x) (P.R / 2) with hl | hl
    · obtain ⟨cs,cm⟩ := cd_inside h hw hn hj i hl
      exact ⟨cs,cm,(read_inside h hw (by omega) (by omega) i hl).1⟩
    · exact exterior h hw hn i (by linarith only [h.R_pos, hl]) hx
  inside hx := (inside h hw i hx).1
  seam := seam h hw i
  clear := clear h hw i
  outside hx hn := outside h hw i hx (hn.trans_lt (by norm_num))

lemma Weld.compile_I {S : Setup} (h : S.Good n P ℓ δ zone g b)
    (w : Weld) (i : Side) (x : V 3) :
    ((w.compile P S i).sp x).I = ((S.slab i).old x).I := by
  simp only [compile]
  split <;>
    exact congrArg RawSp.I ((h.slabs i).perOld.reduce x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
