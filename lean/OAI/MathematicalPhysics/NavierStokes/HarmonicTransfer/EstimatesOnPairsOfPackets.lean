module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DuoBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TestBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketCoefficientBounds

/-!
# Estimates on pairs of packets

Each world gets its own estimate; a third estimate is required, for
the normalized difference (`duoDiff`). This is crucial in Paper II
for passing fields and operations between the narrow and wide regimes.
Even if working entirely in one world, we can use the same language:
`World` can be a singleton (in which case the third estimate is trivial).

Linear operators need only be estimated on single packets: they commute
with the normalized difference (see `DWOver.map`). Multiplication obeys the
two-point Leibniz rule; as addition is free, one gets exactly the same
cost bound on packet pairs as on packets.

The main notions:

* `DWOver`: paired cost with weight (possibly regional).
* `Clear`: paired uniform-cost estimate for **real** macros (with startup
  weight); `Pale` is the single-width counterpart.
* `Fits`: like `Clear` plus silence (`Packet.Silent`).

For some variations and applications to operators see
`PropagatingRegionalPairEstimates.lean`. In particular, to let the normalized
difference have its own regional price see `DBnd` there.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField Set

open Filter Topology
open scoped FastPack

theorem duoDiff_mapC [Scale] [Challenge] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝓒 E] [NormedSpace 𝓡 E] [IsScalarTower 𝓡 𝓒 E]
    [NormedAddCommGroup F] [NormedSpace 𝓒 F] [NormedSpace 𝓡 F] [IsScalarTower 𝓡 𝓒 F]
    (L : E →L[𝓒] F) (x : Duo E) : duoDiff (fun i => L (x i)) = L (duoDiff x) :=
  duoDiff_map (L.restrictScalars 𝓡) x

/-! ## Closed disk conditions on macro packets -/

namespace IsTest
open Packet

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}

theorem wOver {A : Cost} (h : 0 ≤ A) (w : X → Wt) (R : Set X) :
    IsTest (fun f : Packet b => WOver f w R A) where
  disk :=
    { zero := WOver.zero.mono h
      add := fun _ _ => WOver.add_same
      smul := by
        intro c f hc hf
        refine (WOver.smul_bound hf hc).mono ?_
        exact Cost.le_of_eval_le fun i => by rw [Cost.eval_smul, one_mul] }
  closed := isClosed_wOver w R A

variable [Frame X] [Panel b]

theorem good (w) : IsTest (Good (b := b) w) where
  disk :=
    { zero := Good.zero
      add := fun _ _ => Good.add
      smul := fun c _ _ hf => Good.smul hf c }
  closed := isClosed_good

end IsTest

namespace Packet

section

variable [Scale] {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X} {k l : ℝ}

/-! ## Regional pair estimate -/

section
variable [Challenge]

/-- Regional paired cost estimate (with a weight, typically the startup weight). -/
structure DWOver (f : Duo (Packet b)) (w : X → Wt) (R : Set X) (A : Cost) : Prop where
  all (i : World) : WOver (f i) w R A
  diff : WOver (duoDiff f) w R A

variable {f g : Duo (Packet b)} {w v : X → Wt} {R S : Set X} {A B : Cost}

namespace DWOver

theorem mono (hf : DWOver f w R A) (h : A ≤ B) : DWOver f w R B :=
  ⟨fun i => (hf.all i).mono h, hf.diff.mono h⟩

theorem le (hf : DWOver f w R (.const k)) (h : k ≤ l) : DWOver f w R (.const l) :=
  hf.mono (Cost.const_le_const h)

theorem mono_weight (hf : DWOver f w R A) (h : ∀ x ∈ b.dom, x ∈ R → w x ≤ v x) :
    DWOver f v R A :=
  ⟨fun i => (hf.all i).mono_weight h, hf.diff.mono_weight h⟩

theorem restrict (hf : DWOver f w R A) (h : S ⊆ R) : DWOver f w S A :=
  ⟨fun i => (hf.all i).restrict h, hf.diff.restrict h⟩

theorem norm (hf : DWOver f w univ A) : ‖f‖ ≤ A.top :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hf.all .dry).norm)).mpr
    fun i => (hf.all i).norm

theorem norm_const (hf : DWOver f w univ (.const k)) : ‖f‖ ≤ k := by
  simpa only [Cost.top, max_self] using hf.norm

theorem nonneg (hf : DWOver f w univ (.const k)) : 0 ≤ k :=
  (norm_nonneg _).trans hf.norm_const

theorem const {p : Packet b} (h : WOver p w R A) : DWOver (fun _ => p) w R A where
  all _ := h
  diff := by rw [duoDiff_const, ← sub_self p]; exact h.sub_same h

theorem zero : DWOver (b := b) 0 w R 0 := const .zero

theorem one : DWOver (b := b) 1 w R 1 := const .one

theorem cone : DWOver (b := b) 1 w R (.const 1) := one.mono ⟨le_rfl, zero_le_one, zero_le_one⟩

theorem neg (hf : DWOver f w R A) : DWOver (-f) w R A where
  all i := (hf.all i).neg
  diff := by rw [duoDiff_neg]; exact hf.diff.neg

theorem add (hf : DWOver f w R A) (hg : DWOver g w R B) : DWOver (f + g) w R (A ⊔ B) where
  all i := (hf.all i).add (hg.all i)
  diff := by rw [duoDiff_add]; exact hf.diff.add hg.diff

theorem cadd (hf : DWOver f w R (.const k)) (hg : DWOver g w R (.const l)) :
    DWOver (f + g) w R (.const (max k l)) := hf.add hg

theorem add_same (hf : DWOver f w R A) (hg : DWOver g w R A) : DWOver (f + g) w R A :=
  (hf.add hg).mono (sup_le le_rfl le_rfl)

theorem sub (hf : DWOver f w R A) (hg : DWOver g w R B) : DWOver (f - g) w R (A ⊔ B) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem csub (hf : DWOver f w R (.const k)) (hg : DWOver g w R (.const l)) :
    DWOver (f - g) w R (.const (max k l)) := hf.sub hg

theorem sub_same (hf : DWOver f w R A) (hg : DWOver g w R A) : DWOver (f - g) w R A :=
  sub_eq_add_neg f g ▸ hf.add_same hg.neg

theorem smul_bound (hf : DWOver f w R A) {a : 𝓡} (h : ‖a‖ ≤ k) : DWOver (a • f) w R (k • A) where
  all i := (hf.all i).smul_bound h
  diff := by rw [duoDiff_smul]; exact hf.diff.smul_bound h

theorem smul (hf : DWOver f w R A) (a : 𝓡) : DWOver (a • f) w R (‖a‖ • A) :=
  hf.smul_bound le_rfl

theorem mul (hf : DWOver f w R A) (hg : DWOver g w R B) : DWOver (f * g) w R (A * B) where
  all i := (hf.all i).mul (hg.all i)
  diff := by
    rw [duoDiff_mul]
    exact (hf.diff.mul (hg.all .dry)).add_same ((hf.all .wet).mul hg.diff)

theorem cmul (hf : DWOver f w R (.const k)) (hg : DWOver g w R (.const l)) :
    DWOver (f * g) w R (.const (k * l)) :=
  (hf.mul hg).mono (Cost.const_product k l).le

section

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {b' : Tile Y} {w' : Y → Wt} {R' : Set Y}

theorem mapReal (hf : DWOver f w R A) (L : Packet b →L[𝓡] Packet b')
    (h : ∀ p, WOver p w R A → WOver (L p) w' R' B) :
    DWOver (fun i => L (f i)) w' R' B where
  all i := h _ (hf.all i)
  diff := by rw [duoDiff_map]; exact h _ hf.diff

theorem map (hf : DWOver f w R A) (L : Packet b →L[𝓒] Packet b')
    (h : ∀ p, WOver p w R A → WOver (L p) w' R' B) :
    DWOver (fun i => L (f i)) w' R' B :=
  hf.mapReal (L.restrictScalars 𝓡) h

end

theorem da (hf : DWOver f w R A) : DWOver (fun i => da (f i)) w R A :=
  hf.map Packet.da fun _ hp => hp.da

theorem part (hf : DWOver f w R A) (p : Label → Prop) :
    DWOver (fun i => (f i).part p) w R A :=
  hf.map (Pack.partL 𝓒 p) fun _ hp => hp.part _

end DWOver

theorem dWOver_iff :
    DWOver f w R A ↔ f ∈ duoSet (fun _ => {p | WOver p w R A}) :=
  ⟨fun h => ⟨h.all, h.diff⟩, fun h => ⟨h.1, h.2⟩⟩

theorem isClosed_dWOver (w) (R) (A) : IsClosed {f : Duo (Packet b) | DWOver f w R A} := by
  simp only [dWOver_iff, ofPred_mem_eq]
  exact isClosed_duoSet fun _ => isClosed_wOver ..

theorem isDisk_dWOver (w) (R) {A} (h : 0 ≤ A) : IsDisk {f : Duo (Packet b) | DWOver f w R A} := by
  simp only [dWOver_iff, ofPred_mem_eq]
  exact isDisk_duoSet fun _ => (IsTest.wOver h _ _).disk

theorem DWOver.limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Duo (Packet b)}
    (h : Tendsto u l (𝓝 f)) (hu : ∀ᶠ j in l, DWOver (u j) w R A) : DWOver f w R A :=
  (isClosed_dWOver w R A).mem_of_tendsto h hu

end

theorem saturated_wAt (w : Wt) (x : X) (c : Cost) :
    Saturated {f : Packet b | WAt f w x c} := by
  intro f h l
  exact Saturated.norm_le _ (f l x) fun _ ha => h _ ha l

theorem saturated_wOver (u : X → Wt) (R : Set X) (c : Cost) :
    Saturated {f : Packet b | WOver f u R c} := by
  intro f h x hx hr
  exact saturated_wAt _ _ _ f fun _ ha => h _ ha _ hx hr

theorem saturated_real : Saturated {f : Packet b | star f = f} :=
  Saturated.of_smul fun a _ f hf => by
    change star _ = _
    change star f = f at hf
    rw [star_smul, star_trivial, hf]

/-! ## Real macro with uniform cost -/

variable [Frame X] {v : Width} {p q : Packet b}

/-- Single-width counterpart of `Clear`. -/
structure Pale (v : Width) (f : Packet b) (k : ℝ) : Prop where
  bound : WOver f tWeight univ (.const k)
  «macro» : Macro v f
  real : star f = f

namespace Pale

theorem mono (hp : Pale v p k) (h : k ≤ l) : Pale v p l :=
  ⟨hp.bound.le h, hp.macro, hp.real⟩

theorem norm (hp : Pale v p k) : ‖p‖ ≤ k := hp.bound.norm_const

theorem nonneg (hp : Pale v p k) : 0 ≤ k := (norm_nonneg _).trans hp.norm

theorem zero : Pale (b := b) v 0 0 := ⟨.zero, .zero, star_zero _⟩

theorem add (hp : Pale v p k) (hq : Pale v q l) : Pale v (p + q) (max k l) :=
  ⟨hp.bound.add hq.bound, hp.macro.add hq.macro, by rw [star_add, hp.real, hq.real]⟩

theorem neg (hp : Pale v p k) : Pale v (-p) k :=
  ⟨hp.bound.neg, hp.macro.neg, by rw [star_neg, hp.real]⟩

theorem sub (hp : Pale v p k) (hq : Pale v q l) : Pale v (p - q) (max k l) :=
  sub_eq_add_neg p q ▸ hp.add hq.neg

theorem smul (hp : Pale v p k) (a : 𝓡) : Pale v (a • p) (‖a‖ * k) :=
  ⟨hp.bound.smul a, hp.macro.smul a, by rw [star_smul, star_trivial a, hp.real]⟩

theorem da (hp : Pale v p k) : Pale v (da p) k :=
  ⟨hp.bound.da, hp.macro.da, by rw [← da_star, hp.real]⟩

theorem one : Pale (b := b) v 1 1 :=
  ⟨.cone, .one, star_one _⟩

variable [Panel b]

theorem widen (hp : Pale .narrow p k) : Pale v p k :=
  ⟨hp.bound, hp.macro.widen, hp.real⟩

theorem mul (hp : Pale v p k) (hq : Pale v q l) : Pale v (p * q) (k * l) :=
  ⟨hp.bound.cmul hq.bound, hp.macro.mul hq.macro,
   by rw [star_mul, hp.real, hq.real, mul_comm]⟩

theorem pow (hp : Pale v p k) (n : ℕ) : Pale v (p ^ n) (k ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hp

end Pale

theorem pale_iff :
    Pale v p k ↔ WOver p tWeight univ (.const k) ∧ Macro v p ∧ star p = p :=
  ⟨fun h => ⟨h.bound, h.macro, h.real⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem isClosed_pale [Panel b] (v) (k) : IsClosed {p : Packet b | Pale v p k} := by
  simp only [pale_iff, ofPred_and]
  exact (isClosed_wOver ..).inter (isClosed_macro.inter (isClosed_eq continuous_star continuous_id))

theorem isBox_pale [Panel b] (v) (hk : 0 ≤ k) : IsBox {p : Packet b | Pale v p k} where
  zero := Pale.zero.mono hk
  add _ _ hp hq := (Pale.add hp hq).mono (max_le le_rfl le_rfl)
  smul _ _ ha hp := (Pale.smul hp _).mono (mul_le_of_le_one_left hk ha)
  isClosed := isClosed_pale ..
  isBounded :=
    Metric.isBounded_closedBall.subset fun _ hp =>
      mem_closedBall_zero_iff.mpr (Pale.norm hp)

theorem saturated_macro (w) : Saturated {f : Packet b | Macro w f} :=
  Saturated.of_smul fun _ _ _ hf => Macro.smul hf _

theorem saturated_pale (w) (k) : Saturated {f : Packet b | Pale w f k} :=
  fun f h =>
    ⟨saturated_wOver _ _ _ f fun _ ha => (h _ ha).bound,
      saturated_macro _ f fun _ ha => (h _ ha).macro,
      saturated_real f fun _ ha => (h _ ha).real⟩

open HarmonicTransfer.Frame in
/-- With only low modes the weight is free; wide macro bounds just need plain rates. -/
theorem Pale.of_low {m : ℝ} (size : ‖p‖ ≤ m) (real : star p = p)
    (low : ∀ i, ¬Label.low i → p i = 0)
    (ht : ∀ i, TrigonometricField.Rate et (fun _ => Width.wide.tRate) (p i))
    (hz : ∀ i, TrigonometricField.Rate ez (fun x => zRate .wide (z x)) (p i)) :
    Pale .wide p m := by
  have h (i : Label) : TrigonometricField.TSlow .wide i
    (p i) ∧ TrigonometricField.ZSlow .wide i (p i) ∧
      (p i ≠ 0 → Width.wide.κ i = 0) := by
    by_cases hi : Label.low i
    · have zero := Width.κ_wide_low hi
      rw [TrigonometricField.TSlow, TrigonometricField.zSlow_wide,
        TrigonometricField.tenv_zero_freq hi.ω_eq, TrigonometricField.zenv_zero_freq zero]
      exact ⟨ht i, hz i, fun _ => zero⟩
    · rw [low i hi]
      exact ⟨.zero, .zero, fun ne => (ne rfl).elim⟩
  refine ⟨?_, ⟨fun i => (h i).1, fun i => (h i).2.1, ?_⟩, real⟩
  · exact fun _ _ _ => .of_no_K size
      (fun i hi => by rw [low i hi.not_low, TrigonometricField.zero_apply])
  · intro i x _ hne
    have ne : p i ≠ 0 := fun e => hne (by rw [e, TrigonometricField.zero_apply])
    rw [(h i).2.2 ne, norm_zero, mul_zero]
    exact norm_nonneg _

/-! ## Paired versions

Note that a macro in the dry world automatically satisfies the condition at
goal width, so the normalized difference is also a macro there
(`pale_diff`, `good_diff`). This lets us promote linear operator bounds
from single packets to pairs.
-/

variable [Challenge] {f g : Duo (Packet b)}

/-- Good pair of macros with uniform cost bound. -/
structure Fits (f : Duo (Packet b)) (k : ℝ) : Prop where
  bound : DWOver f tWeight univ (.const k)
  good (i : World) : Good i.width (f i)

/-- Like `Fits`, without the requirement of silence. -/
structure Clear (f : Duo (Packet b)) (k : ℝ) : Prop where
  bound : DWOver f tWeight univ (.const k)
  «macro» (i : World) : Macro i.width (f i)
  real (i : World) : star (f i) = f i

theorem Fits.clear (hf : Fits f k) : Clear f k :=
  ⟨hf.bound, fun i => (hf.good i).macro, fun i => (hf.good i).real⟩

theorem Clear.pale (hf : Clear f k) (i : World) : Pale i.width (f i) k :=
  ⟨hf.bound.all i, hf.macro i, hf.real i⟩

namespace Clear

/-- Build from single-width estimates and a cost on normalized difference. -/
theorem assemble (h : ∀ i : World, Pale i.width (f i) k)
    (hd : WOver (duoDiff f) tWeight univ (.const k)) : Clear f k :=
  ⟨⟨fun i => (h i).bound, hd⟩, fun i => (h i).macro, fun i => (h i).real⟩

theorem mono (hf : Clear f k) (h : k ≤ l) : Clear f l :=
  ⟨hf.bound.le h, hf.macro, hf.real⟩

theorem nonneg (hf : Clear f k) : 0 ≤ k := hf.bound.nonneg

theorem zero : Clear (b := b) 0 0 := ⟨.zero, fun _ => .zero, fun _ => star_zero _⟩

theorem one : Clear (b := b) 1 1 := ⟨.cone, fun _ => .one, fun _ => star_one _⟩

theorem add (hf : Clear f k) (hg : Clear g l) : Clear (f + g) (max k l) :=
  assemble (fun i => (hf.pale i).add (hg.pale i)) (hf.bound.cadd hg.bound).diff

theorem neg (hf : Clear f k) : Clear (-f) k :=
  assemble (fun i => (hf.pale i).neg) hf.bound.neg.diff

theorem sub (hf : Clear f k) (hg : Clear g l) : Clear (f - g) (max k l) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem smul (hf : Clear f k) (a : 𝓡) : Clear (a • f) (‖a‖ * k) :=
  assemble (fun i => (hf.pale i).smul a) (hf.bound.smul a).diff

theorem small (h : ∀ i : World, Pale i.width (f i) k) : Clear f (‖duoGap‖⁻¹ * k) := by
  have hc := (one_le_inv₀ (norm_pos_iff.mpr duoGap_ne)).mpr norm_duoGap_le
  apply assemble fun i => (h i).mono (le_mul_of_one_le_left (h i).nonneg hc)
  rw [← norm_inv]
  exact ((h .wet).bound.sub_same (h .dry).bound).smul duoGap⁻¹

variable [Panel b]

theorem pale_diff (hf : Clear f k) : Pale Challenge.goal (duoDiff f) k :=
  let h := ((hf.pale .wet).sub (hf.pale .dry).widen).smul duoGap⁻¹
  ⟨hf.bound.diff, h.macro, h.real⟩

theorem const (hp : Pale .narrow p k) : Clear (fun _ => p) k :=
  ⟨.const hp.bound, fun _ => hp.macro.widen, fun _ => hp.real⟩

theorem mul (hf : Clear f k) (hg : Clear g l) : Clear (f * g) (k * l) :=
  assemble (fun i => (hf.pale i).mul (hg.pale i)) (hf.bound.cmul hg.bound).diff

end Clear

theorem clear_iff [Panel b] :
    Clear f k ↔ f ∈ duoSet (fun v => {p | Pale v p k}) :=
  ⟨fun h => ⟨h.pale, h.pale_diff⟩, fun h => .assemble h.1 (Pale.bound h.2)⟩

theorem Fits.silent (hf : Fits f k) (i) : Silent (f i) := (hf.good i).silent

theorem Clear.fits (hf : Clear f k) (hs : ∀ i, Silent (f i)) : Fits f k :=
  ⟨hf.bound, fun i => ⟨hf.macro i, hs i, hf.real i⟩⟩

namespace Fits

theorem mono (hf : Fits f k) (h : k ≤ l) : Fits f l := ⟨hf.bound.le h, hf.good⟩

theorem norm (hf : Fits f k) : ‖f‖ ≤ k := hf.bound.norm_const

theorem nonneg (hf : Fits f k) : 0 ≤ k := hf.bound.nonneg

theorem zero : Fits (b := b) 0 0 := ⟨.zero, fun _ => .zero⟩

theorem add (hf : Fits f k) (hg : Fits g l) : Fits (f + g) (max k l) :=
  (hf.clear.add hg.clear).fits fun i => (hf.silent i).add (hg.silent i)

theorem neg (hf : Fits f k) : Fits (-f) k := hf.clear.neg.fits fun i => (hf.silent i).neg

theorem sub (hf : Fits f k) (hg : Fits g l) : Fits (f - g) (max k l) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem smul (hf : Fits f k) (a : 𝓡) : Fits (a • f) (‖a‖ * k) :=
  (hf.clear.smul a).fits fun i => (hf.silent i).smul a

theorem da (hf : Fits f k) : Fits (fun i => da (f i)) k :=
  ⟨hf.bound.da, fun i => (hf.good i).da⟩

variable [Panel b]

theorem good_diff (hf : Fits f k) : Good Challenge.goal (duoDiff f) :=
  ((hf.good .wet).sub (hf.good .dry).widen).smul _

theorem const (hp : Good .narrow p) (h : WOver p tWeight univ (.const k)) :
    Fits (fun _ => p) k :=
  ⟨.const h, fun _ => hp.widen⟩

theorem mul_clear (hf : Fits f k) (hg : Clear g l) : Fits (f * g) (k * l) :=
  (hf.clear.mul hg).fits fun i => (hf.silent i).mul_right _

theorem mul (hf : Fits f k) (hg : Fits g l) : Fits (f * g) (k * l) :=
  hf.mul_clear hg.clear

end Fits

theorem Clear.mul_fits [Panel b] (hf : Clear f k) (hg : Fits g l) : Fits (f * g) (k * l) :=
  (hf.mul hg.clear).fits fun i => (hg.silent i).mul_left _

theorem fits_iff_duo [Panel b] :
    Fits f k ↔ f ∈ duoSet (fun v => {p | Good v p ∧ WOver p tWeight univ (.const k)}) :=
  ⟨fun h => ⟨fun i => ⟨h.good i, h.bound.all i⟩, h.good_diff, h.bound.diff⟩,
   fun h => ⟨⟨fun i => (h.1 i).2, h.2.2⟩, fun i => (h.1 i).1⟩⟩

omit [Challenge] in
theorem isBox_good_wOver [Panel b] (w) {c} (hc : 0 ≤ c) :
    IsBox {f : Packet b | Good w f ∧ WOver f tWeight univ (.const c)} :=
  ((IsTest.good w).and (.wOver (Cost.const_nonneg hc) _ _)).box c
    fun _ h => h.2.norm_const

theorem isBox_fits [Panel b] (hk : 0 ≤ k) : IsBox {f : Duo (Packet b) | Fits f k} := by
  simp only [fits_iff_duo, ofPred_mem_eq]
  exact isBox_duoSet fun v => isBox_good_wOver v hk

variable [Panel b]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Frame Y] {b' : Tile Y}

theorem Clear.map (hf : Clear f k) (L : Packet b →L[𝓒] Packet b')
    (h : ∀ v p, Pale v p k → Pale v (L p) l) : Clear (fun i => L (f i)) l := by
  apply Clear.assemble fun i => h _ _ (hf.pale i)
  rw [duoDiff_mapC]
  exact (h _ _ hf.pale_diff).bound

end

/-!
## Lifting through paired estimates

Elementary consequence of Schwarz on rigid boxes. Use when a fixed
formula operates on finitely many real symbolic packet inputs, varying
macro width. If it preserves discs and maps the prescribed boxes into a
particular output box, automatically:

* it maps pairs of inputs (narrow, possibly wider) into the paired
  output box (including the normalized difference bound);
* it respects small changes of pairs without loss.

The latter is a *mixed* estimate: small changes in the paired norm
produce small changes there, so in particular the resulting
double-difference gains the wet-vs-dry scale as well as the scale of
the input change.
-/

variable [Scale] {ι : Type} [Fintype ι] {k : ι → ℝ} {r : ℝ} {g : (ι → Skt) → Skt}

private def box (k : ι → ℝ) (w : Width) : Set (ι → Skt) :=
  {x | ∀ i, Pale w (x i) (k i)}

/-- Sending the prescribed boxes rigidly into the output box. -/
structure Carries (k : ι → ℝ) (g : (ι → Skt) → Skt) (r : ℝ) : Prop where
  maps (w) {x} : (∀ i, Pale w (x i) (k i)) → Pale w (g x) r
  rig (w) : RigOn g {x | ∀ i, Pale w (x i) (k i)}

private lemma boxed (hk : ∀ i, 0 ≤ k i) (w) : IsBox (box k w) :=
  IsBox.pi' fun i => isBox_pale _ (hk i)

variable [Challenge] {x y : Duo (ι → Skt)}

omit [Fintype ι] in
private lemma mem_box : x ∈ duoSet (box k) ↔ ∀ i, Clear (fun w => x w i) (k i) := by
  simp only [clear_iff]
  exact ⟨fun h i => ⟨fun w => h.1 w i, h.2 i⟩,
    fun h => ⟨fun w i => (h i).1 w, fun i => (h i).2⟩⟩

lemma Carries.clear (h : Carries k g r) (hx : ∀ i, Clear (fun w => x w i) (k i)) :
    Clear (fun w => g (x w)) r := by
  have hr := (h.maps _ fun i => (hx i).pale .wet).nonneg
  exact clear_iff.mpr (mapsTo_duoSet (t := fun w => {p | Pale w p r})
    ((boxed (fun i => (hx i).nonneg) _).toIsDisk)
    (isBox_pale _ hr).toIsDisk (isClosed_pale ..) (saturated_pale _ _)
    (h.rig _) (fun _ _ => h.maps _) (mem_box.mpr hx))

lemma Carries.sub (h : Carries k g r) {d : ℝ} (hd : 0 < d) (hd' : d < 1)
    (hy : ∀ i, Clear (fun w => y w i) (k i))
    (hxy : ∀ i, Clear (fun w => x w i - y w i) (d * k i)) :
    Clear (fun w => g (x w) - g (y w)) (d * r) := by
  let a := cpowN (Real.log d)
  have an : ‖a‖ = d := (norm_cpowN _).trans (Real.exp_log hd)
  have anz : a ≠ 0 := norm_pos_iff.mp (an.symm ▸ hd)
  have hr := (h.clear hy).nonneg
  have hs : a⁻¹ • (x - y) ∈ duoSet (box k) := mem_box.mpr fun i =>
    ((hxy i).smul a⁻¹).mono (by rw [norm_inv, an, inv_mul_cancel_left₀ hd.ne'])
  have hit := duoSet_schwarz (t := fun w => {p | Pale w p r})
    (fun w => (boxed (fun i => (hy i).nonneg) w).toIsDisk)
    (fun w => (isBox_pale w hr).toIsDisk) (fun _ => isClosed_pale ..)
    (fun _ => saturated_pale _ _) (fun _ => h.rig _) (fun _ _ => h.maps _)
    (an.trans_lt hd') (mem_box.mpr hy) hs
  have scaled := (clear_iff.mpr hit).smul a
  rwa [smul_inv_smul₀ anz, an] at scaled

end Packet
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
