module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Clip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.HeatCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Trial.PadHeat

/-!
# Transport energy on pads: API

* For `prim`, invariance under the full real group (`mass_act`),
  tensoriality (`mass_ten`).
* Monodromy and energy results for fields on arbitrary arenas.
* Circuit inequalities; modular heat.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open MeasureTheory
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal ENNReal ComplexConjugate

namespace World.Pad


variable {S : World} {I : Span}
variable {R : Type} [TopologicalSpace R] [Surface R] [MeasurableSpace R] [BorelSpace R]
    [SecondCountableTopology R]
variable {Γ : Type} [Group Γ] [MulAction Γ R]

/-! ## Local invariance -/

section
variable {α : Type} [Finite α] {β : Type} [Finite β]

lemma mass_perm (e : α ≃ β) (f : R → S.Pad I α) :
    (prim _ _ _).mass (perm e ∘ f) = (prim _ _ _).mass f :=
  Trial.mass_perm e f

lemma mass_ten {f : R → S.Pad I α} {g : R → S.Pad I β}
    {u : Set R} (hu : MeasurableSet u) (hf : ∀ z ∈ u, NiceAt f z)
    (hg : ∀ z ∈ u, NiceAt g z) :
    (prim _ _ _).mass (fun z => ten (f z) (g z)) u =
      (prim _ _ _).mass f u + (prim _ _ _).mass g u :=
  Trial.mass_ten hu hf hg

lemma J_nonneg (a : Arena R Γ) (f : R → S.Pad I α) : 0 ≤ J a f :=
  ENNReal.toReal_nonneg

lemma J_perm (a : Arena R Γ) (e : α ≃ β) (f : R → S.Pad I α) :
    J a (perm e ∘ f) = J a f := by rw [J,J,Arena.energy,Arena.energy,mass_perm]

end

variable {α : Type} [Fintype α] [DecidableEq α] {ρ : Γ → Matrix α α ℝ} {f g : R → S.Pad I α}

lemma mass_act (g : Matrix α α ℝ) (f : R → S.Pad I α) :
    (prim _ _ _).mass (act g ∘ f) = (prim _ _ _).mass f :=
  Trial.mass_act g f

lemma J_act (a : Arena R Γ) (g : Matrix α α ℝ) (f : R → S.Pad I α) :
    J a (act g ∘ f) = J a f := by rw [J,J,Arena.energy,Arena.energy,mass_act]

/-! ## Transport with integral monodromy -/

section
-- Keep uniform arena hypotheses in this API (including connectedness when unnecessary).
variable [T2Space R]

lemma Mon.total_dir [ConnectedSpace R] [Countable Γ]
    (hf : Mon ρ f) (a : Arena R Γ) :
    a.total ((dir _).mass f) = (dir _).mass f a.fund :=
  Trial.mon_total_dir hf a

lemma Mon.J_eq [ConnectedSpace R] [Countable Γ]
    (hf : Mon ρ f) (a : Arena R Γ) :
    J a f = ((prim _ _ _).mass f).real a.fund :=
  Trial.mon_J_eq hf a

lemma Valid.J_le [ConnectedSpace R] [Countable Γ] {a : Arena R Γ}
    (hf : Valid a ρ f) :
    J a f ≤ 2 * ((dir _).mass f).real a.fund :=
  Trial.valid_J_le hf

lemma Valid.lsc [ConnectedSpace R] [Countable Γ] {a : Arena R Γ}
    {ι : Type*} (hf : Valid a ρ f) {l : Filter ι} {F : ι → R → S.Pad I α}
    (hF : ∀ᶠ i in l, Valid a ρ (F i)) (ht : TendstoLocallyUniformly F f l)
    {d} (hd : d < J a f) :
    ∀ᶠ i in l, d < J a (F i) :=
  Trial.valid_lsc hf hF ht hd

lemma Valid.J_ten [ConnectedSpace R] [Countable Γ] {a : Arena R Γ}
    {β : Type} [Fintype β] [DecidableEq β]
    (hf : Valid a ρ f) {σ} {g : R → S.Pad I β} (hg : Valid a σ g) :
    J a (fun z => ten (f z) (g z)) = J a f + J a g :=
  Trial.valid_J_ten hf hg

lemma Valid.reg_view [ConnectedSpace R] [Countable Γ] {a : Arena R Γ}
    (hf : Valid a ρ f) (b : Band) :
    a.Reg (view (fun _ => b) ∘ f) :=
  Trial.valid_reg_view hf b

variable [ConnectedSpace R] [Countable Γ] {a : Arena R Γ}

lemma Valid.J_view_le (hf : Valid a ρ f) (b : Band) :
    a.J (view (fun _ => b) ∘ f) ≤ J a f :=
  Trial.valid_J_view_le hf b

lemma Valid.J_limit (hf : Valid a ρ f) :
    Tendsto (fun n => a.J (view (window α n) ∘ f)) atTop (𝓝 (J a f)) :=
  Trial.valid_J_limit hf

/-! ## Energy comparisons -/

lemma Valid.J_mix (hf : Valid a ρ f) (hg : Valid a ρ g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    J a (fun z => mix t (f z) (g z)) ≤ (1-t)*J a f + t*J a g :=
  Trial.valid_J_mix hf hg ht

/-- Scalar upper bounds on J are preserved by pointwise hole solving. -/
lemma J_solve {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
    {ι : Type} [Finite ι] [Nonempty ι] (H : Config T ι)
    {F : ι → R → S.Pad I α} (h : ∀ i, Valid a ρ (F i)) {d} (hd : ∀ i, J a (F i) ≤ d)
    (p : T) :
    J a (fun z => W.solve H (fun i => F i z) p) ≤ d :=
  Trial.J_solve H h hd p

lemma Valid.J_compare (hf : Valid a ρ f) (hg : Valid a ρ g) :
    J a (fun z => low (f z) (g z)) + J a (fun z => high (f z) (g z)) ≤ J a f + J a g :=
  Trial.valid_J_compare hf hg

lemma Valid.J_clip (hf : Valid a ρ f) {I'} (hi : I' ≤ I) :
    J a (clip hi ∘ f) ≤ J a f :=
  Trial.valid_J_clip hf hi

end

/-! ## Modular heat -/

open Modular
open scoped UpperHalfPlane
variable {ρ : Modular.group → Matrix α α ℝ} {f g : ℍ → S.Pad I α} {L M : ℝ≥0}

lemma Mon.valid (hf : Mon ρ f) (hl : LipschitzWith L f) :
    Valid arena ρ f :=
  Trial.mon_valid hf hl

lemma Mon.cool (hf : Mon ρ f) (hl : LipschitzWith L f) :
    Modular.Cool f :=
  Trial.mon_cool hf hl

lemma Mon.prox_mon (hf : Mon ρ f) (hl : LipschitzWith L f) (T : ℕ) :
    Mon ρ (prox T f) :=
  Trial.mon_prox_mon hf hl T

lemma Mon.evi (hf : Mon ρ f) (hl : LipschitzWith L f) (hg : Mon ρ g)
    (hl' : LipschitzWith M g) {D} (hD : ∀ z, dist (f z) (g z) ≤ D) (T : ℕ) :
    d2sq (prox T f) g + coeff * T * J arena (prox T f) ≤
      d2sq f g + coeff * T * J arena g :=
  Trial.mon_evi hf hl hg hl' hD T

lemma Mon.transfer (hf : Mon ρ f) (hl : LipschitzWith L f) {T : ℕ}
    {c d : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ n in atTop,
      let F := view (window α n) ∘ f
      d2sq (prox T F) F + c * arena.J (prox T F) ≤ d) :
    d2sq (prox T f) f + c * J arena (prox T f) ≤ d :=
  Trial.mon_transfer hf hl hc h

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
