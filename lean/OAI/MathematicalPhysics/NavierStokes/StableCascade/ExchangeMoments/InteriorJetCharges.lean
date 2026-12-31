module

public import OAI.Analysis.AsymptoticField.Hyperfinite.Basic
public import OAI.Analysis.AsymptoticField.DirectionalJets
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.Taylor


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol

variable [Scale]
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

@[expose] public section

structure Span (a b : Hyper ℝ) : Prop where
  left : a.Moderate
  right : b.Moderate
  pos : a.col < b.col

/-- Canonical choice of lift to the half-open interval. -/
def bead (a b : Hyper ℝ) (t : 𝓡) : Hyper ℝ :=
  Classical.epsilon fun z => z ∈ Ico a b ∧ z.col = t

/-- Canonical candidate to descend to the closed Col interval. -/
def reel {E : Type} (a b : Hyper ℝ) (f : Hyper ℝ → E) (t : 𝓡) :=
  f (bead a b t)

def sheet {E F : Type} (a b : Hyper ℝ) (f : Hyper ℝ → E → F)
    (p : 𝓡 × E) :=
  reel a b f p.1 p.2

def tiny (a b : Hyper ℝ) (R : ℝ) (t : 𝓡) :=
  R * min ‖t - a.col‖ ‖t - b.col‖

def taps (a b : Hyper ℝ) (R : ℝ) (t : 𝓡) : Set 𝓡 :=
  {v | ‖v‖ ≤ tiny a b R t}

def taps2 (a b : Hyper ℝ) (R S : ℝ) (t : 𝓡) : Set (𝓡 × X) :=
  taps a b R t ×ˢ {v | ‖v‖ ≤ S}

/-- On a `Span`, exact descent to a function on the closed Col interval,
nearly internal there, regular with all jets at time width `tiny` on the
interior. Intended for $0 < R ≤ 1$. -/
structure SilkFee (a b : Hyper ℝ) (R : ℝ) (f : Hyper ℝ → Y) (M : ℝ) : Prop where
  pay {t} : t ∈ Ico a b → reel a b f t.col = f t
  ni : NearlyInternalOn (reel a b f) (Icc a.col b.col)
  reg : RegularOn (reel a b f) (Ioo a.col b.col)
  jet {t} : t ∈ Ioo a.col b.col → JetBound (taps a b R t) (reel a b f) t M

/-- As `SilkFee` but for velocities and other fields. Jet charge is joint,
at time width `tiny` and space width $S$. -/
structure WarpFee (a b : Hyper ℝ) (R S : ℝ) (f : Hyper ℝ → X → Y) (M : ℝ) : Prop where
  pay {t} : t ∈ Ico a b → ∀ x, sheet a b f (t.col, x) = f t x
  ni : NearlyInternalOn (sheet a b f) (Icc a.col b.col ×ˢ univ)
  reg : RegularOn (sheet a b f) (Ioo a.col b.col ×ˢ univ)
  jet {t} : t ∈ Ioo a.col b.col → ∀ x, JetBound (taps2 a b R S t) (sheet a b f) (t, x) M

def Silk (a b : Hyper ℝ) (R : ℝ) (f : Hyper ℝ → Y) : Prop :=
  ∃ M, SilkFee a b R f M

def Warp (a b : Hyper ℝ) (R S : ℝ) (f : Hyper ℝ → X → Y) : Prop :=
  ∃ M, WarpFee a b R S f M

variable {a b t : Hyper ℝ} {R S M : ℝ}

theorem Span.lt (h : Span a b) : a < b :=
  h.left.represents.lt h.right.represents h.pos

theorem Span.mod (h : Span a b) (ht : t ∈ Ico a b) : t.Moderate :=
  h.left.between h.right ht.1 ht.2.le

theorem Span.icc (h : Span a b) (ht : t ∈ Ico a b) : t.col ∈ Icc a.col b.col :=
  ⟨h.left.col_le (h.mod ht) ht.1, (h.mod ht).col_le h.right ht.2.le⟩

theorem Span.bead_spec (h : Span a b) {z : 𝓡} (hz : z ∈ Icc a.col b.col) :
    bead a b z ∈ Ico a b ∧ (bead a b z).col = z :=
  Classical.epsilon_spec (h.left.represents.exists_Ico h.right.represents h.pos hz)

/-! ### Constructors with one's own choice of descent to Col -/

theorem silkFee_mk (h : Span a b) {f : Hyper ℝ → Y} {F : 𝓡 → Y}
    (hp : ∀ t ∈ Ico a b, F t.col = f t)
    (hn : NearlyInternalOn F (Icc a.col b.col))
    (hr : RegularOn F (Ioo a.col b.col))
    (hj : ∀ t ∈ Ioo a.col b.col, JetBound (taps a b R t) F t M) :
    SilkFee a b R f M := by
  have he : EqOn (reel a b f) F (Icc a.col b.col) := by
    intro z hz
    obtain ⟨hz, hz'⟩ := h.bead_spec hz
    exact (hp _ hz).symm.trans (congrArg F hz')
  have he' := he.mono Ioo_subset_Icc_self
  exact ⟨fun ht => (he (h.icc ht)).trans (hp _ ht), hn.congr he, hr.congr he',
    fun ht => (hj _ ht).congr (he'.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))⟩

theorem warpFee_mk (h : Span a b) {f : Hyper ℝ → X → Y} {F : 𝓡 × X → Y}
    (hp : ∀ t ∈ Ico a b, ∀ x, F (t.col, x) = f t x)
    (hn : NearlyInternalOn F (Icc a.col b.col ×ˢ univ))
    (hr : RegularOn F (Ioo a.col b.col ×ˢ univ))
    (hj : ∀ t ∈ Ioo a.col b.col, ∀ x, JetBound (taps2 a b R S t) F (t, x) M) :
    WarpFee a b R S f M := by
  have he : EqOn (sheet a b f) F (Icc a.col b.col ×ˢ univ) := by
    rintro ⟨z, x⟩ ⟨hz, -⟩
    obtain ⟨hz, hz'⟩ := h.bead_spec hz
    exact (hp _ hz x).symm.trans (congrArg (fun z => F (z, x)) hz')
  have he' := he.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  refine ⟨?_, hn.congr he, hr.congr he', ?_⟩
  · exact fun ht x => (he ⟨h.icc ht, trivial⟩).trans (hp _ ht x)
  · exact fun ht x => (hj _ ht x).congr (he'.eventuallyEq_of_mem
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩))

theorem SilkFee.silk {f : Hyper ℝ → Y} (h : SilkFee a b R f M) : Silk a b R f :=
  ⟨_, h⟩

theorem WarpFee.warp {f : Hyper ℝ → X → Y} (h : WarpFee a b R S f M) : Warp a b R S f :=
  ⟨_, h⟩

end

/-! ## Algebra, restriction and changing clocks -/

@[expose] public section

variable {Z : Type} {Z₀ : ℕ → Type}
  [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

variable {a b a' b' : Hyper ℝ} {R S R' S' M N : ℝ}

theorem tiny_nonneg {t} (h : 0 ≤ R) : 0 ≤ tiny a b R t :=
  mul_nonneg h (le_min (norm_nonneg _) (norm_nonneg _))

structure Short (a b : Hyper ℝ) : Prop extends Span a b where
  unit : ‖b.col - a.col‖ ≤ 1

theorem Short.tiny_le (d : Short a b) (hr : 0 ≤ R) {t} (ht : t ∈ Icc a.col b.col) :
    tiny a b R t ≤ R :=
  mul_le_of_le_one_right hr ((min_le_left ..).trans ((norm_mono (sub_nonneg.mpr ht.1)
    (sub_le_sub_right ht.2 _)).trans d.unit))

theorem taps_mono {t} (h : R' ≤ R) : taps a b R' t ⊆ taps a b R t :=
  fun _ hv => le_trans hv (mul_le_mul_of_nonneg_right h (le_min (norm_nonneg _) (norm_nonneg _)))

section
variable {f g : Hyper ℝ → Y}

namespace SilkFee

theorem mono (h : SilkFee a b R f M) (hm : M ≤ N) : SilkFee a b R f N :=
  ⟨h.pay, h.ni, h.reg, fun ht => (h.jet ht).mono hm⟩

theorem shrink (h : SilkFee a b R f M) (hr : R' ≤ R) : SilkFee a b R' f M :=
  ⟨h.pay, h.ni, h.reg, fun ht => (h.jet ht).mono_set (taps_mono hr)⟩

theorem congr (h : SilkFee a b R f M) (hab : Span a b)
    (he : EqOn g f (Ico a b)) : SilkFee a b R g M :=
  silkFee_mk hab (fun _ ht => (h.pay ht).trans (he ht).symm) h.ni h.reg (fun _ => h.jet)

theorem const (c : Y) : SilkFee a b R (fun _ => c) ‖c‖ :=
  ⟨fun _ => rfl, NearlyInternalOn.const c, RegularOn.const c, fun _ => JetBound.const c⟩

theorem prod {z : Hyper ℝ → Z} (h : SilkFee a b R f M) (k : SilkFee a b R z N) :
    SilkFee a b R (fun t => (f t, z t)) (max M N) :=
  ⟨fun ht => Prod.ext (h.pay ht) (k.pay ht), h.ni.prod k.ni, h.reg.prod k.reg,
    fun ht => (h.jet ht).prod (k.jet ht)⟩

theorem fst {u : Hyper ℝ → Y × Z} (h : SilkFee a b R u M) :
    SilkFee a b R (fun t => (u t).1) M :=
  ⟨fun ht => congrArg Prod.fst (h.pay ht), h.ni.fst, h.reg.fst, fun ht => (h.jet ht).fst⟩

theorem snd {u : Hyper ℝ → Y × Z} (h : SilkFee a b R u M) :
    SilkFee a b R (fun t => (u t).2) M :=
  ⟨fun ht => congrArg Prod.snd (h.pay ht), h.ni.snd, h.reg.snd, fun ht => (h.jet ht).snd⟩

variable [ModelVectorSpace Y Y₀]

theorem add (h : SilkFee a b R f M) (k : SilkFee a b R g N) :
    SilkFee a b R (fun t => f t + g t) (max M N) :=
  ⟨fun ht => congrArg₂ (· + ·) (h.pay ht) (k.pay ht),
    h.ni.add k.ni, h.reg.add k.reg, fun ht => (h.jet ht).add (k.jet ht)⟩

theorem neg (h : SilkFee a b R f M) : SilkFee a b R (fun t => -f t) M :=
  ⟨fun ht => congrArg Neg.neg (h.pay ht), h.ni.neg, h.reg.neg, fun ht => (h.jet ht).neg⟩

theorem sub (h : SilkFee a b R f M) (k : SilkFee a b R g N) :
    SilkFee a b R (fun t => f t - g t) (max M N) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem smul {u : Hyper ℝ → 𝓡} (h : SilkFee a b R u M) (k : SilkFee a b R f N) :
    SilkFee a b R (fun t => u t • f t) (M * N) :=
  ⟨fun ht => congrArg₂ (· • ·) (h.pay ht) (k.pay ht),
    h.ni.smul k.ni, h.reg.smul k.reg, fun ht => (h.jet ht).smul (k.jet ht)⟩

theorem clm [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Y]
    (h : SilkFee a b R f M) (L : Y →L[𝓡] Z) :
    SilkFee a b R (fun t => L (f t)) (‖L‖ * M) :=
  ⟨fun ht => congrArg L (h.pay ht), h.ni.clm L, h.reg.clm L, fun ht => (h.jet ht).clm L⟩

end SilkFee

namespace Silk

theorem ni (h : Silk a b R f) : NearlyInternalOn (reel a b f) (Icc a.col b.col) :=
  h.choose_spec.ni

theorem reg (h : Silk a b R f) : RegularOn (reel a b f) (Ioo a.col b.col) :=
  h.choose_spec.reg

theorem pay (h : Silk a b R f) {t} (ht : t ∈ Ico a b) : reel a b f t.col = f t :=
  h.choose_spec.pay ht

theorem shrink (h : Silk a b R f) (hr : R' ≤ R) : Silk a b R' f :=
  (h.choose_spec.shrink hr).silk

theorem congr (h : Silk a b R f) (hab : Span a b) (he : EqOn g f (Ico a b)) : Silk a b R g :=
  (h.choose_spec.congr hab he).silk

theorem const (c : Y) : Silk a b R (fun _ => c) :=
  (SilkFee.const c).silk

theorem prod {z : Hyper ℝ → Z} (h : Silk a b R f) (k : Silk a b R z) :
    Silk a b R (fun t => (f t, z t)) :=
  (h.choose_spec.prod k.choose_spec).silk

theorem fst {u : Hyper ℝ → Y × Z} (h : Silk a b R u) : Silk a b R (fun t => (u t).1) :=
  h.choose_spec.fst.silk

theorem snd {u : Hyper ℝ → Y × Z} (h : Silk a b R u) : Silk a b R (fun t => (u t).2) :=
  h.choose_spec.snd.silk

variable [ModelVectorSpace Y Y₀]

theorem add (h : Silk a b R f) (k : Silk a b R g) : Silk a b R (fun t => f t + g t) :=
  (h.choose_spec.add k.choose_spec).silk

theorem neg (h : Silk a b R f) : Silk a b R (fun t => -f t) :=
  h.choose_spec.neg.silk

theorem sub (h : Silk a b R f) (k : Silk a b R g) : Silk a b R (fun t => f t - g t) :=
  (h.choose_spec.sub k.choose_spec).silk

theorem smul {u : Hyper ℝ → 𝓡} (h : Silk a b R u) (k : Silk a b R f) :
    Silk a b R (fun t => u t • f t) :=
  (h.choose_spec.smul k.choose_spec).silk

theorem const_smul (h : Silk a b R f) (c : 𝓡) : Silk a b R (fun t => c • f t) :=
  (Silk.const c).smul h

theorem clm [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Y]
    (h : Silk a b R f) (L : Y →L[𝓡] Z) : Silk a b R (fun t => L (f t)) :=
  (h.choose_spec.clm L).silk

end Silk
end

section
variable {f g : Hyper ℝ → X → Y}

namespace WarpFee

theorem mono (h : WarpFee a b R S f M) (hm : M ≤ N) : WarpFee a b R S f N :=
  ⟨h.pay, h.ni, h.reg, fun ht x => (h.jet ht x).mono hm⟩

theorem shrink (h : WarpFee a b R S f M) (hr : R' ≤ R) (hs : S' ≤ S) :
    WarpFee a b R' S' f M :=
  ⟨h.pay, h.ni, h.reg, fun ht x => (h.jet ht x).mono_set
    (prod_mono (taps_mono hr) (fun _ hv => le_trans hv hs))⟩

theorem congr (h : WarpFee a b R S f M) (hab : Span a b)
    (he : EqOn g f (Ico a b)) : WarpFee a b R S g M :=
  warpFee_mk hab (fun _ ht x => (h.pay ht x).trans (congrFun (he ht) x).symm)
    h.ni h.reg (fun _ => h.jet)

theorem const (c : Y) : WarpFee a b R S (fun _ (_ : X) => c) ‖c‖ :=
  ⟨fun _ _ => rfl, NearlyInternalOn.const c, RegularOn.const c, fun _ _ => JetBound.const c⟩

variable [ModelVectorSpace Y Y₀]

theorem add (h : WarpFee a b R S f M) (k : WarpFee a b R S g N) :
    WarpFee a b R S (fun t x => f t x + g t x) (max M N) :=
  ⟨fun ht x => congrArg₂ (· + ·) (h.pay ht x) (k.pay ht x),
    h.ni.add k.ni, h.reg.add k.reg, fun ht x => (h.jet ht x).add (k.jet ht x)⟩

theorem const_smul (h : WarpFee a b R S f M) (c : 𝓡) :
    WarpFee a b R S (fun t x => c • f t x) (‖c‖ * M) :=
  ⟨fun ht x => congrArg (c • ·) (h.pay ht x),
    (NearlyInternalOn.const c).smul h.ni, (RegularOn.const c).smul h.reg,
    fun ht x => (JetBound.const c).smul (h.jet ht x)⟩

end WarpFee

namespace Warp

theorem ni (h : Warp a b R S f) : NearlyInternalOn (sheet a b f) (Icc a.col b.col ×ˢ univ) :=
  h.choose_spec.ni

theorem reg (h : Warp a b R S f) : RegularOn (sheet a b f) (Ioo a.col b.col ×ˢ univ) :=
  h.choose_spec.reg

theorem pay (h : Warp a b R S f) {t} (ht : t ∈ Ico a b) (x) : sheet a b f (t.col, x) = f t x :=
  h.choose_spec.pay ht x

theorem shrink (h : Warp a b R S f) (hr : R' ≤ R) (hs : S' ≤ S) : Warp a b R' S' f :=
  (h.choose_spec.shrink hr hs).warp

theorem congr (h : Warp a b R S f) (hab : Span a b)
    (he : EqOn g f (Ico a b)) : Warp a b R S g :=
  (h.choose_spec.congr hab he).warp

theorem const (c : Y) : Warp a b R S (fun _ (_ : X) => c) :=
  (WarpFee.const c).warp

variable [ModelVectorSpace Y Y₀]

theorem add (h : Warp a b R S f) (k : Warp a b R S g) :
    Warp a b R S (fun t x => f t x + g t x) :=
  (h.choose_spec.add k.choose_spec).warp

theorem const_smul (h : Warp a b R S f) (c : 𝓡) :
    Warp a b R S (fun t x => c • f t x) :=
  (h.choose_spec.const_smul c).warp

end Warp
end

/-! ### Restriction -/

/-- Sub-interval. -/
structure Stringer (a' b' a b : Hyper ℝ) : Prop where
  small : Span a' b'
  big : Span a b
  lo : a ≤ a'
  hi : b' ≤ b

namespace Stringer

variable (h : Stringer a' b' a b)
include h

theorem ico : Ico a' b' ⊆ Ico a b :=
  Ico_subset_Ico h.lo h.hi

theorem left : a.col ≤ a'.col :=
  h.big.left.col_le h.small.left h.lo

theorem right : b'.col ≤ b.col :=
  h.small.right.col_le h.big.right h.hi

theorem icc : Icc a'.col b'.col ⊆ Icc a.col b.col :=
  Icc_subset_Icc h.left h.right

theorem ioo : Ioo a'.col b'.col ⊆ Ioo a.col b.col :=
  Ioo_subset_Ioo h.left h.right

theorem taps {t} (hr : 0 ≤ R) (ht : t ∈ Ioo a'.col b'.col) :
    ExchangeMoments.taps a' b' R t ⊆ ExchangeMoments.taps a b R t := by
  intro v hv
  refine le_trans hv (mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) hr)
  · exact norm_mono (sub_nonneg.mpr ht.1.le) (sub_le_sub_left h.left _)
  · rw [norm_sub_rev t, norm_sub_rev t]
    exact norm_mono (sub_nonneg.mpr ht.2.le) (sub_le_sub_right h.right _)

end Stringer

theorem SilkFee.restrict {f : Hyper ℝ → Y} (h : SilkFee a b R f M)
    (hr : 0 ≤ R) (k : Stringer a' b' a b) : SilkFee a' b' R f M :=
  silkFee_mk k.small (fun _ ht => h.pay (k.ico ht)) (h.ni.mono k.icc) (h.reg.mono k.ioo)
    (fun _ ht => (h.jet (k.ioo ht)).mono_set (k.taps hr ht))

theorem Silk.restrict {f : Hyper ℝ → Y} (h : Silk a b R f)
    (hr : 0 ≤ R) (k : Stringer a' b' a b) : Silk a' b' R f :=
  (h.choose_spec.restrict hr k).silk

theorem WarpFee.restrict {f : Hyper ℝ → X → Y} (h : WarpFee a b R S f M)
    (hr : 0 ≤ R) (k : Stringer a' b' a b) : WarpFee a' b' R S f M :=
  warpFee_mk k.small (fun _ ht => h.pay (k.ico ht))
    (h.ni.mono (prod_mono k.icc Subset.rfl)) (h.reg.mono (prod_mono k.ioo Subset.rfl))
    (fun _ ht x => (h.jet (k.ioo ht) x).mono_set (prod_mono (k.taps hr ht) Subset.rfl))

theorem Warp.restrict {f : Hyper ℝ → X → Y} (h : Warp a b R S f)
    (hr : 0 ≤ R) (k : Stringer a' b' a b) : Warp a' b' R S f :=
  (h.choose_spec.restrict hr k).warp

/-! ### Changing clocks -/

theorem SilkFee.pull [ModelVectorSpace Y Y₀] {f : Hyper ℝ → Y} (h : SilkFee a b R f M)
    (k : Span a' b') (hr : 0 ≤ R) (φ : Hyper ℝ → Hyper ℝ) (ψ : 𝓡 → 𝓡)
    (ea : φ a' = a) (eb : φ b' = b)
    (hφ : StrictMono φ) (hψ : StrictMono ψ) (d : 𝓡)
    (haff : ∀ x y, ψ x - ψ y = d * (x - y))
    (hp : ∀ {x}, x.Moderate → (φ x).col = ψ x.col) :
    SilkFee a' b' R (f ∘ φ) M := by
  have left : ψ a'.col = a.col := by rw [← hp k.left, ea]
  have right : ψ b'.col = b.col := by rw [← hp k.right, eb]
  have mc : MapsTo ψ (Icc a'.col b'.col) (Icc a.col b.col) := by
    rw [← left, ← right]
    exact fun _ ht => ⟨hψ.monotone ht.1, hψ.monotone ht.2⟩
  have mo : MapsTo ψ (Ioo a'.col b'.col) (Ioo a.col b.col) := by
    rw [← left, ← right]
    exact fun _ ht => ⟨hψ ht.1, hψ ht.2⟩
  obtain ⟨c, hc⟩ : ∃ c, ψ = fun x => d * x + c :=
    ⟨ψ 0, funext fun x => sub_eq_iff_eq_add.mp (by rw [haff, sub_zero])⟩
  have reg (s) : RegularOn ψ s := by rw [hc]; fun_prop
  refine silkFee_mk k ?_ (h.ni.comp ((reg _).ni) mc) (h.reg.comp (reg _) mo) ?_
  · intro t ht
    rw [← hp (k.mod ht)]
    apply h.pay
    rw [← ea, ← eb]
    exact ⟨hφ.monotone ht.1, hφ ht.2⟩
  · intro t ht
    have e : tiny a b R (ψ t) = ‖d‖ * tiny a' b' R t := by
      rw [tiny, ← left, ← right, haff, haff, norm_mul, norm_mul,
        ← mul_min_of_nonneg _ _ (norm_nonneg _), mul_left_comm]
      rfl
    apply (h.jet (mo ht)).comp
    set q := ψ t
    rw [hc]
    refine PositiveOrderJetBound.scalar_affine _ _ (show ‖(0 : 𝓡)‖ ≤ tiny a b R q by
      rw [norm_zero]; exact tiny_nonneg hr) ?_
    intro w hw
    change ‖d * w‖ ≤ tiny a b R (ψ t)
    rw [norm_mul, e]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)

end

/-!
## Interior trims and interpolation

On a trim (times with jet reach at least some uniform positive
floor), we have fixed-width jet tests. Thus Col interpolation
reprices jets at actual amplitudes; no loss at the floor.
-/

section

variable {a b : Hyper ℝ} {R S d : ℝ} {t : 𝓡}

def trim (a b : Hyper ℝ) (R d : ℝ) : Set 𝓡 :=
  {t | t ∈ Ioo a.col b.col ∧ d ≤ tiny a b R t}

public theorem tiny_pos (hr : 0 < R) (ht : t ∈ Ioo a.col b.col) :
    0 < tiny a b R t :=
  mul_pos hr (lt_min
    (norm_pos_iff.mpr (sub_ne_zero.mpr ht.1.ne'))
    (norm_pos_iff.mpr (sub_ne_zero.mpr ht.2.ne)))

theorem trim_subset : trim a b R d ⊆ Ioo a.col b.col :=
  fun _ ht => ht.1

theorem mem_trim (ht : t ∈ Ioo a.col b.col) :
    t ∈ trim a b R (tiny a b R t) :=
  ⟨ht, le_rfl⟩

theorem trim_taps (ht : t ∈ trim a b R d) :
    {v | ‖v‖ ≤ d} ⊆ taps a b R t :=
  fun _ hv => le_trans hv ht.2

public theorem tap_shift (hr : R ≤ 1) (ht : t ∈ Ioo a.col b.col)
    {w : 𝓡} (hw : ‖w‖ < tiny a b R t) :
    t + w ∈ Ioo a.col b.col ∧ tiny a b R (t + w) = tiny a b R t := by
  have h : ‖w‖ < min ‖t - a.col‖ ‖t - b.col‖ :=
    hw.trans_le (mul_le_of_le_one_left (le_min (norm_nonneg _) (norm_nonneg _)) hr)
  obtain ⟨hl, hu⟩ := lt_min_iff.mp h
  constructor
  · constructor
    · rw [← sub_neg_eq_add, lt_sub_comm]
      exact col_lt (sub_nonneg.mpr ht.1.le) (by rwa [norm_neg])
    · rw [← lt_sub_iff_add_lt']
      exact col_lt (sub_nonneg.mpr ht.2.le) (by rwa [norm_sub_rev])
  · have : IsUltrametricDist 𝓡 := ModelVectorSpace.ultraDist
    have eq (c : 𝓡) (hc : ‖w‖ < ‖t - c‖) : ‖t + w - c‖ = ‖t - c‖ := by
      rw [add_sub_right_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hc.ne',
        max_eq_left hc.le]
    rw [tiny, eq _ hl, eq _ hu]
    rfl

theorem trim_thick (hr : R ≤ 1) (hd : 0 < d) :
    JetThick (trim a b R d) {v | ‖v‖ ≤ d} := by
  rintro y ⟨hy, hdy⟩ v hv z hz
  have h : ‖z • v‖ < tiny a b R y := by
    rw [norm_smul]
    calc
      _ ≤ ‖z‖ * d := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ < d := mul_lt_of_lt_one_left hd hz
      _ ≤ _ := hdy
  exact ⟨(tap_shift hr hy h).1, hdy.trans_eq (tap_shift hr hy h).2.symm⟩

theorem tap_nhds (hd : 0 < d) : {v | ‖v‖ ≤ d} ∈ 𝓝 (0 : 𝓡) := by
  simpa only [Metric.closedBall, dist_zero_right] using
    Metric.closedBall_mem_nhds (0 : 𝓡) hd

theorem trim_open (hr : R ≤ 1) (hd : 0 < d) : IsOpen (trim a b R d) :=
  (trim_thick hr hd).isOpen (tap_nhds hd)

variable [ModelVectorSpace Y Y₀] {M : ℝ}

public theorem Silk.reprice {f : Hyper ℝ → Y}
    (h : Silk a b R f) (hab : Span a b) (hr : R ∈ Ioc 0 1)
    (hm : ∀ u ∈ Ico a b, ‖f u‖ ≤ M) : SilkFee a b R f M := by
  refine ⟨fun ht => h.pay ht, h.ni, h.reg, ?_⟩
  obtain ⟨N, h⟩ := h
  intro t ht
  refine h.reg.interp isOpen_Ioo trim_subset
    (trim_thick hr.2 (tiny_pos hr.1 ht)).step
    (fun _ hu => (h.jet hu.1).mono_set (trim_taps hu)) ?_ _ (mem_trim ht)
  intro u hu
  exact hm _ (hab.bead_spec (Ioo_subset_Icc_self hu.1)).1

variable [ModelVectorSpace X X₀]

public theorem Warp.reprice {f : Hyper ℝ → X → Y}
    (h : Warp a b R S f) (hab : Span a b) (hr : R ∈ Ioc 0 1)
    (hm : ∀ u ∈ Ico a b, ∀ x, ‖f u x‖ ≤ M) : WarpFee a b R S f M := by
  refine ⟨fun ht => h.pay ht, h.ni, h.reg, ?_⟩
  obtain ⟨N, h⟩ := h
  intro t ht x
  have hall : JetThick (univ : Set X) {v | ‖v‖ ≤ S} :=
    fun _ _ _ _ _ _ => trivial
  refine h.reg.interp (isOpen_Ioo.prod isOpen_univ) (prod_mono trim_subset Subset.rfl)
    ((trim_thick hr.2 (tiny_pos hr.1 ht)).prod hall).step
    (fun _ hu => (h.jet hu.1.1 _).mono_set (prod_mono (trim_taps hu.1) Subset.rfl))
    ?_ _ ⟨mem_trim ht, trivial⟩
  intro u hu
  exact hm _ (hab.bead_spec (Ioo_subset_Icc_self hu.1.1)).1 _

end

/-!
## Passing to uniform limits

Fixed-price closure on each trim by Col interpolation.
To glue `RegularOn`, use a countable interval exhaustion.
Repricing gets rid of the fixed price.
-/

variable {a b : Hyper ℝ} {R : ℝ}
variable [ModelVectorSpace Y Y₀]
variable {M : ℝ} {f : Hyper ℝ → Y} {g : ℕ → Hyper ℝ → Y}

private theorem reg_trims {F : 𝓡 → Y} (hr : 0 < R)
    (h : ∀ d : ℝ, 0 < d → RegularOn F (trim a b R d)) :
    RegularOn F (Ioo a.col b.col) := by
  refine regularOn_of_cover isOpen_Ioo
    (fun n : ℕ => OpenRep.Ioo (a.col + cpowN (-n)) (b.col - cpowN (-n))) ?_ ?_
  · rintro t ⟨l, u⟩
    have hl := sub_pos.mpr l
    have hu := sub_pos.mpr u
    have hp := lt_min (norm_pos_iff.mpr hl.ne') (norm_pos_iff.mpr hu.ne')
    obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log (min ‖t - a.col‖ ‖b.col - t‖))
    have w := Real.exp_lt_exp.mpr (neg_lt.mp hn)
    rw [Real.exp_log hp, ← norm_cpowN, lt_min_iff] at w
    exact mem_iUnion.mpr ⟨n, add_lt_of_lt_sub_left (col_lt hl.le w.1),
      lt_sub_comm.mp (col_lt hu.le w.2)⟩
  · intro n
    have p := cpowN_pos (-n)
    refine (h _ (mul_pos hr (norm_pos_iff.mpr p.ne'))).mono ?_
    rintro t ⟨ht, l, u⟩
    refine ⟨ht, mul_le_mul_of_nonneg_left (le_min (norm_mono p.le (by linarith)) ?_) hr.le⟩
    rw [norm_sub_rev]
    exact norm_mono p.le (by linarith)

public theorem SilkFee.limit (hab : Span a b) (hr : R ∈ Ioc 0 1)
    (h : ∀ n, SilkFee a b R (g n) M) (ht : TendstoUniformlyOn g f atTop (Ico a b)) :
    SilkFee a b R f M := by
  have h' : TendstoUniformlyOn (fun n => reel a b (g n)) (reel a b f) atTop
      (Icc a.col b.col) :=
    fun _ hu => (ht _ hu).mono fun _ h _ hx => h _ (hab.bead_spec hx).1
  have hs (d : ℝ) (hd : 0 < d) :=
    regularOn_limit_cjet (trim_open hr.2 hd) (tap_nhds hd) (trim_thick hr.2 hd).step
      (fun n => (h n).reg.mono trim_subset)
      (fun n _ hx => ((h n).jet hx.1).mono_set (trim_taps hx))
      (h'.mono (trim_subset.trans Ioo_subset_Icc_self))
  refine ⟨?_, niOn_of_tendstoUniformlyOn (fun n => (h n).ni) h', ?_, ?_⟩
  · intro t htt
    exact tendsto_nhds_unique_of_eventuallyEq (h'.tendsto_at (hab.icc htt))
      (ht.tendsto_at htt) (Eventually.of_forall fun n => (h n).pay htt)
  · exact reg_trims hr.1 fun _ hd => (hs _ hd).1
  · intro t htt
    exact (hs _ (tiny_pos hr.1 htt)).2.1 _ (mem_trim htt)

/-- Closedness even without uniform price. -/
public theorem Silk.limit (hab : Span a b) (hr : R ∈ Ioc 0 1)
    (h : ∀ n, Silk a b R (g n)) (ht : TendstoUniformlyOn g f atTop (Ico a b)) :
    Silk a b R f := by
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp ht.uniformCauchySeqOn 1 zero_lt_one
  obtain ⟨M, hM⟩ := h N
  refine ⟨max 1 M, SilkFee.limit (g := fun n => g (n + N)) hab hr ?_ ?_⟩
  · intro n
    have hd : SilkFee a b R (fun t => g (n + N) t - g N t) 1 := by
      apply ((h _).sub (h _)).reprice hab hr
      intro u hu
      rw [← dist_eq_norm]
      exact (hN _ (by omega) N le_rfl u hu).le
    simpa only [sub_add_cancel] using hd.add hM
  · exact fun _ hu => (tendsto_add_atTop_nat N).eventually (ht _ hu)

/-! ## Rates for GT through age windows -/

@[expose] public section

variable [p : Params]

/-- Time width multiplier. -/
abbrev rateGT := (Real.exp (p.B 996))⁻¹

abbrev priceGT := Real.exp (p.B 995)

/-- Space width. -/
abbrev widthGT := priceGT⁻¹

/-- Smallness of positive positional jets. -/
abbrev liftGT := (Real.exp (p.B 995.1))⁻¹

/-- Extra quietness useful for moving evaluations. -/
abbrev Calm (a b : Hyper ℝ) (g : Hyper ℝ → Y) : Prop :=
  ∀ t ∈ Ioo a.col b.col, PositiveOrderJetBound (taps a b rateGT t) (reel a b g) t {y | ‖y‖ ≤ liftGT}

omit [Scale] in
theorem rateGT_pos : 0 < rateGT := inv_pos.mpr (Real.exp_pos _)

omit [Scale] in
theorem rateGT_le : rateGT ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_exp (p.B_pos _).le)

end

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
