module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI
public import OAI.NumberTheory.HeckeWeil.Tile.Box

/-! # Integral coordinate tests -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory NumberField
open scoped RealInnerProductSpace
open OAI.NumberTheory.HeckeWeil

variable {α β K : Type} [Field K] [NumberField K]

/-- Fits in a box with intervals of M consecutive integral coordinates. -/
def Fits (M : ℕ) (f : α → 𝓞 K) : Prop :=
  ∀ a b i, Tile.coord K (f a) i - Tile.coord K (f b) i < M

variable {M N : ℕ} {f g : α → 𝓞 K}

lemma Fits.pos [Nonempty α] (h : Fits M f) : 0 < M := by
  have : Nonempty (Tile.I K) :=
    Fintype.card_pos_iff.mp (by rw [Tile.card_I]; exact Module.finrank_pos)
  inhabit α
  inhabit Tile.I K
  simpa using h default default default

lemma Fits.mono (h : Fits M f) (e : M ≤ N) : Fits N f :=
  fun a b i => (h a b i).trans_le (by exact_mod_cast e)

lemma Fits.comp (h : Fits M f) (j : β → α) : Fits M (f ∘ j) :=
  fun _ _ => h _ _

lemma Fits.neg (h : Fits M f) : Fits M (-f) := by
  intro a b i
  simpa [sub_eq_add_neg,add_comm] using h b a i

lemma Fits.add (h : Fits M f) (k : Fits N g) : Fits (M+N) (f+g) := by
  intro a b i
  simp only [Pi.add_apply,map_add,Nat.cast_add]
  linarith [h a b i, k a b i]


lemma fits_read (K : Type) [Field K] [NumberField K] (M : ℕ) [NeZero M] :
    Fits M (Tile.read : Tile.Box K M → _) := by
  intro a b i
  rw [Tile.coord_read,Tile.coord_read]
  linarith [(a i).valMinAbs_mem_Ioc.2,(b i).valMinAbs_mem_Ioc.1]


variable {S : Scene} (F : Frame S) (p : Nat.Primes)

/-- Integral coordinate i, as a digit symbol. -/
def entry (i : Tile.I K) (f : α → 𝓞 K) : α → Ainf p :=
  fun a => Tile.coord K (f a) i

def axes (x : F.M) (f : α → 𝓞 K) (k : ℕ) (h : F.M → ℝ) : Ledger S p α :=
  ∑ i, digit F x (entry p i f) k h

instance (x : F.M) (f : α → 𝓞 K) (k : ℕ) (h : F.M → ℝ) :
    Token (axes F p x f k h) := by
  unfold axes; infer_instance

variable [Finite α] [Nonempty α]


lemma stamp_entries (s : S.Site) (f : α → 𝓞 K) :
    ∑ i, stamp S p s (entry p i f) = stamp S p s f := by
  rw [stamp_sum]
  refine stamp_congr _ _ _ fun a b => ⟨fun e => ?_, by simp +contextual [entry]⟩
  apply (Tile.coord K).injective
  funext i
  simpa [entry] using congrArg (W.ghost 0) (congrFun e i)

variable [DigitAPI]

lemma pre_axes [Finite β] [Nonempty β] (j : β → α)
    (x : F.M) (f : α → 𝓞 K) (k : ℕ) {h} (i : Licit h) :
    pre j (axes F p x f k h) = axes F p x (f ∘ j) k h := by
  simp only [axes,map_sum,(digitLaw F).pre _ _ _ _ i]; rfl

@[simp] lemma axes_zero (x : F.M) (f : α → 𝓞 K) (k) :
    axes F p x f k 0 = stamp S p (F.site x) f := by
  simp_rw [axes,(digitLaw F).zero,stamp_entries]

lemma stamp_le_axes (x : F.M) (f : α → 𝓞 K) (k : ℕ) {h} (i : Licit h) :
    stamp S p (F.site x) f ≤ axes F p x f k h := by
  rw [← stamp_entries]
  exact Finset.sum_le_sum fun _ _ => (digitLaw F).stamp _ _ _ i


lemma axes_step (x : F.M) (f : α → 𝓞 K) {k l : ℕ} (hle : k ≤ l) {h} (i : Licit h) :
    axes F p x f k h ≤ axes F p x f l h :=
  Finset.sum_le_sum fun _ _ => (digitLaw F).step _ _ hle i

lemma axes_mono (x : F.M) (f : α → 𝓞 K) (k : ℕ) {h u} (i : Licit h) (j : Licit u)
    (a : ∀ᵐ q ∂Λ F.M, h q ≤ (u q)⁺) :
    axes F p x f k h ≤ axes F p x f k u :=
  Finset.sum_le_sum fun _ _ => (digitLaw F).mono _ _ _ i j a

lemma axes_join (x : F.M) (f : α → 𝓞 K) (k : ℕ) {h u} (i : Licit h) (j : Licit u) :
    axes F p x f k h + axes F p x f k u =
      axes F p x f k (fun q => max (h q) (u q)) := by
  simp only [axes, ← Finset.sum_add_distrib,(digitLaw F).join _ _ _ i j]

lemma axes_move (x y : F.M) (f : α → 𝓞 K) (k : ℕ) {h u} (i : Licit h) (j : Licit u)
    (a : ∀ᵐ q ∂Λ F.M, u q ≤ ((h q)⁺ - ⟪y-x,q⟫)⁺) :
    axes F p y f k u ≤ axes F p x f k h + stamp S p (F.site y) f := by
  rw [axes,axes, ← stamp_entries, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => (digitLaw F).move _ _ _ _ i j a


lemma axes_add (x : F.M) (f g : α → 𝓞 K) (k : ℕ) {h} (i : Licit h) :
    axes F p x (f+g) k h ≤ axes F p x f k h + axes F p x g k h := by
  rw [axes,axes,axes, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show entry p j (f+g) = entry p j f + entry p j g by funext; simp [entry]]
  exact (digitLaw F).add _ _ _ _ i

lemma axes_neg (x : F.M) (f : α → 𝓞 K) (k : ℕ) {h} (i : Licit h) :
    axes F p x (-f) k h = axes F p x f k h := by
  rw [axes,axes]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show entry p j (-f) = -entry p j f by funext; simp [entry]]
  exact (digitLaw F).neg _ _ _ i
