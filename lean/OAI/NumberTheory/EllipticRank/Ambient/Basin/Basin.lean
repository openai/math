module

public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Ink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

instance : Finite A.Chip := Finite.of_surjective
  (fun c : FinEmb k₀.K p × A.g.Tile => Chip.mk c.1 c.2)
  (fun c => ⟨⟨c.v,c.i⟩,rfl⟩)

instance : Nonempty A.Chip :=
  ⟨⟨Classical.ofNonempty,⟨0,A.g.pos⟩⟩⟩

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

lemma exists_cell (p) : ∃ _ : z.Cell p, True := by
  astd; exact ⟨Classical.ofNonempty,trivial⟩

variable {d : z.Pulse p} {t : z.G.R}

/-- Pulse d plays roll t. -/
def Plays (d : z.Pulse p) (t : z.G.R) :=
  z.Beats d t.val

lemma plays_of_beats {h : ℝˢ} (k : z.Beats d h) (m : z.G.Mod h) :
    z.Plays d (z.G.res h) := fun c => by rtrop [k c]

variable {z}

lemma Plays.low (h : z.Plays d t) :
    ∃ a, 0 ≤ a ∧ z.G.Mod a ∧ z.G.res a = t ∧
      ∀ c : z.Cell p, a*z.n*c.freq ≤ d c * c.tick := by
  obtain ⟨w,l⟩ : ∃ w : z.Cell p, ∀ c, w.height (d w) ≤ Cell.height c (d c) := by
    standardize; exact Finite.exists_min _
  have := h w
  refine ⟨w.height (d w), by trop, by rtrop, by rtrop, fun c => ?_⟩
  rw [← le_div_iff₀ (by trop), ← le_div_iff₀ (by trop)]
  exact l c

lemma Plays.high (h : z.Plays d t) :
    ∃ a, 0 ≤ a ∧ z.G.Mod a ∧ z.G.res a = t ∧
      ∀ c : z.Cell p, d c * c.tick ≤ a*z.n*c.lo := by
  obtain ⟨w,l⟩ : ∃ w : z.Cell p, ∀ c, Cell.height c (d c) ≤ w.height (d w) := by
    standardize; exact Finite.exists_max _
  have := h w
  refine ⟨w.height (d w)*(1+z.dust p), by trop, by rtrop, ?_, fun c => ?_⟩
  · rw [mul_add]; rtrop
  rw [mul_right_comm _ (1+_) _, mul_assoc _ (1+_) _, ← c.frequencies.2.2,
    ← div_le_iff₀ (by trop), ← div_le_iff₀ (by trop)]
  exact l c

end Params

section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A} {I : Type}
open Classical in
def prune (f : A.Chip → Prop) : A.Rod I I :=
  fun c => if f c then .id else 0

lemma prune_on {f : A.Chip → Prop} {c : A.Chip} (h : f c) (x : c.Vec I) :
    Rod.hit (prune f) x = x := by simp [Rod.hit,prune,h]

lemma prune_off {f : A.Chip → Prop} {c : A.Chip} (h : ¬ f c) (x : c.Vec I) :
    Rod.hit (prune f) x = 0 := by simp [Rod.hit,prune,h]

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def prune (f : z.Flag p) : z.Pen p := ★(Atlas.prune f)

variable {c : z.Cell p} {f : z.Flag p}

lemma prune_on (h : c ∈ f) (x : z.yarn c) : (z.prune f).hit x = x := by
  standardize with h; exact Atlas.prune_on h x

lemma prune_off (h : ¬ c ∈ f) (x : z.yarn c) : (z.prune f).hit x = 0 := by
  standardize with h; exact Atlas.prune_off h x

lemma prune_sends (f : z.Flag p) (L : z.soil p) : (z.prune f).Sends L L := by
  intro c _ m
  by_cases h : c ∈ f
  · rwa [prune_on _ h]
  · rw [prune_off _ h]; simp

@[internal] def placeFlag (f : IPred (z.k.fin p)) : z.Flag p := ★(fun c => f c.v)

end Params

namespace Atlas
variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}
variable {A : Atlas k₀ p n b} {I : Type} {c : A.Chip}
@[reducible] def zip (x y : c.Vec I) : c.Vec (I ⊕ I) := Sum.elim x y
end Atlas

namespace Params
variable (z : Params)

/-- Guard up through bar. -/
@[internal,trop_unfold] def Strip (x : ℝˢ) := 0 ≤ x ∧ x ≤ z.bar

theorem Width.strip {z : Params} {x} (h : z.Width x) : z.Strip x := by trop

@[internal] def twin := ★[L := z.L](L ⊕ L)

instance : HFinite z.twin := by zstd z; infer_instance

lemma multiple_twin : z.multiple z.twin = 2 := by
  unfold multiple
  rw [div_eq_iff (by trop)]
  zstd z; rw [Nat.card_sum]; push_cast; ring

lemma modL : z.G.Mod (z.multiple z.L) := by rw [multiple_L]; trop
lemma modTwin : z.G.Mod (z.multiple z.twin) := by rw [multiple_twin]; trop

variable [PrismAPI] {p : HPrime} {c : z.Cell p}

abbrev ground (p) := z.Land p z.twin

abbrev bigYarn (c : z.Cell p) := z.vec c z.twin
@[internal] def zip (u v : z.yarn c) : z.bigYarn c := ★(Atlas.zip u v)

end Params
end OAI.NumberTheory.RankCircuits.Square
