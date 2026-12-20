module

public import OAI.NumberTheory.BSD.C06.Frame.Reading
public import OAI.NumberTheory.BSD.C06.Frame.Pattern
public import OAI.NumberTheory.BSD.Prob.Label.Proj
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD.C06.Frame

namespace Copy

variable {C : Stage} {X : C.Obj}
variable {ι κ : Type} [Finite ι] [Finite κ]

lemma len_meet_add_len_join (S : Cuts ι X) (T : Cuts κ X) :
    len (meet S T) + len (join S T) = size κ * len S + size ι * len T := by
  rw [meet, join, len_val, len_left, len_right]

end Copy

namespace Fusion

open Copy

variable {σ Ω : Type} [MeasurableSpace Ω] {W : Type} {C : Stage}

/-- A family of cuts on ι copies of A at each context. -/
abbrev Fam (A : W → C.Obj) (ι : Type) [Finite ι] := ∀ V, Cuts ι (A V)

variable {A : W → C.Obj} {ι κ : Type} [Finite ι] [Finite κ]

def cap (S : Fam A ι) (T : Fam A κ) : Fam A (ι × κ) := fun V => Copy.meet (S V) (T V)
def cup (S : Fam A ι) (T : Fam A κ) : Fam A (ι × κ) := fun V => Copy.join (S V) (T V)

/-- The setting for fusion. -/
structure Data (σ Ω : Type) [MeasurableSpace Ω] (A : W → C.Obj) where
  /-- Validity. -/
  tail : Pattern σ → W → Prop
  /-- Expected true mass of a coin at a context. -/
  m : W → Coin Ω → ℝ
  /-- Candidate class of regular cut families. -/
  reg {ι : Type} [Finite ι] : Pattern σ → Fam A ι → Prop

variable {u v : Pattern σ} {S : Fam A ι} {T : Fam A κ} {f g : Coin Ω}

namespace Data

variable (d : Data σ Ω A)

/-- Length rule. -/
def Has (u : Pattern σ) (S : Fam A ι) (f : Coin Ω) : Prop :=
  ∀ V, d.tail u V → len (S V) = size ι * d.m V f

/-- Regular family with coin. -/
structure Test (u : Pattern σ) (S : Fam A ι) (f : Coin Ω) : Prop where
  reg : d.reg u S
  has : d.Has u S f

structure Strong (u : Pattern σ) (S : Fam A ι) (f : Coin Ω) : Prop extends d.Test u S f where
  compat {κ : Type} [Finite κ] {v : Pattern σ} {T : Fam A κ} {g : Coin Ω} :
    Disjoint u.scope v.scope → d.Test v T g → d.Has (u ∪ v) (cap S T) (f * g)

/-- Fusion hypotheses. -/
structure Stable : Prop where
  anti {u v : Pattern σ} {V} : u ≤ v → d.tail v V → d.tail u V
  modular {u : Pattern σ} {V} : d.tail u V → ∀ f g,
    d.m V (f * g) + d.m V (f.either g) = d.m V f + d.m V g
  regular {ι κ : Type} [Finite ι] [Finite κ] {u v : Pattern σ} {S : Fam A ι} {T : Fam A κ}
    {f g : Coin Ω} : Disjoint u.scope v.scope → d.Test u S f → d.Test v T g →
    d.Has (u ∪ v) (cap S T) (f * g) →
    d.reg (u ∪ v) (cap S T) ∧ d.reg (u ∪ v) (cup S T)

variable {d}

lemma compat_iff (h : d.Stable) (j : Disjoint u.scope v.scope) (s : d.Has u S f)
    (t : d.Has v T g) :
    d.Has (u ∪ v) (cap S T) (f * g) ↔ d.Has (u ∪ v) (cup S T) (f.either g) := by
  refine forall_congr' fun V => forall_congr' fun valid => ?_
  have e := len_meet_add_len_join (S V) (T V)
  rw [s V (h.anti (Pattern.le_union_left j) valid),
    t V (h.anti (Pattern.le_union_right j) valid)] at e
  dsimp only [cap, cup]
  have e' : size κ * (size ι * d.m V f) + size ι * (size κ * d.m V g) =
      size (ι × κ) * d.m V (f * g) + size (ι × κ) * d.m V (f.either g) := by
    rw [← mul_add, h.modular valid, size_prod]; ring
  rw [e'] at e
  constructor
  · intro eq; rw [eq] at e; exact add_left_cancel e
  · intro eq; rw [eq] at e; exact add_right_cancel e

lemma Strong.compat_cup (h : d.Stable) (s : d.Strong u S f)
    (j : Disjoint u.scope v.scope) (t : d.Test v T g) :
    d.Has (u ∪ v) (cup S T) (f.either g) :=
  (compat_iff h j s.has t.has).mp (s.compat j t)

lemma cap_test (h : d.Stable) (j : Disjoint u.scope v.scope)
    (s : d.Strong u S f) (t : d.Test v T g) :
    d.Test (u ∪ v) (cap S T) (f * g) :=
  ⟨(h.regular j s.toTest t (s.compat j t)).1, s.compat j t⟩

lemma cup_test (h : d.Stable) (j : Disjoint u.scope v.scope)
    (s : d.Strong u S f) (t : d.Test v T g) :
    d.Test (u ∪ v) (cup S T) (f.either g) :=
  ⟨(h.regular j s.toTest t (s.compat j t)).2, s.compat_cup h j t⟩

lemma cap_strong (h : d.Stable) (j : Disjoint u.scope v.scope)
    (s : d.Strong u S f) (t : d.Strong v T g) :
    d.Strong (u ∪ v) (cap S T) (f * g) := by
  refine ⟨cap_test h j s t.toTest, ?_⟩
  intro γ _ w U k j' r V valid
  rw [Pattern.scope_union j, Finset.disjoint_union_left] at j'
  rw [Pattern.union_assoc j j'.1 j'.2] at valid
  have e := s.compat (Pattern.disjoint_union_right j j'.1)
    (cap_test h j'.2 t r) V valid
  dsimp only [cap] at e ⊢
  rw [len_meet_assoc, e, Coin.times_assoc]
  simp only [size_prod, mul_assoc]

lemma cup_strong (h : d.Stable) (j : Disjoint u.scope v.scope)
    (s : d.Strong u S f) (t : d.Strong v T g) :
    d.Strong (u ∪ v) (cup S T) (f.either g) := by
  have a := cup_test h j s t.toTest
  refine ⟨a, ?_⟩
  intro γ _ w U k j' r
  apply (compat_iff h j' a.has r.has).mpr
  intro V valid
  rw [Pattern.scope_union j, Finset.disjoint_union_left] at j'
  rw [Pattern.union_assoc j j'.1 j'.2] at valid
  have e := s.compat_cup h (Pattern.disjoint_union_right j j'.1)
    (cup_test h j'.2 t r) V valid
  dsimp only [cup] at e ⊢
  rw [len_join_assoc, e, Coin.either_assoc]
  simp only [size_prod, mul_assoc]

variable (d)

/-- Expected rank conditions for constant tests included. -/
structure Full : Prop extends Stable d where
  zero {V} : d.tail ∅ V → d.m V 0 = 0
  one {V} : d.tail ∅ V → d.m V 1 = (A V).vol
  bot : d.reg ∅ (⊥ : Fam A Unit)
  top : d.reg ∅ (⊤ : Fam A Unit)

variable {d}

theorem bot_strong [C.Full] (h : d.Full) : d.Strong ∅ (⊥ : Fam A Unit) 0 := by
  refine ⟨⟨h.bot, fun V hv => ?_⟩, ?_⟩
  · rw [h.zero hv, mul_zero]; exact len_bot
  · intro β _ w U k j r V valid
    have e : 0 * k = 0 := Coin.ext fun _ => by simp
    rw [e, h.zero (h.anti (Pattern.empty_le _) valid), mul_zero]
    change len (meet (ι := Unit) ⊥ (U V)) = 0
    simp [meet, left]

theorem top_strong (h : d.Full) : d.Strong ∅ (⊤ : Fam A Unit) 1 := by
  refine ⟨⟨h.top, fun V hv => ?_⟩, ?_⟩
  · rw [h.one hv]
    change len (⊤ : Cuts Unit (A V)) = _
    rw [← dup_top, len_dup]; rfl
  · intro β _ w U k j r V valid
    have e : 1 * k = k := Coin.ext fun _ => by simp
    change len (meet (ι := Unit) ⊤ (U V)) = _
    rw [e, size_prod, meet, show left β (⊤ : Cuts Unit (A V)) = ⊤ from amp_top _,
      top_inf_eq, len_right, r.has V (h.anti (Pattern.le_union_right j) valid), mul_assoc]

end Data
end Fusion

/-! ## Test readings

Generate from atomic readings by meet and join on disjoint patterns.
-/

open Copy

/-- Which readings are given as atoms. -/
structure Atoms (σ Ω : Type) [MeasurableSpace Ω] {C : Stage} (X : C.Obj) where
  atom {ι : Type} [Finite ι] : Pattern σ → Cuts ι X → Coin Ω → Prop

namespace Atoms

open MeasureTheory

variable {σ Ω : Type} [MeasurableSpace Ω] {C : Stage} {X : C.Obj}
variable (a : Atoms σ Ω X)

/-- Readings generated from atoms and constants. -/
inductive Gen : {ι : Type} → [Finite ι] → Pattern σ → Cuts ι X → Coin Ω → Prop where
  | atom {ι : Type} [Finite ι] [Nonempty ι] {u} {S : Cuts ι X} {f} :
      a.atom u S f → Gen u S f
  | bot : Gen ∅ (⊥ : Cuts Unit X) 0
  | top : Gen ∅ (⊤ : Cuts Unit X) 1
  | meet {ι κ : Type} [Finite ι] [Finite κ] {u v} {S : Cuts ι X} {T : Cuts κ X} {f g} :
      Gen u S f → Gen v T g → Disjoint u.scope v.scope →
      Gen (u ∪ v) (Copy.meet S T) (f * g)
  | join {ι κ : Type} [Finite ι] [Finite κ] {u v} {S : Cuts ι X} {T : Cuts κ X} {f g} :
      Gen u S f → Gen v T g → Disjoint u.scope v.scope →
      Gen (u ∪ v) (Copy.join S T) (f.either g)

/-- Coins readable away from an arbitrary finite set. -/
def publicCoins : Set (Coin Ω) :=
  { f | ∀ s, ∃ (ι : Type) (_ : Finite ι) (u : Pattern σ) (S : Cuts ι X),
    Disjoint u.scope s ∧ a.Gen u S f }

variable {a} {ι : Type} [Finite ι] {u : Pattern σ} {S : Cuts ι X} {f : Coin Ω}

lemma Gen.nonempty (h : a.Gen u S f) : Nonempty ι := by
  induction h with
  | atom | bot | top => infer_instance
  | meet _ _ _ i j | join _ _ _ i j => infer_instance

variable (a)

lemma rich [TopologicalSpace Ω]
    (ct : ∀ {ι : Type} [Finite ι] [Nonempty ι] {u} {S : Cuts ι X} {f},
      a.atom u S f → Continuous f.run)
    (sep : ∀ x y : Ω, x ≠ y → ∃ f ∈ a.publicCoins, f x < f y) :
    Rich a.publicCoins := by
  have aux {ι : Type} [Finite ι] {u} {S : Cuts ι X} {f} (h : a.Gen u S f) :
      Continuous f.run := by
    induction h with
    | atom h => exact ct h
    | bot | top => exact continuous_const
    | meet _ _ _ i j => exact i.mul j
    | join _ _ _ i j => exact (i.add j).sub (i.mul j)
  refine ⟨fun f hf => ?_, fun s => ⟨Unit, inferInstance, ∅, ⊥, by simp, .bot⟩,
    fun s => ⟨Unit, inferInstance, ∅, ⊤, by simp, .top⟩, ?_, ?_, sep⟩
  · obtain ⟨_, _, _, _, _, h⟩ := hf ∅
    exact aux h
  all_goals
    intro f hf g hg s
    obtain ⟨ι, _, u, S, dis, h⟩ := hf s
    obtain ⟨κ, _, v, T, dis', k⟩ := hg (u.scope ∪ s)
    obtain ⟨j, dis''⟩ := Finset.disjoint_union_right.mp dis'
  · exact ⟨ι × κ, inferInstance, u ∪ v, _,
      Pattern.disjoint_union_left dis dis'', h.meet k j.symm⟩
  · exact ⟨ι × κ, inferInstance, u ∪ v, _,
      Pattern.disjoint_union_left dis dis'', h.join k j.symm⟩

/-- A label which reads all generated readings. -/
def ReadingLaw [C.Full] (x : Label X.Cut Ω) : Prop :=
  ∀ {ι : Type} [Finite ι] {u} {S : Cuts ι X} {f}, a.Gen u S f → Reads x S f

theorem exists_readingLaw [C.Full] [TopologicalSpace Ω] [CompactSpace Ω]
    [TopologicalSpace.MetrizableSpace Ω] [BorelSpace Ω]
    (rich : Rich a.publicCoins) (μ : Measure Ω) [IsFiniteMeasure μ]
    (vol : X.vol = μ.real Set.univ)
    (rule : ∀ {ι : Type} [Finite ι] {u} {S : Cuts ι X} {f},
      a.Gen u S f → len S = size ι * Coin.mass μ f) :
    ∃ x : Label X.Cut Ω, a.ReadingLaw x ∧ x.mass = μ := by
  let R : Set (Reading Ω X) := {r | ∃ u, a.Gen u r.cut r.coin}
  have dense : Reading.Dense μ R := by
    refine ⟨vol, ?_, ?_⟩
    · exact ⟨{ι := Unit, cut := ⊥, coin := 0}, ⟨∅, Gen.bot⟩, rfl, rfl⟩
    intro s hs ε he r hr r' hr'
    obtain ⟨u, h⟩ := hr
    obtain ⟨u', h'⟩ := hr'
    obtain ⟨f, hf, hd⟩ := rich.exists_event μ hs he
    obtain ⟨ι, _, v, T, j, k⟩ := hf (u.scope ∪ u'.scope)
    obtain ⟨j₁, j₂⟩ := Finset.disjoint_union_left.mp j.symm
    have := k.nonempty
    exact ⟨{ι := ι, cut := T, coin := f}, ⟨v, k⟩, hd,
      Reading.sep_of_meet _ _ (rule h) (rule k) (rule (h.meet k j₁)),
      Reading.sep_of_meet _ _ (rule h') (rule k) (rule (h'.meet k j₂))⟩
  obtain ⟨x, eq, hr⟩ := dense.exists_label
  refine ⟨x, ?_, eq⟩
  intro ι _ u S f h
  have := h.nonempty
  exact hr {ι := ι, cut := S, coin := f} ⟨u,h⟩

/-- Local length-rule argument. The context V is fixed (e.g. default).
Atoms supported within u must identify there with strong tests.
This implies the length rule for any reading generated on u. -/
theorem len_of_fusion [C.Full] {W : Type} {A : W → C.Obj} {d : Fusion.Data σ Ω A}
    (h : d.Full) {V} (hv : d.tail u V) (e : A V ≅ₒ X)
    (strong : ∀ {β : Type} [Finite β] [Nonempty β] {w} {T : Cuts β X} {k},
      a.atom w T k → w ≤ u → ∃ T' : Fusion.Fam A β,
        d.Strong w T' k ∧ T' V = (arrow β e.hom).comap T)
    (hs : a.Gen u S f) :
    len S = size ι * d.m V f := by
  have aux {β : Type} [Finite β] {w} {T : Cuts β X} {k}
      (g : a.Gen w T k) (le : w ≤ u) : ∃ T' : Fusion.Fam A β,
        d.Strong w T' k ∧ T' V = (arrow β e.hom).comap T := by
    induction g with
    | atom t => exact strong t le
    | bot =>
      refine ⟨⊥, Fusion.Data.bot_strong h, ?_⟩
      exact (Hom.ker_eq_bot.mpr (arrow_injective _ e.bijective.1)).symm
    | top => exact ⟨⊤, Fusion.Data.top_strong h, (Hom.comap_top _).symm⟩
    | meet _ _ j p q =>
      obtain ⟨L, hl, el⟩ := p ((Pattern.le_union_left j).trans le)
      obtain ⟨R, hr, er⟩ := q ((Pattern.le_union_right j).trans le)
      refine ⟨Fusion.cap L R, Fusion.Data.cap_strong h.toStable j hl hr, ?_⟩
      simp only [Fusion.cap, meet, left, right, el, er, Hom.comap_inf, comap_amp]
    | join _ _ j p q =>
      obtain ⟨L, hl, el⟩ := p ((Pattern.le_union_left j).trans le)
      obtain ⟨R, hr, er⟩ := q ((Pattern.le_union_right j).trans le)
      refine ⟨Fusion.cup L R, Fusion.Data.cup_strong h.toStable j hl hr, ?_⟩
      simp only [Fusion.cup, join, left, right, el, er,
        comap_sup_surjective (arrow_surjective _ e.bijective.2), comap_amp]
  obtain ⟨T, g, eq⟩ := aux hs le_rfl
  rw [← len_comap_bijective (arrow_bijective ι e.bijective), ← eq]
  exact g.has V hv

theorem intertwines [C.Full] [TopologicalSpace Ω] [CompactSpace Ω]
    [TopologicalSpace.MetrizableSpace Ω] [BorelSpace Ω]
    {Y : C.Obj} (b : Atoms σ Ω Y)
    {x : Label X.Cut Ω} {y : Label Y.Cut Ω}
    (rich : Rich a.publicCoins) (hx : a.ReadingLaw x) (hy : b.ReadingLaw y)
    {p : X ⟶ₒ Y} (s : Scope)
    (atoms : ∀ {β : Type} [Finite β] [Nonempty β] {w} {T : Cuts β X} {k},
      a.atom w T k → Disjoint w.scope s →
        ∃ U, b.atom w U k ∧ (arrow β p).map T ≤ U) :
    x.Intertwines p y := by
  have aux {β : Type} [Finite β] {w} {T : Cuts β X} {k}
      (g : a.Gen w T k) (d : Disjoint w.scope s) :
      ∃ U, b.Gen w U k ∧ (arrow β p).map T ≤ U := by
    induction g with
    | atom t =>
      obtain ⟨U, u, le⟩ := atoms t d
      exact ⟨U, .atom u, le⟩
    | bot => exact ⟨⊥, .bot, (Hom.map_bot _).le⟩
    | top => exact ⟨⊤, .top, le_top⟩
    | meet _ _ j l r =>
      rw [Pattern.scope_union j, Finset.disjoint_union_left] at d
      obtain ⟨L, hl, el⟩ := l d.1
      obtain ⟨R, hr, er⟩ := r d.2
      refine ⟨meet L R, .meet hl hr j, ?_⟩
      unfold meet left right
      apply le_inf
      · refine (Hom.map_mono _ inf_le_left).trans ?_
        rw [map_amp]
        exact amp_mono _ el
      · refine (Hom.map_mono _ inf_le_right).trans ?_
        rw [map_amp]
        exact amp_mono _ er
    | join _ _ j l r =>
      rw [Pattern.scope_union j, Finset.disjoint_union_left] at d
      obtain ⟨L, hl, el⟩ := l d.1
      obtain ⟨R, hr, er⟩ := r d.2
      refine ⟨join L R, .join hl hr j, ?_⟩
      unfold join left right
      rw [Hom.map_sup, map_amp, map_amp]
      exact sup_le_sup (amp_mono _ el) (amp_mono _ er)
  apply intertwines_of_readings rich
  intro k hk
  obtain ⟨β, _, w, T, d, g⟩ := hk s
  obtain ⟨U, h, le⟩ := aux g d
  exact ⟨β, inferInstance, g.nonempty, T, U, hx g, hy h, le⟩

end Atoms

/-! ## Label projections preserve readings -/

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {C : Stage} {X Y : C.Obj}
variable {ι : Type} [Finite ι]

lemma Coin.discord_event_compl (μ : Measure Ω) [IsFiniteMeasure μ] (f : Coin Ω)
    {s : Set Ω} (hs : MeasurableSet s) :
    discord μ f (event hs) + discord μ f (event hs.compl) = μ.real Set.univ := by
  rw [← mass_one]
  unfold discord mass
  rw [← integral_add (diff _ _).integrable (diff _ _).integrable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [diff_apply, diff_apply, one_apply]
  by_cases hx : x ∈ s
  · rw [event_in _ hx, event_out hs.compl (fun h => h hx)]
    ring
  · rw [event_out _ hx, event_in hs.compl hx]
    ring

lemma Copy.range_arrow (f : X ⟶ₒ Y) :
    (arrow ι f).range = dup ι f.range := by
  simpa only [dup_top, Hom.map_top] using map_dup ι f ⊤

lemma Copy.ker_arrow (f : X ⟶ₒ Y) :
    (arrow ι f).ker = dup ι f.ker := by
  simpa only [dup_bot, Hom.comap_bot] using comap_dup ι f ⊥

theorem Reads.stable [Nonempty ι] [C.Full] {x : Label X.Cut Ω}
    {S : Cuts ι X} {f : Coin Ω} (h : Reads x S f) (t : Set Ω) :
    (arrow ι (x.proj t)).Stable S := by
  rw [Label.proj, ← x.cell_toMeasurable t]
  let s := toMeasurable x.mass t
  have hs : MeasurableSet s := measurableSet_toMeasurable ..
  have hd : dist S (dup ι (x.ev s)) + dist S (dup ι (x.ev sᶜ)) =
      size ι * x.mass.real Set.univ := by
    rw [dist_eq_err, dist_eq_err, h s hs, h _ hs.compl, ← mul_add,
      Coin.discord_event_compl]
  rw [Reading.dist_eq, Reading.dist_eq, len_dup, len_dup, x.len_ev, x.len_ev,
    ← measureReal_add_measureReal_compl hs, mul_add] at hd
  have sq : arrow ι (x.cell s).proj * arrow ι (x.cell s).proj = arrow ι (x.cell s).proj :=
    congrArg (arrow ι) (x.cell s).proj_sq
  rw [← Cell.proj_ofProj sq, ← Cell.preserves_iff_stable, Cell.preserves_iff_len,
    ← Cell.range_proj, ← Cell.ker_proj, Cell.proj_ofProj sq, Copy.range_arrow,
    Copy.ker_arrow, Cell.range_proj, Cell.ker_proj, x.yes_cell, x.no_cell hs]
  linarith only [hd]

end OAI.NumberTheory.BSD.C06.Frame
