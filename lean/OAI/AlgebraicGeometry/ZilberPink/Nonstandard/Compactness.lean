module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Ultraproduct
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.SignatureReduction

/-!
# Countermodels; compactness in a fixed world budget
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Raw

scoped instance : Nonempty Sym := ⟨id⟩

def selectors : List (Clause Sym) :=
  [([],[(.fst (.pair .x .y),.x)]),
   ([],[(.snd (.pair .x .y),.y)])]

lemma selectors_spec (m : Model Sym) :
    (∀ c ∈ selectors, m.Has c) ↔ m.Solid := by
  simp [selectors, Model.Has, Model.ClauseAt, Model.eval, Model.Solid, forall_and]

end Raw

open Raw Filter

namespace Compact

structure Budget where
  cs : List (Clause Sym)
  std : ∀ c ∈ cs, standard.Has c
  selectors : Raw.selectors ⊆ cs

def OK (B : Budget) (w : World) : Prop :=
  (∀ c ∈ B.cs, w.raw.Has c) ∧ w.raw.Saturated

lemma budget {P : World → Prop} (h : ∀ᶠ w in World.good, P w) :
    ∃ B : Budget, ∀ w, OK B w → P w := by
  rw [World.good, eventually_inf_principal] at h
  obtain ⟨cs,hstd,h⟩ := h
  refine ⟨⟨selectors ++ cs, ?_, fun _ => List.mem_append_left _⟩, ?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim
      ((selectors_spec _).mpr (fun _ _ => ⟨rfl,rfl⟩) c) (hstd c)
  · exact fun w hw => h w (fun c hc => hw.1 c (List.mem_append_right _ hc)) hw.2

lemma realize (B : Budget) (extra : ℕ → List (Clause Sym))
    (h : ∀ n, Consistent.{0} (extra n ++ B.cs)) :
    ∃ w, OK B w ∧ ∀ c, (∀ᶠ n in atTop, c ∈ extra n) → w.raw.Has c := by
  choose m hm using h
  have hcs (c) (hc : c ∈ B.cs) :=
    Ultra.has m c (Eventually.of_forall fun n => hm n _ (List.mem_append_right _ hc))
  have hl : (Ultra.model m).big.Solid :=
    (selectors_spec _).mp fun c hc => hcs c (B.selectors hc)
  have hs : (Ultra.model m).Solid := by
    intro x y
    have e := hl ⟨x⟩ ⟨y⟩
    exact ⟨congrArg ULift.down e.1, congrArg ULift.down e.2⟩
  exact ⟨.small _ hs, ⟨hcs, Ultra.saturated m⟩,
    fun c hc => Ultra.has m c ((hc.filter_mono Nat.hyperfilter_le_atTop).mono
      fun n hn => hm n _ (List.mem_append_left _ hn))⟩

lemma finite (B : Budget) (d : ℕ → Clause Sym)
    (h : ∀ w, OK B w → ∃ i, ¬ w.raw.Has (d i)) :
    ∃ k, ¬ Consistent.{0} ((List.range k).map d ++ B.cs) := by
  by_contra! hn
  obtain ⟨w,hw,h'⟩ := realize B _ hn
  obtain ⟨i,hi⟩ := h w hw
  exact hi (h' _ ((eventually_gt_atTop i).mono fun _ hn =>
    List.mem_map.mpr ⟨_, List.mem_range.mpr hn,rfl⟩))

lemma single (B : Budget) (d : ℕ → Clause Sym)
    (h : ∀ w, OK B w → (∃ i, ¬ w.raw.Has (d i)) ∧ Monotone fun i => ¬ w.raw.Has (d i)) :
    ∃ k, ¬ Consistent.{0} (d k :: B.cs) := by
  obtain ⟨k,hk⟩ := finite B d (fun w hw => (h w hw).1)
  refine ⟨k,fun hn => ?_⟩
  obtain ⟨w,hw,h'⟩ := realize B (fun _ => [d k]) (fun _ => hn)
  have e := h' (d k) (by simp)
  apply hk
  exact Consistent.down.{9} ⟨w.raw, fun c hc => (List.mem_append.mp hc).elim
    (fun hc => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      exact Classical.byContradiction fun hbad => (h w hw).2 (List.mem_range.mp hi).le hbad e)
    (hw.1 c)⟩

end Compact

instance : World.good.NeBot := by
  refine ⟨fun hn => ?_⟩
  have h : ∀ᶠ _ in World.good, False := by rw [hn]; simp
  obtain ⟨B,hB⟩ := Compact.budget (P := fun _ => False) h
  obtain ⟨w,hw,_⟩ := Compact.realize B (fun _ => [])
    (fun _ => Consistent.down.{9} ⟨standard,B.std⟩)
  exact hB w hw

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
