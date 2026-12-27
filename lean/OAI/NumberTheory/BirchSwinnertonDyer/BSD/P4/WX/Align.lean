module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StrictLocal

/-!
# Local alignment of matching box addresses

When ranges of axes, support, budget are appropriately ordered,
and two boxes have the same addresses along an index reparametrization,
one can lift this to an actual match locally on the target index.

Thus strictness transports for captures of the same Dress (even in
larger windows), given regularity also on the local pieces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open Log _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W V : WX C}

private lemma list_stamp_ext [Nonempty W.α] {l l' : List (Cut W.T)}
    (h : ∀ i, l.map (W.stamp i).cut = l'.map (W.stamp i).cut) :
    l = l' := by
  obtain ⟨i⟩ := ‹Nonempty W.α›
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons => cases h i
  | cons a t ih =>
    cases l' with
    | nil => cases h i
    | cons b u =>
      exact congr (congrArg List.cons (stamp_cut_ext (fun j => (List.cons.inj (h j)).1)))
        (ih fun j => (List.cons.inj (h j)).2)

theorem align {r : V.α → W.α}
    (range : ∀ i, W.range (r i) ⊆ V.range i)
    (support : ∀ i, W.support (r i) ⊆ V.support i)
    (budget : (W.b.comp r).LinLe V.b)
    {x : W.Box} {y : V.Box}
    (addr : ∀ i, x.addr (r i) = y.addr i) :
    Locally (fun t =>
      ∃ e : W.I ↪ V.I,
        ∃ sub : ∀ j, (W.B (r (t j))).Sub e (V.B (t j)),
          Step.MatchBox (V := V.subwindow t) ⟨r ∘ t,e,sub,budget.comp t⟩ x ((V.substep t).box y)) := by
  classical
  have sub (i) : ∃ e : W.I ↪ V.I, (W.B (r i)).Sub e (V.B i) := by
    choose f hf using Set.range_subset_iff.mp (range i)
    refine ⟨⟨f,fun a b h => (W.k (r i)).injective ?_⟩,support i,hf⟩
    rw [← hf,← hf,h]
  choose e he using sub
  have perm (i) : ∃ l : y.ps.permutations.toFinset,
      l.val.map (V.stamp i).cut = x.ps.map (W.stamp (r i)).cut := by
    have h : (x.ps.map (W.stamp (r i)).cut).Perm (y.ps.map (V.stamp i).cut) :=
      Multiset.coe_eq_coe.mp (congrArg TCell.ps (addr i))
    rw [← List.mem_permutations, ← List.map_permutations] at h
    obtain ⟨l,m,z⟩ := List.mem_map.mp h
    exact ⟨⟨l,List.mem_toFinset.mpr m⟩,z⟩
  choose u hu using perm
  refine ((Locally.cases e).and (Locally.cases u)).mono ?_
  rintro J ne t ⟨⟨a,ha⟩,⟨l,hl⟩⟩
  let U := V.subwindow t
  have : Nonempty U.α := ne
  let s : W.Step U := ⟨r ∘ t,a,fun j => ha j ▸ he (t j),budget.comp t⟩
  let p := V.substep t
  refine ⟨a,s.sub,show s.MatchBox x (p.box y) from ?_⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · funext j
    apply WW.reaxis_injective (U.k j)
    change (s.tray x.toTray).stampW _ = (p.tray y.toTray).stampW _
    rw [s.tray_stampW,p.tray_stampW]
    exact congrArg TCell.w (addr _)
  · have z : x.ps.map s.tm.cut = l.val.map p.tm.cut := by
      apply list_stamp_ext
      intro j
      rw [List.map_map, List.map_map, Function.comp_def, Function.comp_def,
        funext (s.stamp_cut_tm j), funext (p.stamp_cut_tm j), ← hl j]
      exact (hu (t j)).symm
    rw [z]
    exact (List.mem_permutations.mp (List.mem_toFinset.mp l.property)).map _
  · apply stamp_ext
    intro j
    change U.stamp _ (s.tm x.d) = U.stamp _ (p.tm y.d)
    rw [s.stamp_tm,p.stamp_tm]
    exact congrArg TCell.d (addr _)

namespace Box

/-- Regularity under restricting/repeating the window index at unchanged budget. -/
def HoldingG (y : V.Box) (g : Glass C.R) : Prop :=
  ∀ {J} (t : J → V.α), ((V.substep t).box y).BlankG g

abbrev Holding (y : V.Box) := y.HoldingG (.clear _)

variable {g : Glass C.R} {y : V.Box}

lemma HoldingG.sub (h : y.HoldingG g) {J} (t : J → V.α) :
    ((V.substep t).box y).HoldingG g := by
  intro _ t'
  rw [← Step.trans_box]
  exact h (t ∘ t')

/-- Strictness transports along pointwise increases of window size,
for stable captures. -/
theorem CapturesG.strict_of_enlarge
    {x : W.Box} {D : W.α → Dress C} {r : V.α → W.α}
    (h : x.CapturesG g D) (k : y.CapturesG g (D ∘ r))
    (q : h.Strict) (z : y.HoldingG g)
    (range : ∀ i, W.range (r i) ⊆ V.range i)
    (support : ∀ i, W.support (r i) ⊆ V.support i)
    (budget : (W.b.comp r).LinLe V.b) : k.Strict := by
  have addr (i) : x.addr (r i) = y.addr i := (h.sees _).addr.trans (k.sees i).addr.symm
  apply k.strict_locally
  refine (align range support budget addr).mono ?_
  rintro _ _ t ⟨_,_,m⟩
  exact ⟨_,(V.substep t).match_box _,z t,h.strict_step _ m (z t) q⟩

end Box

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
