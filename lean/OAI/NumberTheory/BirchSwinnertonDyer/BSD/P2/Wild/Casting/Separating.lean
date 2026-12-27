module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Isolation

/-!
# Recovering the masses over a place from the absolute color marginal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise

variable {F L : Level}

def key (h : F ≤ L) (w : Place F) : Set L.G :=
  {g | ∃ x : Place L, Level.below h x = w ∧ g • x = x}

namespace Pair

lemma unique {x y : AbsPlace} {σ : GQ} (ne : σ ≠ 1) (hx : σ • x = x)
    (hy : σ • y = y) : x = y := by
  refine AbsPlace.ext fun F => ?_
  by_contra hw
  apply ne; ext z
  obtain ⟨K,hK⟩ := Level.exists_mem z
  obtain ⟨M,k,h⟩ := exists_ge_ge K F
  have hm : x.res M ≠ y.res M := by
    rw [← x.below_res h, ← y.below_res h] at hw
    exact ne_of_apply_ne _ hw
  obtain ⟨L,j,hL⟩ := ((eventually_ge_atTop M).and (Level.eventually_of_smul hm)).exists
  have r := hL j _ _ (L.res σ) (x.below_res j) (y.below_res j)
    (congrArg (·.res L) hx) (congrArg (·.res L) hy)
  rw [Level.restr_res] at r
  let t : M := ⟨z, Level.le_iff.mp k hK⟩
  rw [show z = (t : Qbar) from rfl, ← M.coe_res, r]
  rfl

variable (w : Place F)

def candidates (σ : GQ) (i : Ici F) : Set AbsPlace :=
  {x | x.res F = w} ∩ {x | (σ • x).res i = x.res i}

lemma compact (σ : GQ) (i) : IsCompact (candidates w σ i) :=
  (AbsPlace.isCompact_res F w).inter_right <| isClosed_eq
    ((AbsPlace.continuous_res i).comp (continuous_const_smul σ))
    (AbsPlace.continuous_res i)

lemma anti (σ) : Antitone (candidates w σ) := by
  rintro i j hij x ⟨hx,e⟩
  exact ⟨hx, by simpa only [AbsPlace.below_res, _root_.Set.mem_ofPred] using congrArg (Level.below hij) e⟩

lemma has (i : Ici F) (σ) : i.val.res σ ∈ key i.property w ↔ (candidates w σ i).Nonempty := by
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨v,rfl⟩ := AbsPlace.surjective_res i x
    exact ⟨v, by simpa using hx, e⟩
  · rintro ⟨x,hx,e⟩; exact ⟨x.res i, by simpa using hx, e⟩

lemma iff_fixed {σ : GQ} (ne : σ ≠ 1) {x : AbsPlace} (hx : σ • x = x) :
    (∀ i : Ici F, i.val.res σ ∈ key i.property w) ↔ x.res F = w := by
  simp only [has]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ (anti w σ).directed_ge h (compact w σ) (fun i => (compact w σ i).isClosed)
    rw [mem_iInter] at hy
    rw [unique ne hx (show σ • y = y from
      abs_ext (F := F) fun L k => (hy ⟨L,k⟩).2)]
    exact (hy ⊥).1
  · exact fun h i => ⟨x,h,congrArg (fun x : AbsPlace => x.res i) hx⟩

lemma recover (P : Pair F) :
    Tendsto (fun i : Ici F => ∑' x, P.D i.property x (key i.property w)) atTop
      (𝓝 (P.D le_rfl w univ)) := by
  let s (i : Ici F) := {p : GQ × AbsPlace | i.val.res p.1 ∈ key i.property w}
  have anti' : Antitone s := by
    intro i j hij p hp
    exact (has ..).mpr (((has w j p.1).mp hp).mono (anti _ _ hij))
  have eq : P.π (⋂ i, s i) = P.D le_rfl w univ := by
    rw [← P.π_cell]
    refine measure_congr ?_
    filter_upwards [P.π_nontrivial, P.π_fixed] with p ne hp
    apply propext
    rw [mem_iInter]
    exact (iff_fixed w ne hp).trans (by simp [cell])
  simp only [← P.π_color, ← eq]
  exact tendsto_measure_iInter_atTop (fun i =>
    ((cl_color (key i.property w)).preimage continuous_fst).isClosed.measurableSet.nullMeasurableSet)
    anti' ⟨⊥, measure_ne_top _ _⟩

end Pair
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Casting
