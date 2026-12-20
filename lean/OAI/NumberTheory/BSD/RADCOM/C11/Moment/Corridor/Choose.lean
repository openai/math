module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.GradeLace
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Align
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Degree
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainFlag

/-!
# Modification by charged optimizers

Generate anchors by applying a relation across a given filtration.
Modify by selecting a new filtration against these anchors.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Moment
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable {C : Sheet} [C.Length]
  {γ : Type} [Finite γ] [LinearOrder γ]

structure Modified (d : Deg C.Cut ℝ) (f g : C.Fil γ) (U : C.Cut) (c s : ℝ) :
    Prop where
  chain : g.Chain
  filters : d.Filters g
  hi {i} (hi : ¬ IsMax i) :
    Pinned d c s (Lace.act f.base g.base U (f.hi i)) (g.hi i)

variable {d : Deg C.Cut ℝ} {f g : C.Fil γ} {U : C.Cut} {c s : ℝ}

theorem Modified.lo (h : Modified d f g U c s) (hf : f.Chain) {i} (hi : ¬ IsMin i) :
    Pinned d c s (Lace.act f.base g.base U (f.lo i)) (g.lo i) := by
  obtain ⟨j, hj⟩ := exists_covBy_of_wellFoundedGT hi
  rw [← h.chain.step hj, ← hf.step hj]
  exact h.hi (not_isMax_iff.mpr ⟨_, hj.lt⟩)

variable [C.Complete] [Nonempty γ] {X : C.Ob}

private theorem makeChain [C.Ab] (z : γ → Iic X.full) (hz : Monotone z) :
    ∃ g : C.Fil γ, g.base = X ∧ g.Chain ∧ ∀ i, ¬ IsMax i → g.hi i = z i := by
  let := Fintype.ofFinite γ
  let := Fintype.toOrderTop γ
  let y (i) := if i = ⊤ then ⊤ else z i
  have m : Monotone y := by
    intro i j hij
    dsimp [y]
    split
    next h => rw [ite_eq_left (top_unique (h ▸ hij))]
    next => split
            · exact le_top
            · exact hz hij
  let chain := FChain.ofHi y m (top_unique (le_iSup_of_le ⊤ (by simp [y])))
  refine ⟨chain.toFil, rfl, chain.chain_toFil, fun i hi => (chain.toFil_hi i).trans ?_⟩
  exact congrArg Subtype.val (ite_eq_right (isMax_iff_eq_top.not.mp hi))

theorem exists_modified [C.Ab] (hf : f.Chain)
    (ha : ∀ i, d.Reg (Lace.act f.base X U (f.hi i)))
    (host : ∀ y, d.Reg y → y ≤ X.full)
    (htop : d.Reg X.full)
    (hd : (d.comap (Subtype.val : Iic X.full → _)).Law)
    (hfeas : (d.comap (Subtype.val : Iic X.full → _)).Feasible)
    (hs : Strike (d.comap (Subtype.val : Iic X.full → _))) (hc : 0 ≤ c)
    {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, ∃ g : C.Fil γ, g.base = X ∧ Modified d f g U c s := by
  let A (i) : Iic X.full := ⟨Lace.act f.base X U (f.hi i), Lace.act_le ..⟩
  have mono : Monotone A := fun _ _ hij => Lace.mono_act _ _ _ (hf.mono_hi hij)
  obtain ⟨s, hs', z, hz, hpin⟩ := hs.align hd hfeas (A := A) ha mono hc hab
  obtain ⟨g, hg, hc', hhi⟩ := makeChain z hz
  have him {i} (hi : ¬ IsMax i) :
      Pinned d c s (Lace.act f.base g.base U (f.hi i)) (g.hi i) := by
    rw [hg, hhi i hi]
    exact ⟨(hpin i).reg, fun {y} hy => (hpin i).le (y := ⟨y, host y hy⟩) hy⟩
  have hireg (i) : d.Reg (g.hi i) := by
    by_cases hi : IsMax i
    · rw [hc'.last hi, hg]
      exact htop
    · exact (him hi).reg
  refine ⟨s, hs', g, hg, hc', ⟨hc'.toValid, fun i => ?_, hireg⟩, him⟩
  by_cases hi : IsMin i
  · rw [hc'.first hi]
    exact hd.bot
  · obtain ⟨j, hj⟩ := exists_covBy_of_wellFoundedGT hi
    rw [← hc'.step hj]
    exact hireg j

end OAI.NumberTheory.BSD.RADCOM.C11.Moment
