module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.ALimit.Depth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Filter

namespace BSD.H.Mat

open P2 P2.H

universe u

section Shifts
variable {A : Arith.{u}} {F : Level} {d : Pole → Depth A}

def Data.ray (h : Data d F) {p} (hp : Effective F p) (hw : 0 < p.width) : P2.H.Shift A where
  weight := p.width
  weight_pos := hw
  toFun s := d (max s 0 • p)
  map_add' _ _ hs ht := by
    rw [max_eq_left (add_nonneg hs ht), max_eq_left hs, max_eq_left ht, add_smul]
    exact h.add (hp.smul hs) (hp.smul ht)
  of_nonpos' _ hs := by rw [max_eq_right hs, zero_smul, h.zero]
  cost_apply' _ := by rw [h.cost (hp.smul (le_max_right _ _)), Pole.width_smul, mul_comm]

lemma Data.ray_apply (h : Data d F) {p} (hp : Effective F p) (hw : 0 < p.width)
    {s : ℝ} (hs : 0 ≤ s) :
    h.ray hp hw s = d (s • p) := by
  change d (max s 0 • _) = _
  rw [max_eq_left hs]

lemma Effective.base (F : Level) (v : Place ℚ) : Effective F (Pole.atBase v) :=
  ⟨⟨Pole.isPin_atBase v, Pole.atLevel_atBase _ _⟩, Pole.atBase_nonneg _⟩

lemma eventually_effective {p : Pole} (a : 0 ≤ p) (b : p.IsPin) :
    ∀ᶠ F in atTop, Effective F p :=
  p.eventually_atLevel.mono fun _ i => ⟨⟨b,i⟩,a⟩

section
local notation "f₀" => Classical.ofNonempty (α := Level)

@[instance_reducible]
def shifts (d : Pole → Depth A) (h : ∀ F, Data d F) : Shifts A where
  depthFn := d
  depth_zero' := (h f₀).zero
  depth_cost' a b :=
    let ⟨F,c⟩ := (eventually_effective a b).exists
    (h F).cost c
  depth_add' a b c e :=
    let ⟨F,x,y⟩ := ((eventually_effective a b).and (eventually_effective c e)).exists
    (h F).add x y
  depth_inf' a b c e :=
    let ⟨F,x,y⟩ := ((eventually_effective a b).and (eventually_effective c e)).exists
    ((h F).lattice x y).1
  depth_sup' a b c e :=
    let ⟨F,x,y⟩ := ((eventually_effective a b).and (eventually_effective c e)).exists
    ((h F).lattice x y).2
  shiftAtFn F v := (h F).ray (.place F v) (by simp [Level.mass_pos])
  weight_shiftAt' _ _ := by simp [Data.ray]
  depth_place' _ _ {_} hs := by rw [Data.ray_apply _ _ _ hs]
  shiftBaseFn v := (h f₀).ray (.base _ v) (by simp)
  weight_shiftBase' _ := by simp [Data.ray]
  depth_base' _ {_} hs := by rw [Data.ray_apply _ _ _ hs]

end

lemma world (d : Pole → Depth A) (h : ∀ F, Data d F) :
    @World A (shifts d h) := fun F => (h F).action

end Shifts

end BSD.H.Mat

namespace BSD.H.Bundles.ALimit

open P2 P2.H Mat SharedCat Topology

universe v

variable {I : Type v} {A : I → Arith.{v}} {l : Ultrafilter I} {F : Level}

private lemma pick {B : Arith.{v}} (d : Pole → Depth B) (K : Level) (r : Rate) :
    ∃ (X : B.C) (g : Box r → GenHom X X), Neutral X ∧ mass X = 1 ∧ (Data d K →
      g 1 = 𝟙 _ ∧ g 0 = 0 ∧
      (∀ M N, Allowed K M → Allowed K N → g (M+N) = g M + g N ∧ g (M*N) = g N ≫ g M) ∧
      (∀ M N, Allowed K M → (∀ᶠ n in atTop, M n = N n) → g M = g N) ∧
      (∀ M p q, Effective K p → Effective K q → Budget K (p-q) M →
        Carries (d p) (d q) (g M))) := by
  by_cases h : Data d K
  · obtain ⟨a⟩ := h.action r
    exact ⟨a.obj,a.act,a.neutral,a.rank,fun _ =>
      ⟨a.one,a.zero,fun _ _ u w => ⟨a.add u w,a.mul u w⟩,fun _ _ => a.congr,
        fun _ _ _ => a.carries⟩⟩
  · exact ⟨𝟙_ _,fun _ => 0,inferInstance,by simp, fun b => False.elim (h b)⟩

lemma Receipt.matData [CountablyIncomplete l] [∀ i, FrameCompat (A i)] (r : Receipt A l)
    (d : ∀ i, Pole → Depth (A i)) (h : ∀ᶠ i in l, Data (d i) F) :
    Data (fun p => r.depth (fun i => d i p)) F := by
  have t {p} (hp : Effective F p) :
      Tendsto (fun i => (d i p).cost) l (𝓝 p.width) :=
    tendsto_const_nhds.congr' (h.mono fun _ hi => (hi.cost hp).symm)
  have b {p} (hp : Effective F p) : CostBound l (fun i => d i p) := .of_tendsto (t hp)
  refine {
    zero := (r.depth_congr (e := fun _ => 0) (h.mono fun _ hi => hi.zero)).trans r.depth_zero
    add hp hq := Eq.trans (r.depth_congr ?_) (r.depth_add (b hp) (b hq))
    cost hp := tendsto_nhds_unique (r.tendsto_cost (b hp)) (t hp)
    coprm hp hq v := r.coprm (b hp) (b hq) (h.mono fun _ hi => hi.coprm hp hq v)
    action := ?_
  }
  · exact h.mono fun _ hi => hi.add hp hq
  intro k
  choose x g nx mx s using fun i => pick (d i) F k
  let X : Fam A l := Fam.ofNeutral x ⟨1,.of_forall (fun i => (mx i).le)⟩
  refine ⟨{
    obj := r.F.obj X
    neutral := r.neutral X (.of_forall nx)
    rank := tendsto_nhds_unique (r.tendsto_mass X)
      (tendsto_const_nhds.congr' (.of_forall fun i => (mx i).symm))
    act M := r.arrow X X (fun i => g i M)
    one := Eq.trans (r.arrow_congr X X ?_) (r.arrow_id X)
    zero := Eq.trans (r.arrow_congr X X ?_) (r.arrow_zero X X)
    add u w := Eq.trans (r.arrow_congr X X ?_) (r.arrow_add ..)
    mul u w := Eq.trans (r.arrow_congr X X ?_) (r.arrow_comp ..).symm
    congr u w := r.arrow_congr X X (h.mono fun i hi => (s i hi).2.2.2.1 _ _ u w)
    carries hp hq v := r.carries X X (b hp) (b hq) _
      (h.mono fun i hi => (s i hi).2.2.2.2 _ _ _ hp hq v)
  }⟩
  · exact h.mono fun i hi => (s i hi).1
  · exact h.mono fun i hi => (s i hi).2.1
  · exact h.mono fun i hi => ((s i hi).2.2.1 _ _ u w).1
  · exact h.mono fun i hi => ((s i hi).2.2.1 _ _ u w).2

end BSD.H.Bundles.ALimit

end OAI.NumberTheory.BirchSwinnertonDyer
