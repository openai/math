module

public import OAI.NumberTheory.BirchSwinnertonDyer.RelativeTorsion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.HaarDet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Box
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.BoxMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Accumulate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Adelic parity fold of an arithmetic paired complex

We fold by taking parity boxes of a rapidly thinning pair of lattices.
The resulting folded pair is characterized by commuting with lane projections;
we absorb predecessor offsets using the `Steps` formalism.

-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe u

namespace BSD.P4.Graph

open P3.Vol P3.Paired Probe Fold

variable {P : Probe.{u}} [P.Saturated]

/-! ## Folding by boxes -/
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Grading by absolute lane number. -/
def grading : Grading (fun _ => 0) Slice :=
  Grading.ofCode (fun _ n => n.val.natAbs) (by
    let code (n : ℤ) := (2*n.natAbs) + (if n ≥ 0 then 1 else 0)
    have h : Function.Injective code := by
      intro n m e
      dsimp [code] at e
      split_ifs at e <;> omega
    refine ⟨fun _ n => code n, fun _ => h.comp Subtype.val_injective, ?_⟩
    refine Moderate.of_le' (f := fun x => 2 * (x.2.val.natAbs : ℝ) + 1) (by growth_bound) ?_
    intro x
    rw [abs_of_nonneg (by positivity)]
    norm_cast
    dsimp [code]
    split <;> omega)

lemma grading_deg (i : ZMod 2) (n : Slice i) : (grading.deg i n : ℝ) = |(n.val : ℝ)| :=
  by change (n.val.natAbs : ℝ) = _; simp

structure Slim (X : Pair (Lat P) ℤ) : Prop where
  controlled : Lat.Controlled (↑) X.R
  decay : Stretched (fun _ => 0) (fun n : ℤ => |(n : ℝ)|) (fun n => .ofReal (X.R n).dim)
  a : Lat.Tame (↑) X.blocks.a
  b : Lat.Tame (↑) X.blocks.b
  c : Lat.Tame (↑) X.blocks.c
  p : Lat.Tame (↑) X.blocks.p

variable {x : Pair (Lat P) ℤ}

lemma grading_poly : Poly grading.cost (fun p => (p.2.val : ℝ)) :=
  grading.cost_deg.of_le' fun p => by rw [grading_deg]

namespace Slim

variable (h : Slim x)

include h in
lemma goodBox : Lat.GoodBox grading (fun _ n => x.R n) := by
  let r (p : Sigma Slice) := p.2.val
  constructor
  · exact (h.controlled.reindex r).mono grading_poly
  · simp only [Grading.Decays, grading_deg]
    exact h.decay.reindex r

abbrev rolls (i : ZMod 2) : Lat P := h.goodBox.box i

def π : Shuttle x.R h.rolls :=
  fun n i e => h.goodBox.π i ⟨n, e⟩

lemma joint : Joint h.π :=
  fun _ _ _ _ t => Lat.boxπ_ext fun n => t n n.2

def ι : Feed x.R h.rolls :=
  fun n i e => h.goodBox.ι i ⟨n, e⟩

lemma duality : Duality h.π h.ι where
  same _ _ _ := Lat.boxι_boxπ_self ..
  diff _ _ _ _ _ ne := Lat.boxι_boxπ_ne _ _ fun e => ne (congrArg Subtype.val e)

lemma exists_step (k : Offset) {f : ∀ n, x.R n ⟶ x.R (k.l n)} (hf : Lat.Tame (↑) f) :
    ∃ g, Step h.π h.π k f g := by
  let y (i) := h.rolls (k.p i)
  have ht : Lat.Tame grading.cost (fun p =>
      f p.2 ≫ h.ι _ _ (k.follows p.2.2)) := by
    refine ((hf.reindex (fun p : Sigma Slice => p.2.val)).mono grading_poly).comp ?_
    exact Lat.tame_boxι _ _ _
  obtain ⟨g, _, hg⟩ := h.goodBox.exists_desc (X := y)
    (fun i n => f n ≫ h.ι _ _ (k.follows n.2)) ht
  refine ⟨g, ⟨fun n i e => Lat.boxι_ext ?_⟩⟩
  rintro ⟨m, he⟩
  have hm : h.ι m i he ≫ g i = f m ≫ h.ι _ _ (k.follows he) := hg i ⟨m, he⟩
  change h.ι m i he ≫ (g i ≫ _) = h.ι m i he ≫ h.π n i e ≫ f n
  erw [← Category.assoc, ← Category.assoc, hm, Category.assoc]
  by_cases ne : m = n
  · subst m; rw [h.duality.same, h.duality.same n i e, Category.comp_id, Category.id_comp]
  · erw [(h.duality.reindex k).diff m n i he e ne,
      h.duality.diff m n i he e ne, comp_zero, zero_comp]

lemma exists_blocks : ∃ b, Steps h.π x.blocks b :=
  let ⟨a, ha⟩ := h.exists_step .suc h.a
  let ⟨b, hb⟩ := h.exists_step (.trans .suc .suc) h.b
  let ⟨c, hc⟩ := h.exists_step .suc h.c
  let ⟨p, hp⟩ := h.exists_step .id h.p
  ⟨⟨a,b,c,p⟩,ha,hb,hc,hp⟩

/-- Arithmetic fold. Slots can be chosen after realization. -/
@[instance_reducible]
def roll : Pair (Lat P) (ZMod 2) where
  R := h.rolls
  blocks := h.exists_blocks.choose
  isDiff := h.exists_blocks.choose_spec.isDiff h.joint x.isDiff

lemma steps : Steps h.π x.blocks h.roll.blocks := h.exists_blocks.choose_spec

end Slim
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
