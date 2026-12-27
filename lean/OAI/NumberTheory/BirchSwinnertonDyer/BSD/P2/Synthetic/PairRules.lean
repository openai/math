module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SharpDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Criterion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Subdivision


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

open MonoidalCategory

/-! ## Joint kernels, also fixed-level -/

def margin (p : Profile) (x y : Tick) : Prop :=
  ∃ ε > 0, ∀ u ∈ x.cell.set, ∀ v ∈ y.cell.set,
    x.depth + (u/v).R⁻¹ * y.depth + ε ≤ p (u/v)

/-- Possible labels at F for a cell. -/
abbrev Images (F : Level) (x : Tick) :=
  {g : F.G // ∃ u ∈ x.cell.set, F.res u.g = g}

def projTick {F : Level} (x : Tick) (a : Images F x) : Tick :=
  ⟨⟨F,a.val, x.cell.a,x.cell.b,x.cell.lt⟩, x.depth,x.pos⟩

lemma extend {F : Level} {x : Tick} {a : Images F x} {u}
    (hu : u ∈ (projTick x a).cell.set) :
    ∃ v ∈ x.cell.set, F.resTime v = F.resTime u := by
  obtain ⟨w,hw,he⟩ := a.2
  exact ⟨⟨u.t, w.g⟩, ⟨hu.1, hw.2⟩, TimeType.ext rfl (he.trans hu.2.symm)⟩

lemma project {p : Profile} {F : Level} (hp : p.AtLevel F)
    {x y} (h : margin p x y) (a : Images F x) (b : Images F y) :
    margin p (projTick x a) (projTick y b) := by
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε,hε,fun u hu v hv => ?_⟩
  obtain ⟨s,hs,he⟩ := extend hu
  obtain ⟨t,ht,hf⟩ := extend hv
  have e : F.resTime (s/t) = F.resTime (u/v) := by rw [map_div,map_div,he,hf]
  have e' : (s/t).R = (u/v).R := by simpa using congrArg TimeType.R e
  rw [← hp e, ← e']
  exact h s hs t ht

lemma project_induction {F : Level} (x : Tick) (P : Pole → Prop)
    (bot : P 0)
    (sup : ∀ a b, P a → P b → P (a ⊔ b))
    (down : ∀ a, x.pole ≤ a → P a → P x.pole)
    (images : ∀ a : Images F x, P (projTick x a).pole) : P x.pole := by
  classical
  have span (s : Finset (Images F x)) :
      ∃ p : Pole, P p ∧ 0 ≤ p ∧ ∀ a ∈ s, (projTick x a).pole ≤ p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, bot, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨p,hp,h,hh⟩ := ih
      refine ⟨_, sup _ _ hp (images a), le_sup_of_le_left h, fun b hb => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact le_sup_right
      · exact le_sup_of_le_left (hh b hb)
  obtain ⟨p,hp,h,hh⟩ := span Finset.univ
  apply down p _ hp
  rintro (v|u)
  · rw [x.isAnchor]; exact h _
  · by_cases hu : u ∈ x.cell.set
    · let a : Images F x := ⟨_,u,hu,rfl⟩
      have ha : u ∈ (projTick x a).cell.set := ⟨hu.1,rfl⟩
      apply le_trans _ (hh a (Finset.mem_univ _) (.inr u))
      rw [Tick.pole_inr, _root_.ite_eq_left hu, Tick.pole_inr, _root_.ite_eq_left ha]
      exact le_rfl
    · rw [Tick.pole_inr, _root_.ite_eq_right hu]
      exact h _

section

variable {L : Type*} [SemilatticeInf L] [OrderTop L]

private lemma dominates {F : Level} {x : Tick} (f : Pole → L)
    (f0 : f 0 = ⊤)
    (fs : ∀ a b, f (a ⊔ b) = f a ⊓ f b)
    {A : L}
    (h : ∀ a : Images F x, A ≤ f (projTick x a).pole) :
    A ≤ f x.pole := by
  refine project_induction x (fun a => A ≤ f a) ?_ ?_ ?_ h
  · rw [f0]; exact le_top
  · intro a b ha hb
    rw [fs]
    exact le_inf ha hb
  · intro a hx ha
    apply ha.trans
    rw [← inf_eq_left, ← fs, sup_eq_left.mpr hx]

/-- Single-level reduction whenever tests with decrements `a,b` satisfy
the obvious two grid rules. Extend to negative decrements e.g. by clipping. -/
theorem lift_margin {s : Profile} {F : Level} (hF : s.AtLevel F)
    (f : Pole → Pole → L)
    (x0 : ∀ c, f 0 c = ⊤)
    (xs : ∀ a b c, f (a ⊔ b) c = f a c ⊓ f b c)
    (y0 : ∀ c, f c 0 = ⊤)
    (ys : ∀ a b c, f c (a ⊔ b) = f c a ⊓ f c b)
    {A : L}
    (h : ∀ x y : Tick, x.cell.F = F → y.cell.F = F → margin s x y →
      A ≤ f x.pole y.pole)
    (x y : Tick) (m : margin s x y) :
    A ≤ f x.pole y.pole :=
  dominates (F := F) (fun u => f u y.pole) (x0 _) (fun a b => xs a b _) (fun a =>
    dominates (F := F) (fun v => f _ v) (y0 _) (fun w z => ys w z _) (fun b =>
      h _ _ rfl rfl (project hF m a b)))

end

section Kernel

open Subobject

variable {C : Type*} [Category* C] [Abelian C]

/-- Lowering of pole by a decrement (clips negative components). -/
def drop (W : Wire C) (p a : Pole) : Subobject (W.obj p) :=
  W.cut (inf_le_left : p ⊓ (p-a) ≤ p)

def tickCut (W : Wire C) (p : Pole) (x : Tick) : Subobject (W.obj p) :=
  W.cut (sub_le_self p x.nonneg)

lemma tickCut_eq (W : Wire C) (p : Pole) (x : Tick) :
    tickCut W p x = drop W p x.pole :=
  W.cut_congr _ _ (inf_eq_right.mpr (sub_le_self p x.nonneg)).symm

lemma drop_zero (W : Wire C) (p : Pole) : drop W p 0 = ⊤ :=
  (W.cut_congr _ le_rfl (by simp)).trans (W.cut_refl p)

lemma drop_sup (W : Wire C) (p a b : Pole) :
    drop W p (a ⊔ b) = drop W p a ⊓ drop W p b := by
  rw [drop,drop,drop,W.meet]
  apply W.cut_congr
  rw [sub_sup, inf_inf_inf_comm p (p-a), inf_idem]

variable [MonoidalCategory C] [TensorExact C]

/-- Test in terms of the two co-readouts (quotient tensor). -/
def quotTest (W : Wire C) (p : Pole × Pole) (x y : Tick) :
    Subobject (W.obj p.1 ⊗ W.obj p.2) :=
  kernelSubobject ((tickCut W p.1 x).proj ⊗ₘ (tickCut W p.2 y).proj)

lemma quotTest_eq (W : Wire C) (p) (x y) :
    quotTest W p x y = W.square.test p x y := by
  rw [quotTest, kernel_tensor,kernel_proj,kernel_proj,PairSheet.test_eq,W.square_cut,W.square_cut]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,Sheet.cut_refl]; rfl

variable [Length C] [Length.Complete C]

theorem vanish_fixed_level (W : Wire C) (p) (s : Profile) (hc : Continuous s)
    (F : Level) (hF : s.AtLevel F) :
    W.square.vanish p s =
      ⨅ x : Tick, ⨅ y : Tick, ⨅ _ : x.cell.F = F ∧ y.cell.F = F ∧ margin s x y,
        quotTest W p x y := by
  apply le_antisymm
  · refine le_iInf fun x => le_iInf fun y => le_iInf fun h => ?_
    rw [quotTest_eq]
    exact W.square.vanish_le_test _ ((Profile.qual_raw_iff hc).mpr h.2.2)
  · apply (PairSheet.le_vanish (W := W.square)).mpr
    intro x y h
    rw [← quotTest_eq]
    have eq (x y) : quotTest W p x y =
        kernelSubobject ((drop W p.1 x.pole).proj ⊗ₘ (drop W p.2 y.pole).proj) := by
      rw [← tickCut_eq, ← tickCut_eq]
      rfl
    simp only [eq]
    apply lift_margin hF (fun u v => kernelSubobject
      ((drop W p.1 u).proj ⊗ₘ (drop W p.2 v).proj)) _ _ _ _ _ _ _
        ((Profile.qual_raw_iff hc).mp h)
    · intro _
      rw [tensorHom_def',kernel_comp,kernel_whiskerRight,kernel_proj,drop_zero,
        tensor_top_top,pull_top]
    · intro _ _ _
      simp only [tensorHom_def',kernel_comp,kernel_whiskerRight,kernel_proj,drop_sup,
        inf_tensor,pull_inf]
    · intro _
      rw [tensorHom_def,kernel_comp,kernel_whiskerLeft,kernel_proj,drop_zero,
        tensor_top_top,pull_top]
    · intro _ _ _
      simp only [tensorHom_def,kernel_comp,kernel_whiskerLeft,kernel_proj,drop_sup,
        tensor_inf,pull_inf]
    · intro a b ha hb m
      exact iInf_le_of_le a (iInf_le_of_le b (iInf_le _ ⟨ha,hb,m⟩))

end Kernel

/-! ## Two-axis laws -/

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]

open Filter

/-- A bounded class of prescriptions. -/
def Controlled {K : Type} [Fintype K] (p : K → Seam) (c : ℝ) (P : Rx) : Prop :=
  P.x.width ≤ c ∧ P.y.width ≤ c ∧
    ∃ a : K → ℝ, (∀ i, |a i| ≤ c) ∧ P.seam = ∑ i, a i • (p i).toProfile

lemma Controlled.add {K : Type} [Fintype K] {p : K → Seam} {c d : ℝ} {P Q : Rx}
    (h : Controlled p c P) (g : Controlled p d Q) : Controlled p (c+d) (P+Q) := by
  obtain ⟨hx,hy,a,ha,e⟩ := h
  obtain ⟨gx,gy,b,hb,f⟩ := g
  exact ⟨by simpa using add_le_add hx gx, by simpa using add_le_add hy gy, a+b,
    fun i => (abs_add_le ..).trans (add_le_add (ha i) (hb i)),
    by simp [e,f,add_smul,Finset.sum_add_distrib]⟩

/-- Sharp pair rules (one orientation). For Good = effective and pinned
with compact smooth seam. The guard implication assumes Split: disjoint,
pins only on X, both Good, and the stated local guard costs. -/
structure PairRules (W : PairSheet C) : Prop where
  rect (D) : len (W.obj D) = D.1.width⁺ * D.2.width⁺
  nullLength {s : Seam} (hs : 0 ≤ s) (he : s.energy = 0) (D) :
    size (W.vanish D s) = (D.1.width - s.mu)⁺ * (D.2.width - s.nu)⁺
  restrict {s : Seam} (hs : 0 ≤ s) {D E} (h : D ≤ E) :
    (W.vanish E s).pull (W.incl h) = W.vanish D s
  exactLength (P : Rx) (hp : P.Good) :
    ∀ᶠ D in wideRects, size (W.kernel D P) = P.B D
  guard {P Q V} (h : Rx.Split P Q V) :
    ∀ᶠ D in wideRects, W.lower D (0,V) ≤ W.kernel D P ⊔ W.kernel D Q
  uniform {K : Type} [Fintype K] (p : K → Seam) (c : ℝ) :
    ∀ᶠ D in wideRects, ∀ P, P.Good → Controlled p c P →
      size (W.kernel D P) = P.B D ∧
      ∀ Q V, Rx.Split P Q V → Controlled p c Q →
        W.lower D (0,V) ≤ W.kernel D P ⊔ W.kernel D Q

theorem pairRules {W : PairSheet C} (h : W.IsSharp 1) : PairRules W where
  rect D := (h.lengths D).trans (one_mul _)
  nullLength hs he D :=
    (h.nullLength hs (Seam.smooth _) ((Seam.bv _).energy_eq_zero.mp he) D).trans (one_mul _)
  restrict hs _ _ := h.pullback hs (Seam.smooth _)
  exactLength P hp :=
    (h.toIsTight.kernel_length_eventually hp.nonneg hp.pinned hp.smooth).mono
      fun _ g => g.trans (one_mul _)
  guard sp := h.guardRule sp
  uniform {K} _ p c := by
    have H (d) : ∀ᶠ D in wideRects, ∀ P, Controlled p d P → P.Clear D := by
      filter_upwards [Rx.clear_list _ (fun i => (p i).smooth) d] with D h
      rintro P ⟨hx,hy,a,ha,he⟩
      exact h P a ha he hx hy
    filter_upwards [H c,H (c+c)] with D Pk Sk
    intro P hp hcp
    exact ⟨(h.toIsTight.kernel_length_good hp (Pk P hcp)).trans (one_mul _),
      fun Q V hs hcq => h.guard_of_clear hs (Sk _ (hcp.add hcq))⟩

theorem pairRules_both {W : PairSheet C} (h : W.IsSharp 1) :
    PairRules W ∧ PairRules W.swap :=
  ⟨pairRules h, pairRules h.swap⟩

end Synthetic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
