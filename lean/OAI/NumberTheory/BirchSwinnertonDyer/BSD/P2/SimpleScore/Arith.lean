module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject

/-!
Arithmetic scores: rationality, cost, saturation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
open Set Filter Topology _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory BSD.SharedCat BSD.P2.H MeasureTheory

variable {A : Arith} {X Y Z : A.C}
variable {f g : SimpleScore (Cut X)} {a b : SimpleScore (Subobject X)}

protected def Rational (f : SimpleScore (Cut X)) : Prop := f.All H.Rational

protected def Clear (f : SimpleScore (Cut X)) : Prop := f.All H.Clear

protected def Saturated (a : SimpleScore (Subobject X)) : Prop := a.All H.Saturated

theorem Clear.rational (hf : f.Clear) : f.Rational := fun _ => (hf _).rational

theorem closedPred_rational : ClosedPred (H.Rational (X := X)) :=
  ⟨rational_bot _,rational_top _,fun hx => hx.inf,fun hx => hx.sup⟩

theorem closedPred_clear [Neutral X] : ClosedPred (H.Clear (X := X)) :=
  ⟨clear_bot _,clear_top _,fun hx => hx.inf,fun hx => hx.sup⟩

section
variable {L : Type*} [Lattice L] [BoundedOrder L] {x : SimpleScore L}
variable {p : L → Prop}

theorem All.shift (hx : x.All p) (t) : (x.shift t).All p := fun _ => hx _

theorem all_const (hb : p ⊥) (ht : p ⊤) (t) : (const t).All p := by
  intro u
  rw [level_const]
  split <;> assumption

theorem All.scale (hx : x.All p) (t) : (x.scale t).All p := by
  unfold SimpleScore.scale
  split
  · intro; exact hx _
  · exact all_const hx.bot hx.top _

theorem all_ind (hb : p ⊥) (ht : p ⊤) {z} (hz : p z) : (ind z).All p := by
  intro u
  rw [level_ind]
  split_ifs <;> assumption

theorem all_atoms {ι : Type*} {s : Finset ι} {w : ι → ℝ} {y : ι → L} {h}
    (hb : p ⊥) (hs : ∀ z z', p z → p z' → p (z ⊔ z')) (hy : ∀ i ∈ s, p (y i)) :
    (atoms s w y h).All p := by
  intro t
  rw [level_atoms]
  exact Finset.sup_induction hb (fun _ h _ => hs _ _ h) fun _ hi => hy _ (Finset.mem_filter.mp hi).1

end

theorem Rational.strict (hf : f.Rational) (t) : H.Rational (f.strict t) := All.strict hf t

theorem Rational.shift (hf : f.Rational) (t) : (f.shift t).Rational := All.shift hf _

theorem Rational.scale (hf : f.Rational) (t) : (f.scale t).Rational := All.scale hf _

theorem Rational.inf (hf : f.Rational) (hg : g.Rational) : (f ⊓ g).Rational :=
  All.inf closedPred_rational hf hg

theorem Rational.sup (hf : f.Rational) (hg : g.Rational) : (f ⊔ g).Rational :=
  All.sup closedPred_rational hf hg

theorem Rational.add (hf : f.Rational) (hg : g.Rational) : (f + g).Rational :=
  All.add closedPred_rational hf hg

theorem rational_atoms {ι : Type*} {s : Finset ι} {w : ι → ℝ} {y : ι → Cut X} {h}
    (hy : ∀ i ∈ s, H.Rational (y i)) : (atoms s w y h).Rational :=
  all_atoms closedPred_rational.bot (fun _ _ => closedPred_rational.sup) hy

@[simp] theorem rational_const (t) : (const t : SimpleScore (Cut X)).Rational :=
  all_const closedPred_rational.bot closedPred_rational.top _

@[simp] theorem rational_zero : (0 : SimpleScore (Cut X)).Rational := rational_const _

theorem rational_ind {z : Cut X} (hz : H.Rational z) : (ind z).Rational :=
  all_ind closedPred_rational.bot closedPred_rational.top hz

theorem Clear.strict (hf : f.Clear) (t) : H.Clear (f.strict t) := All.strict hf t

theorem Clear.shift (hf : f.Clear) (t) : (f.shift t).Clear := All.shift hf _

theorem Clear.scale (hf : f.Clear) (t) : (f.scale t).Clear := All.scale hf _

section
variable [Neutral X]

theorem Clear.inf (hf : f.Clear) (hg : g.Clear) : (f ⊓ g).Clear :=
  All.inf closedPred_clear hf hg

theorem Clear.sup (hf : f.Clear) (hg : g.Clear) : (f ⊔ g).Clear :=
  All.sup closedPred_clear hf hg

theorem Clear.add (hf : f.Clear) (hg : g.Clear) : (f + g).Clear :=
  All.add closedPred_clear hf hg

theorem clear_atoms {ι : Type*} {s : Finset ι} {w : ι → ℝ} {y : ι → Cut X} {h}
    (hy : ∀ i ∈ s, H.Clear (y i)) : (atoms s w y h).Clear :=
  all_atoms closedPred_clear.bot (fun _ _ => closedPred_clear.sup) hy

@[simp] theorem clear_const (t) : (const t : SimpleScore (Cut X)).Clear :=
  all_const closedPred_clear.bot closedPred_clear.top _

@[simp] theorem clear_zero : (0 : SimpleScore (Cut X)).Clear := clear_const _

theorem clear_ind {z : Cut X} (hz : H.Clear z) : (ind z).Clear :=
  all_ind closedPred_clear.bot closedPred_clear.top hz

end

theorem isMap_liftCut : IsMap (liftCut (X := X)) := ⟨liftCut_mono,by simp,by simp⟩

section
variable (a b)

def generic : SimpleScore (Cut X) := a.map _ isMap_liftCut

@[simp] theorem level_generic (t) : a.generic.level t = liftCut (a.level t) := rfl

@[simp] theorem strict_generic (t) : a.generic.strict t = liftCut (a.strict t) := strict_map ..

@[simp] theorem rational_generic : a.generic.Rational := fun _ => rational_liftCut _

@[simp] theorem generic_const (t) :
    (const t : SimpleScore (Subobject X)).generic = const t := map_const ..

@[simp] theorem generic_zero : (0 : SimpleScore (Subobject X)).generic = 0 := map_zero ..

@[simp] theorem generic_shift (t) : (a.shift t).generic = a.generic.shift t := rfl

@[simp] theorem generic_scale (t) : (a.scale t).generic = a.generic.scale t := map_scale ..

@[simp] theorem generic_inf : (a ⊓ b).generic = a.generic ⊓ b.generic := ext fun _ => liftCut_inf ..

@[simp] theorem generic_sup : (a ⊔ b).generic = a.generic ⊔ b.generic := ext fun _ => liftCut_sup ..

@[simp] theorem generic_add : (a + b).generic = a.generic + b.generic :=
  map_add_of _ _ _ _ liftCut_inf liftCut_sup
end

@[gcongr] theorem generic_mono (h : a ≤ b) : a.generic ≤ b.generic := map_mono _ _ h

section Saturation
variable [Bundle X]

theorem Rational.sat_props (hf : f.Rational) :
    (Antitone fun t => H.sat (f.level t)) ∧ H.sat (⊥ : Cut X) = ⊥ ∧ H.sat (⊤ : Cut X) = ⊤ :=
  ⟨fun _ _ h => (hf _).sat_mono (hf _) (f.antitone h),by simp, by simp⟩

protected def sat (f : SimpleScore (Cut X)) (hf : f.Rational) : SimpleScore (Subobject X) :=
  f.mapOn H.sat hf.sat_props.1 hf.sat_props.2.1 hf.sat_props.2.2

variable (hf : f.Rational) (hg : g.Rational)

@[simp] theorem level_sat (t) : (f.sat hf).level t = H.sat (f.level t) := rfl

@[simp] theorem strict_sat (t) : (f.sat hf).strict t = H.sat (f.strict t) := strict_mapOn ..

theorem Grid.sat {s} (hs : f.Grid s) : (f.sat hf).Grid s := hs.mapOn ..

@[simp] theorem saturated_sat : (f.sat hf).Saturated := fun t => (hf t).saturated

@[simp] theorem generic_sat : (f.sat hf).generic = f := ext fun t => (hf t).liftCut_sat

theorem Saturated.sat_generic (ha : a.Saturated) : a.generic.sat a.rational_generic = a :=
  ext fun t => (ha t).sat_liftCut

theorem le_sat_iff : a ≤ f.sat hf ↔ a.generic ≤ f :=
  ⟨fun h t => (hf t).le_sat_iff.mp (h t),fun h t => (hf t).le_sat_iff.mpr (h t)⟩

@[simp] theorem sat_le_sat : f.sat hf ≤ g.sat hg ↔ f ≤ g := by rw [le_sat_iff, generic_sat]

@[gcongr] theorem sat_mono (h : f ≤ g) : f.sat hf ≤ g.sat hg := (sat_le_sat ..).mpr h

theorem sat_inf : (f ⊓ g).sat (hf.inf hg) = f.sat hf ⊓ g.sat hg :=
  ext fun t => (hf t).sat_inf (hg t)

theorem le_sat_add : f.sat hf + g.sat hg ≤ (f + g).sat (hf.add hg) := by
  simp [le_sat_iff]

theorem sat_add_of
    (hs : ∀ t u, H.sat (f.level t ⊔ g.level u) = H.sat (f.level t) ⊔ H.sat (g.level u)) :
    (f + g).sat (hf.add hg) = f.sat hf + g.sat hg := by
  refine le_antisymm (le_add_iff'.mpr fun t u => ?_) (le_sat_add hf hg)
  rw [level_sat,level_sat,level_sat,← hs]
  exact (hf.add hg _).sat_mono ((hf t).sup (hg u)) (level_add_le_sup le_rfl)

@[simp] theorem sat_const (t) :
    (const t : SimpleScore (Cut X)).sat (rational_const _) = const t := by
  refine ext fun u => ?_; rw [level_sat,level_const,level_const]; split <;> simp

@[simp] theorem sat_zero : (0 : SimpleScore (Cut X)).sat rational_zero = 0 := sat_const _

theorem sat_shift (t) : (f.shift t).sat (hf.shift t) = (f.sat hf).shift t := rfl

theorem sat_scale (t) : (f.scale t).sat (hf.scale t) = (f.sat hf).scale t := by
  generalize_proofs hp
  revert hp
  unfold scale
  split
  · intro; rfl
  · intro; exact sat_zero

end Saturation

theorem Clear.sat_add [Neutral X] (hf : f.Clear) (hg : g.Clear) :
    (f + g).sat (hf.add hg).rational = f.sat hf.rational + g.sat hg.rational :=
  sat_add_of _ _ fun t u => (hf t).sat_sup (hg u)

/-- Centered negative degree (for rational cuts in a bundle). -/
def cutCost (U : Cut X) : ℝ := deg X / mass X * size U - cutDeg U

theorem deg_div_mul_mass (X : A.C) [Bundle X] : deg X / mass X * mass X = deg X := by
  by_cases h : mass X = 0
  · rw [h,mul_zero]; exact (deg_of_isZero (mass_eq_zero_iff.mp h)).symm
  exact div_mul_cancel₀ _ h

@[simp] theorem cutCost_bot [Bundle X] : cutCost (⊥ : Cut X) = 0 := by simp [cutCost]

@[simp] theorem cutCost_top [Bundle X] : cutCost (⊤ : Cut X) = 0 := by
  simp [cutCost,deg_div_mul_mass]

theorem cutCost_submodular {U V : Cut X} (hU : H.Rational U) (hV : H.Rational V) :
    cutCost (U ⊓ V) + cutCost (U ⊔ V) ≤ cutCost U + cutCost V := by
  unfold cutCost
  rw [sub_add_sub_comm,sub_add_sub_comm (_ * size U),← mul_add,← mul_add,size_inf_add_size_sup]
  exact sub_le_sub_left ((hU.supermodular hV).trans_eq (add_comm ..)) _

def cost (f : SimpleScore (Cut X)) := f.lovasz cutCost

theorem cost_add_le (hf : f.Rational) (hg : g.Rational) :
    (f + g).cost ≤ f.cost + g.cost :=
  lovasz_add_le_on _ _ _ closedPred_rational (fun _ _ => cutCost_submodular) hf hg

theorem cost_trace (f : SimpleScore (Cut X)) :
    f.cost = deg X / mass X * f.trace - f.lovasz cutDeg := by
  unfold cost cutCost trace
  rw [lovasz_sub_fn,lovasz_mul_fn]

@[simp] theorem cost_zero : (0 : SimpleScore (Cut X)).cost = 0 := lovasz_zero _

theorem cost_scale (f : SimpleScore (Cut X)) {r} (h : 0 ≤ r) :
    (f.scale r).cost = r * f.cost := lovasz_scale _ _ h

theorem lovasz_subdeg_add (a b : SimpleScore (Subobject X)) :
    (a + b).lovasz subdeg = a.lovasz subdeg + b.lovasz subdeg :=
  lovasz_add _ _ _ fun _ _ => (add_comm ..).trans (subdeg_modular ..)

section
variable [Bundle X]

@[simp] theorem cost_const (r) : (const r : SimpleScore (Cut X)).cost = 0 := by simp [cost]

@[simp] theorem cost_shift (f : SimpleScore (Cut X)) (r) : (f.shift r).cost = f.cost := by
  simp [cost,lovasz_shift]

@[simp] theorem cost_ind (U : Cut X) : (ind U).cost = cutCost U := by simp [cost]

theorem cost_integral (f : SimpleScore (Cut X)) : f.cost = ∫ t, cutCost (f.level t) :=
  lovasz_eq_integral _ _ cutCost_bot cutCost_top

theorem integrable_cost (f : SimpleScore (Cut X)) :
    Integrable (fun t => cutCost (f.level t)) :=
  integrable_level _ _ cutCost_bot cutCost_top

theorem cost_integral_Ioc {s t} (h₁ : const s ≤ f) (h₂ : f ≤ const t) :
    f.cost = ∫ u in Ioc s t, cutCost (f.level u) :=
  lovasz_eq_integral_Ioc _ _ cutCost_bot cutCost_top h₁ h₂

theorem cost_le {s t r} (hst : s ≤ t) (h₁ : const s ≤ f) (h₂ : f ≤ const t)
    (h : ∀ u ∈ Ioc s t, cutCost (f.level u) ≤ r) : f.cost ≤ (t - s) * r :=
  lovasz_le_of_bound _ _ cutCost_bot cutCost_top hst h₁ h₂ h

theorem cost_submodular (hf : f.Rational) (hg : g.Rational) :
    (f ⊓ g).cost + (f ⊔ g).cost ≤ f.cost + g.cost := by
  simp_rw [cost_integral, ← integral_add (integrable_cost _) (integrable_cost _)]
  exact integral_mono ((integrable_cost _).add (integrable_cost _))
    ((integrable_cost _).add (integrable_cost _)) fun t => cutCost_submodular (hf t) (hg t)

theorem cost_generic_le (a : SimpleScore (Subobject X)) :
    a.generic.cost ≤ deg X / mass X * a.generic.trace - a.lovasz subdeg := by
  rw [cost_trace]
  exact sub_le_sub_left (lovasz_le (by simp) (by simp) fun t => subdeg_le_cutDeg _) _

theorem cost_sat (hf : f.Rational) :
    f.cost = deg X / mass X * f.trace - (f.sat hf).lovasz subdeg := by
  rw [cost_trace]
  congr 1
  exact lovasz_congr fun _ => rfl

theorem cost_add_of (hf : f.Rational) (hg : g.Rational)
    (h : (f + g).sat (hf.add hg) = f.sat hf + g.sat hg) :
    (f + g).cost = f.cost + g.cost := by
  rw [cost_sat (hf.add hg),cost_sat hf,cost_sat hg,h,lovasz_subdeg_add,trace_add]
  ring

end

section
variable [Neutral X]

theorem cutCost_neutral (U : Cut X) : cutCost U = -cutDeg U := by
  simp [cutCost,deg_eq_zero]

theorem cutCost_nonneg (U : Cut X) : 0 ≤ cutCost U := by
  rw [cutCost_neutral]; exact neg_nonneg.mpr (cutDeg_nonpos _)

theorem cost_neutral (f : SimpleScore (Cut X)) : f.cost = -f.lovasz cutDeg := by
  simp [cost_trace,deg_eq_zero]

theorem cost_nonneg (f : SimpleScore (Cut X)) : 0 ≤ f.cost :=
  lovasz_nonneg _ _ cutCost_bot cutCost_top fun _ => cutCost_nonneg _

theorem Clear.cost_zero (hf : f.Clear) : f.cost = 0 := by
  have h : ∀ t, cutCost (f.level t) = 0 := fun t => by
    rw [cutCost_neutral,(hf t).cutDeg_zero,neg_zero]
  simp [cost_integral,h]

theorem clear_iff : f.Clear ↔ f.Rational ∧ f.cost = 0 := by
  refine ⟨fun hf => ⟨hf.rational,hf.cost_zero⟩, fun ⟨hf,hc⟩ t => ⟨hf t, ?_⟩⟩
  refine (cutDeg_nonpos _).eq_or_lt.resolve_right fun ht => hc.not_gt ?_
  exact lovasz_pos (a := t) _ _ cutCost_bot cutCost_top (fun _ => cutCost_nonneg _)
    (by rw [cutCost_neutral]; exact neg_pos.mpr ht)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
