module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Multi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Obj.Purity

/-! Residues on stacks. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}
variable {ι : Type} {X Y : ι → I → Type}
variable [∀ t i, AddCommGroup (X t i)] [∀ t i, AddCommGroup (Y t i)]

namespace Wire

def stack (f : ∀ t, Wire (X t) (Y t)) : Wire (Stack X) (Stack Y) :=
  fun i => {
    toFun x t := f t i (x t)
    map_zero' := funext fun _ => map_zero _
    map_add' _ _ := funext fun _ => map_add _ _ _
  }

@[simp] lemma stack_apply (f : ∀ t, Wire (X t) (Y t)) (i) (x) (t) :
    stack f i x t = f t i (x t) := rfl

lemma stack_oneSlot (f : ∀ t, Wire (X t) (Y t)) (t) :
    (stack f).comp (oneSlot X t) = (oneSlot Y t).comp (f t) := by
  refine ext fun i x => funext fun u => ?_
  by_cases h : u = t
  · subst u; simp
  · simp [h]

end Wire

def Subwire.stack (H : ∀ t, Subwire (X t)) : Subwire (Stack X) :=
  fun i => {
    carrier := {x | ∀ t, x t ∈ H t i}
    zero_mem' _ := AddSubgroup.zero_mem _
    add_mem' h k t := AddSubgroup.add_mem _ (h t) (k t)
    neg_mem' h t := AddSubgroup.neg_mem _ (h t)
  }

lemma stack_range (f : ∀ t, Wire (X t) (Y t)) :
    (Wire.stack f).range = Subwire.stack (fun t => (f t).range) := by
  ext i y
  constructor
  · rintro ⟨x,rfl⟩ t
    exact ⟨x t,rfl⟩
  · intro h
    change ∀ t, ∃ v, f t i v = y t at h
    choose x hx using h
    exact ⟨x,funext hx⟩

section
variable [Finite ι] {f : ∀ t, Wire (X t) (Y t)}

lemma inj_stack (h : ∀ t, e.Inj (f t)) : e.Inj (Wire.stack f) := by
  filter_upwards [eventually_all.mpr h] with i hi
  exact fun _ _ eq => funext fun t => hi t (congrFun eq t)

lemma surj_stack (h : ∀ t, e.Surj (f t)) : e.Surj (Wire.stack f) := by
  filter_upwards [eventually_all.mpr h] with i hi
  intro y
  choose x hx using fun t => hi t (y t)
  exact ⟨x, funext hx⟩

end

namespace Obj

variable [∀ t i, Finite (X t i)] [∀ t i, Finite (Y t i)]
variable {f : ∀ t, Wire (X t) (Y t)}
variable {x : ∀ t, e.Obj (X t)} {y : ∀ t, e.Obj (Y t)}

section
variable [Finite ι]

lemma arrow_multi (h : ∀ t, (x t).Arrow (f t) (y t)) :
    (multi x).Arrow (Wire.stack f) (multi y) :=
  to_multi.mpr fun t => (h t).comp ((ensemble x).eval t)

lemma ins_multi (y : ∀ t, e.Obj (Y t)) (h : ∀ t, e.Inj (f t)) :
    (multi y).ins (Wire.stack f) = multi (fun t => (y t).ins (f t)) := by
  apply eq_of_forall_ge_iff
  intro w
  rw [ins_le (inj_stack h),to_multi, ← arrow_id, to_multi]
  exact forall_congr' fun t => by rw [to_ins (h t)]; rfl

lemma out_multi (x : ∀ t, e.Obj (X t)) (h : ∀ t, e.Surj (f t)) :
    (multi x).out (Wire.stack f) = multi (fun t => (x t).out (f t)) := by
  apply eq_of_forall_le_iff
  intro w
  rw [le_out (surj_stack h),from_multi, ← arrow_id,from_multi]
  exact forall_congr' fun t => by rw [Wire.stack_oneSlot,from_out (h t),Wire.id_comp]

lemma iso_multi (h : ∀ t, (x t).Iso (f t) (y t)) :
    (multi x).Iso (Wire.stack f) (multi y) := by
  have j t := (h t).bij.inj
  have p t := (h t).bij.surj
  refine ⟨(inj_stack j).and (surj_stack p), ?_⟩
  rw [out_multi x p]
  exact congrArg multi (funext fun t => (h t).eqn)

end

section
variable [Fintype ι]

lemma rank_multi (x : ∀ t, e.Obj (X t)) (a b : ℝ) (H : ∀ t, Subwire (X t)) :
    (multi x).rank a b (Subwire.stack H) = ∑ t, (x t).rank a b (H t) := by
  let j := fun t => (H t).inc
  have hj (t) : e.Inj (j t) := (H t).ses.inj
  have r : (fun t => (j t).range) = H := by
    ext t i v
    exact ⟨by rintro ⟨w,rfl⟩; exact w.2, fun h => ⟨⟨v,h⟩,rfl⟩⟩
  have rj := (stack_range j).trans (congrArg _ r)
  rw [← rj,rank_range _ _ _ (inj_stack hj),ins_multi x hj,size_multi]
  rfl

end

lemma multi_eq_iff [Finite ι] {x' : ∀ t, e.Obj (X t)} :
    multi x = multi x' ↔ ∀ t, x t = x' t := by
  simp only [le_antisymm_iff,multi_le_multi,forall_and]

lemma sat_mid_iff {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    {u v : e.Obj A} {T : ℝ} (hT : 0 ≤ T) :
    u.Sat T v ↔ u ≤ v ∧ v ≤ u.shift T ∧
      v ⊓ u.shift (T/2) = v.shift (-(T/2)) ⊔ u :=
  ⟨fun h => ⟨h.le,h.upper, by
      rw [h.chord_obj ⟨by linarith,by linarith⟩, show T/2-T = -(T/2) by ring]⟩,
   fun h => Sat.of_mid_obj hT h.1 h.2.1 h.2.2⟩

lemma sat_multi_iff [Finite ι] {x' : ∀ t, e.Obj (X t)} {T : ℝ} (hT : 0 ≤ T) :
    (multi x).Sat T (multi x') ↔ ∀ t, (x t).Sat T (x' t) := by
  simp only [sat_mid_iff hT,multi_shift,multi_inf,multi_sup,multi_le_multi,
    multi_eq_iff,forall_and]

lemma pure_multi_iff [Finite ι] {a b : ℝ} (hab : a ≤ b) :
    (multi x).Pure a b ↔ ∀ t, (x t).Pure a b := by
  simp only [Pure,anchor_stack,sat_multi_iff (sub_nonneg.mpr hab)]

end Obj
namespace Obj.Iso

variable {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
variable [∀ i, Finite (M i)] [∀ i, Finite (N i)]
variable {j : Wire M N} {u u' : e.Obj M} {v v' : e.Obj N}

lemma caps_iff (h : u.Iso j v) (a b : ℝ) : u.Caps a b ↔ v.Caps a b :=
  ⟨fun k => h.eqn ▸ k.out h.bij.surj,
    fun k => h.inv.eqn ▸ k.out h.bij.inv.surj⟩

lemma sat_iff (h : u.Iso j v) (k : u'.Iso j v') (T : ℝ) :
    u.Sat T u' ↔ v.Sat T v' := by
  by_cases hT : 0 ≤ T
  · rw [sat_mid_iff hT,sat_mid_iff hT,h.le_iff k,k.le_iff (h.shift _),
      (k.inf (h.shift _)).eq_iff ((k.shift _).sup h)]
  · exact iff_of_false (fun s => hT s.nonneg) (fun s => hT s.nonneg)

lemma pure_iff (h : u.Iso j v) (a b : ℝ) : u.Pure a b ↔ v.Pure a b :=
  (anchor h.bij a).sat_iff h _

end BSD.Ad.Macro.Obj.Iso

end OAI.NumberTheory.BirchSwinnertonDyer
