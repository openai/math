module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Stencil.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

/-!
# Through tables and through products

Directional derivatives (for the stencil format of F.D6–8) commute with table
sums. Also: mixed derivatives in disjoint arguments act independently on
separated inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Stencil

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

open ZoomCalc Place Function Filter

variable [Zoom]

section Constant

variable {A : Type} [AddCommGroup A] [Module K A] (f : A → KC)

private theorem cmul {f : A → KC} {x v : A} {d} (h : HasDifZ f x v d) (c : KC) :
    HasDifZ (fun y => c * f y) x v (c * d) :=
  h.linear (LinearMap.mulLeft K c)

/-- Constant multiples work even for the totalized directional derivative:
a nonzero multiplier is invertible and reflects existence. This means no
regularity checks are needed in *factoring* a mixed derivative with respect
to disjoint arguments. -/
theorem difZ_cmul (x v : A) (c : KC) :
    difZ (fun y => c * f y) x v = c * difZ f x v := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases h : ∃ b, HasDifZ f x v b
  · exact (cmul (hasDifZ_of_exists h) c).difZ
  have hn : ¬ ∃ b, HasDifZ (fun y => c * f y) x v b := by
    rintro ⟨b,hb⟩
    exact h ⟨_, by simpa [hc] using cmul hb c⁻¹⟩
  simp only [difZ, dite_eq_right h, dite_eq_right hn]

theorem dirs_cmul (x : A) (c : KC) (l : List A) :
    dirs (fun y => c * f y) x l = c * dirs f x l := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [dirs, ih, difZ_cmul]

theorem dirs_iterZ (x : A) (l : List A) :
    dirs f x l = iterZ l.length f x l.get := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    simp only [dirs, ih]
    rfl

end Constant

section ThroughTables

variable [TransferTheory] [FilterTheory]
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [Reps A R] [RepsCart A R]
  {J J₀ : Type} [Reps J J₀]
  {r : ℝ} {f : J → A → KC}

theorem lifts_dirs {x : J → A} (h : ∀ j, Hol (f j) (disc r (x j)))
    (lift : Lifts (uncurry f)) (hx : Lifts x) (l : List A) :
    Lifts (fun j => dirs (f j) (x j) l) := by
  simp only [dirs_iterZ]
  exact (lift.mono (Set.subset_univ _)).iterZ_family (fun j _ => h j) hx (.const _)

theorem dirs_tab [ArcTheory] [IntegrationTheory] [GenericTheory] [Tabular J]
    {x : A} (h : ∀ j, Hol (f j) (disc r x)) (lift : Lifts (uncurry f)) (l : List A) :
    dirs (fun y => ∫ᶻ j, f j y ∂tabZ J) x l = ∫ᶻ j, dirs (f j) x l ∂tabZ J := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [dirs]
    have h' (y : A) (hy : y ∈ disc r x) (j : J) : Hol (f j) (disc r y) :=
      (h j).mono (disc_subset hy)
    have e : (fun y => dirs (fun z => ∫ᶻ j, f j z ∂tabZ J) y l) =ᶠ[nhdsZ x]
        fun y => ∫ᶻ j, dirs (f j) y l ∂tabZ J :=
      (eventually_mem_set.mpr (disc_mem_nhdsZ r)).mono fun y hy => ih (h' y hy)
    have hf (j : J) : Hol (fun y => dirs (f j) y l) (disc r x) := by
      simp only [dirs_iterZ]
      exact (h j).hol_iterZ_const (.disc ..) _ _
    rw [difZ_congr e]
    exact (hasDifZ_integralZ_finite_hol (f := fun y j => dirs (f j) y l)
      (fun j _ => hf j)
      (fun y hy => lifts_dirs (h' y hy) lift (.const y) l) (.disc ..) a).difZ

end ThroughTables

section Parts
variable {ι : Type} [DecidableEq ι]

theorem partsD_cmul (f : (ι → K) → KC) (x : ι → K) (c : KC) (l : List ι) :
    partsD (fun y => c * f y) x l = c * partsD f x l :=
  dirs_cmul ..

variable [Finite ι] [TransferTheory] [FilterTheory]
  {J J₀ : Type} [Reps J J₀]
  {r : ℝ} {f : J → (ι → K) → KC}

theorem lifts_partsD {x : J → ι → K} (h : ∀ j, Hol (f j) (disc r (x j)))
    (lift : Lifts (uncurry f)) (hx : Lifts x) (l : List ι) :
    Lifts (fun j => partsD (f j) (x j) l) :=
  lifts_dirs h lift hx _

theorem partsD_tab [ArcTheory] [IntegrationTheory] [GenericTheory] [Tabular J]
    {x : ι → K} (h : ∀ j, Hol (f j) (disc r x)) (lift : Lifts (uncurry f)) (l : List ι) :
    partsD (fun y => ∫ᶻ j, f j y ∂tabZ J) x l = ∫ᶻ j, partsD (f j) x l ∂tabZ J :=
  dirs_tab h lift _

end Parts

section Mixed

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module K A] [Module K B]

theorem dirs_append (f : A → KC) (x : A) (l l' : List A) :
    dirs f x (l ++ l') = dirs (fun y => dirs f y l') x l := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, dirs, ih]

theorem dirs_map (P L : A → B)
    (h : ∀ (x v : A) (t : K), P (x + t • v) = P x + t • L v)
    (g : B → KC) (x : A) (l : List A) :
    dirs g (P x) (l.map L) = dirs (fun y => g (P y)) x l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, dirs, dirs]
    exact difZ_congr_line (Eventually.of_forall fun t => by rw [← h, ih])

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem dirs_slot (g : (ι → A) → KC) (x : ι → A) (i : ι) (l : List A) :
    dirs g x (l.map (Pi.single i)) = dirs (fun y => g (update x i y)) (x i) l := by
  refine Eq.trans ?_ (dirs_map (update x i) (Pi.single (M := fun _ => A) i) ?_ _ _ _)
  · rw [update_eq_self]
  · intro y v t
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [h]

private theorem dirs_blocks (f : ι → A → KC) (x : ι → A) (l : ι → List A)
    (u : List ι) (hu : u.Nodup) :
    dirs (fun y => ∏ i, f i (y i)) x (u.flatMap fun i => (l i).map (Pi.single i)) =
      ∏ i, dirs (f i) (x i) (if i ∈ u then l i else []) := by
  induction u generalizing x with
  | nil => simp [dirs]
  | cons i u ih =>
    obtain ⟨hi,hu⟩ := List.nodup_cons.mp hu
    let r (j : ι) := if j ∈ i :: u then l j else []
    let c := ∏ j ∈ Finset.univ.erase i, dirs (f j) (x j) (r j)
    have eqn (y : A) :
        dirs (fun z => ∏ j, f j (z j)) (update x i y)
          (u.flatMap fun j => (l j).map (Pi.single j)) = c * f i y := by
      rw [ih _ hu, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      simp only [update_self, ite_eq_right hi, dirs]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [r, (Finset.mem_erase.mp hj).1]
    rw [List.flatMap_cons, dirs_append, dirs_slot]
    simp only [eqn, dirs_cmul]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ite_eq_left List.mem_cons_self]

/-- Factoring a span payload. -/
theorem spanD_sep (f : ι → Y2 → KC) (y : ι → Y2) (l : ι → List (Fin 2)) :
    spanD (fun z => ∏ i, f i (z i)) y l = ∏ i, partsD (f i) (y i) (l i) := by
  simpa [spanD, partsD, Function.comp_def] using dirs_blocks f y
    (fun i => (l i).map fun j => Pi.single j 1) Finset.univ.toList (Finset.nodup_toList _)

theorem dirs_pair (h : A × B → KC) (x : A) (y : B) (l : List A) (r : List B) :
    dirs h (x,y) (l.map (·,0) ++ r.map (0,·)) =
      dirs (fun a => dirs (fun b => h (a,b)) y r) x l := by
  have h₁ : ∀ (a b : A) (t : K),
      (a + t • b,y) = (a,y) + t • (b,0) := by intros; ext <;> simp
  rw [dirs_append, dirs_map (·,y) (·,0) h₁]
  congr 1
  funext a
  exact dirs_map (a,·) (0,·) (by intros; ext <;> simp) _ _ _

theorem debtD_sep (g : X3 → KC) (f : Y2 → KC)
    (x : X3) (y : Y2) (l : List (Fin 3) × List (Fin 2)) :
    debtD (fun z => f z.2 * g z.1) (x,y) l = partsD g x l.1 * partsD f y l.2 := by
  have aux (c : KC) (r : List Y2) :
      dirs (fun b => f b * c) y r = dirs f y r * c := by simp [mul_comm _ c, dirs_cmul]

  rw [mul_comm (partsD ..)]
  simpa only [debtD, List.map_map, Function.comp_def, aux, dirs_cmul, partsD] using
    (dirs_pair (fun z => f z.2 * g z.1) x y
      (l.1.map fun j => Pi.single j 1) (l.2.map fun j => Pi.single j 1))

end Mixed

/-! ## Linear payloads

A formal stencil consumes derivatives through a finite linear expression.
Record this property of each tail operator. It allows unconditional commutation
through integralZ even though the space of payloads can be infinite-dimensional.
-/

inductive Endcap {α : Type} : ((α → KC) → KC) → Prop
| zero : Endcap (fun _ => 0)
| get (a : α) : Endcap (fun f => f a)
| plus {p q} : Endcap p → Endcap q → Endcap (fun f => p f + q f)
| mul (c : KC) {p} : Endcap p → Endcap (fun f => c * p f)

variable {α v : Type}

namespace Endcap

variable {p : (α → KC) → KC} (h : Endcap p)
include h

theorem mul_right (c : KC) : Endcap (fun f => p f * c) :=
  (funext fun f => mul_comm c (p f)) ▸ h.mul c

theorem along {β : Type} (a : α → β) : Endcap (fun f => p (fun i => f (a i))) := by
  induction h with
  | zero => exact .zero
  | get _ => exact .get _
  | plus _ _ h k => exact h.plus k
  | mul c _ h => exact h.mul c

theorem add (f g : α → KC) : p (f + g) = p f + p g := by
  induction h with
  | zero => simp
  | get _ => rfl
  | plus _ _ h k => dsimp only; rw [h, k, add_add_add_comm]
  | mul _ _ h => dsimp only; rw [h, mul_add]

theorem cmul (c : KC) (f : α → KC) : p (fun i => c * f i) = c * p f := by
  induction h with
  | zero => simp
  | get _ => rfl
  | plus _ _ h k => dsimp only; rw [h, k, mul_add]
  | mul _ _ h => dsimp only; rw [h, mul_left_comm]

theorem lifts {J R : Type} [Reps J R]
    {g : J → α → KC} (hg : ∀ i, Lifts (fun j => g j i)) :
    Lifts (fun j => p (g j)) := by
  induction h with
  | zero => exact .const _
  | get i => exact hg i
  | plus _ _ h k => exact h.add k
  | mul _ _ h => exact LiftsOn.mul (.const _) h

theorem tab {J R : Type} [Reps J R] [Tabular J] (g : J → α → KC) :
    p (fun i => ∫ᶻ j, g j i ∂tabZ J) = ∫ᶻ j, p (g j) ∂tabZ J := by
  induction h with
  | zero => simp
  | get _ => rfl
  | plus _ _ h k => simp only [h, k, integralZ_add]
  | mul c _ h =>
    dsimp only
    rw [h]
    exact map_integralZ _ _ (LinearMap.mulLeft K c)

omit h

theorem sum {ι : Type} {g : ι → (α → KC) → KC} (s : Finset ι)
    (hg : ∀ i, Endcap (g i)) :
    Endcap (fun f => ∑ i ∈ s, g i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i _ hi h => simpa only [Finset.sum_insert hi] using (hg i).plus h

theorem cond (q : Prop) [Decidable q] (h : Endcap p) :
    Endcap (fun f => if q then p f else 0) := by
  by_cases hq : q
  · simpa [hq]
  · simp only [ite_eq_right hq]; exact .zero

end Endcap

theorem Rule.eval_cap (r : Rule v α) (w : v → K) (x : X3) : Endcap (r.eval w x) := by
  unfold Rule.eval
  induction r with
  | nil => exact .zero
  | cons a _ h =>
    simp only [List.map_cons, List.sum_cons]
    exact .plus (.mul _ (.get _)) h

variable {d : Dim} {k : Kind} (t : Tail d k v) (z : Stamp d k v) (x : X3)

theorem grad_cap (ζ : K) (i : Fin 4) : Endcap (fun f => grad ζ f i) := by
  cases i using Fin.cases with
  | zero => exact .mul _ (.get [])
  | succ i => exact .get [i]

theorem Stamp.transport_cap (i) : Endcap (z.transport i) :=
  .mul _ (.sum _ fun j => (grad_cap z.zeta j).mul_right _)

theorem Tail.payW_cap (e w a b) : Endcap (t.payW z x e w a b) :=
  .mul _ (Rule.eval_cap ..)

theorem Tail.mendW_cap (e w i b) : Endcap (t.mendW z x e w i b) :=
  .plus (.mul _ (.get _)) (.mul _ (Rule.eval_cap ..))

theorem Tail.payK_cap (i p b μ ν) : Endcap (t.payK z x i p b μ ν) :=
  .plus (.cond _ (.mul _ (.get _))) (.mul _ (Rule.eval_cap ..))

theorem Tail.mendK_cap (i p b c) : Endcap (t.mendK z x i p b c) :=
  .plus (.cond _ (z.transport_cap _)) (.mul _ (Rule.eval_cap ..))

theorem Endcap.chain {β : Type} {p : (β → KC) → KC} (h : Endcap p)
    {g : (α → KC) → β → KC} (hg : ∀ i, Endcap (fun f => g f i)) :
    Endcap (fun f => p (g f)) := by
  induction h with
  | zero => exact .zero
  | get i => exact hg i
  | plus _ _ h k => exact h.plus k
  | mul _ _ h => exact h.mul _

theorem hess_cap (ζ : K) (i j : Fin 4) : Endcap (fun f => hess ζ f i j) :=
  (grad_cap ζ i).chain (fun l => (grad_cap ζ j).along (l ++ ·))

open Symbol

theorem leadH_cap (ζ : K) (a b μ ν : Fin 4) : Endcap (leadH ζ a b μ ν) := by
  let g := (EE.linDensity_linear (0 : KC) 1 eta eta 0 0 (ι := Fin 4)).toLinearMap
  let L := g.comp ((LinearMap.inr ..).comp (LinearMap.inr ..))
  let v (p : Fin 4 × Fin 4) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) KC :=
    fun i j => if p = (i,j) then Staff.unit a b else 0
  have e : leadH ζ a b μ ν = fun f =>
      ∑ p : Fin 4 × Fin 4, hess ζ f p.1 p.2 * L (v p) μ ν := by
    funext f
    have hv :
        (fun i j => hess ζ f i j • Staff.unit a b) =
        ∑ p : Fin 4 × Fin 4, hess ζ f p.1 p.2 • v p := by
      funext i j; simp [v, smul_ite]
    have bridge (w) : L w = EE.linDensity 0 1 eta eta 0 0 0 0 w := by
      simp only [L, g, LinearMap.comp_apply, LinearMap.inr_apply, EE.JointLinear3.toLinearMap_apply]
    rw [leadH, ← bridge]
    rw [hv, map_sum]
    simp [Matrix.sum_apply]
  rw [e]
  exact .sum _ fun p => (hess_cap ..).mul_right _

theorem Tail.payH_cap (a b μ ν) : Endcap (t.payH z x a b μ ν) :=
  .plus (leadH_cap ..) (.mul _ (Rule.eval_cap ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Stencil
