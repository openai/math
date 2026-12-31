module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat
public import OAI.NumberTheory.Langlands.Shape
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
public import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Unisolvent projections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticGeometry.Langlands.Script Generic Filter
open scoped Matrix
variable [Division] [TorsionData] [TorsionLaws]

/-- Simultaneously generic on every finite list of distinct coordinates. -/
def Universal {I : Type} (u : Ultrafilter (Param I)) : Prop :=
  ∀ {d : Type} [Fintype d] (i : d → I), Function.Injective i →
    Uni (u.map (fun x => x ∘ i))

lemma universal_exists (give : ∀ (d : Type) [Fintype d], ∃ u : Ultrafilter (Param d), Uni u)
    (I : Type) :
    ∃ u : Ultrafilter (Param I), Universal u := by
  classical
  choose p h using fun s : Finset I => give s
  let tag (s : Finset I) (x : Param s) (i : I) := if e : i ∈ s then x ⟨i,e⟩ else 0
  let u : Ultrafilter (Finset I) := Ultrafilter.of atTop
  refine ⟨u.bind (fun s => (p s).map (tag s)), ?_⟩
  intro d _ i hi W hW f hf e
  change ∀ᶠ s in (u : Filter (Finset I)), ∀ᶠ x in p s, f (tag s x ∘ i) = 0 at e
  have inc : ∀ᶠ s in (u : Filter (Finset I)), ∀ a, i a ∈ s := by
    apply eventually_all.mpr
    intro a
    apply Ultrafilter.of_le
    exact (eventually_ge_atTop ({i a} : Finset I)).mono fun _ h => h (by simp)
  obtain ⟨s,e,inc⟩ := (e.and inc).exists
  let j : d → s := fun a => ⟨i a,inc a⟩
  let T : Matrix d s P := Matrix.of (fun a b => if j a = b then 1 else 0)
  have Tx (x) : T *ᵥ x = x ∘ j := by
    funext a
    simp [Matrix.mulVec, dotProduct, T]
  have hf0 : (fun x => f (T *ᵥ x)) = 0 := by
    refine h s _ (hW.pull T) _ (gamma_pull hf T) ?_
    filter_upwards [e] with x hx
    simpa [Tx, show tag s x ∘ i = x ∘ j from funext fun a => dite_eq_left (inc a)] using hx
  have hj : Function.Injective j :=
    fun _ _ h => hi (congrArg Subtype.val h)
  funext y
  simpa [Tx, show Function.extend j y 0 ∘ j = y from funext (fun a => hj.extend_apply ..)] using congrFun hf0 (Function.extend j y 0)

abbrev Cols (d : Type) (s : Shape) : Type :=
  Shape.rec Empty d (fun _ _ X Y => X ⊕ Y) s

instance (d : Type) [Fintype d] (s : Shape) : Fintype (Cols d s) :=
  Shape.rec (motive := fun s => Fintype (Cols d s)) (inferInstanceAs (Fintype Empty)) ‹_›
    (fun s t _ _ => inferInstanceAs (Fintype (Cols d s ⊕ Cols d t))) s

def bundle (d : Type) (s : Shape) : Cols d s ≃ s.pos × d :=
  Shape.rec (motive := fun s => Cols d s ≃ s.pos × d)
    (Equiv.emptyProd d).symm (Equiv.punitProd d).symm
    (fun _ _ x y => (Equiv.sumCongr x y).trans (Equiv.sumProdDistrib ..).symm) s

variable {d : Type}

def axis {s : Shape} (c : Param (Cols d s)) (a : s.pos) : Param d :=
  fun k => c ((bundle d s).symm (a,k))

abbrev Roll (d : Type) := Param (ℕ × d)

def localize {s : Shape} (i : s.pos → ℕ) (x : Roll d) : Param (Cols d s) :=
  x ∘ (Prod.map i id ∘ bundle d s)

omit [Division] [TorsionData] [TorsionLaws] in
lemma axis_localize (s : Shape) (i : s.pos → ℕ) (x : Roll d) (a) :
    axis (localize i x) a = fun k => x (i a,k) := by
  funext k
  simp [axis,localize]

omit [TorsionLaws] in
lemma uni_localize [Fintype d] {s : Shape} {i : s.pos → ℕ}
    (hi : Function.Injective i) {u : Ultrafilter (Roll d)} (h : Universal u) :
    Uni (u.map (localize i)) :=
  h _ ((hi.prodMap Function.injective_id).comp (bundle _ _).injective)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
