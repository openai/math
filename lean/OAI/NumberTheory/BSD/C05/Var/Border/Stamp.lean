module
public import OAI.NumberTheory.BSD.C05.Var.Term
import OAI.NumberTheory.BSD.C05.Var.Basic
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.CutPi

/-!
# Cut algebra of the injection

A map out of multiple copies. Push a cut on A to B, measure overlap
of a target cut with the range, project preimages of that cut back to A.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Stamp

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {C : Stage} {ι : Type} [Fintype ι]

section
variable {A B : C.Obj} (m : C.pi (fun _ : ι => A) ⟶ₒ B)

/-- Push ι copies of a cut. -/
def push (U : A.Cut) : B.Cut :=
  m.map (Cut.pi fun _ => U)

/-- Length on the image. -/
def overlap (V : B.Cut) : ℝ :=
  len (m.range ⊓ V)

/-- Project preimage to each component and take the sum. -/
def pull (V : B.Cut) : A.Cut :=
  Finset.univ.sup fun i : ι => (eval _ i).map (m.comap V)

theorem push_top : push m ⊤ = m.range := by simp [push]

variable {U : A.Cut} {V : B.Cut}

theorem push_le [DecidableEq ι] (h : ∀ i, (m ∘ₒ single _ i).map U ≤ V) :
    push m U ≤ V := by
  rw [push, m.gc, Cut.pi_le]
  intro i
  rw [← m.gc, ← Hom.comp_map]
  exact h i

theorem len_push (h : Function.Injective m) (U : A.Cut) :
    len (push m U) = Fintype.card ι * len U := by
  rw [push, Hom.len_map_of_injective h, Cut.len_pi]
  simp

theorem overlap_top (h : Function.Injective m) :
    overlap m ⊤ = Fintype.card ι * len (⊤ : A.Cut) := by
  rw [overlap, inf_top_eq, ← push_top, len_push m h]

theorem le_overlap (h : Function.Injective m) (k : push m U ≤ V) :
    Fintype.card ι * len U ≤ overlap m V := by
  rw [← len_push m h]
  exact len_mono (le_inf (m.map_le_range _) k)

theorem overlap_le (V : B.Cut) :
    overlap m V ≤ Fintype.card ι * len (pull m V) := by
  have h : m.comap V ≤ Cut.pi (fun _ => pull m V) :=
    Cut.le_pi.mpr (fun i => Finset.le_sup (f := fun i => (eval _ i).map (m.comap V))
      (Finset.mem_univ i))
  rw [overlap, ← m.map_comap]
  exact (m.len_map_le _).trans (by simpa [Cut.len_pi] using len_mono h)

theorem pull_eq [Nonempty ι] (h : Function.Injective m) (he : push m U = m.range ⊓ V) :
    pull m V = U := by
  rw [push, ← m.map_comap] at he
  apply_fun m.comap at he
  simp only [Hom.comap_map_of_injective h] at he
  simp [pull, ← he, Finset.sup_const Finset.univ_nonempty]

variable [C.Tensor] [DecidableEq ι] {Z R S : C.Obj}
    (ea : (Z ⊗ₒ R) ⟶ₒ A) (eb : (Z ⊗ₒ S) ⟶ₒ B)

/-- Exact preimage for a split cut. -/
theorem pull_split [Nonempty ι] [C.TensorFlat]
    (h : Function.Injective m)
    (ha : Function.Surjective ea) (hb : Function.Injective eb)
    (T : Z.Cut)
    (hua : ea.map (R.tensRight.cut T) = U) (hvb : eb.map (S.tensRight.cut T) = V)
    (maps : ∀ i, ∃ d : R ⟶ₒ S, eb ∘ₒ Z.id ⊗ₕ d = (m ∘ₒ single _ i) ∘ₒ ea) :
    pull m V = U := by
  choose d hd using maps
  let K := Finset.univ.sup (fun i => (d i).range)
  have map (T' : Z.Cut) : push m (ea.map (R.tensRight.cut T')) = eb.map (T' ⊗ₛ K) := by
    apply eq_of_forall_ge_iff
    intro Y
    rw [push, m.gc, Cut.pi_le, eb.gc, Cut.tens_finset_sup, Finset.sup_le_iff]
    simp only [Finset.mem_univ, forall_const]
    refine forall_congr' fun i => ?_
    rw [← m.gc, ← Hom.comp_map, ← Hom.comp_map, ← hd, Hom.comp_map, eb.gc,
      tensRight_cut, Hom.map_tens, Hom.map_top, Hom.id_map]
  have mt := map ⊤
  rw [AddFun.cut_top, Hom.map_top, Hom.range_eq_top.mpr ha, push_top] at mt
  apply pull_eq m h
  rw [← hua, map, mt, ← hvb, tensRight_cut, inf_comm, ← eb.map_inf_comap,
    Hom.comap_map_of_injective hb, ← Cut.tens_eq_inf]

end

open Term
variable {M : MarkAlg} [C.Tensor] {W : Ground M C} {X Y : Bundle W}
    {s : Scope} {f : (Bundle.pi (fun _ : ι => X)).Map Y}

theorem pp_push (hf : Arrow s f) {U : X.Cut} (hu : PP s U) :
    PP s (X := Y) (fun w => push (f w) (U w)) :=
  (PP.pi (fun _ : ι => hu)).map hf

theorem pp_pull (hf : Arrow s f) (hx : X.Good s) {V : Y.Cut} (hv : PP s V) :
    PP s (X := X) (fun w => pull (f w) (V w)) := by
  let U (i : ι) := (Bundle.eval (fun _ => X) i).map (f.comap V)
  have he (w) : (Finset.univ.sup U) w = pull (f w) (V w) := by
    rw [Finset.sup_apply]
    rfl
  rw [← funext he]
  exact PP.finset_sup hx (fun i _ => (hv.comap hf).map (Arrow.eval (fun _ => hx) i))

end OAI.NumberTheory.BSD.C05.Stamp
