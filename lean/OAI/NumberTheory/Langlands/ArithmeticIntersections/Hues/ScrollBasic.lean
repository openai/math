module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Scroll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Plain

import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-!
# Basic nibs and realization as plain presentations
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Digit Mist Filter BLine Study TensorProduct
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable [IsAlgClosed (Tilt p (Cp p))]
variable {V : Set (BLine (Tilt p (Cp p)))}
variable {D : Type} [AddCommGroup D]

lemma paint_stain (t : Paint V) : (line K).WRegOn V (fun z => stain _ z t) := by
  intro n
  simp only [stain_coeff]
  exact (t.coeff n).val.property

lemma paint_soak {M : Type} [AddCommGroup M] [Module A M] (x : Paint V ⊗[A] M) :
    (line K).MRegOn V (fun z => soak (stain _ z) x) := by
  induction x with
  | add _ _ i j =>
    simp only [map_add]
    exact i.add j
  | tmul =>
    simp only [soak_tmul]
    exact MRegOn.atom (paint_stain _) _

lemma Scroll.Writes.plain [ShellAPI] [Finite D] [PPower p D]
    {c : Scroll V D} {U : K → DShell p D} {w : ℝ}
    (h : c.Writes U w) (hw : 0 ≤ w) :
    Plain (line K) V U w .left := by
  have hb : BDepth (-w) w (fun u => (c.nib u).box) (-logP p) 0 :=
    fun _ hu => Rack.box_between _ _ (fun i => (abs_le.mp (h.bound _ hu i)).1)
      (fun i => (abs_le.mp (h.bound _ hu i)).2)
  have hb' : Cubed (fun u => (c.nib u).box) w :=
    ⟨ShellFacts.step (h.step.map Nib.box) (fun _ hu => (hb hu).isLat), hb⟩
  have hm : Painted (line K) V (fun u => (c.nib u).evalM) := by
    refine .of_cols (h.step.map Nib.evalM) (fun _ _ x => ?_)
    simp only [Nib.evalM, DA.extend_ι]
    exact paint_soak ((c.nib _).col x)
  have hx : Cubed (fun _ => std p (DA p D)) w :=
    ⟨isShellOn_std, fun _ _ => between_std (neg_nonpos.mpr hw) hw⟩
  exact .rows hx hb' hm h.shape

namespace Nib

open ArithmeticGeometry.Langlands

variable {R : Rack p} (a : Nib V D R)

def modBox : DA p R.label →ₗ[A] a.Target :=
  (a.box.comap (inc p _)).mkQ

/-- Row tests specialized at z. -/
def feel (z : K) : D →+ a.Target :=
  (soak (stain _ z)).toAddMonoidHom.comp a.etch

lemma feel_eq (z : K) (x : D) :
    a.feel z x = a.modBox (a.evalCol z x) :=
  soak_natural (stain _ z) a.modBox (a.col x)

lemma cut_ker (z : K) :
    a.cut z = (LinearMap.ker (DA.extend p (a.feel z))).map (inc p _) := by
  have e : DA.extend p (a.feel z) = a.modBox.comp (a.evalM z) := by
    apply DA.ext
    intro x
    rw [DA.extend_ι, LinearMap.comp_apply, evalM, DA.extend_ι, feel_eq]
  rw [e]
  have h x : x ∈ LinearMap.ker (a.modBox.comp (a.evalM z)) ↔
      locMap (a.evalM z) (inc p _ x) ∈ a.box := by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, locMap_inc]
    exact Submodule.Quotient.mk_eq_zero _
  apply le_antisymm
  · rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,(h x).mpr hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩, (h x).mp hx⟩

lemma bounded : ∃ n r, BoxBound p a.Target n r := by
  obtain ⟨l,hl⟩ := (Set.finite_range a.depth).bddBelow
  obtain ⟨u,hu⟩ := (Set.finite_range a.depth).bddAbove
  obtain ⟨r,hr⟩ := exists_lt_depth p (max u 0)
  obtain ⟨n,hn⟩ := PPower.exists_kill (p:=p) (D:=DA p R.label)
  have hbox : Between l u a.box :=
    Rack.box_between _ _ (fun i => hl (Set.mem_range_self i)) (fun i => hu (Set.mem_range_self i))
  have h0 : 0 ≤ r := by
    have : 0 < (r : ℝ) := pos_of_mul_pos_left
      ((le_max_right _ _).trans_lt hr) (logP_pos p).le
    exact_mod_cast this.le
  have hs : Function.Surjective a.modBox :=
    Submodule.mkQ_surjective _
  refine ⟨n,r,⟨fun x => ?_, fun x => ?_⟩⟩ <;> obtain ⟨y,rfl⟩ := hs x
  · rw [← map_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hn, map_zero]
  · rw [← map_smul]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [Submodule.mem_comap, map_smul, ← qmul_of_nonneg h0]
    exact hbox.1 (qshift_le_shift ((le_max_left _ _).trans hr.le)
      ⟨_,⟨_,rfl⟩,rfl⟩)

end Nib
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues
