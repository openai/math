module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Blocks

/-! Wires bundling and unbundling labels, and wires for compatible bands. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}

section
variable {X Y Z : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]


namespace Wire

def shear (f : Wire X Y) : Wire (Pair X Y) (Pair X Y) :=
  fst.pair (snd + f.comp fst)

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
@[simp] lemma shear_apply (f : Wire X Y) (i) (a) :
    f.shear i a = (a.1,a.2 + f i a.1) := rfl

omit [∀ i, Finite (X i)] [∀ i, Finite (Y i)] in
lemma bij_shear (e : Macro I) (f : Wire X Y) : e.Bij f.shear :=
  Eventually.of_forall fun i =>
    Function.bijective_iff_has_inverse.mpr
      ⟨shear (-f) i,fun _ => by simp, fun _ => by simp⟩

end Wire

namespace Obj

variable {x : e.Obj X} {y : e.Obj Y} {f : Wire X Y}

lemma Arrow.shear (h : x.Arrow f y) :
    (x.tensor y).Iso f.shear (x.tensor y) :=
  .of_arrow (Wire.bij_shear e f)
    ((arrow_fst ..).pair ((arrow_snd ..).add (h.comp (arrow_fst ..)))) le_rfl

lemma shear_iff :
    (x.tensor y).Iso f.shear (x.tensor y) ↔ x.Arrow f y :=
  ⟨fun h => ((arrow_snd ..).comp (h.arrow.comp (arrow_inl ..))).change (by simp),
   fun h => h.shear⟩

lemma Iso.conjugate (h : x.Iso f y) {p : Wire X X} {q : Wire Y Y} (bp : e.Bij p) (bq : e.Bij q)
    (c : e.Same (f.comp p) (q.comp f)) :
    x.Iso p x ↔ y.Iso q y := by
  have g : (x.out p).Iso f (y.out q) := h.out bp.surj bq.surj h.bij c.symm
  exact ⟨fun a => ⟨bq,(g.eq_iff h).mp a.eqn⟩,
    fun a => ⟨bp,(g.eq_iff h).mpr a.eqn⟩⟩

end Obj
end

variable {α β γ ι : Type}

namespace Strip

abbrev left (A : Strip I (α ⊕ β)) : Strip I α := fun i => A i ∘ Sum.inl
abbrev right (A : Strip I (α ⊕ β)) : Strip I β := fun i => A i ∘ Sum.inr
abbrev row (A : Strip I (ι × α)) (t : ι) : Strip I α := fun i => A i ∘ Prod.mk t

end Strip

namespace Wire

def bundle (A : Strip I (α ⊕ β)) : Wire (Pair A.left.L A.right.L) A.L :=
  fun i => (Labels.bundle (A i)).toAddMonoidHom

lemma bij_bundle (e : Macro I) (A : Strip I (α ⊕ β)) : e.Bij (bundle A) :=
  Eventually.of_forall fun i => (Labels.bundle (A i)).bijective

def batch (A : Strip I (ι × α)) : Wire (Stack (fun t => (A.row t).L)) A.L :=
  fun _ => ⟨⟨fun x p => x p.1 p.2,rfl⟩,fun _ _ => rfl⟩

@[simp] lemma batch_apply (A : Strip I (ι × α)) (i) (x) (p) :
    batch A i x p = x p.1 p.2 := rfl

lemma bij_batch (e : Macro I) (A : Strip I (ι × α)) : e.Bij (batch A) :=
  Eventually.of_forall fun _ => Function.bijective_iff_has_inverse.mpr
    ⟨fun y t a => y (t,a), fun _ => rfl, fun _ => rfl⟩

def relabel (σ : α ≃ β) (B : Strip I β) :
    Wire (Strip.L (fun i => B i ∘ σ)) B.L :=
  fun i => (Labels.relabel σ (B i)).toAddMonoidHom

lemma bij_relabel (e : Macro I) (σ : α ≃ β) (B : Strip I β) : e.Bij (relabel σ B) :=
  Eventually.of_forall fun i => (Labels.relabel σ (B i)).bijective

open Classical in
/-- Apply a family of matrices label-side. Zero on incompatible bands. -/
def run [Fintype α] (A : Strip I α) (B : Strip I β) (f : I → Matrix β α ℝ) :
    Wire A.L B.L :=
  fun i => if h : PassBands (f i) (A i) (B i) then h.map else 0

lemma run_eq [Fintype α] {A : Strip I α} {B : Strip I β} {f : I → Matrix β α ℝ}
    {i} (h : PassBands (f i) (A i) (B i)) (x) :
    run A B f i x = Labels.run (A i) (B i) (f i) x := by
  rw [run,_root_.dite_eq_left h]; rfl

lemma run_one [Fintype α] [DecidableEq α] (A : Strip I α) : run A A 1 = id _ := by
  refine ext fun i x => ?_
  rw [run_eq (h := PassBands.one (A i)),Pi.one_apply,Labels.run_one,Labels.extract_self,id_apply]

end Wire

/-- Compatibility for a family of rectangular matrices. -/
abbrev Passes (e : Macro I) (A : Strip I α) (B : Strip I β) (f : I → Matrix β α ℝ) :=
  ∀ᶠ i in e.filter, PassBands (f i) (A i) (B i)

/-- Invertible compatibility for a family of square matrices. -/
abbrev Carries [Fintype α] [DecidableEq α] (e : Macro I) (A B : Strip I α)
    (f : I → Matrix α α ℝ) :=
  ∀ᶠ i in e.filter, FitsBands (f i) (A i) (B i)

namespace Passes

variable {A : Strip I α} {B : Strip I β} {C : Strip I γ}
variable {f : I → Matrix β α ℝ} {g : I → Matrix γ β ℝ}

lemma mul [Fintype β] (hg : e.Passes B C g) (hf : e.Passes A B f) :
    e.Passes A C (fun i => g i * f i) :=
  (hg.and hf).mono fun _ hi => hi.1.mul hi.2

lemma run_mul [Fintype α] [Fintype β] (hg : e.Passes B C g) (hf : e.Passes A B f) :
    e.Same (Wire.run A C (fun i => g i * f i)) ((Wire.run B C g).comp (Wire.run A B f)) := by
  filter_upwards [hg,hf,hg.mul hf] with i g' f' gf
  apply AddMonoidHom.ext
  intro x
  rw [Wire.comp_apply,Wire.run_eq gf,Wire.run_eq g',Wire.run_eq f',
    Labels.run_mul g'.high f'.low]

lemma run_eq [Fintype α] (hf : e.Passes A B f) :
    ∀ᶠ i in e.filter, ∀ x, Wire.run A B f i x = Labels.run (A i) (B i) (f i) x :=
  hf.mono fun _ hi => Wire.run_eq hi

lemma one [DecidableEq α] (A : Strip I α) : e.Passes A A 1 :=
  Eventually.of_forall fun _ => PassBands.one _

end Passes

namespace Carries

variable [Fintype α] [DecidableEq α] {A B : Strip I α} {f : I → Matrix α α ℝ}

lemma passes (hf : e.Carries A B f) : e.Passes A B f := hf.mono fun _ hi => hi.pass

lemma bij (hf : e.Carries A B f) : e.Bij (Wire.run A B f) := by
  filter_upwards [hf] with i hi
  rw [Wire.run,_root_.dite_eq_left hi.pass]
  exact hi.map.bijective

lemma inv (hf : e.Carries A B f) : e.Carries B A (fun i => (f i)⁻¹) :=
  hf.mono fun _ hi => hi.inv

end Carries

section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {A : Strip I (α ⊕ β)} {f : I → Matrix β α ℝ}

lemma Passes.shear (h : e.Passes A.left A.right f) :
    e.Carries A A (fun i => shearMatrix (f i)) :=
  h.mono fun _ hi => FitsBands.shear hi

lemma Passes.shear_comm (h : e.Passes A.left A.right f) :
    e.Same ((Wire.bundle A).comp (Wire.run A.left A.right f).shear)
      ((Wire.run A A (fun i => shearMatrix (f i))).comp (Wire.bundle A)) := by
  filter_upwards [h.run_eq,h.shear.passes.run_eq] with i hi hs
  apply AddMonoidHom.ext
  intro x
  rw [Wire.comp_apply,Wire.shear_apply,hi,Wire.comp_apply,hs]
  exact (Labels.run_shear (A i) (f i) x).symm

lemma Passes.arrow_iff (h : e.Passes A.left A.right f) {x : e.Obj A.left.L}
    {y : e.Obj A.right.L} {z : e.Obj A.L} (b : (x.tensor y).Iso (Wire.bundle A) z) :
    x.Arrow (Wire.run A.left A.right f) y ↔
      z.Iso (Wire.run A A (fun i => shearMatrix (f i))) z := by
  rw [← Obj.shear_iff]
  exact b.conjugate (Wire.bij_shear ..) h.shear.bij h.shear_comm

end
end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
