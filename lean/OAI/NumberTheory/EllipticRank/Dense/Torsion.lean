module
public import OAI.NumberTheory.RankCircuits.HX.Quotient
public import OAI.NumberTheory.EllipticRank.HX.Matrix
public import OAI.NumberTheory.EllipticRank.HX.Scalar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense
namespace Runner
variable {n : ℕˢ}

def num (n : ℕˢ) (hn : G.Mod n) : G.Integer :=
  ⟨n, by change G.Mod (↑(↑n : ℤˢ)); simpa⟩

@[legal] lemma legal_num : Legal (@num G) := by unfold num; legal

lemma val_lt (i : HFin n) : hval i < n := by standardize; exact i.isLt
lemma mod_val (i : HFin n) (hn : G.Mod n) : G.Mod (hval i) := by
  have h : (hval i : ℝˢ) < n := by exact_mod_cast val_lt i
  trop only [h,hn]

end Runner

scoped instance : SMul G.Integer (X.El s) := ⟨fun a x => Hom.scalar X a x⟩
scoped instance : SMul G.Integer (X ⟶ₕ Y) := ⟨fun a f => (Hom.scalar Y a).comp f⟩

lemma smul_el (a : G.Integer) (x : X.El s) : a • x = Hom.scalar X a x := rfl

@[simp] lemma smul_apply (a : G.Integer) (f : X ⟶ₕ Y) (x : X.El s) :
    (a • f) x = a • f x := Hom.comp_apply ..

@[simp] lemma map_smul (a : G.Integer) (f : X ⟶ₕ Y) (x : X.El s) :
    f (a • x) = a • f x := f.scalar_natural_apply ..

scoped instance : Module G.Integer (X.El s) where
  one_smul := by simp [smul_el]
  mul_smul := by simp [smul_el]
  smul_zero := by simp [smul_el]
  smul_add := by simp [smul_el]
  add_smul := by simp [smul_el]
  zero_smul := by simp [smul_el]

scoped instance : Module G.Integer (X ⟶ₕ Y) where
  one_smul f := by ext; simp
  mul_smul a b f := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a f g := by ext; simp [smul_add]
  add_smul a b f := by ext; simp [add_smul]
  zero_smul f := by ext; simp

@[legal] lemma legal_hsmul : Legal (fun X Y : C.Obj =>
    (· • · : G.Integer → (X ⟶ₕ Y) → (X ⟶ₕ Y))) := by
  change Legal (fun _ _ a f => Hom.comp (Hom.scalar _ a) f)
  legal

@[legal] lemma legal_esmul : Legal (fun X : C.Obj =>
    (· • · : G.Integer → X.El s → X.El s)) := by
  change Legal (fun (X : C.Obj) a (x : X.El s) => Hom.scalar X a x)
  legal

@[simp] lemma fst_smul (a : G.Integer) (x : (X ×ₕ Y).El s) :
    (a • x).fst = a • x.fst := by rw [← Hom.fst_apply,Dense.map_smul,Hom.fst_apply]

@[simp] lemma snd_smul (a : G.Integer) (x : (X ×ₕ Y).El s) :
    (a • x).snd = a • x.snd := by rw [← Hom.snd_apply,Dense.map_smul,Hom.snd_apply]

@[simp] lemma eval_smul {W : I → C.Obj} (a : G.Integer) (x : (Obj.pi W).El s) (i : I) :
    (a • x).eval i = a • x.eval i := map_smul ..

@[simp] lemma entry_smul {W : I → C.Obj} {Z : J → C.Obj} (a : G.Integer)
    (f : Obj.pi Z ⟶ₕ Obj.pi W) (i j) :
    (a • f).entry i j = a • f.entry i j := by ext; simp [Hom.entry_apply]

lemma smul_mem (a : G.Integer) {x : X.El s} {U : X.Sub} (h : x ∈ₕ U) :
    a • x ∈ₕ U := by
  rw [← U.proj_eq_zero, map_smul, U.proj_eq_zero.mpr h, smul_zero]

/-- No torsion for nonzero small integers (so they act invertibly). -/
class Flat (X : C.Obj) : Prop where
  inj {a : G.Integer} (h : a ≠ 0) : (Hom.scalar X a).Injective

namespace Flat
variable [Flat X]

lemma smul_inj {a : G.Integer} (h : a ≠ 0) {x y : X.El s} (e : a • x = a • y) :
    x = y := inj h e

lemma unsmul {a : G.Integer} (h : a ≠ 0) (x : X.El s) : ∃ y, a • y = x :=
  ((inj h).bijective le_rfl).2 x

instance [Flat Y] : Flat (X ×ₕ Y) where
  inj {a} h := by
    rw [Hom.injective_iff_top]
    intro x y he
    change a • x = a • y at he
    ext
    · exact smul_inj h (by simpa using congrArg El.fst he)
    · exact smul_inj h (by simpa using congrArg El.snd he)

instance : Flat (X.pow I) where
  inj {a} h := by
    rw [Hom.injective_iff_top]
    intro x y he
    change a • x = a • y at he
    ext i
    exact smul_inj h (by simpa using congrArg (·.eval i) he)

instance (U : X.Sub) : Flat U.obj where
  inj {a} h _ _ _ he := U.inc_injective (smul_inj h (by rw [← map_smul, ← map_smul]; exact congrArg _ he))

instance (U : X.Sub) : Flat U.quo where
  inj {a} h := by
    suffices hh : (Hom.scalar U.quo a).Surjective from (hh.bijective le_rfl).1
    intro s x
    obtain ⟨x,rfl⟩ := U.proj_surjective x
    obtain ⟨y,rfl⟩ := unsmul h x
    exact ⟨_,(map_smul ..).symm⟩

lemma unsmul_mem {a : G.Integer} (h : a ≠ 0) {x : X.El s} {U : X.Sub} (hx : a • x ∈ₕ U) :
    x ∈ₕ U := by
  rw [← U.proj_eq_zero] at hx ⊢
  exact smul_inj h (by rw [← map_smul,hx,smul_zero])

end Flat
end Dense
end OAI.NumberTheory.RankCircuits.HX
