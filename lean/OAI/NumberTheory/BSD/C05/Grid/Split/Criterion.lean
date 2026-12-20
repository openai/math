module

public import OAI.NumberTheory.BSD.Cat.Arrow.Rank
import OAI.NumberTheory.BSD.Cat.Exact

public import OAI.NumberTheory.BSD.C05.Grid.Abel.API
public import OAI.NumberTheory.BSD.C05.Grid.Raise.Transport
public import OAI.NumberTheory.BSD.C05.Grid.Sect.DTest
public import OAI.NumberTheory.BSD.C05.Grid.Sect.Limit
public import OAI.NumberTheory.BSD.C05.Grid.Split.Bi

/-!
# Consequences of grid criterion

* Basic range calculus.
* One-point test for properties of morphisms of grids.
* Applying finite tests to one side of a bigrid.
* Taking a limit of grids. In particular the row grid
  obtained by taking sections on the right side of a bigrid.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.C05

set_option maxSynthPendingDepth 2

variable {C : Stage}

/-! ## Basic range calculus -/

namespace Rep.Hom

variable {Q : Shape} {D E F : Rep Q C}

def toRange (φ : D ⟶ᵣ E) : D ⟶ᵣ φ.range.sub :=
  φ.restrict _ le_rfl

theorem toRange_surjective (φ : D ⟶ᵣ E) : φ.toRange.Surjective :=
  fun i => (φ.app i).toRange_surjective

theorem incl_toRange (φ : D ⟶ᵣ E) : φ.range.incl.comp φ.toRange = φ := rfl

theorem lexact_ker (φ : D ⟶ᵣ E) : φ.ker.incl.LExact φ :=
  fun i => Obj.Hom.lexact_ker (φ.app i)

theorem LExact.short_toRange {φ : D ⟶ᵣ E} {ψ : E ⟶ᵣ F}
    (h : φ.LExact ψ) : φ.Short ψ.toRange :=
  fun i => ⟨(h i).1, (h i).2.trans (ψ.app i).ker_toRange.symm, ψ.toRange_surjective i⟩

theorem Injective.short_range {φ : D ⟶ᵣ E} (h : φ.Injective) :
    φ.Short φ.range.proj :=
  fun i => ⟨h i, (φ.range.app i).ker_proj.symm, φ.range.proj_surjective i⟩

/-- Iso onto range. -/
def Injective.isoToRange {φ : D ⟶ᵣ E} (h : φ.Injective) :
    D ≅ᵣ φ.range.sub :=
  φ.toRange.iso fun i =>
    ⟨Injective.of_comp (φ := φ.toRange) (ψ := φ.range.incl) h i, φ.toRange_surjective i⟩

theorem exists_factor_of_zero {φ : E ⟶ᵣ F} (i : φ.Injective) (g : D ⟶ᵣ F)
    (h : φ.range.proj.comp g = 0) :
    ∃ f : D ⟶ᵣ E, φ.comp f = g := by
  have hl : g.range ≤ φ.range := by
    rw [← φ.range.ker_proj]
    intro j
    exact Obj.Hom.range_le_ker.mpr (congrArg (fun f => Hom.app f j) h)
  let e := i.isoToRange
  refine ⟨e.symm.hom.comp (g.restrict _ hl), ?_⟩
  calc
    _ = φ.range.incl.comp ((e.hom.comp e.symm.hom).comp (g.restrict _ hl)) := rfl
    _ = _ := by rw [e.hom_symm_comp]; rfl

end Rep.Hom

variable {M : MarkAlg} {ι κ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
variable {k : C.Scalars Kalg} {m n : ℝ}
variable [C.Strict] [GridMassAPI]

/-! ## One-point tests -/

namespace Rep.Grid

variable {d e : GDiag M ι C} (hd : d.Grid k m) (he : e.Grid k n)
include hd he

theorem ker (φ : d ⟶ᵣ e) : ∃ r, φ.ker.sub.Grid k r :=
  of_lexact φ.lexact_ker hd he

theorem range (φ : d ⟶ᵣ e) : ∃ r, φ.range.sub.Grid k r :=
  let ⟨_, hk⟩ := ker hd he φ
  ⟨_, of_short hk hd φ.lexact_ker.short_toRange⟩

theorem rank (φ : d ⟶ᵣ e) :
    ∃ r, ∀ i, (φ.app i).rk = r * i.face.val.cap i.width := by
  obtain ⟨r,hr⟩ := range hd he φ
  exact ⟨r, fun i => (φ.app i).range.vol_sub.symm.trans (hr.vol i.face i.width)⟩

variable {i : FVtx ι DFace.Tiny} (hi : i.face.val.cap i.width ≠ 0)
include hi

theorem rank_at (φ : d ⟶ᵣ e) (r : ℝ)
    (h : (φ.app i).rk = r * i.face.val.cap i.width) (j) :
    (φ.app j).rk = r * j.face.val.cap j.width := by
  obtain ⟨s, hs⟩ := rank hd he φ
  have e : r = s := mul_right_cancel₀ hi (h.symm.trans (hs i))
  rw [e, hs]

variable {φ ψ : d ⟶ᵣ e}

theorem zero_at (h : φ.app i = 0) : φ = 0 := by
  refine Hom.ext_app fun j => Obj.Hom.rk_eq_zero.mp ?_
  rw [rank_at hd he hi φ 0 (by rw [h, Obj.Hom.rk_zero, zero_mul]), zero_mul]

theorem eq_at (h : φ.app i = ψ.app i) : φ = ψ :=
  sub_eq_zero.mp (zero_at hd he hi (φ := φ - ψ)
    (by rw [Hom.sub_app, h, sub_self]))

theorem injective_at (h : Function.Injective (φ.app i)) : φ.Injective :=
  fun j => Obj.Hom.rk_eq_src.mp ((rank_at hd he hi φ m
    ((Obj.Hom.rk_of_injective h).trans (hd.vol ..)) j).trans (hd.vol ..).symm)

theorem surjective_at (h : Function.Surjective (φ.app i)) : φ.Surjective :=
  fun j => Obj.Hom.rk_eq_tgt.mp ((rank_at hd he hi φ n
    ((Obj.Hom.rk_of_surjective h).trans (he.vol ..)) j).trans (he.vol ..).symm)

theorem bijective_at (h : Function.Bijective (φ.app i)) : φ.Bijective :=
  fun j => ⟨injective_at hd he hi h.1 j, surjective_at hd he hi h.2 j⟩

/-- To match two morphisms of grids, one of them injective, via an
isomorphism of their sources it suffices to match at one point. -/
theorem iso_at {t : GDiag M ι C} {s : ℝ} (ht : t.Grid k s)
    {j : e ⟶ᵣ t} (hj : j.Injective) (f : d ⟶ᵣ t)
    (u : d.obj i ≅ₒ e.obj i) (hu : j.app i ∘ₒ u.hom = f.app i) :
    ∃ v : d ≅ᵣ e, j.comp v.hom = f ∧ (v.app i).hom = u.hom := by
  have hq := of_short he ht hj.short_range
  have z : j.range.proj.comp f = 0 := by
    apply zero_at hd hq hi
    have zj := hj.short_range.rexact.left.comp_zero
    rw [Hom.comp_app, ← hu, ← Obj.Hom.assoc, ← Hom.comp_app, zj, Hom.zero_app]
    rfl
  obtain ⟨g, hg⟩ := Hom.exists_factor_of_zero hj f z
  have h : g.app i = u.hom := Obj.Hom.ext fun x => hj i
    (DFunLike.congr_fun ((congrArg (fun a => Hom.app a i) hg).trans hu.symm) x)
  exact ⟨g.iso (bijective_at hd he hi (h ▸ u.bijective)), hg, h⟩

end Rep.Grid

/-! ## Finite tests in right direction -/

namespace BiRep

variable (B : BiG M ι κ C)

/-- Equation of the finite test, as a map of left diagrams. -/
def equation (t : DTest κ) (V : DWidth κ) :
    Rep.pi (fun c => B.left ⟨t.src c,V⟩) ⟶ᵣ Rep.pi (fun r => B.left ⟨t.tgt r,V⟩) where
  app i := t.eqn (B.right i) V
  naturality a h := (t.comm_eqn (.ofHom (B.map a h) V)).symm

variable {B}

/-- The volume of the test on the right is proportional to capacity
on the left (thus, taking a point on the left and dividing by
capacity, independent of that point and left width). -/
theorem Grid.test (h : B.Grid k m) (t : DTest κ) (V : DWidth κ) :
    ∃ r : ℝ, ∀ p U, t.vol (B.right ⟨p,U⟩) V = r * p.val.cap U := by
  let := Fintype.ofFinite t.Col
  let := Fintype.ofFinite t.Row
  obtain ⟨r, hr⟩ := Rep.Grid.ker
    (Rep.Grid.pi (fun c => h.left (t.src c) V))
    (Rep.Grid.pi (fun i => h.left (t.tgt i) V)) (B.equation t V)
  exact ⟨r, hr.vol⟩

end BiRep

/-! ## Limits -/

namespace Rep

/-- A limit of grids is a grid if one leg is pointwise mono. -/
theorem IsLim.grid {J : Type} [Preorder J]
    {Y : J → GDiag M ι C} {X : GDiag M ι C} {μ : J → ℝ}
    {r : ∀ {i j}, i ≤ j → Y i ⟶ᵣ Y j} {p : ∀ j, X ⟶ᵣ Y j}
    (l : IsLim r p) (h : ∀ j, (Y j).Grid k (μ j))
    {i} (hi : (p i).Injective) :
    ∃ s, X.Grid k s := by
  have ht : X.Tight := fun f g _ _ hf W he =>
    l.bijective_res _ W fun j => (h j).tight f g hf W he
  have hr := Reg.of_limit l (fun j => (h j).toReg)
  exact hr.exists_mass ht (μ i) fun f W =>
    (Obj.Hom.vol_le_of_injective (hi ⟨f,W⟩)).trans_eq ((h i).vol f W)

end Rep

namespace BiRep

variable {B : BiG M ι κ C} (H : B.Ready)

omit [C.Strict] [GridMassAPI] in
theorem Ready.isLim (V : DWidth κ) :
    Rep.IsLim
      (fun {q q' : (⊥ : DFace κ).PCOver} h =>
        B.resR (show q.val ≤ q'.val from h) V)
      (fun q => H.eval q.val V) :=
  fun i => (H i).isLim ⊥ V

/-- Row grid criterion. The injectivity hypothesis will be used at
a large point. -/
theorem Ready.exists_mass (hg : B.Grid k m)
    {V : DWidth κ} {q : PCFace κ} (hi : (H.eval q V).Injective) :
    ∃ s, (H.row V).Grid k s :=
  (H.isLim V).grid (fun x => hg.left x.val V) (i := ⟨q,bot_le⟩) hi

end BiRep
end OAI.NumberTheory.BSD.C05
