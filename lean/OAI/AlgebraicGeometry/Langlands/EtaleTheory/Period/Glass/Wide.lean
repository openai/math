module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Echo
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Split
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic

/-! Cohomology with large coefficients. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open CategoryTheory Tower

namespace Glass

variable (p : ℕ) (A : Type) [CommRing A]

abbrev box (n : ℕ) := Ab.ul (Glass p A n)

def tick (n) : box p A (n+1) →+* box p A n :=
  (step p A n).ulift

@[instance_reducible]
def tall : Tower p where
  obj := box p A
  step n := (tick p A n).toAddMonoidHom
  killed _ x := ULift.ext _ _ (killed _ _ _ x.down)

def color (n) (s : A) : Ab.residue (p^(n+1)) →+ box p A n :=
  Ab.residueLift (M := box p A n) (ULift.up (mk p A n s)) ((tall p A).killed n _)

lemma color_one (n) (s : A) : color p A n s 1 = ULift.up (mk p A n s) :=
  Ab.residueLift_one ..

def brush (s : A) : (scalar p).Hom (tall p A) where
  app n := color p A n s
  comm n := by
    intro x
    suffices (tick p A n).toAddMonoidHom.comp (color p A (n+1) s) =
        (color p A n s).comp (scalarStep p n).toAddMonoidHom from DFunLike.congr_fun this x
    refine Ab.residue_ext ?_
    rw [AddMonoidHom.comp_apply, color_one, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      RingHom.toAddMonoidHom_eq_coe]
    change tick _ _ _ _ = color _ _ _ _ (scalarStep _ _ _)
    rw [map_one, color_one]
    exact ULift.ext _ _ (step_mk ..)

lemma color_int (n) (s : A) (z : ℤ) :
    color p A n s z = z • (ULift.up (mk p A n s) : box p A n) :=
  Ab.residueLift_int ..

lemma color_mul (n) (s t : A) (x y) :
    color p A n (s*t) (x*y) = color p A n s x * color p A n t y := by
  obtain ⟨x,rfl⟩ := Ab.residue_int_surjective _ x
  obtain ⟨y,rfl⟩ := Ab.residue_int_surjective _ y
  rw [← Int.cast_mul, color_int, color_int, color_int, zsmul_eq_mul,
    zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, map_mul]
  exact mul_mul_mul_comm (_ : box p A n) _ (ULift.up _) (ULift.up _)

def product : (tall p A).Pair (tall p A) (tall p A) where
  app n := @AddMonoidHom.mul (box p A n) _
  comm n := map_mul (tick p A n)

variable (S : Site) (X : Spc)

abbrev wide (i) := (Adic.const S X (tall p A)).H i

def paint (i) (s : A) : (RAdic.co S p X i).Hom (wide p A S X i) :=
  (Adic.constMap S X (brush p A s)).H i

def blend {i j k : ℕ} (e : i+j=k) : (wide p A S X i).Pair (wide p A S X j) (wide p A S X k) :=
  (Adic.constPair S X (product p A)).cup e

lemma blend_app {i j k : ℕ} (e : i+j=k) (n) :
    (blend p A S X e).app n = chord S X (@AddMonoidHom.mul (box p A n) _) e := rfl

lemma paint_app (i n) (s : A) :
    (paint p A S X i s).app n = echo S X i (color p A n s) := rfl

lemma paint_mul {i j k : ℕ} (e : i+j=k) (s t : A) :
    (RAdic.intCup S p X e).Comm (blend p A S X e)
      (paint p A S X i s) (paint p A S X j t) (paint p A S X k (s*t)) := by
  have h : (Adic.unitMul p S X).Comm (Adic.constPair S X (product p A))
      (Adic.constMap S X (brush p A s))
      (Adic.constMap S X (brush p A t))
      (Adic.constMap S X (brush p A (s*t))) :=
    fun n _ => color_mul p A n s t
  exact h.cup e

variable [Fact p.Prime]

abbrev pure (i) (s : A) : (RAdic.co S p X i).lim → (wide p A S X i).lim :=
  (paint p A S X i s).lim

namespace Palette

variable {p A} (c : Palette p A)

def look (j : c.I) (n : ℕ) : box p A n →+ Ab.residue (p^(n+1)) :=
  AddMonoidHom.mk' (fun x => ULift.up (c.pr j n x.down))
    (fun _ _ => ULift.ext _ _ (map_add ..))

def spect (j : c.I) : (tall p A).Hom (scalar p) where
  app := c.look j
  comm n x := ULift.ext _ _ (c.pr_step n j (Z.step p n) x.down).symm

variable (i : ℕ)

def sep (j : c.I) : (wide p A S X i).Hom (RAdic.co S p X i) :=
  (Adic.constMap S X (c.spect j)).H i

omit [Fact p.Prime] in
lemma sep_app (j : c.I) (n) : (c.sep S X i j).app n = echo S X i (c.look j n) := rfl

private lemma stretch (a : ℤ_[p]) (n)
    (f : Ab.residue (p^(n+1)) →+ Ab.residue (p^(n+1)))
    (h : f 1 = (scal p a).val n) (x : (RAdic.co S p X i).lim) :
    echo S X i f (x.val n) = (a • x).val n := by
  obtain ⟨z,hz⟩ := Ab.residue_int_surjective _ (f 1)
  have ef : f = z • AddMonoidHom.id _ :=
    Ab.residue_ext (by rw [AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      zsmul_eq_mul, mul_one, hz])
  have ev : (scal p a).val n = (z • scalarOne p).val n := by
    rw [← h, lim.zsmul_val]
    exact DFunLike.congr_fun ef 1
  have eqn : (Tower.element x).lim (scal p a) = a • x := by
    change (Tower.element x).lim (a • scalarOne p) = _
    rw [map_smul, element_lim]
  rw [ef, map_zsmul, AddMonoidHom.smul_apply, echo_id, ← eqn, Hom.lim_val, ev,
    ← Hom.lim_val, map_zsmul, element_lim, lim.zsmul_val]

lemma sep_paint (j : c.I) (s : A) (x) :
    (c.sep S X i j).lim (pure p A S X i s x) = c.dot j s • x := by
  refine lim.ext' fun n => ?_
  rw [pure, Hom.lim_val, Hom.lim_val, sep_app, paint_app, echo_echo]
  apply stretch
  rw [AddMonoidHom.comp_apply, color_one, c.tape_val]
  rfl

def undo (n) (j : c.I) : Ab.residue (p^(n+1)) →+ box p A n :=
  AddMonoidHom.mk' (fun x => ULift.up (x.down • c.b n j))
    (fun _ _ => ULift.ext _ _ (add_smul ..))

omit [Fact p.Prime] in
lemma small (n) (x : box p A n) :
    ∃ t : Finset c.I, (∀ j, j ∉ t → c.look j n x = 0) ∧
      ∑ j ∈ t, c.undo n j (c.look j n x) = x := by
  let z := (c.b n).repr x.down
  refine ⟨z.support, fun j hj => ULift.ext _ _ (Finsupp.notMem_support_iff.mp hj), ?_⟩
  apply (AddEquiv.ulift (α := Glass p A n)).injective
  rw [map_sum]
  exact (c.b n).linearCombination_repr _

omit [Fact p.Prime] in
lemma split (h : LeanEcho S X) (n) (x : (wide p A S X i).obj n) :
    (Function.support (fun j => (c.sep S X i j).app n x)).Finite ∧
      ((∀ j, (c.sep S X i j).app n x = 0) → x = 0) := by
  simp_rw [sep_app]
  exact h.split (fun j => c.look j n) (c.undo n) (c.small n) x

def window (c : Palette p A) (h : LeanEcho S X) :
    Window (pure p A S X i) where
  c := c
  read j := (c.sep S X i j).lim.toAddMonoidHom
  read_write := c.sep_paint S X i
  finite x n := (c.split S X i h n (x.val n)).1
  ext {x y} e := by
    refine lim.ext' fun n => sub_eq_zero.mp ((c.split S X i h n _).2 fun j => ?_)
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun z => z.val n) (e j)

end Palette
end Glass
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
