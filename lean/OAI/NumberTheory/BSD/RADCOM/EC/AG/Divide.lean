module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Atlas
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Grid
import OAI.NumberTheory.BSD.RADCOM.EC.AG.CommonGen
import OAI.NumberTheory.BSD.RADCOM.EC.AG.Affine

/-!
# Division by Cartier sections

Elementary `H⁰` exactness at the first two terms for restriction to a
Cartier divisor, independent of higher cohomology.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A : Type} [CommRing A] {X : Space A} {L M : Line X} {s t : X.Fn}
variable {m : Type} [Fintype m] [DecidableEq m]
  {V : Bundle X m} {b : Matrix m Unit X.Fn}

private def total (V : Bundle X m) : Space A where
  pts R := X R × Matrix m Unit R
  map g x :=
    let z := fun i => (x i).1
    (X.map g z, V.act ⟨g,z⟩ * g.mat (fun i => (x i).2))
  map_proj R i x := Prod.ext (map_proj ..) (by
    dsimp
    have := V.proj R i (fun i => (x i).1)
    rw [this, Matrix.one_mul]
    rfl)
  map_thenMap f g x := Prod.ext (map_thenMap ..) (by
    dsimp
    rw [V.comp, Matrix.mul_assoc, g.mat_mul]
    rfl)

private def divRel (hs : s ∈ L.sects) (hb : b ∈ (V.twist L).sects) :
    (X.prod (total V)).Sub where
  mem p := p.1 = p.2.1 ∧ s p.1 • p.2.2 = b.map (Fn.eval p.1)
  map_mem := by
    intro ι R S g p h
    let x := fun i => (p i).1
    let y := fun i => (p i).2.2
    have e : x = fun i => (p i).2.1 := funext fun i => (h i).1
    refine ⟨congrArg _ e, ?_⟩
    change s (X.map g x) • (V.act ⟨g,_⟩ * g.mat y) = b.map (Fn.eval (X.map g x))
    have hh : b.map (Fn.eval (X.map g x)) =
        (V.twist L).act ⟨g,x⟩ * g.mat (fun i => s (x i) • y i) := by
      have eq : (fun i => s (x i) • y i) = (fun i => b.map (Fn.eval (x i))) :=
        funext fun i => (h i).2
      rw [eq]
      exact Bundle.mem_sects.mp hb ⟨g,x⟩
    rw [hh, ← e, g.mat_smul, Bundle.twist_act, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Line.mem_sects_grid.mp hs]

private theorem exists_at (hs : s ∈ L.sects) (hb : b ∈ V.sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0)
    {R} (x : X R) :
    ∃ y : Matrix m Unit R, s x • y = b.map (Fn.eval x) := by
  have h (S : LR A) (f : R →ₐ[A] S) (hf : f (s x) = 0) :
      (b.map (Fn.eval x)).map f = 0 := by
    have e := hz (X.mapOne f x) (by rw [L.map_sect_one hs, hf, mul_zero])
    rw [V.map_sect_one hb] at e
    replace e := congrArg ((↑(V.unit (.one f x)).unit⁻¹ : Matrix m m S) * ·) e
    rwa [← Matrix.mul_assoc, (V.unit _).val_inv_mul, Matrix.one_mul,
      Matrix.mul_zero] at e
  have hd (i j) : s x ∣ b i j x := by
    let I := Ideal.span {s x}
    refine Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem (I := I)).mp ?_)
    apply Spec.coord_injective A _
    refine Fn.ext _ _ fun {S} y => ?_
    rw [Spec.coord_apply, Spec.coord_apply, map_zero]
    let f : R →ₐ[A] S := y.comp (Ideal.Quotient.mkₐ A I)
    have hf : f (s x) = 0 := by
      change y (Ideal.Quotient.mk I (s x)) = _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
    exact Matrix.ext_iff.mpr (h S f hf) i j
  choose y hy using hd
  exact ⟨Matrix.of y, Matrix.ext fun i j => (hy i j).symm⟩

public section

namespace Space.Cartier

theorem divide_twist [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (hb : b ∈ (V.twist L).sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0) :
    ∃ a ∈ V.sects, s • a = b := by
  have he : ∀ R (x : X R), ∃ y, divRel hs hb (x,y) := by
    intro R x
    obtain ⟨y,e⟩ := exists_at hs hb hz x
    exact ⟨(x,y),rfl,e⟩
  obtain ⟨f,hf⟩ := hc.solve hs (divRel hs hb) he (by
    intro R x y z hr hy hz
    refine Prod.ext (hy.1.symm.trans hz.1) (Matrix.ext fun i j => hr.1 ?_)
    exact Matrix.ext_iff.mpr (hy.2.trans hz.2.symm) i j)
  refine ⟨Mat.fn (fun x => (f x).2), Bundle.mem_sects.mpr ?_, ?_⟩
  · rintro S ⟨g,x⟩
    change (f (X.map g x)).2 = V.act ⟨g,x⟩ * g.mat (fun i => (f (x i)).2)
    rw [f.natural]
    have e : V.act ⟨g,x⟩ = V.act ⟨g,fun i => (f (x i)).1⟩ :=
      congrArg (fun z => V.act ⟨g,z⟩) (funext fun _ => (hf _ _).1)
    rw [e]
    rfl
  · exact Mat.fn_ext fun x => (hf _ x).2

theorem divide_sect [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (hb : b ∈ V.sects)
    (hz : ∀ {R} (x : X R), s x = 0 → b.map (Fn.eval x) = 0) :
    ∃ a ∈ (V.twist (-L)).sects, s • a = b :=
  hc.divide_twist hs (by rw [Bundle.twist_twist, neg_add_cancel, Bundle.twist_zero]; exact hb) hz

theorem cancel_sect (hc : X.Cartier s) (hb : b ∈ V.sects)
    (h : s • b = 0) : b = 0 := by
  apply Mat.fn_ext
  intro R x
  obtain ⟨S,y,f,_,rfl,hr⟩ := hc x
  have hz : b.map (Fn.eval y) = 0 := by
    ext i j
    apply hr.1
    simp only [Matrix.zero_apply, mul_zero]
    exact congrArg (fun u : X.Fn => u y) (Matrix.ext_iff.mpr h i j)
  rw [V.map_sect_one hb, hz, Mat.map_zero, Matrix.mul_zero, Mat.map_zero]

theorem divide_line [X.Admissible] (hc : X.Cartier s) (hs : s ∈ L.sects)
    (ht : t ∈ M.sects) (hz : ∀ {R} (x : X R), s x = 0 → t x = 0) :
    ∃ u ∈ (M - L).sects, s * u = t := by
  have hb : Matrix.of (fun _ _ => t) ∈ M.bundle.sects :=
    (M.mem_bundle_sects).mpr ht
  obtain ⟨a,ha,e⟩ := hc.divide_sect hs hb (fun x h => Matrix.ext fun _ _ => hz x h)
  rw [Line.twist_bundle, add_comm, ← sub_eq_add_neg, Line.mem_bundle_sects] at ha
  exact ⟨_,ha,Matrix.ext_iff.mpr e () ()⟩

theorem cancel_line (hc : X.Cartier s) (ht : t ∈ M.sects)
    (h : s * t = 0) : t = 0 := by
  have hb : Matrix.of (fun _ _ => t) ∈ M.bundle.sects :=
    (M.mem_bundle_sects).mpr ht
  exact Matrix.ext_iff.mpr (hc.cancel_sect hb (Matrix.ext fun _ _ => h)) () ()

end Space.Cartier

end
end OAI.NumberTheory.BSD.RADCOM.AG
