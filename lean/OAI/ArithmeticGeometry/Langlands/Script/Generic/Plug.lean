module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Rep
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Substitution

/-!
# Evaluate an arrow family at an operator-valued seat
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED
open scoped Ac Scalar

variable {C : Ac.{0}} [Scalar C] {X Y Z : C}
variable {R : Type} [CommRing R] [Algebra K0 R]
variable [Division] [TorsionData] {d : Type} [Fintype d]
open Torsion

variable (r : Rep R Y) (x : Seat d R) (W : Width d)

private def evalBlade :
    (Param d → K0) →ₗ[K0] Mor X Y →ₗ[K0] Mor X Y where
  toFun f := {
    toFun a := a ≫ₐ r (x.read W f)
    map_add' _ _ := Mor.add_seq ..
    map_smul' _ _ := Scalar.smul_seq ..
  }
  map_add' _ _ := LinearMap.ext fun _ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, Mor.seq_add, LinearMap.add_apply]
  map_smul' _ _ := LinearMap.ext fun _ => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, Scalar.seq_smul, RingHom.id_apply,
      LinearMap.smul_apply]

@[no_expose] def plug : (Param d → Mor X Y) →ₗ[K0] Mor X Y :=
  substitute (evalBlade r x W)

theorem plug_blade (f) (a : Mor X Y) :
    plug r x W (blade f a) = a ≫ₐ r (x.read W f) :=
  substitute_blade (evalBlade r x W) f a

theorem plug_sum {K : Type*} [Fintype K] (f : K → Param d → K0) (a : K → Mor X Y) :
    plug r x W (fun p => ∑ k, f k p • a k) =
      ∑ k, a k ≫ₐ r (x.read W (f k)) := by
  rw [show (fun p => ∑ k, f k p • a k) = ∑ k, blade (f k) (a k) from
    by funext; rw [Finset.sum_apply]; rfl]
  simp only [map_sum, plug_blade]

variable {V : Submodule K0 (Param d → K0)} {p : Param d → Mor X Y}

theorem plug_interp (hp : Based V p) (P : Puncture V) :
    plug r x W p = ∑ i, p i.val ≫ₐ r (x.read W (P.L i).val) :=
  (substitute_sum (evalBlade r x W) hp P).symm

omit [Division] [TorsionData] [Fintype d] in
theorem Based.display (hp : Based V p) :
    ∃ (K : Type) (_ : Fintype K) (f : K → Param d → K0) (c : K → Param d),
      (∀ k, f k ∈ V) ∧ p = (fun t => ∑ k, f k t • p (c k)) := by
  obtain ⟨V',hV',_,hp'⟩ := hp.small
  obtain ⟨P,_⟩ := Puncture.select (V := V') (fun _ => True)
    (fun _ _ h => funext fun x => h x trivial)
  exact ⟨_, inferInstance, (fun i => (P.L i).val), Subtype.val,
    fun i => hV' (P.L i).property, funext fun _ => (hp'.interpolate P _).symm⟩

variable {W} {U : Width d} (s : Rep R Z)

def Seat.Multiplier (W U : Width d) (u : Rˣ) : Prop :=
  ∀ f ∈ gamma W, ∀ g ∈ gamma U,
    x.read (W+U) (f*g) = ↑u * (x.read W f * x.read U g)

theorem plug_seq {u : Rˣ} (hu : x.Multiplier W U u)
    (hp : Based (gamma W) p)
    {q : Param d → Mor Y Z} (hq : Based (gamma U) q) (over : ∀ t, r.Over s (q t)) :
    plug s x (W+U) (fun t => p t ≫ₐ q t) =
      plug r x W p ≫ₐ plug s x U q ≫ₐ s u := by
  obtain ⟨K,_,f,c,hf,ef⟩ := hp.display
  obtain ⟨J,_,g,t,hg,eg⟩ := hq.display
  rw [ef, eg, plug_sum, plug_sum]
  have h (a) :
      (∑ k, f k a • p (c k)) ≫ₐ ∑ j, g j a • q (t j) =
        ∑ z : K × J, (f z.1 * g z.2) a • (p (c z.1) ≫ₐ q (t z.2)) := by
    rw [Mor.sum_seq]
    simp only [Scalar.smul_seq]
    simp only [Mor.seq_sum, Finset.smul_sum, Scalar.seq_smul,
      Fintype.sum_prod_type, Pi.mul_apply, mul_smul]
  rw [funext h, plug_sum, Fintype.sum_prod_type, Mor.sum_seq, Mor.sum_seq]
  simp only [Mor.seq_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Mor.seq_assoc]
  rw [hu _ (hf k) _ (hg j), ← Mor.seq_assoc (r _), over, Mor.seq_assoc,
    Rep.seq, Rep.seq, mul_comm (u:R), mul_assoc]

theorem plug_relation {I : Type} [Fintype I] (hw : W.Nonneg) (hu : U.Nonneg)
    {p : I → Param d → Mor X Y} (hp : ∀ i, Based (gamma W) (p i))
    {q : I → Param d → Mor Y Z} (hq : ∀ i, Based (gamma U) (q i))
    (over : ∀ i t, r.Over s (q i t)) (h : ∀ t, ∑ i, p i t ≫ₐ q i t = 0) :
    ∑ i, plug r x W (p i) ≫ₐ plug s x U (q i) = 0 := by
  obtain ⟨u,hu⟩ := x.mul _ _ hw hu
  refine s.cancel_unit u _ ?_
  simp only [Mor.sum_seq, Mor.seq_assoc, ← plug_seq r x s hu (hp _) (hq _) (over _),
    ← map_sum]
  exact (congrArg _ (show ∑ i, (fun t => p i t ≫ₐ q i t) = 0 by
    funext t; rw [Finset.sum_apply, h]; rfl)).trans (map_zero _)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
