module

public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.BiproConcrete

/-! # Unit pencils for commutative actions -/

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {B : Type} [CommRing B]
  {C : Ac.{0}} [Abel C] {X : C}

lemma jointMono_primitive (f : B →+* Mor X X)
    {ι : Type*} [Fintype ι] (u : ι → B)
    (hu : Ideal.span (Set.range u) = ⊤) : JointMono (fun i => f (u i)) := by
  intro x hx
  have hi : (1 : B) ∈ Ideal.span (Set.range u) := by rw [hu]; trivial
  obtain ⟨v,hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hi
  have e : (∑ i, f (u i) ≫ₐ f (v i)) = aid X := by
    have := congrArg f hv
    simp only [map_one, map_sum, map_mul] at this
    exact this
  rw [← Mor.aid_apply x, ← e]
  simp [hx]

variable {k : Type} [Field k] [Algebra k B]

public lemma cocountable_primitive [Measured C] [HaveDiffuse] (f : B →+* Mor X X)
    (n : ℕ) (u : Fin n → B) (hu : Ideal.span (Set.range u) = ⊤) :
    {c : k | ¬ IsUnit (f (∑ i, c ^ i.val • u i))}.Countable := by
  let t (a) := f (algebraMap k B a)
  have hd (a b) (hne : a ≠ b) : (t a - t b).Monic := by
    have h : IsUnit (t a - t b) := by
      unfold t
      rw [← map_sub, ← map_sub]
      exact ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map _).map _
    exact ((Mor.isUnit_iff _).mp h).monic
  have c (x y) : Commute (f x) (f y) := (Commute.all _ _).map _
  simpa only [t, Algebra.smul_def,map_sum,map_pow,map_mul] using
    pencil_cocountable _ (jointMono_primitive f u hu)
      (fun _ _ => c ..) t hd (fun _ _ => c ..) (fun _ _ => c ..)

namespace ArithmeticIntersections.Arith

open FundamentalCurve

public lemma end_primitive [HaveDiffuse] {R : Arith} {s : k →+* R.k} {Y : R.G}
    (f : B →ₐ[k] R.End s Y)
    (n : ℕ) (u : Fin n → B) (hu : Ideal.span (Set.range u) = ⊤) :
    {c : k | ¬ IsUnit (f (∑ i, c ^ i.val • u i))}.Countable :=
  cocountable_primitive (KEnd.hom.toRingHom.comp f.toRingHom) n u hu

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
