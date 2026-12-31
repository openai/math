module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Basin
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Square-zero thickening and ideal order
-/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

def Dual (T M : Type) := TrivSqZeroExt T M

namespace Dual

variable {T M : Type} [CommRing T] [AddCommGroup M] [Module T M]

open TrivSqZeroExt
local instance : Module Tᵐᵒᵖ M :=
  Module.compHom M (RingEquiv.toOpposite T).symm.toRingHom

local instance : IsCentralScalar T M := ⟨fun _ _ => rfl⟩

instance : CommRing (Dual T M) := inferInstanceAs (CommRing (TrivSqZeroExt T M))

def fst : Dual T M →+* T := (fstHom T T M).toRingHom

def snd : Dual T M →+ M := (sndHom T M).toAddMonoidHom

lemma snd_mul (x y : Dual T M) : snd (x*y) = fst x • snd y + fst y • snd x := rfl

def mk (x : T) (m : M) : Dual T M := (x,m)

lemma fst_mk (x : T) (m : M) : fst (mk x m) = x := rfl

lemma snd_mk (x : T) (m : M) : snd (mk x m) = m := rfl

def base : T →+* Dual T M := inlHom T M

lemma fst_base (x : T) : fst (base (M:=M) x) = x := rfl
lemma snd_base (x : T) : snd (base (M:=M) x) = 0 := rfl

lemma ext {x y : Dual T M} (h : fst x = fst y) (g : snd x = snd y) : x = y :=
  TrivSqZeroExt.ext h g

lemma nil (I : Ideal T) (n : ℕ) (hi : I^(n+1) = ⊥)
    (h : ∀ a ∈ I^n, ∀ m : M, a • m = 0) :
    (I.comap (fst (M:=M)))^(n+1) = ⊥ := by
  let J := I.comap (fst (M:=M))
  have aux (k : ℕ) (x) (_ : x ∈ J^k) :
      fst x ∈ I^k ∧ ∀ r, r+k=n+1 → ∀ a ∈ I^r, a • snd x = 0 := by
    induction k generalizing x with
    | zero =>
      refine ⟨by simp, fun r e a ha ↦ ?_⟩
      rw [show r=n+1 by omega,hi,Ideal.mem_bot] at ha
      rw [ha,zero_smul]
    | succ k ih =>
      rename_i hx
      rw [pow_succ] at hx
      change x ∈ (J^k : Ideal _) • J at hx
      induction hx using Submodule.smul_induction_on' with
      | add _ _ _ _ i j =>
        rw [map_add]
        exact ⟨Ideal.add_mem _ i.1 j.1,fun r e a ha ↦ by
          rw [map_add,smul_add,i.2 _ e _ ha,j.2 _ e _ ha,add_zero]⟩
      | smul y hy z hz =>
        obtain ⟨hy',sy⟩ := ih y hy
        change fst z ∈ I at hz
        rw [smul_eq_mul,map_mul,pow_succ]
        refine ⟨Ideal.mul_mem_mul hy' hz,fun r e a ha ↦ ?_⟩
        rw [snd_mul,smul_add,← mul_smul,← mul_smul,
          sy (r+1) (by omega) _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hz),add_zero]
        exact h _ (by rw [show n=r+k by omega,pow_add]; exact Ideal.mul_mem_mul ha hy') _
  refine le_bot_iff.mp ?_
  intro x hx
  obtain ⟨f,s⟩ := aux _ _ hx
  rw [hi,Ideal.mem_bot] at f
  rw [Ideal.mem_bot]
  exact ext (by rw [map_zero,f]) (by simpa using s 0 (zero_add _) 1 (by simp))

end Dual

namespace Basin
variable (P : Basin)

abbrev First := Dual P.T (P.bit 1)

def jet : P.T →+* P.First where
  toFun a := Dual.mk a ⟨P.slope (P.c a),slope_bit (P.c_bit _)⟩
  map_zero' := Dual.ext rfl (Subtype.ext (by simp [Dual.snd_mk]))
  map_one' := Dual.ext rfl (Subtype.ext (by
    show P.slope (P.c 1) = 0
    rw [← map_one P.f,slope_const]))
  map_add' a b := Dual.ext rfl (Subtype.ext (by simp [Dual.snd_mk]))
  map_mul' a b := Dual.ext rfl (Subtype.ext (by
    rw [Dual.snd_mul]
    show P.slope (P.c (a*b)) = P.c a * _ + P.c b * _
    rw [map_mul,slope_c_mul,add_comm,central P b]
    rfl))

lemma jet_const (b) : P.jet (P.f b) = Dual.base (P.f b) :=
  Dual.ext rfl (Subtype.ext (P.slope_const b))

lemma high_power (k : ℕ) (a) (h : a ∈ P.I^k) : P.c a ∈ P.high k := by
  induction k generalizing a with
  | zero => exact high_any _
  | succ k i =>
    rw [pow_succ] at h
    change a ∈ (P.I^k : Ideal _) • P.I at h
    induction h using Submodule.smul_induction_on' with
    | smul _ h _ g => rw [smul_eq_mul,map_mul]; exact high_mul (i _ h) (high_c g)
    | add _ _ _ _ i j => rw [map_add]; exact AddSubgroup.add_mem _ i j

lemma first_nil {k} (e : P.n = k+1) (h : P.I^(k+1) = ⊥) :
    (P.I.comap (Dual.fst (M:=P.bit 1)))^(k+1) = ⊥ :=
  Dual.nil _ _ h (fun _ ha m => Subtype.ext
    (high_zero (high_mul (P.high_power _ _ ha) (bit_high m.property)) e.le))

end Basin
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf

