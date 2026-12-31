module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Columns.Amplification
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!

# Clearing denominators for additive maps and actions

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
namespace Resonance
open Function

/-- Power of the natural number p, acting additively. -/
def shift (p n : ℕ) (X : Type) [AddCommGroup X] : X →+ X where
  toFun x := p^n • x
  map_zero' := smul_zero _
  map_add' := smul_add _

lemma shift_apply (p n) {X : Type} [AddCommGroup X] (x : X) :
    shift p n X x = p^n • x := rfl

def Free (p : ℕ) (X : Type) [AddCommGroup X] :=
  ∀ n, Bijective (shift p n X)

def Dense (p : ℕ) {A X : Type} [AddCommGroup A] [AddCommGroup X] (f : A →+ X) :=
  ∀ x : X, ∃ (n : ℕ) (a : A), f a = shift p n X x

variable {p : ℕ} {A X Y : Type} [AddCommGroup A] [AddCommGroup X] [AddCommGroup Y]
  {f : A →+ X} {n : ℕ}

theorem ext (hx : Dense p f) (hy : Free p Y)
    (g h : X →+ Y) (e : ∀ a, g (f a) = h (f a)) : g = h := by
  ext x
  obtain ⟨n,a,ha⟩ := hx x
  apply (hy n).1
  simpa [shift_apply,ha] using e a

private lemma mono (x : X) (a : A) (ha : f a = shift p n X x) {m} (hle : n ≤ m) :
    f (shift p (m - n) A a) = shift p m X x := by
  rw [shift_apply,map_nsmul,ha,shift_apply,← mul_smul,← pow_add,Nat.sub_add_cancel hle]
  rfl

theorem common (hx : Dense p f) {I : Type} [Fintype I] (x : I → X) :
    ∃ (n : ℕ) (a : I → A), ∀ i : I, f (a i) = shift p n X (x i) := by
  choose n a ha using fun i => hx (x i)
  exact ⟨Finset.univ.sup n,_,fun i => mono _ _ (ha i) (Finset.le_sup (Finset.mem_univ i))⟩

theorem lift (hx : Dense p f) (hf : Injective f) (hy : Free p Y)
    (g : A →+ Y) : ∃ h : X →+ Y, ∀ a, h (f a) = g a := by
  choose n a ha using (show Dense p f from hx)
  choose y hy₀ using fun x => (hy (n x)).2 (g (a x))
  have agree (x) (m) (b) (hb : f b = shift p m X x) :
      shift p m Y (y x) = g b := by
    have : p^m • a x = p^n x • b := hf (by
      rw [map_nsmul,map_nsmul,ha,hb,shift_apply,shift_apply,smul_comm])
    apply (hy (n x)).1
    rw [shift_apply,shift_apply,smul_comm,← shift_apply _ (n x),hy₀,← map_nsmul,this,
        map_nsmul,shift_apply]
  have e (b) : y (f b) = g b := by
    simpa [shift_apply] using agree _ 0 b (by simp [shift_apply])
  refine ⟨⟨⟨y,by simpa using e 0⟩, ?_⟩, e⟩
  intro x z
  obtain ⟨m,b,hb⟩ := common hx (fun i : Bool => if i then x else z)
  change y (x+z) = y x + y z
  apply (hy m).1
  rw [map_add,agree x m _ (hb true),agree z m _ (hb false),← map_add]
  exact agree _ _ _ (by simp [hb])

variable {R W : Type} [Ring R] [Module R Y] [AddCommGroup W] [Module R W]

theorem free_linearMap (hy : Free p Y) : Free p (W →ₗ[R] Y) := by
  intro m
  let e : Y →ₗ[R] Y :=
    { shift p m Y with
      map_smul' := fun r x => smul_comm (p^m : ℕ) r x }
  let e := LinearEquiv.ofBijective e (hy m)
  constructor
  · intro f g h
    ext x
    exact e.injective (DFunLike.congr_fun h x)
  · intro f
    exact ⟨e.symm.toLinearMap ∘ₗ f,LinearMap.ext fun x => e.apply_symm_apply (f x)⟩

variable (p) [Fact p.Prime]

abbrev unit : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom


theorem dense_unit : Dense p (unit p).toAddMonoidHom := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0,0, by simp [hx]⟩
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hp) (Padic.norm_p_lt_one (p := p))
  refine ⟨n, ⟨shift p n _ x, ?_⟩, rfl⟩
  rw [shift_apply,nsmul_eq_mul,Nat.cast_pow,norm_mul,norm_pow]
  exact ((lt_div_iff₀ hp).mp hn).le

theorem lift_action {S : Type} [Ring S] (hs : Free p S) (f : ℤ_[p] →+* S) :
    ∃ g : ℚ_[p] →+* S, ∀ a, g (unit p a) = f a := by
  obtain ⟨g, hg⟩ := lift (dense_unit p) Subtype.val_injective hs f.toAddMonoidHom
  change ∀ a, g (unit p a) = f a at hg
  refine ⟨{g with
    map_one' := by simpa using hg 1
    map_mul' := ?_}, hg⟩
  intro x y
  obtain ⟨m,a,ha⟩ := dense_unit p x
  obtain ⟨n,b,hb⟩ := dense_unit p y
  change unit p _ = _ at ha hb
  change g (x*y) = g x * g y
  apply (hs (m+n)).1
  have e {S : Type} [Ring S] (A B : S) :
      p^(m+n) • (A*B) = (p^m • A) * (p^n • B) := by
    rw [pow_add,mul_smul,smul_mul_assoc,mul_smul_comm]
  rw [shift_apply,shift_apply,e (g x),← map_nsmul,← map_nsmul,← map_nsmul,e]
  rw [shift_apply] at ha hb
  rw [←ha,←hb,←map_mul,hg,hg,hg,map_mul]

end Resonance
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
