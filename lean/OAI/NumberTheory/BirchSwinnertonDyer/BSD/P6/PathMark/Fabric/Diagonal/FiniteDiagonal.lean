module
import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.FabricBasic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Unramified actions at a fiber
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

namespace Diagonal

variable {A B V : Type} [CommRing A] [CommRing B] [AddCommGroup V] [Module ℂ V]
variable (r : A →+* B) (w : A →+* ℂ) (T : B →+* Module.End ℂ V)

/-- No vertical derivations at any character in the fiber. -/
def Still (r : A →+* B) (w : A →+* ℂ) : Prop :=
  ∀ χ : B →+* ℂ, χ.comp r = w → ∀ d : B → ℂ, (∀ a b, d (a+b) = d a + d b) →
    (∀ a b, d (a*b) = χ a * d b + χ b * d a) → (∀ a, d (r a) = 0) → ∀ b, d b = 0

private def Stable (G : Submodule ℂ V) : Prop := ∀ b x, x ∈ G → T b x ∈ G

private def Eigen (b : B) (G : Submodule ℂ V) (c : ℂ) : Prop :=
  ∃ x ∈ G, x ≠ 0 ∧ T b x = c • x

private def δ (b : B) (c : ℂ) : Module.End ℂ V :=
  T b - c • LinearMap.id

variable [Module.Finite ℂ V] {G : Submodule ℂ V}

private theorem exists_eigen (h : Stable T G) [Nontrivial G] (b : B) : ∃ c, Eigen T b G c := by
  let f : Module.End ℂ G := (T b).restrict (fun _ hy => h b _ hy)
  obtain ⟨c,e⟩ := f.exists_eigenvalue
  obtain ⟨x,hx⟩ := e.exists_hasEigenvector
  exact ⟨c,x,x.property,fun k => hx.2 (Subtype.ext k),
    congrArg Subtype.val hx.apply_eq_smul⟩

private theorem proper (h : Stable T G) {b c} (k : Eigen T b G c) :
    G.map (δ T b c) < G ∧ Stable T (G.map (δ T b c)) := by
  have m x (hx : x ∈ G) : δ T b c x ∈ G :=
    G.sub_mem (h b _ hx) (G.smul_mem c hx)
  refine ⟨lt_of_le_not_ge (Submodule.map_le_iff_le_comap.mpr m) (fun hm => ?_), ?_⟩
  · let f : Module.End ℂ G := (δ T b c).restrict (fun {_} => m _)
    have s : Function.Surjective f := fun y =>
      have ⟨x,hx,e⟩ := hm y.property; ⟨⟨x,hx⟩,Subtype.ext e⟩
    obtain ⟨x,hx,ne,e⟩ := k
    have z : f ⟨x,hx⟩ = f 0 := by rw [map_zero]; exact Subtype.ext (sub_eq_zero.mpr e)
    exact ne (congrArg Subtype.val ((LinearMap.injective_iff_surjective.mpr s) z))
  · rintro a _ ⟨x,hx,rfl⟩
    refine ⟨_,h a _ hx,?_⟩
    simp only [δ,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul]
    rw [←Module.End.mul_apply,←map_mul,mul_comm,map_mul,Module.End.mul_apply]

private theorem spanAux (base : ∀ a x, T (r a) x = w a • x) (k : Still r w)
    (h : Stable T G) (M : Submodule ℂ V)
    (m : ∀ χ : B →+* ℂ, χ.comp r = w → ∀ x ∈ G, (∀ b, T b x = χ b • x) → x ∈ M) :
    G ≤ M := by
  induction G using WellFoundedLT.induction generalizing M with
  | ind G ih =>
  intro x hx
  by_contra hm
  have ne : x ≠ 0 := by rintro rfl; exact hm M.zero_mem
  have : Nontrivial G := ⟨⟨⟨x,hx⟩,0,fun e => ne (congrArg Subtype.val e)⟩⟩
  have small {b c} (e : Eigen T b G c) {y} (hy : y ∈ G) : δ T b c y ∈ M := by
    obtain ⟨l,s⟩ := proper T h e
    exact ih _ l s M (fun χ ek z hz => m χ ek z (l.le hz)) ⟨y,hy,rfl⟩
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ
    (show M.mkQ x ≠ 0 from mt (Submodule.Quotient.mk_eq_zero _).mp hm)
  let g := f.comp M.mkQ
  have gx : g x = 1 := hf
  have act {b c} (e : Eigen T b G c) {y} (hy : y ∈ G) : g (T b y) = c * g y := by
    have z : g (T b y - c • y) = 0 :=
      (congrArg f (show M.mkQ _ = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr (small e hy))).trans (map_zero f)
    rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at z
  let χ : B →+* ℂ := {
    toFun := fun b => g (T b x)
    map_zero' := by simp
    map_one' := by simp [gx]
    map_add' := by simp
    map_mul' := fun a b => by
      obtain ⟨c,e⟩ := exists_eigen T h a
      rw [map_mul,Module.End.mul_apply,act e (h b _ hx),act e hx,gx,mul_one]
  }
  have eq {b c} (e : Eigen T b G c) : χ b = c :=
    (act e hx).trans (by rw [gx,mul_one])
  have E b : Eigen T b G (χ b) := by
    obtain ⟨c,e⟩ := exists_eigen T h b
    rwa [eq e]
  have rχ : χ.comp r = w := RingHom.ext fun a => by
    change g (T (r a) x) = _
    rw [base,map_smul,gx,smul_eq_mul,mul_one]
  have sq a b : T a (T b x - χ b • x) = χ a • (T b x - χ b • x) := by
    obtain ⟨l,s⟩ := proper T h (E b)
    refine ih _ l s (LinearMap.eqLocus (T a) (χ a • LinearMap.id)) ?_ ⟨x,hx,rfl⟩
    intro i _ y hy hi
    by_cases n : y = 0
    · rw [n]; exact Submodule.zero_mem _
    rw [eq (b := a) ⟨y,l.le hy,n,hi a⟩]
    exact hi a
  apply hm
  refine m χ rχ x hx (fun c => sub_eq_zero.mp ?_)
  by_contra hn
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  refine hp (k χ rχ (fun b => p (T b x - χ b • x)) ?_ ?_ ?_ c)
  · intro a b
    rw [map_add,map_add,LinearMap.add_apply,add_smul,add_sub_add_comm,map_add]
  · intro a b
    have z := congrArg p (sq a b)
    rw [map_mul,map_mul,Module.End.mul_apply]
    simp only [map_sub,map_smul,smul_eq_mul] at z ⊢
    linear_combination z
  · intro a
    rw [base,show χ (r a) = w a from DFunLike.congr_fun rχ a,sub_self,map_zero]

variable {ι : Type} [Fintype ι] {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

omit [Fintype ι] [Module.Finite ℂ V] in
private theorem single_surj (e : ∀ i, V →ₗ[ℂ] W i) (sur : ∀ i, Function.Surjective (e i))
    (c : ι → B →+* ℂ) (ci : Function.Injective c)
    (h : ∀ i b v, e i (T b v) = c i b • e i v)
    (i) (y : W i) (s : Finset ι) (hi : i ∉ s) :
    ∃ v, e i v = y ∧ ∀ j ∈ s, e j v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv⟩ := sur i y
    exact ⟨v,hv,by simp⟩
  | @insert j s _ ih =>
    rw [Finset.mem_insert,not_or] at hi
    obtain ⟨v,rfl,hv⟩ := ih hi.2
    obtain ⟨b,n⟩ : ∃ b, c i b ≠ c j b := not_forall.mp fun he => hi.1 (ci (RingHom.ext he))
    refine ⟨(c i b - c j b)⁻¹ • (T b v - c j b • v), ?_, ?_⟩
    · rw [map_smul,map_sub,map_smul,h,←sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr n)]
    · intro l hl
      rw [map_smul,map_sub,map_smul,h]
      rcases Finset.mem_insert.mp hl with rfl|hl
      · simp
      · simp [hv _ hl]

/-- Splitting by specializations. -/
theorem bijective (base : ∀ a x, T (r a) x = w a • x) (k : Still r w)
    (e : ∀ i, V →ₗ[ℂ] W i) (sur : ∀ i, Function.Surjective (e i))
    (c : ι → B →+* ℂ) (ci : Function.Injective c)
    (h : ∀ i b v, e i (T b v) = c i b • e i v)
    (cover : ∀ χ : B →+* ℂ, χ.comp r = w → ∃ i, c i = χ)
    (lift : ∀ i (p : V →ₗ[ℂ] ℂ), (∀ b v, p (T b v) = c i b • p v) →
      ∃ g : W i →ₗ[ℂ] ℂ, p = g ∘ₗ e i) :
    Function.Bijective (LinearMap.pi e) := by
  classical
  constructor
  · let D : B →+* Module.End ℂ (Module.Dual ℂ V) := {
      toFun := fun b => (T b).dualMap
      map_add' := by intro a b; rw [map_add]; ext p x; exact map_add p _ _
      map_zero' := by rw [map_zero]; ext p x; exact map_zero p
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [mul_comm,map_mul]; rfl
    }
    have db a p : D (r a) p = w a • p := LinearMap.ext fun x => by
      change p (T (r a) x) = w a • p x
      rw [base,map_smul]
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    by_contra n
    obtain ⟨p,hp⟩ := Module.Projective.exists_dual_ne_zero ℂ n
    apply hp
    refine spanAux r w D db k (G := ⊤) (fun _ _ _ => trivial)
      (LinearMap.ker (Module.Dual.eval ℂ V v)) ?_ (show p ∈ (⊤ : Submodule ℂ _) from trivial)
    intro χ hw q _ hq
    obtain ⟨i,rfl⟩ := cover χ hw
    obtain ⟨g,rfl⟩ := lift i q (fun b => DFunLike.congr_fun (hq b))
    change g (e i v) = 0
    rw [show e i v = 0 from congrFun hv i,map_zero]
  · intro y
    choose v hv a using fun i => single_surj T e sur c ci h i (y i)
      (Finset.univ.erase i) (by simp)
    refine ⟨∑ i, v i,funext fun i => ?_⟩
    change e i _ = _
    rw [map_sum,Fintype.sum_eq_single i (fun j ne => a j i (by simp [Ne.symm ne])),hv]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Diagonal
