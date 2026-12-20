module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Link
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Tensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Theorem

/-!
# The detector over the corner tensor algebra
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress
open Detection PiTensorProduct
open scoped TensorProduct

variable {C R I : Type} [CommRing C] [Algebra k C] [CommRing R] [Algebra k R] {q : ℕ}
variable (D : Test C q) (v : Vault k C R I)

local notation "A" => (⨂[k] _ : Pos q, R)
local notation "Z" => D.Col → A
local notation "Out" => D.Row → A

def uses : Tag → Bool
  | .full | .V => false
  | .H | .Hplus => true

def mask (t : Tag) : R := if uses t then v.e else 1

def pale (t : Tag) : Submodule k R :=
  (v.vac.space t).comap v.chart.toLinearMap

def dark : Tag → Submodule k R
  | .H => v.N
  | .Hplus => v.Nplus
  | t => pale v t

def rooms (s : Tag → Submodule k R) : Submodule k Z :=
  Submodule.pi Set.univ (fun j => box (fun i => s (D.tag j i)))

def X := rooms D (dark v)
def Y := rooms D (pale v)

def selector : Z →ₗ[k] Z :=
  LinearMap.mulLeft k (fun j => ⨂ₜ[k] i, mask v (D.tag j i))


lemma selector_apply (x j) :
    selector D v x j = (⨂ₜ[k] i, mask v (D.tag j i)) * x j := rfl

lemma selector_inj [Fintype I] {n} (g : v.Good n) :
    ∀ x ∈ X D v, selector D v x = 0 → x = 0 := by
  intro x hx zero
  funext j
  apply box_inj _ _ _ (hx j (Set.mem_univ _)) (congrFun zero j)
  intro i
  cases D.tag j i with
  | H => exact g.inj
  | Hplus => exact g.injPlus
  | _ => intro y _ hy; simpa using (show 1 * y = 0 from hy)

def delta' : Z →ₗ[A] Out :=
  LinearMap.pi fun r => ∑ j, ∑ t,
    (⨂ₜ[k] i, v.act (D.coeff r j t i)) • LinearMap.proj j

def delta := (delta' D v).restrictScalars k

lemma delta_smul (a : A) (x) : delta D v (a • x) = a • delta D v x :=
  map_smul (delta' D v) a x

lemma delta_single [DecidableEq D.Col] (j x r) :
    delta D v (Pi.single j (tprod k x)) r =
      ∑ t, ⨂ₜ[k] i, v.act (D.coeff r j t i) * x i := by
  simp only [delta,LinearMap.restrictScalars_apply,delta',LinearMap.pi_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same,tprod_mul_tprod]; rfl
  · intro l _ ne; simp [ne]
  · simp


def dim := finrank k ((Y D v).map (delta D v))

abbrev Cutter := cuts A Z (delta D v) (X D v) (Y D v) (selector D v) (dim D v)

lemma cutter [FiniteDimensional k R] [IsAlgClosed k] : Nonempty (Cutter D v) :=
  cut _ _ _ _ _ _ rfl

lemma vacuum [FiniteDimensional k R] [Fintype I] {n} (g : v.Good n) :
    D.rank (fun _ => v.vac) ≤ dim D v := by
  classical
  let f : Out →ₗ[k] (D.Row → (⨂[k] _ : Pos q, I → C)) :=
    post (map fun _ => v.chart.toLinearMap)
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le f _)
  rw [Test.output,Submodule.span_le]
  rintro _ ⟨j,x,hx,rfl⟩
  let y i := v.chart.symm (x i)
  have mem : Pi.single j (tprod k y) ∈ Y D v := by
    intro l _
    by_cases e : l = j
    · subst l; rw [Pi.single_eq_same]
      apply box_mem
      intro i
      change v.chart (v.chart.symm _) ∈ v.vac.space (D.tag j i)
      simpa using hx i
    · rw [Pi.single_eq_of_ne e]; exact Submodule.zero_mem _
  refine ⟨_, ⟨_,mem,rfl⟩, ?_⟩
  funext r
  simp only [f,post_apply,delta_single,map_sum,map_tprod,
    LinearEquiv.coe_coe,g.chart,y,LinearEquiv.apply_symm_apply]
  rfl

variable {B : Type} [Fintype B] [DecidableEq B]
local notation "Reg" => Pos q → B
variable (T : Pos q → Matrix B B R)

def path (t : Tag) (L : Matrix B B R) : Matrix B B R :=
  if uses t then L else 1

variable (k)

def current (a b : Reg) : Z :=
  fun j => ⨂ₜ[k] i, path (D.tag j i) (T i) (a i) (b i)

def passage : (Reg → Z) →ₗ[k] (Reg → Z) :=
  block (fun a b => LinearMap.mulLeft k (current k D T a b))

omit [CommRing C] [Algebra k C] in
lemma passage_apply (x a) :
    passage k D T x a = ∑ b, current k D T a b * x b := block_apply ..

variable {k}

def action (c : Cutter D v) := c.op (passage k D T)

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
