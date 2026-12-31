module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Ports
public import OAI.ArithmeticGeometry.Langlands.PClosure

/-!
# Integral packing

Given matrices integral in the product of completions, we can pack them
over the p-adic integers using the doubled integral basis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Ports

open Matrix Module NumberField

variable (p : ℕ) [Fact p.Prime]

def into : ℤ_[p] →+* QpBar p :=
  (algebraMap ℚ_[p] (QpBar p)).comp (algebraMap _ _)

theorem isometry_into : Isometry (into p) :=
  (isometry_algebraMap ℚ_[p] (QpBar p)).comp
    (show Isometry (algebraMap ℤ_[p] ℚ_[p]) from fun _ _ => rfl)

variable {p} {E S D : Type} [Field E] [NumberField E] [DecidableEq (Color E)]
  [Fintype S]

theorem continuous_left (b : Basis (Color E) (QpBar p) (S → QpBar p)) :
    Continuous (Algebra.leftMulMatrix b) := by
  classical
  let f := Algebra.leftMulMatrix b
  have e : ⇑f = fun x => ∑ s, x s • f (Pi.single s 1) := by
    funext x
    simp only [← map_smul, ← map_sum]
    congr 1
    ext s
    simp [Pi.single_apply]
  rw [e]
  fun_prop

private theorem left_integral (σ : S → E →+* QpBar p)
    (b : Basis (Color E) (QpBar p) (S → QpBar p)) (hb : Captures b σ)
    {y : S → QpBar p}
    (hy : y ∈ closure (Set.range (fun (x : 𝓞 E) s => σ s x))) (i j) :
    (Algebra.leftMulMatrix b) y i j ∈ Set.range (into p) := by
  refine closure_minimal ?_ ((isometry_into p).isClosedEmbedding.isClosed_range.preimage
    ((continuous_left b).matrix_elem i j)) hy
  rintro _ ⟨x,rfl⟩
  rw [Set.mem_preimage, hb, map_apply]
  exact ⟨_,map_intCast _ _⟩

variable [Fintype D] [DecidableEq D]

theorem p_pack (σ : S → E →+* QpBar p)
    (b : Basis (Color E) (QpBar p) (S → QpBar p)) (hb : Captures b σ)
    (A : S → AbsGal ℚ →* Matrix D D (QpBar p))
    (hc : ∀ s, Continuous (A s))
    (hi : ∀ g i j, (fun s => A s g i j) ∈
      closure (Set.range (fun (x : 𝓞 E) s => σ s x))) :
    ∃ P : AbsGal ℚ →* Matrix (D × Color E) (D × Color E) ℤ_[p], Continuous P ∧
      ∀ g, (P g).map (into p) = Pack.mat b (fun s => A s g) := by
  let M (g : AbsGal ℚ) := Pack.mat b (fun s => A s g)
  choose f hf using show ∀ g i j, ∃ x, into p x = M g i j from
    fun g i j => left_integral σ b hb (hi g i.1 j.1) i.2 j.2
  let F g := of (f g)
  have e g : (F g).map (into p) = M g := by ext; exact hf _ _ _
  have one : F 1 = 1 := by
    apply map_injective (isometry_into p).injective
    dsimp only
    rw [e]
    simp only [M, map_one]
    rw [Matrix.map_one, show (fun _ : S => (1 : Matrix D D (QpBar p))) = 1 from rfl, Pack.mat_one]
    · exact map_zero _
    · exact map_one _
  have mul g k : F (g*k) = F g * F k := by
    apply map_injective (isometry_into p).injective
    dsimp only
    rw [Matrix.map_mul, e, e, e]
    simp only [M, map_mul, ← Pack.mat_mul]
    rfl
  refine ⟨{ toFun := F, map_one' := one, map_mul' := mul }, ?_, e⟩
  apply continuous_matrix
  intro i j
  apply (isometry_into p).isEmbedding.continuous_iff.mpr
  change Continuous (fun g => into p (f g i j))
  simp only [hf, M, Pack.mat_apply]
  exact ((continuous_left b).comp (continuous_pi fun s => (hc s).matrix_elem _ _)).matrix_elem _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.Ports
