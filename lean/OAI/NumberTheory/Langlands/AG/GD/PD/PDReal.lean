module

public import Mathlib.Topology.Instances.Real.Lemmas
public import OAI.NumberTheory.Langlands.AG.GD.PDPre
public import OAI.NumberTheory.Langlands.AG.GD.PD.PDNorm

/-!
# Norm descent for real proper descent witnesses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Set _root_.CategoryTheory Space

set_option autoImplicit false

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {F : Map H G f}

namespace PD

open Filter Topology
open scoped TensorProduct

namespace Round

/-- Approximate the identity on ℝ by additive maps to ℚ.
Additivity matters to respect relations among several real presentations. -/
lemma hamel :
    ∃ f : ℕ → (ℝ →ₗ[ℚ] ℚ), ∀ x, Tendsto (fun t => (f t x : ℝ)) atTop (𝓝 x) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  choose g _ _ d using fun i =>
    Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_strictMono.monotone (b i)
  let f (t : ℕ) := b.constr ℚ (fun i => g i t)
  refine ⟨f,fun x => ?_⟩
  have h : x ∈ Submodule.span ℚ (range b) := b.span_eq.symm ▸ Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    simp only [f, Module.Basis.constr_basis]
    exact d i
  | zero => simp
  | add _ _ _ _ r s => simpa only [map_add, Rat.cast_add] using r.add s
  | smul a x _ r =>
    simp only [map_smul, smul_eq_mul, Rat.cast_mul]
    rw [Rat.smul_def]
    exact tendsto_const_nhds.mul r

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

def φ : ℕ → ℝ →ₗ[ℚ] ℚ := hamel.choose

lemma lim (x) : Tendsto (fun t => (φ t x : ℝ)) atTop (𝓝 x) :=
  hamel.choose_spec x

def act (n : ℕ) : RealCoeff M →ₗ[ℤ] RealCoeff M :=
  TensorProduct.map
    (((Rat.castHom ℝ).toAddMonoidHom.comp (φ n).toAddMonoidHom).toIntLinearMap)
    LinearMap.id

lemma raw (x : ℝ) (a : M) : x • RealCoeff.of a = x ⊗ₜ[ℤ] a := by
  change x • ((1 : ℝ) ⊗ₜ[ℤ] a) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma pure (n) (x : ℝ) (a : M) :
    act n (x • RealCoeff.of a) = φ n x • RealCoeff.of a := by
  erw [← Rat.cast_smul_eq_qsmul ℝ, raw, raw, act, TensorProduct.map_tmul]
  rfl

lemma smul (n) (x : ℝ) {a : RealCoeff M} (h : RealCoeff.Rational a) :
    act n (x • a) = φ n x • a := by
  obtain ⟨m,p,b,e⟩ := h
  have v : (m : ℝ) ≠ 0 := by exact_mod_cast p.ne'
  apply (smul_right_inj v).mp
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul,
    smul_comm m x, smul_comm m (φ n x), e, pure]

lemma rational (n) (a : RealCoeff M) : RealCoeff.Rational (act n a) := by
  induction a using TensorProduct.inductionOn with
  | tmul => rw [← raw, pure]; exact (RealCoeff.rational_of _).smul _
  | add _ _ h g => rw [map_add]; exact h.add g

lemma natural (n) (u : M →+ N) (a : RealCoeff M) :
    act n (RealCoeff.map u a) = RealCoeff.map u (act n a) := by
  induction a using TensorProduct.inductionOn with
  | tmul =>
    rw [← raw, map_smul, RealCoeff.map_of, pure, pure,
      map_rat_smul, RealCoeff.map_of]
  | add _ _ h g => rw [map_add, map_add, h, g, map_add, map_add]

lemma tendsto (u : RealCoeff M →ₗ[ℝ] ℝ) (a : RealCoeff M) :
    Tendsto (fun n => u (act n a)) atTop (𝓝 (u a)) := by
  induction a using TensorProduct.inductionOn with
  | tmul =>
    simp only [← raw, pure, ← Rat.cast_smul_eq_qsmul ℝ, map_smul]
    exact (lim _).mul tendsto_const_nhds
  | add _ _ h g => simpa only [map_add] using h.add g

lemma light {S} {r} (h : G.FinLit S r) :
    ∀ᶠ n in atTop, ∃ U, EPicR.Shade (act n r) U ∧ S ⊆ U := by
  induction h with
  | @scaled _ _ t d s p =>
    rcases p.eq_or_lt with e | p
    · rw [← e, zero_smul]
      exact .of_forall (fun _ => ⟨_, by rw [map_zero]; exact .zero, subset_univ S⟩)
    filter_upwards [(lim t).eventually (lt_mem_nhds p)] with n hn
    have q : 0 < φ n t := Rat.cast_pos (K := ℝ) |>.mp hn
    rw [smul n _ d.rational]
    exact ⟨_,d.smul q,s⟩
  | add _ _ h g =>
    filter_upwards [h,g] with n hn gn
    obtain ⟨_,d,s⟩ := hn
    obtain ⟨_,e,t⟩ := gn
    rw [map_add]
    exact ⟨_,d.add e,subset_inter s t⟩

end Round

variable [ChartedAPI k] [TileAPI k]

lemma norm_principal (b : G.TileBase) (a : G.Airy) (t : G.Tiled) {x v}
    (p : G.PrincipalPoint x) (h : G.PD (𝟙 X) x v) : v ∈ G.weakAt x := by
  obtain ⟨Y,H,f,F,c,u,cy,m,l⟩ := h
  rw [Category.comp_id] at m l
  intro β d
  refine ge_of_tendsto (Round.tendsto β.eval v) ?_
  filter_upwards [Round.light l] with n hn
  obtain ⟨U,w,s⟩ := hn
  rw [EPicR.pull, Round.natural] at w
  exact norm_shade b a t c u cy p m (Round.rational n v) w s β d

lemma descent (b : G.TileBase) (a : G.Airy) (c : F.Cart) (u : UniversallyClosed f)
    (t : G.Tiled) {x v} (h : H.PD f x (EPicR.pull F v)) : v ∈ G.weakAt x := by
  have d : G.PD (𝟙 X) x v := trans c u h
  obtain ⟨z,e,p⟩ := b.hull_point x
  have l := G.isClosed_hull {x}
  have s := G.stable_hull {x}
  have b' := b.red s l.isLocallyClosed
  have a' := a.cart _ (b.cart_red s l.isLocallyClosed)
  rw [← e]
  exact (weakAt_red_iff s l _ _).mp (norm_principal b' a' (t.red b s l) p
    (pb _ b.obj b'.obj (.id_vert _) (by rw [e]; exact d)))

end PD

theorem PD.proof [ChartDimAPI k] [TileAPI k] [Clear k] : PDAPI k where
  of_lit := of_lit
  pb := pb
  add := add
  zero := zero
  uniform := uniform
  norm b a c u t h := descent b a c u t h

end OAI.NumberTheory.Langlands.AG.GD
