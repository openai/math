module

public import OAI.NumberTheory.Langlands.ArchGL.Arrows
public import OAI.NumberTheory.Langlands.ArchGL.Presentation
public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
public import OAI.NumberTheory.Langlands.ArchIndCell
public import OAI.NumberTheory.Langlands.ArchBlock.ArchBlockLines
import OAI.NumberTheory.Langlands.ArchGL.Discrete.Embed
import OAI.NumberTheory.Langlands.ArchGL.Two.Criterion
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.Decompose

/-!
# From discrete blocks into principal series

Dense principal series data are the expansions `ArchBlock.lines`. In the
opposite direction (embedding) we use the Hermitian dual characters.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

open LocalChar
open scoped ComplexConjugate

lemma hd_arch (m : ℤ) (s : ℂ) : hd (arch K m s) = arch K m (-conj s) := by
  refine ContinuousMonoidHom.ext fun x => Units.ext ?_
  rw [coe_hd, coe_arch, coe_arch, map_mul, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, neg_mul, Complex.exp_neg]
  have hn : ‖(archEmb K x / (‖(x:K)‖:ℂ)) ^ m‖ = 1 := by simp
  rw [mul_inv, ← Complex.inv_eq_conj hn, inv_inv]

/-- Ordered expansion lines. -/
def expand (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    (b : ArchBlock) → Fin b.dim → LocalChar K
  | .real e s => fun _ => arch K e.val s
  | .complex m s => fun _ => arch K m s
  | .plane k s =>
      ![arch K (k.val + 1) (s + k.val / 2), normPow K (s - k.val / 2)]

def expanded (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (A : Multiset ArchBlock) : Multiset (LocalChar K) :=
  A.bind (fun b => ↑(b.lines K))

lemma principal_scalar [HasArchInd] (χ : Fin n → LocalChar K)
    (z : Kˣ) (v) :
    (principal χ).sρ (MGL.scalar _ z) v = ((∏ i, χ i z : ℂˣ) : ℂ) • v := by
  let s := Blocks.ones n
  let d := fun i => MGL.scalar (Fin (s.size i)) z
  let p : s.lower K := ⟨s.block d, s.block_mem_lower d⟩
  have hp : s.lowerProj p = d := s.lowerProj_block d
  have hz : MGL.scalar _ z = p.val := s.scalar_eq_block z
  have hm : s.delta d = 1 := by
    have hu := (MGL.detNorm_pos (MGL.scalar (Fin 1) z)).ne'
    simp [Blocks.delta_apply,d,s,hu]
  have hc : s.leviChar χ d = ∏ i, χ i z := by
    simp [Blocks.leviChar_apply,d,s,Matrix.GeneralLinearGroup.det_scalar]
  refine principalSect_injective χ (funext fun x => ?_)
  rw [principalSect_sρ, ← Matrix.GeneralLinearGroup.scalar_commute,
    hz, principalSect_lower, Blocks.lowerSpec_half, hp, hm, hc]
  let E : (principal χ).Smooth →L[ℂ] ℂ := (s.lowerSpec K).sectAt _ x
  change _ * E v = E _
  simp

/-- Another upstream analytic property used here: on an irreducible representation
the smooth intertwiner ranges are dense or zero. -/
class RangeDensity : Prop where
  dense {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
    {π σ : HilbRep (MGL n K)} {T : π.Smooth →L[ℂ] σ.Smooth} :
    Equivariant T → σ.Irred → T ≠ 0 → DenseRange T

variable [ArrowTools] [PrincipalWh] {ψ : AddCharacter K}

lemma arrow_line [HasArchInd] (hψ : ψ ≠ 1) (χ : LocalChar K) :
    Arrow ψ (line χ) (principal fun _ => χ) := by
  let y : Fin 1 → LocalChar K := fun _ => χ
  obtain ⟨L,hL,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (PrincipalWh.ne_bot y hψ)
  obtain ⟨u,hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  let l : (line χ).Smooth →L[ℂ] ℂ := (line χ).sVal
  let T := l.smulRight u
  refine ⟨T, fun g v => ?_, fun M hM hm hz => ?_⟩
  · have e : l ((line χ).sρ g v) = χ (MGL.det g) * l v := rfl
    change l _ • u = (principal y).sρ g (l v • u)
    have h := principal_scalar y (MGL.det g) (l v • u)
    rw [MGL.scalar_det_fin_one] at h
    rw [e, h]
    simp [mul_smul,y]
  · obtain ⟨c,hc⟩ := PrincipalWh.unique y _ hψ _ hM hm _ hL
    have hd : DenseRange l := ArrowTools.dense _
    have he (a : ℂ) : M (a • u) = 0 :=
      hd.induction_on a (isClosed_eq (by fun_prop) continuous_const)
        (fun v => DFunLike.congr_fun hz v)
    have h := he 1
    rw [one_smul] at h
    exact hu (by rw [hc, smul_apply, h, smul_zero])

set_option backward.isDefEq.respectTransparency.types false in
omit [ArrowTools] [PrincipalWh] in
private lemma hd_plane (k : ℕ+) (s : ℂ) (hu : s.re = 0) :
    hd ∘ expand K (.plane k s) = Discrete.chars K k s := by
  have hs : conj s = -s := by apply Complex.ext <;> simp [hu]
  funext i
  change Fin 2 at i
  fin_cases i <;> simp [expand, Discrete.chars, ← arch_zero, hd_arch, hs,
    map_ofNat, sub_eq_add_neg, add_comm]

variable [HasArchCell] [Operations] [Irreducibility]

lemma block_arrow (hψ : ψ ≠ 1) (hs : Function.Surjective ψ.scale)
    (b : ArchBlock) (hdg : b.degree = absDegree K) (hu : b.Unitary) :
    Arrow ψ (b.rep K) (principal (hd ∘ expand K b)) := by
  have h (m : ℤ) (s : ℂ) (e : s.re = 0) :
      Arrow ψ (line (arch K m s)) (principal fun _ => hd (arch K m s)) := by
    rw [hd_eq ((isUnitary_iff _).mpr (by simp [e]))]
    exact arrow_line hψ _
  cases b with
  | real => exact h _ _ hu
  | complex => exact h _ _ hu
  | plane k s =>
    rw [hd_plane k s hu]
    let π := (ArchBlock.plane k s).rep K
    obtain ⟨T,hT,hi⟩ := Discrete.embed_plane hdg.symm s k
    have hn : T ≠ 0 := by
      intro hz
      have : Nontrivial π := (Operations.block _ hdg hu).irred.1
      obtain ⟨x,hx⟩ := exists_ne (0 : π)
      apply hx
      refine (ArrowTools.dense π).induction_on x (isClosed_eq continuous_id' continuous_const)
        (fun u => ?_)
      have : u = 0 := hi (by rw [hz]; rfl)
      rw [this,map_zero]
    refine ⟨T,hT,(Two.active_of_neg hn ?_).whExact hT hs⟩
    simp [Two.degree, Discrete.chars]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast absDegree_pos K)
      (by linarith [show (0 : ℝ) ≤ k.val by positivity])

/-- Unordered contents of a tuple. -/
def contents {ι : Type} [Fintype ι] {α : Type} (x : ι → α) : Multiset α :=
  Finset.univ.val.map x

omit [ArrowTools] [PrincipalWh] [HasArchCell] [Operations] [Irreducibility] in
lemma contents_sum {ι : Type} [Fintype ι] {α : Type} (x : ι → α) :
    contents x = ∑ i, ({x i} : Multiset α) := by
  unfold contents Finset.sum
  rw [← Multiset.sum_map_singleton (s := Finset.univ.val.map x), Multiset.map_map]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
omit [ArrowTools] [PrincipalWh] [HasArchCell] [Operations] [Irreducibility] in
lemma contents_expand (b : ArchBlock) : contents (expand K b) = ↑(b.lines K) := by
  rw [contents_sum]
  cases b <;> simp [ArchBlock.dim, expand, ArchBlock.lines]
  erw [Fin.sum_univ_two]
  rfl

lemma Of.expand_arrow {π : HilbRep (MGL n K)} {A} (h : Of π A)
    (hψ : ψ ≠ 1) (hs : Function.Surjective ψ.scale) :
    ∃ x : Fin n → LocalChar K, contents x = expanded K A ∧
      Arrow ψ π (principal (hd ∘ x)) := by
  obtain ⟨p,rfl,hiso⟩ := h.presentation
  let f : (Σ i, Fin (p.parts.size i)) → LocalChar K :=
    fun a => expand K (p.b a.1) a.2
  let x := f ∘ p.parts.equiv.symm
  refine ⟨x,?_,(Arrow.of_iso hiso).trans (ArrowTools.parInd hψ p.parts p.blocks _ fun i => ?_)⟩
  · rw [contents_sum]
    refine (p.parts.equiv.symm.sum_comp (fun a => ({f a} : Multiset _))).trans ?_
    rw [Fintype.sum_sigma, expanded, Presentation.labels, Multiset.bind_map]
    conv_rhs =>
      arg 2; ext i
      rw [← contents_expand, contents_sum]
    rfl
  · have e : (hd ∘ x) ∘ p.parts.coord i = hd ∘ expand K (p.b i) := by
      funext j
      exact congrArg (hd ∘ f) (p.parts.equiv_symm_coord i j)
    rw [e]
    exact block_arrow hψ hs _ (p.degree i) (p.unitary i)

lemma Of.expansion [RangeDensity] [HasArchDual] {π : HilbRep (MGL n K)} {A}
    (h : Of π A) (hψ : ψ ≠ 1) (hs : Function.Surjective ψ.scale) :
    ∃ x : Fin n → LocalChar K, contents x = expanded K A ∧ (principal x).SmoothTo π ∧
      wh ψ π ≠ ⊥ ∧ bessel ψ π π ⊆ bessel ψ (principal x) (principal (hd ∘ x)) := by
  obtain ⟨x,hx,ha⟩ := h.expand_arrow hψ hs
  obtain ⟨q,hq⟩ := paired_principal x
  have hw := PrincipalWh.ne_bot (hd ∘ x) hψ
  suffices hd : (principal x).SmoothTo π from
    ⟨x, hx, hd, ha.ne_bot hw,
      ha.bessel_dual hψ ((PrincipalWh.unique x).transfer hd) hw hq⟩
  obtain ⟨T,hT,wT⟩ := ha
  obtain ⟨S,hS,e⟩ := ArrowTools.transpose h.unitary.paired hq.symm hT
  refine ⟨S, RangeDensity.dense hS h.irred (fun hz => ?_), hS⟩
  have hv (u) : T u = 0 := by
    refine HilbRep.Smooth.ext (q.symm.injective (ext_inner_right ℂ fun v => ?_))
    refine (ArrowTools.dense _).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
    simpa [hz] using e u v
  obtain ⟨L,hL,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  exact wT L hL hne (ContinuousLinearMap.ext (fun u => by simp [hv]))

end OAI.NumberTheory.Langlands.ArchGL
