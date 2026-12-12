module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Opposite
public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainLaws
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.FixedPoints
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Motions in the chosen components

Real unipotent movements preserve component in both Jacobi and big domains,
as do positive weight scalings.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology

lemma plus_real (a : PointedDomain) : a.P.pts ℝ ≤ a.D.plus := le_sup_left

lemma moves_path [DomainLaws] (a : PointedDomain) {T : Type} [TopologicalSpace T] (f : T → a.P)
    (hf : Continuous f) (hp : ∀ t, f t ∈ a.D.plus)
    {t₀ t : T} (h₀ : f t₀ = 1) (ht : t ∈ connectedComponent t₀) :
    f t ∈ a.moves := by
  let g := fun t => (⟨_,hp t⟩ : a.D.plus)
  have cg : Continuous g := hf.subtype_mk _
  refine DomainLaws.moves_conn _ (g t) ?_
  rw [← show g t₀ = 1 from Subtype.ext h₀]
  exact cg.mapsTo_connectedComponent t₀ ht

lemma real_path [DomainLaws] {a : PointedDomain} {G : QGrp} (ρ : G.Hom a.P)
    {T : Type} [TopologicalSpace T] (f : T → G)
    (hf : Continuous f) (hp : ∀ t, f t ∈ G.pts ℝ)
    {t₀ t : T} (h₀ : f t₀ = 1) (ht : t ∈ connectedComponent t₀) :
    ρ (f t) ∈ a.moves :=
  moves_path _ _ (ρ.continuous.comp hf)
    (fun t => plus_real _ (ρ.mem_pts (hp t))) (by dsimp; rw [h₀,map_one]) ht

lemma N_cont : Continuous (fun p : (n → ℂ) × ℂ => S.N p.1 p.2) :=
  (S.N_regular regular_fst regular_snd).continuous_euclidean

lemma N_real (v z) : S.N v z ∈ S.J.pts ℝ ↔ twist cc v = v ∧ cc z = z := by
  rw [pts_real_iff,S.N_gal,S.N_eq]

lemma in_cc {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (t₀ t : T) :
    t ∈ connectedComponent t₀ :=
  isPreconnected_univ.subset_connectedComponent (mem_univ _) (mem_univ _)

lemma move_W [DomainLaws] {a : PointedDomain} (ρ : S.J.Hom a.P)
    {j} (hj : S.lev j = 1) (hr : j ∈ S.J.pts ℝ) : ρ j ∈ a.moves := by
  rw [S.eq_N hj] at hr ⊢
  generalize S.V j = v, S.Z j = z at *
  obtain ⟨hv,hz⟩ := (S.N_real ..).mp hr
  let f (t : ℝ) := S.N ((t:ℂ) • v) (t*z)
  have e : f 1 = S.N v z := by simp [f]
  rw [← e]
  apply real_path ρ f _ _ (by simp [f,S.N_zero]) (in_cc 0 1)
  · exact S.N_cont.comp (show Continuous (fun t : ℝ => ((t:ℂ) • v, t*z)) by fun_prop)
  · intro t
    unfold f
    rw [S.N_real]
    have ht : cc (t:ℂ) = t := Complex.conj_ofReal _
    refine ⟨?_, by rw [map_mul,ht,hz]⟩
    funext i
    change cc (t * v i) = t * v i
    rw [map_mul,ht,show cc (v i) = v i from congrFun hv i]

lemma move_w [DomainLaws] {a : PointedDomain} (ρ : S.J.Hom a.P)
    {t : ℂˣ} (ht : 0 < (t:ℂ)) : ρ (S.w t) ∈ a.moves := by
  obtain ⟨hpos,him⟩ := Complex.pos_iff.mp ht
  let f (x : ℝ) := Units.mk0 (Real.exp x : ℂ) (by exact_mod_cast Real.exp_ne_zero x)
  have e : f (Real.log (t:ℂ).re) = t := by
    apply Units.ext
    simp only [f,Units.val_mk0,Real.exp_log hpos]
    exact Complex.ext rfl him
  rw [← e]
  apply real_path ρ (fun x => S.w (f x)) _ _ _ (in_cc 0 _)
  · refine S.w_regular.continuous_euclidean.comp ?_
    apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    exact Complex.continuous_ofReal.comp Real.continuous_exp
  · intro x
    rw [pts_real_iff, ← S.w_gal,
      show twist cc (f x) = f x from Units.ext (Complex.conj_ofReal _)]
  · rw [show f 0 = 1 by apply Units.ext; simp [f], map_one]
variable [Needs]

lemma separate_real {j} (hj : j ∈ S.jac.D.plus) :
    S.lev j ∈ S.J.pts ℝ ∧ twist cc (S.V j) = S.V j := by
  have : (S.U.subgroupOf S.J.sub).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer
      (S.U_le_W.trans (unipotentRadical_le _))).mpr S.U_normal
  change j ∈ S.J.pts ℝ ⊔ S.U.subgroupOf S.J.sub at hj
  rw [sup_comm, Subgroup.mem_sup_of_normal_left] at hj
  obtain ⟨u,hu,g,hg,rfl⟩ := hj
  obtain ⟨x,rfl⟩ := (S.mem_U u).mp hu
  rw [map_mul,S.lev_u,one_mul]
  have hl := S.lev.mem_pts hg
  refine ⟨hl, ?_⟩
  have eq := mul_inv_eq_iff_eq_mul.mpr (S.radial g).symm
  have hn := mul_mem hg (inv_mem hl)
  rw [eq,S.N_real] at hn
  have ep : S.u x * (show S.J from g) = S.pack (S.V g) (x+S.Z g) (S.P g) := by
    rw [← S.N_L, ← S.u_N, mul_assoc, ← S.lev_eq, S.radial]
  rw [ep,S.V_pack]
  exact hn.1

variable [DomainLaws]

lemma W_moves {j} (hj : S.lev j = 1) (hr : j ∈ S.J.pts ℝ) : j ∈ S.jac.moves :=
  S.move_W (a := S.jac) S.J.id hj hr

lemma iW_moves {j} (hj : S.lev j = 1) (hr : j ∈ S.J.pts ℝ) :
    S.i j ∈ S.big.pure.moves :=
  S.move_W _ hj hr

lemma w_moves {t : ℂˣ} (ht : 0 < (t:ℂ)) : S.w t ∈ S.jac.moves :=
  S.move_w (a := S.jac) S.J.id ht

lemma iw_moves {t : ℂˣ} (ht : 0 < (t:ℂ)) : S.i (S.w t) ∈ S.big.pure.moves :=
  S.move_w _ ht

lemma u_moves (z) : S.u z ∈ S.jac.moves := by
  apply moves_path S.jac S.u S.u_regular.continuous_euclidean _ S.u_zero (in_cc _ _)
  intro x
  apply (le_sup_right : S.U.subgroupOf S.J.sub ≤ S.jac.D.plus)
  exact (S.mem_U _).mpr ⟨_,rfl⟩

lemma step_moves (k z) : S.step k z ∈ S.jac.moves := S.u_moves _

lemma N_moves {v} (hv : twist cc v = v) (z) : S.N v z ∈ S.jac.moves := by
  rw [← add_zero z, ← S.u_N]
  exact mul_mem (S.u_moves _) (S.W_moves (S.lev_N ..)
    ((S.N_real ..).mpr ⟨hv,map_zero _⟩))

lemma ilev_moves {j : S.jac.moves} (hj : j ∈ connectedComponent 1) :
    S.i (S.lev j.val) ∈ S.big.pure.moves :=
  real_path S.i _ (S.lev.continuous.comp continuous_subtype_val)
    (fun h => (S.separate_real (S.jac.moves_le h.property)).1) (map_one _) hj

omit [DomainLaws] in
lemma mj_pos {j : S.jac.moves} (hj : j ∈ connectedComponent 1) :
    0 < (S.mj j.val : ℂ) := by
  have im (g : S.jac.moves) : (S.mj g.val : ℂ).im = 0 := by
    have hl := (S.separate_real (S.jac.moves_le g.property)).1
    rw [pts_real_iff] at hl
    rw [← Complex.conj_eq_iff_im, ← S.mj_lev g.val]
    exact congrArg Units.val ((S.mj_gal ..).symm.trans (congrArg S.mj hl))
  refine Complex.pos_iff.mpr ⟨?_,(im j).symm⟩
  let f (g : S.jac.moves) := (S.mj g.val : ℂ).re
  have cf : Continuous f := Complex.continuous_re.comp (Units.continuous_val.comp
    (S.mj_regular.continuous_euclidean.comp continuous_subtype_val))
  by_contra! he
  have h1 : 0 ≤ f 1 := by simp [f]
  obtain ⟨g,-,hg⟩ := isPreconnected_connectedComponent.intermediate_value₂ hj
    mem_connectedComponent cf.continuousOn continuousOn_const he h1
  exact (S.mj g.val).ne_zero (Complex.ext hg (im g))

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
