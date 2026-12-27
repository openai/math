module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Weyl

/-!
# Compact: Joining the models to reconstruct the compact group
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev Twice (n : Type) := n ⊕ n

namespace Joint

open Model

def box : PairM n →ₐ[ℂ] M (Twice n) where
  toFun x := Matrix.fromBlocks x.1 0 0 x.2
  map_one' := Matrix.fromBlocks_one
  map_zero' := Matrix.fromBlocks_zero
  map_mul' := by simp [Matrix.fromBlocks_multiply]
  map_add' := by simp [Matrix.fromBlocks_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]
    rfl

lemma box_eq (x : PairM n) : box x = Matrix.fromBlocks x.1 0 0 x.2 := rfl

lemma box_inj : Function.Injective (box (n := n)) := by
  intro x y h
  exact Prod.ext (congrArg Matrix.toBlocks₁₁ h) (congrArg Matrix.toBlocks₂₂ h)

lemma box_star (x : PairM n) : box (star x) = star (box x) := by
  rw [box_eq, box_eq, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero]
  rfl

lemma box_diag (x : PairM n) :
    (box x).IsDiag ↔ x.1.IsDiag ∧ x.2.IsDiag := by
  constructor
  · intro h
    exact ⟨fun _ _ ne => h (Sum.inl_injective.ne ne), fun _ _ ne => h (Sum.inr_injective.ne ne)⟩
  · rintro ⟨l,r⟩ (i|i) (j|j) ne
    · exact l (ne ∘ congrArg _)
    · rfl
    · rfl
    · exact r (ne ∘ congrArg _)

lemma box_lie (x y : PairM n) : box ⁅x, y⁆ = ⁅box x, box y⁆ := by
  rw [Ring.lie_def, map_sub, map_mul, map_mul, Ring.lie_def]

def both : G n × G n →* G (Twice n) :=
  MonoidHom.toHomUnits {
    toFun x := box (x.1.val, x.2.val)
    map_one' := map_one box
    map_mul' x y := map_mul box (x.1.val, x.2.val) (y.1.val, y.2.val)
  }

lemma both_inj : Function.Injective (both (n := n)) := by
  intro x y h
  have e : (x.1.val, x.2.val) = (y.1.val, y.2.val) := box_inj (congrArg Units.val h)
  exact Prod.ext (Units.ext (congrArg Prod.fst e)) (Units.ext (congrArg Prod.snd e))

@[fun_prop] lemma continuous_box : Continuous (box (n := n)) :=
  box.toLinearMap.continuous_of_finiteDimensional

@[fun_prop] lemma continuous_both : Continuous (both (n := n)) :=
  embed.continuous_iff.mpr (continuous_box.comp
    ((continuous_val continuous_fst).prodMk (continuous_val continuous_snd)))

lemma ex_both (x : PairM n) : ex (box x) = both (ex x.1, ex x.2) := by
  refine Units.ext ((NormedSpace.map_exp box continuous_box x).symm.trans ?_)
  exact congrArg box (Prod.ext (Prod.fst_exp x) (Prod.snd_exp x))

variable {E : Submodule ℝ (V n)} {m r : Model E} (t : Twin m r)

def packed := t.J.map box.toLinearMap

def plane := Submodule.comap D.toLinearMap ((packed t).restrictScalars ℝ)

lemma into_plane {a} (ha : a ∈ E) : ∃ v ∈ plane t, D v = box (t.h a) := by
  obtain ⟨v, hv⟩ := exists_D
    ((box_diag (t.h a)).mpr ⟨D_diag _, D_diag _⟩)
    (by rw [← box_star, Twin.str_h])
  exact ⟨v, ⟨_, t.hmem ha, hv.symm⟩, hv⟩

lemma from_plane {v} (hv : v ∈ plane t) : ∃ a ∈ E, D v = box (t.h a) := by
  obtain ⟨⟨x, y⟩, h, e⟩ := hv
  change box (x,y) = D v at e
  have d := (box_diag (x,y)).mp (by rw [e]; exact D_diag v)
  have s : star (x,y) = (x,y) := box_inj (by rw [box_star, e, star_D])
  obtain ⟨a, rfl⟩ := exists_D (x := x) d.1 (congrArg Prod.fst s)
  obtain ⟨b, rfl⟩ := exists_D (x := y) d.2 (congrArg Prod.snd s)
  obtain rfl := Twin.tie_diag h
  exact ⟨a, m.D_mem.mp (Twin.projected h).1, e.symm⟩

def joint : Model (plane t) where
  L := packed t
  Lstar := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, Twin.Jstar hx, box_star x⟩
  br := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, Twin.Jbr hx hy, box_lie x y⟩
  D_mem := Iff.rfl
  regular := by
    rintro _ ⟨x, hx, rfl⟩ h
    apply (box_diag x).mpr
    apply Twin.regular_pair hx
    intro a ha
    obtain ⟨v, hv, e⟩ := into_plane t ha
    exact box_inj (by rw [map_mul, map_mul, ← e]; exact h v hv)

lemma torus_pair {v} (hv : v ∈ plane t) :
    ∃ a ∈ E, tor v = both (tor a, tor (t.f a)) := by
  obtain ⟨a, ha, e⟩ := from_plane t hv
  refine ⟨a, ha, ?_⟩
  rw [tor, e, ← map_smul, ex_both]
  rfl

def lift (m r : Model E) : m.K × r.K →ₜ* G (Twice n) where
  toFun p := both (p.1.val, p.2.val)
  map_one' := map_one both
  map_mul' p q := map_mul both (p.1.val, p.2.val) (q.1.val, q.2.val)
  continuous_toFun := by fun_prop

lemma lift_emb (m r : Model E) : IsEmbedding (lift m r) :=
  ((map_continuous (lift m r)).isClosedEmbedding (fun _ _ e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst (both_inj e)))
      (Subtype.ext (congrArg Prod.snd (both_inj e))))).isEmbedding

lemma lifted (k : (joint t).K) : ∃ p, lift m r p = k.val := by
  have le : (joint t).K ≤ (lift m r).range := by
    refine (joint t).K_le ((isCompact_range (map_continuous (lift m r))).isClosed) ?_
    rintro _ ⟨x, hx, rfl⟩ s
    have sx : star x = -x := box_inj (by rw [box_star, map_neg]; exact s)
    obtain ⟨hy, hz⟩ := Twin.projected hx
    exact ⟨(⟨_, m.ex_mem hy (congrArg Prod.fst sx)⟩, ⟨_, r.ex_mem hz (congrArg Prod.snd sx)⟩),
      (ex_both x).symm⟩
  exact le k.property

def proj : (joint t).K →ₜ* m.K × r.K where
  toFun k := (lifted t k).choose
  map_one' := (lift_emb m r).injective ((lifted t 1).choose_spec.trans (map_one _).symm)
  map_mul' k l := (lift_emb m r).injective (by
    rw [(lifted t _).choose_spec, map_mul, (lifted t _).choose_spec, (lifted t _).choose_spec]
    rfl)
  continuous_toFun := (lift_emb m r).continuous_iff.mpr
    (continuous_subtype_val.congr (fun k => (lifted t k).choose_spec.symm))

def p₁ : (joint t).K →ₜ* m.K := (ContinuousMonoidHom.fst ..).comp (proj t)
def p₂ : (joint t).K →ₜ* r.K := (ContinuousMonoidHom.snd ..).comp (proj t)

lemma pair (k : (joint t).K) : both ((p₁ t k).val, (p₂ t k).val) = k.val :=
  (lifted t k).choose_spec

lemma values (k : (joint t).K) {u v} (h : k.val = both (u,v)) :
    (p₁ t k).val = u ∧ (p₂ t k).val = v :=
  Prod.mk.inj (both_inj ((pair t k).trans h))

lemma expLift {x} (hx : x ∈ t.J) (sx : Skew x) :
    ∃ k, (p₁ t k).val = ex x.1 ∧ (p₂ t k).val = ex x.2 := by
  have h : box x ∈ (joint t).L := ⟨x,hx,rfl⟩
  refine ⟨⟨_, (joint t).ex_mem h (by rw [Skew, ← box_star, sx, map_neg])⟩,
    values t _ (ex_both x)⟩

private lemma surj {A : Type} [Group A] [TopologicalSpace A] [CompactSpace A]
    (p : A →ₜ* m.K) (h : ∀ x ∈ m.L, Skew x → ∃ k, (p k).val = ex x) :
    Function.Surjective p := by
  have le : m.K ≤ (m.K.subtype.comp p.toMonoidHom).range :=
    m.K_le (isCompact_range (continuous_subtype_val.comp (map_continuous p))).isClosed h
  intro k
  obtain ⟨u, hu⟩ := le k.property
  exact ⟨u, Subtype.ext hu⟩

lemma onto₁ : Function.Surjective (p₁ t) := by
  refine surj _ (fun z hz sz => ?_)
  obtain ⟨x, hx, sx, rfl⟩ := t.fst_surj hz sz
  obtain ⟨k, hk, -⟩ := expLift t hx sx
  exact ⟨k, hk⟩

lemma onto₂ : Function.Surjective (p₂ t) := by
  refine surj _ (fun z hz sz => ?_)
  obtain ⟨x, hx, sx, rfl⟩ := t.snd_surj hz sz
  obtain ⟨k, -, hk⟩ := expLift t hx sx
  exact ⟨k, hk⟩

/-- Transfer a closed comparison through the graph torus. -/
lemma tor_transfer (R : G n → G n → Prop)
    (hc : IsClosed {p : G n × G n | R p.1 p.2})
    (h : ∀ a ∈ E, R (tor a) (tor (t.f a)))
    (u : T (plane t)) :
    R (p₁ t ((joint t).inc u)) (p₂ t ((joint t).inc u)) := by
  induction u using tor_ind'
  · exact hc.preimage
      (show Continuous (fun u => ((p₁ t ((joint t).inc u)).val, (p₂ t ((joint t).inc u)).val))
      by fun_prop)
  · rename_i v hv
    obtain ⟨a, ha, e⟩ := torus_pair t hv
    obtain ⟨e₁,e₂⟩ := values t ((joint t).inc (tOf hv)) e
    rw [e₁,e₂]
    exact h a ha

/-- The lattice match gives a continuous matrix readout of one torus from the other. -/
private lemma readout (f : V n ≃ₗᵢ[ℝ] V n)
    (he : ∀ a, f a ∈ E ↔ a ∈ E)
    (hl : ∀ a, f a ∈ lattice E ↔ a ∈ lattice E) :
    ∃ F : G n → M n, Continuous F ∧ F 1 = 1 ∧
      ∀ a ∈ E, F (tor a) = (tor (f a)).val := by
  choose g cg hg using fun i : n =>
    lattice_exp ((hl (f.symm (wt E i))).mp (by rw [f.apply_symm_apply]; exact wt_lat _ _))
  let F (k : G n) := Matrix.diagonal (fun i => g i k)
  have h (a) (ha : a ∈ E) : F (tor a) = (tor (f a)).val := by
    rw [tor_eq]
    unfold F
    congr 1
    funext i
    rw [hg i a ha, ← f.inner_map_map, f.apply_symm_apply, wt_inner _ ((he a).mpr ha)]
  exact ⟨F, (continuous_pi cg).matrix_diagonal, by simpa using h 0 E.zero_mem, h⟩

lemma tor_kernel (u : T (plane t)) :
    p₁ t ((joint t).inc u) = 1 ↔ p₂ t ((joint t).inc u) = 1 := by
  constructor
  · intro h
    obtain ⟨F, c, one, r⟩ := readout t.f t.plane t.lat
    have e := tor_transfer t (fun x y => F x = y.val)
      (isClosed_eq (by fun_prop) (by fun_prop)) r u
    rw [h, Subgroup.coe_one, one] at e
    exact Subtype.ext (Units.ext e.symm)
  · intro h
    obtain ⟨F, c, one, r⟩ := readout (E := E) t.f.symm
      (fun _ => by rw [← t.plane, t.f.apply_symm_apply])
      (fun _ => by rw [← t.lat, t.f.apply_symm_apply])
    have e := tor_transfer t (fun x y => F y = x.val)
      (isClosed_eq (by fun_prop) (by fun_prop))
      (fun a ha => by rw [r _ ((t.plane a).mpr ha), t.f.symm_apply_apply]) u
    rw [h, Subgroup.coe_one, one] at e
    exact Subtype.ext (Units.ext e.symm)

lemma joint_kernel (k : (joint t).K)
    (h : p₁ t k = 1 ∨ p₂ t k = 1) : k = 1 := by
  have eq : p₁ t k = 1 ↔ p₂ t k = 1 := by
    obtain ⟨x, u, rfl⟩ := (joint t).conjugate k
    simp [rad, mul_inv_eq_one, tor_kernel]
  have h₂ := h.elim eq.mp id
  apply Subtype.ext
  rw [← pair t k, eq.mpr h₂, h₂]
  exact map_one both

lemma bij₁ : Function.Bijective (p₁ t) :=
  ⟨(injective_iff_map_eq_one _).mpr (fun k h => joint_kernel t k (.inl h)), onto₁ t⟩

lemma bij₂ : Function.Bijective (p₂ t) :=
  ⟨(injective_iff_map_eq_one _).mpr (fun k h => joint_kernel t k (.inr h)), onto₂ t⟩

def homeo {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [T2Space B] (p : A →ₜ* B) (h : Function.Bijective p) : A ≃ₜ* B :=
  let e := MulEquiv.ofBijective p h
  ⟨e, map_continuous p,
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
      (map_continuous p)).symm.continuous⟩

/-- The joint model gives an isomorphism. -/
def iso : m.K ≃ₜ* r.K :=
  (homeo _ (bij₁ t)).symm.trans (homeo _ (bij₂ t))

lemma iso_p₁ (k : (joint t).K) : iso t (p₁ t k) = p₂ t k :=
  congrArg (p₂ t) ((homeo _ (bij₁ t)).symm_apply_apply k)

private lemma class_trace {A : Subgroup (G n)}
    (p : (joint t).K →ₜ* A) (x : (joint t).K) (u : T (plane t)) :
    Matrix.trace (p ((joint t).rad x u)).val.val =
      Matrix.trace (p ((joint t).inc u)).val.val := by
  rw [rad, map_mul, map_mul, map_inv]
  exact trace_adj (p x).val _

lemma iso_trace (p : Equiv.Perm n) (hp : ∀ a ∈ E, t.f a = pv p a)
    (k : m.K) :
    Matrix.trace (iso t k).val.val = Matrix.trace k.val.val := by
  obtain ⟨k, rfl⟩ := onto₁ t k
  obtain ⟨x, u, rfl⟩ := (joint t).conjugate k
  rw [iso_p₁, class_trace, class_trace]
  refine tor_transfer t (fun y z => Matrix.trace z.val = Matrix.trace y.val)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ u
  intro a ha
  rw [hp a ha, tor_pv, act_val, trace_adj]

/-- On the maximal torus, the effect is as specified. -/
lemma iso_torus {a} (ha : a ∈ E) :
    (iso t (m.inc (tOf ha))).val = tor (t.f a) := by
  obtain ⟨v, hv, e⟩ := into_plane t ha
  have torEq : tor v = both (tor a, tor (t.f a)) := by
    rw [tor, e, ← map_smul, ex_both]; rfl
  let k := (joint t).inc (tOf hv)
  obtain ⟨l, r⟩ := values t k torEq
  rw [← show p₁ t k = m.inc (tOf ha) from Subtype.ext l, iso_p₁, r]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Joint
