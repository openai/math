module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Model.Action
public import OAI.ArithmeticGeometry.Langlands.Sen.CC.StageJet

/-!
# Descending the infinitesimal operator

On specialized vectors, the orbit sampled at a scalar z close to zero
agrees with the Galois action at that parameter. Thus when two specializations
are related by a factor c, their transforms are related by g(c).
By closedness of the specialization kernel, we can pass to the derivative.
This both descends D to jet vectors and determines its interaction with K
and t.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC.Model

open FF Filter Topology Matrix

variable [Theory] [Theta] [TLaws] [Estimates] [PeriodRings] [PeriodRingModel] [PeriodRealization]
  {p : ℕ} [Fact p.Prime] {b : Band p}
  {d : Type} [Fintype d] [DecidableEq d] {v : Rep p d} (m : Model b v)

abbrev K := cycloField p m.level

def j (J : ℕ) : m.R →ₐ[ℚ_[p]] Jet m.K J := b.jet _ J m.highI

def jv (J : ℕ) : m.M →ₗ[ℚ_[p]] (d → Jet m.K J) where
  toFun x := m.j J ∘ x
  map_add' _ _ := funext fun _ ↦ map_add (m.j J) ..
  map_smul' _ _ := funext fun _ ↦ map_smul (m.j J) ..

lemma jv_surjective (J : ℕ) : Function.Surjective (m.jv J) := by
  intro x
  choose y hy using fun i ↦ b.jet_surjective m.level J m.highI (x i)
  exact ⟨y, funext hy⟩

lemma jv_closed (J : ℕ) : IsClosed {x | m.jv J x = 0} := by
  have e : {x | m.jv J x = 0} = ⋂ i : d, {x : m.M | m.j J (x i) = 0} :=
    Set.ext fun x ↦ by rw [Set.mem_iInter]; exact funext_iff
  rw [e]
  exact isClosed_iInter (fun i ↦ (b.jet_closed _ J m.highI).preimage
    (show Continuous (fun x : m.M ↦ x i) from continuous_apply i))

lemma jv_smul (J : ℕ) (a) (x) :
    m.jv J (a • x) = m.j J a • m.jv J x :=
  funext fun _ ↦ map_mul (m.j J) ..

lemma val_jv (J : ℕ) (x) :
    Jet.val m.K J ∘ m.jv J x = b.trunc J ∘ m.i x :=
  funext fun _ ↦ b.val_jet _ _ m.highI _

lemma jv_orbit :
    ∀ᶠ z : ℚ_[p] in 𝓝 0, ∀ g, param g = z → ∀ J x,
      Jet.val m.K J ∘ m.jv J (m.orbitData.val z x) =
      (b.trunc J).mapMatrix (m.c.mat g) *ᵥ
        (Trunc.gal J g ∘ (Jet.val m.K J ∘ m.jv J x)) := by
  filter_upwards [m.orbit] with z h
  intro g hg J x
  rw [m.val_jv, m.val_jv, h g hg, Cocy.vec_apply]
  have e : Trunc.gal J g ∘ (b.trunc J ∘ m.i x) = b.trunc J ∘ (g • m.i x) :=
    funext fun _ ↦ b.gal_trunc ..
  rw [e]
  exact funext ((b.trunc J).map_mulVec _ _)

variable {J : ℕ}

def Affine (a c : Jet m.K J) : Prop :=
  ∀ᶠ z : ℚ_[p] in 𝓝 0, ∃ g, param g = z ∧
    Trunc.gal J g (Jet.val _ J a) = Jet.val _ J (a + z • c)

lemma orbit_relation {a c : Jet m.K J} (ha : m.Affine a c)
    {x y : m.M} (h : m.jv J y = a • m.jv J x) :
    ∀ᶠ z : ℚ_[p] in 𝓝 0,
      m.jv J (m.orbitData.val z y) = (a + z • c) • m.jv J (m.orbitData.val z x) := by
  filter_upwards [ha, m.jv_orbit] with z hh he
  obtain ⟨g, hg, hh⟩ := hh
  let f := Jet.val m.K J
  let r := a + z • c
  have e : Trunc.gal J g ∘ (f ∘ m.jv J y) =
      f r • (Trunc.gal J g ∘ (f ∘ m.jv J x)) := by
    rw [h, show f r = _ from hh.symm]
    funext i
    change Trunc.gal J g (f (a * _)) = _
    rw [map_mul, map_mul]; rfl
  have e' : f ∘ m.jv J (m.orbitData.val z y) =
      f r • (f ∘ m.jv J (m.orbitData.val z x)) := by
    unfold f
    rw [he g hg, he g hg, e, mulVec_smul]
  exact funext fun i ↦ Jet.val_injective _ _
    ((congrFun e' i).trans (map_mul f _ _).symm)

lemma D_relation {a c : Jet m.K J} (ha : m.Affine a c)
    {x y : m.M} (h : m.jv J y = a • m.jv J x) :
    m.jv J (m.orbitData.D y) = a • m.jv J (m.orbitData.D x) + c • m.jv J x := by
  have js : Function.Surjective (m.j J) := b.jet_surjective _ J m.highI
  obtain ⟨a, rfl⟩ := js a
  obtain ⟨c, rfl⟩ := js c
  have ht : Tendsto (fun z : ℚ_[p] ↦ a + z • c) (𝓝[≠] 0) (𝓝 a) := by
    have cont : Continuous (fun z : ℚ_[p] ↦ a + z • c) := by fun_prop
    simpa using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  rw [← sub_eq_zero, ← m.jv_smul, ← m.jv_smul, ← map_add, ← map_sub]
  refine (m.jv_closed J).mem_of_tendsto ((m.orbitData.derivative y).sub
    ((ht.smul (m.orbitData.derivative x)).add_const _)) ?_
  filter_upwards [self_mem_nhdsWithin, (m.orbit_relation ha h).filter_mono nhdsWithin_le_nhds]
    with z (hz : z ≠ 0) e
  simp only [map_sub, map_add, map_smul, m.jv_smul]
  rw [e, h, sub_eq_zero, inv_smul_eq_iff₀ hz, smul_add,
    smul_comm z, smul_inv_smul₀ hz, smul_sub, ← smul_assoc]
  simp only [add_smul]
  abel

variable (J)

omit [Theta] [TLaws] [Estimates] [PeriodRealization] in
lemma affine_coeff (c : m.K) : m.Affine (algebraMap _ (Jet m.K J) c) 0 := by
  let x := algebraMap m.K (QpBar p) c
  have ho : IsOpen (MulAction.stabilizer (Gp p) x : Set (Gp p)) := by
    exact stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (x := x) (L := QpBar p)
  filter_upwards [near_param (ho.mem_nhds (Subgroup.one_mem _))] with z hz
  obtain ⟨g, hg, e⟩ := hz
  have hx : g x = x := hg
  refine ⟨g, e, ?_⟩
  rw [smul_zero, add_zero, AlgHom.commutes,
    IsScalarTower.algebraMap_apply m.K (QpBar p), Trunc.gal_bar, hx]

omit [Theta] [TLaws] [Estimates] [PeriodRealization] in
lemma affine_t : m.Affine (Jet.t m.K J) (Jet.t m.K J) := by
  filter_upwards [near_realize] with z hz
  obtain ⟨g, rfl⟩ := hz
  refine ⟨g, rfl, ?_⟩
  have h : Jet.val m.K J (param g • Jet.t m.K J) =
      param g • Jet.val m.K J (Jet.t m.K J) :=
    map_smul ((Jet.val m.K J).restrictScalars ℚ_[p]) _ _
  rw [map_add, h, Jet.val_t, Trunc.gal_t, param, sub_smul, one_smul]
  abel

def DJ (v' : d → Jet m.K J) : d → Jet m.K J :=
  m.jv J (m.orbitData.D ((m.jv_surjective J v').choose))

lemma DJ_proj (x : m.M) : m.DJ J (m.jv J x) = m.jv J (m.orbitData.D x) := by
  unfold DJ
  rw [m.D_relation (x := x) (m.affine_coeff J 1)
    (by rw [map_one, one_smul]; exact (m.jv_surjective J _).choose_spec)]
  simp

lemma DJ_relation {a c : Jet m.K J} (ha : m.Affine a c) (x) :
    m.DJ J (a • x) = a • m.DJ J x + c • x := by
  obtain ⟨x, rfl⟩ := m.jv_surjective J x
  obtain ⟨y, hy⟩ := m.jv_surjective J (a • m.jv J x)
  rw [← hy, DJ_proj, DJ_proj]
  exact m.D_relation ha hy

abbrev dynamics : Dynamics p d where
  K := m.K
  D I := {
    toFun := m.DJ I
    map_add' x y := by
      obtain ⟨x, rfl⟩ := m.jv_surjective I x
      obtain ⟨y, rfl⟩ := m.jv_surjective I y
      rw [← map_add, DJ_proj, DJ_proj, DJ_proj, map_add, map_add]
    map_smul' c x := by
      have e := m.DJ_relation I (m.affine_coeff I c) x
      rw [zero_smul, add_zero, algebraMap_smul, algebraMap_smul] at e
      exact e }
  t_smul I := m.DJ_relation I (m.affine_t I)
  res {I J} le x := by
    change m.DJ I _ = _ ∘ m.DJ J x
    obtain ⟨x, rfl⟩ := m.jv_surjective J x
    have h (y : m.M) : Jet.res _ le ∘ m.jv J y = m.jv I y :=
      funext fun _ ↦ b.jet_res _ _ m.highI _ _
    rw [h, DJ_proj, DJ_proj, h]

end OAI.ArithmeticGeometry.Langlands.Sen.CC.Model

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open FF

namespace Dynamics

open Polynomial

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {d : Type}
variable (D : Dynamics p d) (J : ℕ)

lemma binom_zero : D.binom J 0 = 1 := by
  rw [binom, Ring.choose_zero_right, map_one]

lemma binom_step (n : ℕ) (x) :
    D.binom J (n+1) x =
    (↑(n+1 : ℕ) : ℚ_[p])⁻¹ • D.binom J n (D.D J x - n • x) := by
  have h := congrArg (aeval (D.D J))
    (Ring.choose_smul_choose (X : Polynomial D.K) (Nat.le_succ n))
  rw [map_nsmul, map_mul, Nat.choose_succ_self_right, show n.succ - n = 1 by omega,
    Ring.choose_one_right, map_sub, aeval_X, map_natCast, ← nsmul_one] at h
  rw [eq_inv_smul_iff₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
    Nat.cast_smul_eq_nsmul]
  exact congrArg (fun f : Module.End D.K _ ↦ f x) h

end Dynamics

namespace Model

open Matrix

variable [Theory] [Theta] [TLaws] [Estimates] [PeriodRings] [PeriodRingModel] [PeriodRealization]
  {p : ℕ} [Fact p.Prime] {b : Band p}
  {d : Type} [Fintype d] [DecidableEq d] {v : Rep p d} (m : Model b v) (J : ℕ)

lemma jv_D (x : m.M) :
    m.jv J (m.orbitData.D x) = m.dynamics.D J (m.jv J x) :=
  (m.DJ_proj J x).symm


lemma jv_coeff (n : ℕ) (x : m.M) :
    m.jv J (m.orbitData.coeff n x) = m.dynamics.binom J n (m.jv J x) := by
  induction n generalizing x with
  | zero => rw [Taylor.zero, Dynamics.binom_zero]; rfl
  | succ n ih =>
    rw [Taylor.succ, map_smul, ih, map_sub, m.jv_D, map_nsmul, Dynamics.binom_step]

lemma jv_unitVec (j : d) : m.jv J (m.unitVec j) = Pi.single j 1 := by
  funext i
  change m.j J ((Pi.single j 1 : d → m.R) i) = _
  by_cases h : i = j <;> simp [h]

lemma W_trunc (n : ℕ) :
    (m.W n).map (b.trunc J) =
      (m.dynamics.coeff J n).map (Jet.val m.dynamics.K J) := by
  ext i j
  -- Align jet types.
  change b.trunc J _ = Jet.val m.K J (m.dynamics.binom J n (Pi.single j 1) i)
  rw [← m.jv_unitVec J j, ← m.jv_coeff]
  exact (congrFun (m.val_jv ..) i).symm

theorem compatible : Compatible (BdRPlus.ofCircle p) m.frame m.dynamics := by
  intro J n
  rw [← m.W_trunc]
  exact map_mul (b.trunc J).mapMatrix m.x.val (m.W n)

end Model
end OAI.ArithmeticGeometry.Langlands.Sen.CC
