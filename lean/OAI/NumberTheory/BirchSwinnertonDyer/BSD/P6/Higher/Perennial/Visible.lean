module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Range
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Calibrate


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
noncomputable section

namespace Perennial
section
open BSDSpec.Periods BSD.Plate Filter TensorProduct Module

/-! ### Simultaneous linear constraints -/

variable {I : Type} {l : Filter I}
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
variable [AddCommGroup W] [Module k W]

lemma simultaneous [Module.Finite k V] (P : I → Submodule k V)
    (S : Set V) (h : ∀ v ∈ S, ∀ᶠ g in l, v ∈ P g) :
    ∀ᶠ g in l, Submodule.span k S ≤ P g := by
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (IsNoetherian.noetherian (Submodule.span k S))
  have he : ∀ᶠ g in l, ∀ v ∈ (s : Set V), v ∈ P g :=
    (eventually_all_finite s.finite_toSet).mpr fun v hv => h v (hs hv)
  rw [e]
  exact he.mono fun g h => Submodule.span_le.mpr (fun _ => h _)

lemma simultaneous_eq [Module.Finite k V] {S : Set V} (hS : Submodule.span k S = ⊤)
    (f g : I → V →ₗ[k] W) (h : ∀ v ∈ S, ∀ᶠ i in l, f i v = g i v) :
    ∀ᶠ i in l, f i = g i := by
  have e := simultaneous (fun i => (f i).eqLocus (g i)) S h
  rw [hS] at e
  exact e.mono fun _ hi => LinearMap.ext (fun _ => hi trivial)

section
variable {U : Type} [AddCommGroup U] [Module ℚ U]

lemma test_bc (P : Submodule ℚ U) (x : ℂ ⊗[ℚ] U)
    (h : ∀ e ∈ P.dualAnnihilator, e.baseChange ℂ x = 0) :
    x ∈ P.baseChange ℂ := by
  rw [BC.mem_iff_coeff, ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := P)]
  intro p
  rw [Submodule.mem_dualCoannihilator]
  intro e he
  rw [dual_coeff, h e he, map_zero]

lemma dual_zero {P : Submodule ℚ U} {e : Dual ℚ U}
    (he : P ≤ LinearMap.ker e) {x : ℂ ⊗[ℚ] U} (hx : x ∈ P.baseChange ℂ) :
    e.baseChange ℂ x = 0 := by
  induction hx using BC.bc_induction with
  | tmul a u hu =>
    have : e u = 0 := he hu
    rw [Dual.baseChange_apply_tmul, this, zero_smul]
  | add x y _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]

lemma test_bc_ev [Module.Finite ℚ U] (P : Submodule ℚ U) (x : I → ℂ ⊗[ℚ] U)
    (h : ∀ e : Dual ℚ U, P ≤ LinearMap.ker e → ∀ᶠ g in l, e.baseChange ℂ (x g) = 0) :
    ∀ᶠ g in l, x g ∈ P.baseChange ℂ := by
  let f (g : I) : Dual ℚ U →ₗ[ℚ] ℂ :=
    (Dual.baseChange ℂ).flip (x g)
  have H := simultaneous (fun g => LinearMap.ker (f g)) (P.dualAnnihilator : Set _)
    (fun e he => h e (fun u hu => (Submodule.mem_dualAnnihilator e).mp he u hu))
  exact H.mono fun g hg => test_bc P _ (fun _ he => hg (Submodule.subset_span he))
end

/-! ### Block of a subquotient -/

/-- A subspace lifting Q/P and a projection onto it killing P. -/
structure Band (P Q : Submodule k V) where
  U : Submodule k V
  π : V →ₗ[k] U
  mem : ∀ x : U, (x : V) ∈ Q
  id : ∀ x : U, π ↑x = x
  sub : ∀ x ∈ Q, x - (π x : V) ∈ P
  kill : ∀ x ∈ P, π x = 0

variable {P Q : Submodule k V}

lemma band (hle : P ≤ Q) : Nonempty (Band P Q) := by
  obtain ⟨C,h⟩ := P.exists_isCompl
  let U := Q ⊓ C
  let p : V →ₗ[k] C := C.projectionOnto P h.symm
  have diff (x : V) : x - (p x : V) ∈ P := Submodule.sub_projection_mem h.symm x
  have hp (x : Q) : (p x : V) ∈ U := by
    have := Q.sub_mem x.property (hle (diff x))
    rw [sub_sub_cancel] at this
    exact ⟨this,(p x).property⟩
  let f : Q →ₗ[k] U := (C.subtype ∘ₗ p ∘ₗ Q.subtype).codRestrict U hp
  obtain ⟨π,hπ⟩ := f.exists_extend
  have e (x : V) (hx : x ∈ Q) : (π x : V) = p x :=
    congrArg Subtype.val (LinearMap.congr_fun hπ ⟨x,hx⟩)
  refine ⟨⟨U,π,fun x => x.property.1,?_,fun x hx => by rw [e x hx]; exact diff x,?_⟩⟩
  · intro x
    apply Subtype.ext
    rw [e _ x.property.1]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h.symm ⟨_,x.property.2⟩)
  · intro x hx
    apply Subtype.ext
    rw [e _ (hle hx)]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right h.symm ⟨x,hx⟩)

/-- Preserves a subspace. -/
def Preserves (f : Module.End k V) (P : Submodule k V) : Prop :=
  ∀ x ∈ P, f x ∈ P

namespace Band

variable (b : Band P Q)

def block (f : Module.End k V) : Module.End k b.U :=
  b.π ∘ₗ f ∘ₗ b.U.subtype

lemma block_one : b.block 1 = 1 := LinearMap.ext b.id

lemma block_π (f : Module.End k V) (hf : Preserves f P)
    {x : V} (hx : x ∈ Q) :
    b.block f (b.π x) = b.π (f x) := by
  have h := b.kill _ (hf _ (b.sub _ hx))
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

lemma block_mul (f g : Module.End k V) (hf : Preserves f P) (hg : Preserves g Q) :
    b.block (f * g) = b.block f * b.block g :=
  LinearMap.ext fun x => (b.block_π f hf (hg _ (b.mem x))).symm

lemma block_val (e : Dual k V) (he : P ≤ LinearMap.ker e)
    {x : V} (hx : x ∈ Q) :
    e (b.π x) = e x := by
  have h : e (x - (b.π x : V)) = 0 := he (b.sub x hx)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm
end Band

/-- Spectral constraint on Q/P for an operator. -/
structure Screen (S : Set k) (f : Module.End k V) (P Q : Submodule k V) : Prop where
  le : P ≤ Q
  left : Preserves f P
  right : Preserves f Q
  eigen : ∀ μ, ∀ x ∈ Q, x ∉ P → f x - μ • x ∈ P → μ ∈ S

namespace Screen

variable {S : Set k} {f : Module.End k V}

lemma block (h : Screen S f P Q) (b : Band P Q) {μ : k}
    (he : (b.block f).HasEigenvalue μ) : μ ∈ S := by
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  have e : b.π (f ↑x) = μ • x := hx.apply_eq_smul
  refine h.eigen μ x (b.mem x) ?_ ?_
  · intro hin
    exact hx.2 ((b.id x).symm.trans (b.kill _ hin))
  · have ht := b.sub _ (h.right _ (b.mem x))
    rw [e] at ht
    exact ht

lemma refl (h : Preserves f P) : Screen S f P P :=
  ⟨le_rfl,h,h,fun _ _ hx hn => (hn hx).elim⟩

lemma trans {R : Submodule k V} (h : Screen S f P Q) (h' : Screen S f Q R) :
    Screen S f P R where
  le := h.le.trans h'.le
  left := h.left
  right := h'.right
  eigen μ x hx hn he := by
    by_cases hq : x ∈ Q
    · exact h.eigen μ x hq hn he
    · exact h'.eigen μ x hx hq (h.le he)

lemma scalar (hle : P ≤ Q) {c : k} (hc : c ∈ S) (h : ∀ x ∈ Q, f x - c • x ∈ P) :
    Screen S f P Q where
  le := hle
  left x hx := by
    have := P.add_mem (h x (hle hx)) (P.smul_mem c hx)
    rwa [sub_add_cancel] at this
  right x hx := by
    have := Q.add_mem (hle (h x hx)) (Q.smul_mem c hx)
    rwa [sub_add_cancel] at this
  eigen μ x hx hn he := by
    have ht := P.sub_mem (h x hx) he
    rw [sub_sub_sub_cancel_left, ← sub_smul] at ht
    have : μ = c := by
      by_contra hm
      exact hn ((P.smul_mem_iff (sub_ne_zero.mpr hm)).mp ht)
    exact this.symm ▸ hc

end Screen

/-! ### Pairing -/

lemma eigen_pair [Module.Finite k W] (b : V →ₗ[k] W →ₗ[k] k)
    (hne : ∀ x, (∀ y, b x y = 0) → x = 0)
    (f : Module.End k V) (g : Module.End k W)
    (c : k) (hc : c ≠ 0)
    (h : ∀ x y, b (f x) (g y) = c * b x y)
    {μ : k} (he : f.HasEigenvalue μ) :
    ∃ ν, g.HasEigenvalue ν ∧ μ * ν = c := by
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  have h' (y) : μ * b x (g y) = c * b x y := by
    rw [← h, hx.apply_eq_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hm : μ ≠ 0 := by
    rintro rfl
    exact hx.2 (hne x (fun y => (mul_eq_zero.mp ((h' y).symm.trans (zero_mul _))).resolve_left hc))
  let ν := c / μ
  have eq : μ * ν = c := mul_div_cancel₀ c hm
  refine ⟨ν, ?_, eq⟩
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, Ne,
    LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective]
  intro hs
  refine hx.2 (hne x (fun y => ?_))
  obtain ⟨z,rfl⟩ := hs y
  change b x (g z - ν • z) = 0
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
  apply mul_left_cancel₀ hm
  rw [h', ← mul_assoc, eq]

lemma simultaneous_pair [Module.Finite k V] [Module.Finite k W]
    (b : V →ₗ[k] W →ₗ[k] k)
    {S : Set V} (hS : Submodule.span k S = ⊤)
    {T : Set W} (hT : Submodule.span k T = ⊤)
    (f : I → Module.End k V) (g : I → Module.End k W) (c : I → k)
    (h : ∀ x ∈ S, ∀ y ∈ T, ∀ᶠ i in l, b (f i x) (g i y) = c i * b x y) :
    ∀ᶠ i in l, ∀ x y, b (f i x) (g i y) = c i * b x y := by
  let b' (i) : V →ₗ[k] W →ₗ[k] k :=
    ((b.flip ∘ₗ g i).flip ∘ₗ f i)
  have e := simultaneous_eq hS b' (fun i => c i • b) (fun x hx =>
    simultaneous_eq hT _ _ (h x hx))
  exact e.mono fun _ he x y => LinearMap.congr_fun (LinearMap.congr_fun he x) y

/-! ### Combining Tate comparisons into a spectral criterion -/

section
variable {U : Type} [AddCommGroup U] [Module ℚ U]
variable (D : Set (ℂ ⊗[ℚ] U)) (r : I → Module.End ℂ (ℂ ⊗[ℚ] U))
    (t : I → ℤ → ℂ)

/-- Local compatibility for Tate periods, including zero. -/
def TateSync (l : Filter I) : Prop :=
  ∀ (v) (_ : v ∈ D) (e : Dual ℚ U) (m : ℤ) (q : ℚ),
    e.baseChange ℂ v = tau ^ m * q →
    ∀ᶠ i in l, e.baseChange ℂ (r i v) = t i m * e.baseChange ℂ v

variable {D r t} [Module.Finite ℚ U] {A B : Submodule ℚ U}

lemma TateSync.preserves (h : TateSync D r t l)
    (hA : Subcomparison D A) :
    ∀ᶠ i in l, Preserves (r i) (A.baseChange ℂ) := by
  set S := D ∩ (A.baseChange ℂ : Set _)
  have e : ∀ᶠ i in l, Submodule.span ℂ S ≤ (A.baseChange ℂ).comap (r i) := by
    apply simultaneous
    rintro v ⟨hv,hv'⟩
    change ∀ᶠ i in l, r i v ∈ A.baseChange ℂ
    refine test_bc_ev _ _ ?_
    intro e he
    have h0 := dual_zero he hv'
    filter_upwards [h v hv e 0 0 (by simp [h0])] with i hi
    rw [hi,h0,mul_zero]
  exact e.mono fun _ he _ hx => he (hA hx)

lemma TateSync.scaled (h : TateSync D r t l)
    (hA : ∀ᶠ i in l, Preserves (r i) (A.baseChange ℂ))
    (x : U) (v : ℂ ⊗[ℚ] U) (hv : v ∈ D) (m : ℤ)
    (hd : v - (tau ^ m) ⊗ₜ x ∈ A.baseChange ℂ) :
    ∀ᶠ i in l, r i (1 ⊗ₜ x) - t i m • (1 ⊗ₜ x) ∈ A.baseChange ℂ := by
  let y : ℂ ⊗[ℚ] U := 1 ⊗ₜ x
  have hd' : v - tau ^ m • y ∈ A.baseChange ℂ := by
    rwa [show tau ^ m • y = (tau ^ m) ⊗ₜ x by simp [y, smul_tmul']]
  refine test_bc_ev A _ ?_
  intro e he
  have ev := dual_zero he hd
  rw [map_sub, sub_eq_zero, Dual.baseChange_apply_tmul, Algebra.smul_def, mul_comm] at ev
  filter_upwards [h v hv e m (e x) ev, hA] with i hi hp
  have d := dual_zero he hd'
  have d' := dual_zero he (hp _ hd')
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul] at d
  rw [map_sub, map_sub, sub_eq_zero, map_smul, map_smul, smul_eq_mul] at d'
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul]
  apply mul_left_cancel₀ (zpow_ne_zero m tau_ne_zero)
  rw [← d', hi, mul_left_comm (tau ^ m), d]

lemma TateSync.step (h : TateSync D r t l)
    (hA : ∀ᶠ i in l, Preserves (r i) (A.baseChange ℂ))
    (hstep : Step D A B) :
    ∀ᶠ i in l, Screen (Set.range (t i)) (r i) (A.baseChange ℂ) (B.baseChange ℂ) := by
  obtain ⟨hle,m,hs⟩ := hstep
  have e : ∀ᶠ i in l, B.baseChange ℂ ≤
      (A.baseChange ℂ).comap (r i - t i m • 1 : Module.End ℂ (ℂ ⊗[ℚ] U)) := by
    rw [Submodule.baseChange_eq_span]
    apply simultaneous
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,hd⟩ := hs x hx
    exact h.scaled hA x v hv m hd
  exact e.mono fun i he => Screen.scalar (Submodule.baseChange_mono ℂ hle)
    ⟨m,rfl⟩ (fun _ hx => he hx)

lemma TateSync.screen (h : TateSync D r t l)
    (hA : Subcomparison D A)
    (hstep : Relation.ReflTransGen (Step D) A B) :
    ∀ᶠ i in l, Screen (Set.range (t i)) (r i) (A.baseChange ℂ) (B.baseChange ℂ) := by
  induction hstep with
  | refl => exact (h.preserves hA).mono fun _ => Screen.refl
  | tail _ hs ih =>
    have next := h.step (ih.mono fun _ => Screen.right) hs
    exact (ih.and next).mono fun _ hi => hi.1.trans hi.2
end

end

open BSDSpec.Periods BSD.Plate BSD.Weight ExtQ Module TensorProduct Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X : Rzn V}
variable {W : Type} [AddCommGroup W] [Module ℚ W] {Y : Rzn W}
variable {z : ℂ} {b n : ℕ}

/-! ### Realizing with a weight range -/

/-- A realization for the comparison with the right weight bounds. -/
def Visible (D : Set (ℂ ⊗[ℚ] V)) (n : ℕ) : Prop :=
  ∃ X : Rzn V, X.sheet = D ∧ X.Eligible ∧ RangeWt X n (2*n)

/-- Presented comparisons can be so realized. -/
def Vista : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℚ V] {D : Set (ℂ ⊗[ℚ] V)} {n},
    Presented D n → Visible D n

/-! ### Pairing-certified -/

private lemma see_rational_bil (hx : X.Eligible) (hy : Y.Eligible)
    (j : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W) →ₗ[ℂ] ℂ)
    (h : ∀ x y, ∃ q : ℚ, j (emb ℂ x) (emb ℂ y) = q)
    {v w} (hv : v ∈ X.D) (hw : w ∈ Y.D) :
    See (j v w) (fun g => j (X.rhoC g v) (Y.rhoC g w)) := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  let e := (((j.restrictScalars₁₂ ℚ ℚ).compl₁₂ (emb ℂ) (emb ℂ))).compr₂ p
  have he (x y) : j (emb ℂ x) (emb ℂ y) = e x y := by
    obtain ⟨q,hq⟩ := h x y
    change _ = (p (j (emb ℂ x) (emb ℂ y)) : ℂ)
    rw [hq]
    exact congrArg ((↑) : ℚ → ℂ) (LinearMap.congr_fun hp q).symm
  have eq (x y) : bil e x y = j x y := by
    rw [bil_eq]
    induction x using induction_emb <;> try simp [*]
    induction y using induction_emb <;> simp [*]
  simpa only [eq] using see_bil hx hy e hv hw

/-- Sharp upper bound from purity certification. -/
lemma Vista.sharp (vista : Vista) (hx : X.Eligible) (wx : RangeWt X n (2*n))
    (p : Certified X.sheet n) : RangeWt X n n := by
  obtain ⟨W,_,_,D',n',d,hD',hn,p⟩ := p
  obtain ⟨Y,rfl,hy,wy⟩ := vista hD'
  obtain ⟨j,hj,hne,hD⟩ := p
  have := X.finite
  have := Y.finite
  have e : ∀ᶠ g in 𝓝 1, ∀ x y, j (X.rhoC g x) (Y.rhoC g y) =
      cycC g ^ (-(d:ℤ)) * j x y := by
    refine simultaneous_pair j X.form.span Y.form.span _ _ _ ?_
    intro v hv w hw
    refine (see_rational_bil hx hy j hj hv hw).unique (see_tate _ ?_)
    obtain ⟨a,ha,h⟩ := hD v hv w hw
    rw [h,zpow_neg,zpow_natCast]
    change (tau ^ d)⁻¹ * (tau ^ d * a) ∈ alg
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ tau_ne_zero)]
    exact mem_alg.mpr ha
  intro ε hε
  filter_upwards [wx ε hε, wy ε hε, Fr.tendsto_g.eventually e, eventually_cycC] with f hx hy he hc
  intro z hz
  refine ⟨(hx z hz).1, ?_⟩
  have c := zpow_ne_zero (-(d:ℤ)) (cycC_ne_zero f.g)
  obtain ⟨w,hw,h⟩ := eigen_pair j hne _ _ _ c he hz
  rw [← h,mul_ne_zero_iff] at c
  have ew := congrArg (wt f.q) h
  rw [hc, wt_mul _ c.1 c.2, wt_self_zpow f.one_lt_q] at ew
  push_cast at ew
  have hr : (n:ℝ) + n' = 2*d := by exact_mod_cast hn
  linarith [(hy w hw).1]

/-! ### Tate subquotients -/

private lemma see_dual (hx : X.Eligible) (e : Dual ℚ V) {v} (hv : v ∈ X.D) :
    See (e.baseChange ℂ v) (fun g => e.baseChange ℂ (X.rhoC g v)) := by
  simpa only [Rzn.row_dual] using see hx e hv

private lemma sync (hx : X.Eligible) :
    TateSync X.sheet X.rhoC (fun g m => cycC g ^ (-m)) (𝓝 1) := by
  intro v hv e m q he
  refine (see_dual hx e hv).unique (see_tate _ ?_)
  change tau ^ (-m) * _ ∈ alg
  rw [he,zpow_neg,inv_mul_cancel_left₀ (zpow_ne_zero m tau_ne_zero)]
  exact alg.algebraMap_mem q

lemma exhibit_tate_period (b : ℕ) (hx : X.Eligible) (hz : TatePeriod X.sheet z) :
    Exhibit b z := by
  have := X.finite
  obtain ⟨P,Q,hP,hQ,e,he,v,hv,hv',rfl⟩ := hz
  have h := (sync hx).screen hP hQ
  obtain ⟨B⟩ := band h.self_of_nhds.le
  refine exhibit (r := fun g => B.block (X.rhoC g)) ?_ ?_
    (e.baseChange ℂ ∘ₗ B.U.subtype) (B.π v) ?_
  · refine ⟨by rw [X.rhoC_one,B.block_one], ?_⟩
    filter_upwards [X.rhoC_mul, continuousAt_fst.eventually h, continuousAt_snd.eventually h]
      with g hm h₁ h₂
    rw [hm,B.block_mul _ _ h₁.left h₂.right]
  · filter_upwards [Fr.tendsto_g.eventually h,eventually_cycC] with f hf hc
    apply clear_even
    intro w hw
    obtain ⟨m,rfl⟩ := hf.block B hw
    exact ⟨m,by rw [hc,wt_self_zpow f.one_lt_q, Int.cast_neg]; ring⟩
  · refine (see_dual hx e hv).congr ?_
    filter_upwards [h] with g hg
    rw [B.block_π _ hg.left hv']
    exact (B.block_val _ (fun _ => dual_zero he) (hg.right _ hv')).symm

/-! ### Field inclusion -/

theorem Vista.le (hv : Vista) (hb : 2 ≤ b) : field b ≤ exhibitField b := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (ha|rfl|⟨V,_,_,D,n,hD,h⟩)
  · exact alg_le_exhibitField b (mem_alg.mpr ha)
  · exact pi_mem_exhibitField b
  obtain ⟨X,rfl,hx,wx⟩ := hv hD
  apply Exhibit.mem
  rcases h with ⟨hz, hn⟩ | ht
  · refine exhibit_period hx ?_ (Rzn.period_spec.mpr hz)
    rcases hn with hn|p
    · have hn' : (n:ℝ) + 2 ≤ 2*b := by exact_mod_cast (show n + 2 ≤ 2*b by omega)
      exact wx.spectralGood (by linarith)
    · exact (hv.sharp hx wx p).spectralGood
        (by linarith only [show (2:ℝ) ≤ b by exact_mod_cast hb])
  · exact exhibit_tate_period b hx ht

end Perennial

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
