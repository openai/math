module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Map
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Estimates for calibrated Hamiltonians

## Crude phase estimates

Expecting a loss from s⁻¹. (Sharper estimates on polynomial Hamiltonian fields
proceed via normalized coefficients rather than this estimate.)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter Symp
open scoped FastNormed FastCore FastCLM

variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {S : Set E} {T : Set F}
    {c : Cal.Scale l} {p q : ℝ} {d : ℕ}

namespace Cal.Est

theorem offsets : Est c 0 (Three.offsets : PhGerm l S d _) := ident.map _

theorem onPh [CompleteSpace E] {a : LGerm l S G} (ha : Est c p a) (d : ℕ) :
    Est c p (a.onPh d) :=
  ha.pre LMap.fst

open AGerm ContinuousLinearMap

private theorem compEst {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {x : LGerm l S (F →L[ℝ] G)} {y : LGerm l S (K →L[ℝ] F)} {X Y}
    (hx : Est c p x) (hX : x.Rep X) (hy : Est c q y) (hY : y.Rep Y) :
    ∃ z : LGerm l S _, Est c (p + q) z ∧ z.Rep (fun i s => (X i s).comp (Y i s)) :=
  let A := compL ℝ K F G
  ⟨_, (hx.map A).app hy, (hX.map A).app hY⟩

private theorem flipEst {x : LGerm l S (F →L[ℝ] G)} {X}
    (hx : Est c p x) (hX : x.Rep X) :
    ∃ z : LGerm l S _, Est c p z ∧ z.Rep (fun i s => (compL ℝ F G ℝ).flip (X i s)) :=
  ⟨_, hx.map _, hX.map _⟩

/- Pushforward by A costs twice A. -/
private theorem pushEst {x : LGerm l S (Bivec F)} {a : LGerm l S (F →L[ℝ] G)} {P A}
    (hx : Est c p x) (hP : x.Rep P) (ha : Est c q a) (hA : a.Rep A) :
    ∃ y : LGerm l S _, Est c (q + (p + q)) y ∧
      y.Rep (fun i z => Sharp.push (P i z) (A i z)) := by
  obtain ⟨_, h₁, r₁⟩ := flipEst ha hA
  obtain ⟨_, h₂, r₂⟩ := compEst hx hP h₁ r₁
  exact compEst ha hA h₂ r₂

private theorem prodEst {x : LGerm l S (Bivec F)} {P}
    (hx : Est c p x) (hP : x.Rep P) (Q : Bivec G) (hp : 0 ≤ p) :
    ∃ y : LGerm l S _, Est c p y ∧ y.Rep (fun i z => Sharp.prod (P i z) Q) := by
  obtain ⟨_, h, r⟩ := pushEst hx hP ((GEst.const_fixed (inl ℝ F G)).est c) (const_rep _)
  rw [add_zero, zero_add] at h
  exact ⟨_, h.add (((GEst.const_fixed (Sharp.push Q (inr ℝ F G))).est c).mono hp),
    r.add (const_rep _)⟩

variable [CompleteSpace E] {s : (LGerm l S ℝ)ˣ}
open UnitsChart

private theorem toZEst (hs : Est c 0 s.val) (hi : Est c q (s⁻¹).val) (d : ℕ) (hq : 0 ≤ q) :
    ∃ a : PhGerm l S d _, Est c q a ∧
      a.Rep (fun i z => fderiv ℝ (toZ (s.val.rep i)) (toX (s.val.rep i) z)) := by
  have hz := (hs.onPh d).smul offsets
  rw [add_zero] at hz
  let b : LMap l (ph S d) S := .fst
  have rb : b.Rep _ := LMap.fst_rep
  let f := b.pair (.ofGEst _ (est_zero.mp hz))
  have rf : f.Rep (fun i => toX (s.val.rep i)) :=
    AGerm.Rep.pair rb ((s.val.rep_ok.onPh d).smul offsets_rep)
  have hy := (hi.onPh d).smul offsets
  rw [add_zero] at hy
  have ri : (s⁻¹).val.Rep (fun i x => (s.val.rep i x)⁻¹) :=
    (s⁻¹).val.rep_ok.congr (s.val.rep_ok.unitOK.mono fun _ h => h.2.symm)
  exact ⟨_, (((b.est.est c).mono hq).pair hy).der.pre f,
    (AGerm.Rep.pair rb ((ri.onPh d).smul offsets_rep)).der.pre rf⟩

/-- Coarse estimate on the phase tensor. -/
theorem phase {π : Tensor (.local l S)} (hπ : Est c p π.tensor)
    (hs : Est c 0 s.val) (hi : Est c q (s⁻¹).val) (d : ℕ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    Est c (q + p + q) (π.phase d s).tensor := by
  obtain ⟨_, ha, ra⟩ := toZEst hs hi d hq
  obtain ⟨_, hx, rx⟩ := prodEst (hπ.onPh d) (π.tensor.rep_ok.onPh d) (pairsTensor d) hp
  obtain ⟨_, hy, ry⟩ := pushEst hx rx ha ra
  rw [(π.phase_rep d s).eq' ry, add_assoc]
  exact hy

end Cal.Est
end OAI.MathematicalPhysics.NewtonianGravity.Three

end
end

/-!
## Fields of calibrated polynomial Hamiltonians

We connect variable-length BCH in polynomials to that of fields.
The weight criterion bounds the field (and more strongly the
base component), giving additional powers on high offset degrees
when tested close to zero offset.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
open Filter PolyHam
open scoped FastCore

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι} {D : Dim}

/-! ### BCH -/

section

variable (M : Model D l)

theorem field_scale (c : ι → ℝ) (H : NHam D l) :
    M.field (H.scale c) =
      (AGerm.const c : LGerm l D.phaseDom ℝ) • M.field H := by
  rw [scale_eq_C_mul]
  exact fieldPh_const_mul ..

theorem field_reidx (H : NHam D l) (h : Tendsto ρ u l) :
    (M.field H).reidx h = (M.reindex h).field (H.reidx h) := by
  rw [Model.field, Model.field, reidx_fieldPh, M.reidx_tensor, M.map_s]

theorem field_aggregate (J : ι → Type) [∀ i, Fintype (J i)]
    (w : ι → ℝ) (H : NHam D (widen l J)) :
    M.field (H.aggregate J w) = ((M.wide J).field H).aggregate J w := by
  rw [Model.field, ← aggregate_fieldPh, M.reidx_tensor, M.map_s]
  rfl

open BCH (Word wordProj_tendsto wordCoeff)

theorem field_vterm (n : ℕ) (m : ι → ℕ) (H : NHam D (widen l (fun i => Fin (m i)))) :
    M.field (vterm M.tensor n m H) = BCH.vterm n m ((M.wide _).field H) := by
  rw [vterm, BCH.vterm, field_aggregate]
  refine congrArg (AGerm.aggregate (Word m n) 1) ?_
  unfold wordTerm
  rw [M.reidx_tensor]
  let N := M.wide (Word m n)
  let := N.tensor.poisson
  let x (a : Fin n) := H.reidx (wordProj_tendsto a)
  change N.field (PolyHam.scale (wordCoeff m n) (pbNest n x)) = _
  have e : N.field (pbNest n x) = BCH.vecNest n (N.field ∘ x) := fieldPh_pbNest ..
  rw [field_scale, e]
  refine congrArg (_ • ·) (congrArg (BCH.vecNest n) (funext fun a => ?_))
  exact ((M.wide _).field_reidx H (wordProj_tendsto a)).symm

theorem field_vtrunc (n : ℕ) (m : ι → ℕ) (H : NHam D (widen l (fun i => Fin (m i)))) :
    M.field (vtrunc M.tensor n m H) = BCH.vtrunc n m ((M.wide _).field H) := by
  simp only [vtrunc, map_sum, field_vterm, BCH.vtrunc]

end

/-! ### Field estimates -/

open ContinuousLinearMap

-- Shortcuts on the standard normed spaces in this file.
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem boundedSMul : IsBoundedSMul ℝ E := inferInstance
private theorem tower : IsScalarTower ℝ ℝ E := inferInstance
end
attribute [local instance 1005] boundedSMul tower

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set E} {p q : ℝ}

open AGerm

private theorem pre_id (a : LGerm l S F) : a.pre 1 = a :=
  (a.rep_ok.pre LMap.one_rep).eq' a.rep_ok

private theorem pre_add (x : LGEnd l S) (a b : LGerm l S F) :
    pre (a + b) x = pre a x + pre b x :=
  map_add (pullL x.into) ..

private theorem pre_pair (x : LGEnd l S) (a : LGerm l S F) (b : LGerm l S G) :
    pre (a.pair b) x = (pre a x).pair (pre b x) :=
  ((a.rep_ok.pair b.rep_ok).pre x.rep_ok).eq
    ((a.rep_ok.pre x.rep_ok).pair (b.rep_ok.pre x.rep_ok)) (.of_forall fun _ => rfl)

private theorem pre_smul (x : LGEnd l S) (r : LGerm l S ℝ) (a : LGerm l S F) :
    pre (r • a) x = pre r x • pre a x :=
  ((r.rep_ok.smul a.rep_ok).pre x.rep_ok).eq
    ((r.rep_ok.pre x.rep_ok).smul (a.rep_ok.pre x.rep_ok)) (.of_forall fun _ => rfl)

omit [CompleteSpace E] in
private theorem mapL_smul (g : F →L[ℝ] G) (r : LGerm l S ℝ) (a : LGerm l S F) :
    mapL g (r • a) = r • mapL g a :=
  ((r.rep_ok.smul a.rep_ok).mapL g).eq (r.rep_ok.smul (a.rep_ok.mapL g))
    (.of_forall fun _ => map_smul ..)

omit [CompleteSpace E] in
private theorem mapL_fst (a : LGerm l S F) (b : LGerm l S G) :
    mapL (fst ..) (a.pair b) = a :=
  ((a.rep_ok.pair b.rep_ok).mapL _).eq' a.rep_ok

end

/-- At λ=0 the base component is proportional to yaw. -/
private def Vertical (a : LGerm l D.phaseDom D.NB) : Prop :=
  ∀ᶠ z in (ADom.local l D.phaseDom).filter, z.2.1.q = 0 →
    ∃ c : ℝ, a.rep z.1 z.2 = c • z.2.1.yawField

variable {a b : LGerm l D.phaseDom D.NB}

private theorem Vertical.zero : Vertical (0 : LGerm l D.phaseDom D.NB) :=
  AGerm.zero_rep.rep_eq.mono fun _ he _ => ⟨0, he.trans (zero_smul ..).symm⟩

private theorem Vertical.add (h : Vertical a) (k : Vertical b) : Vertical (a + b) := by
  filter_upwards [h, k, (a.rep_ok.add b.rep_ok).rep_eq] with z ha hb he
  intro hz
  obtain ⟨c, hc⟩ := ha hz
  obtain ⟨d, hd⟩ := hb hz
  exact ⟨c + d, by rw [he, hc, hd, add_smul]⟩

private theorem Vertical.smul (h : Vertical a) (r : LGerm l D.phaseDom ℝ) :
    Vertical (r • a) := by
  filter_upwards [h, (r.rep_ok.smul a.rep_ok).rep_eq] with z ha he
  intro hz
  obtain ⟨c, hc⟩ := ha hz
  exact ⟨_ * c, by rw [he, hc, mul_smul]⟩

open AGerm (mapL)

/-- Field bounds at a test input x. -/
private structure Good (M : Model D l) (x : LGEnd l D.phaseDom) (p : ℝ)
    (V : LGerm l D.phaseDom D.NPhase) : Prop where
  all : Est M.scale p (V.pre x)
  base : Est M.scale (p - 0.9889) (mapL (fst ..) (V.pre x))
  direction : Vertical (mapL (fst ..) V)

variable {M : Model D l} {x : LGEnd l D.phaseDom} {p q : ℝ}

namespace Good

variable {V W : LGerm l D.phaseDom D.NPhase}

private theorem mono (h : Good M x p V) (hp : p ≤ q) : Good M x q V :=
  ⟨h.all.mono hp, h.base.mono (by est [hp]), h.direction⟩

private theorem zero : Good M x p 0 := by
  have e : AGerm.pre (0 : LGerm l D.phaseDom D.NPhase) x = 0 :=
    map_zero (AGerm.pullL x.into)
  exact ⟨by rw [e]; exact Est.zero, by rw [e, map_zero]; exact Est.zero,
    by rw [map_zero]; exact Vertical.zero⟩

private theorem add (h : Good M x p V) (k : Good M x p W) : Good M x p (V + W) where
  all := by rw [pre_add]; exact h.all.add k.all
  base := by rw [pre_add, map_add]; exact h.base.add k.base
  direction := by rw [map_add]; exact h.direction.add k.direction

private theorem nsmul (h : Good M x p V) (n : ℕ) : Good M x p (n • V) := by
  induction n with
  | zero => rw [zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

private theorem sum {A : Type} {s : Finset A} {f : A → LGerm l D.phaseDom D.NPhase}
    (h : ∀ i ∈ s, Good M x p (f i)) : Good M x p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Good M x p) (fun _ _ => add) zero h

private theorem smul {r : LGerm l D.phaseDom ℝ} (h : Good M x p V)
    (hr : Est M.scale q (r.pre x)) : Good M x (q + p) (r • V) where
  all := by rw [pre_smul]; exact hr.smul h.all
  base := by rw [pre_smul, mapL_smul, add_sub_assoc]; exact hr.smul h.base
  direction := by rw [mapL_smul]; exact h.direction.smul _

private theorem pair {z : LGerm l D.phaseDom D.Z}
    (ha : Est M.scale (p - 0.9889) a) (hd : Vertical a) (hz : Est M.scale p z) :
    Good M x p (a.pair z) where
  all := Est.pre ((ha.mono (by est)).pair hz) x
  base := by rw [pre_pair, mapL_fst]; exact Est.pre ha x
  direction := by rw [mapL_fst]; exact hd

end Good

private theorem pure_vertical {f} (h : M.Pure p f) :
    Vertical ((M.tensor.ham f).onPh D.d) := by
  filter_upwards [((M.tensor.ham f).rep_ok.onPh D.d).rep_eq,
    (ph_tendsto D.d).eventually h.ham_at_zero] with z e h
  rw [e]
  exact h

private theorem zpos_est (i : Axis D.d) :
    Est M.scale 0 (zpos i : LGerm l D.phaseDom ℝ) :=
  Est.offsets.map _

private theorem field_C {f} (h : M.Pure p f) :
    Good M x (p - 0.0011) (M.field (MvPolynomial.C f)) := by
  rw [field, fieldPh_C]
  refine Good.pair ((Est.onPh h.ham D.d).mono (by est)) (pure_vertical h) ?_
  let := M.tensor.poisson
  have e : -(M.s⁻¹.val * M.tensor.pb M.s.val f) = logPb M.s f := by
    rw [← mul_neg, ← Tensor.pb_skew]
    rfl
  rw [e]
  exact ((Est.onPh h.logPb.est D.d).smul Est.offsets).mono (by est)

private theorem exists_half : ∃ f, M.Pure 0 f ∧
    M.s.val • M.tensor.ham M.s.val = M.tensor.ham f := by
  have h : M.Pure 0 (M.s.val * M.s.val) := by
    have hp := (Unitless.one (M := M)).to_pure
    rw [mul_one, sq] at hp
    exact hp.mono (by est)
  refine ⟨_, h.rat_smul (2⁻¹), ?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_inv, Rat.cast_ofNat, map_smul, Tensor.ham_mul,
      ← two_smul ℝ, inv_smul_smul₀ (by est : (2 : ℝ) ≠ 0)]

private theorem good_pair (i : Axis D.d) :
    Good M x 0 (((-zpos i : LGerm l D.phaseDom ℝ) •
      (M.s.val • M.tensor.ham M.s.val).onPh D.d).pair
        (AGerm.const (fun _ => i.vec))) := by
  obtain ⟨f, h, e⟩ := exists_half (M := M)
  rw [e]
  exact Good.pair (((zpos_est i).neg.smul (Est.onPh h.ham D.d)).mono (by est))
    ((pure_vertical h).smul _) ((GEst.const_fixed _).est _)

private theorem pre_zpos
    (hx : Est M.scale (-q) (x.toG.map (snd ..))) (i : Axis D.d) :
    Est M.scale (-q) ((zpos i).pre x) := by
  have e : (zpos i).pre x = (x.toG.map (snd ..)).map (proj i) :=
    ((zpos_rep i).pre x.rep_ok).eq' ((x.rep_ok.map _).map _)
  rw [e]
  exact hx.map _

private theorem est_prod {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {X : Scale l} (s : Finset A) (p : A → ℝ) (f : A → LGerm l S ℝ)
    (h : ∀ i, Est X (p i) (f i)) : Est X (∑ i ∈ s, p i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact Est.one
  | @insert i _ hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

private theorem pre_zprod (hx : Est M.scale (-q) (x.toG.map (snd ..)))
    (m : Index D.d) :
    Est M.scale (-q * m.degree) ((zprod m).pre x) := by
  change Est _ _ (AGerm.pullAlg x.into (zprod m))
  simp only [zprod, map_prod, map_pow, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
  exact est_prod _ _ _ fun i => (pre_zpos hx i).pow _

private theorem good_nmono {f} (hf : M.Unitless p f) (m : Index D.d)
    (hx : Est M.scale (-q) (x.toG.map (snd ..))) (hq : 0 ≤ q) :
    Good M x (p - q * ((m.degree - 1 : ℕ) : ℝ)) (M.field (nmono M.s m f)) := by
  rw [field, fieldPh_nmono]
  refine Good.add (((field_C hf.to_pure).smul (pre_zprod hx m)).mono ?_) ?_
  · have e : ((m.degree - 1 : ℕ) : ℝ) ≤ m.degree := Nat.cast_le.mpr (Nat.sub_le ..)
    est [mul_le_mul_of_nonneg_left e hq]
  · rw [sub_eq_add_neg, ← neg_mul]
    refine Good.smul (Good.sum fun i _ => ?_) (Est.pre (Est.onPh hf.est D.d) x)
    by_cases hi : m i = 0
    · rw [hi, zero_smul]; exact Good.zero
    refine Good.nsmul ?_ _
    rw [← degree_sub hi, Nat.add_sub_cancel]
    exact ((good_pair i).smul (pre_zprod hx _)).mono (add_zero _).le

theorem Unitless.field_nmono_pre {f} (hf : M.Unitless p f) (m : Index D.d)
    (hx : Est M.scale (-q) (x.toG.map (snd ..))) (hq : 0 ≤ q) :
    Est M.scale (p - q * ((m.degree - 1 : ℕ) : ℝ)) ((M.field (nmono M.s m f)).pre x) :=
  (good_nmono hf m hx hq).all

variable {H : NHam D l}

private theorem good (h : M.Weight p H) {k : ℕ}
    (hcut : ∀ m : Index D.d, m.degree < k → H.coeff m = 0)
    (hx : Est M.scale (-q) (x.toG.map (snd ..))) (hq : 0 ≤ q) :
    Good M x (p - q * ((k - 1 : ℕ) : ℝ)) (M.field H) := by
  rw [as_sum_nmono M.s H, map_sum]
  refine Good.sum fun m hm => ?_
  have e : k ≤ m.degree :=
    le_of_not_gt fun hk => MvPolynomial.mem_support_iff.mp hm (hcut m hk)
  have he : ((k - 1 : ℕ) : ℝ) ≤ ((m.degree - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right e 1)
  refine Good.mono ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left he hq) p)
  by_cases hm0 : m = 0
  · subst m
    rw [nmono_def, factor_ncoeff, MvPolynomial.monomial_zero', map_zero, Nat.zero_sub,
      Nat.cast_zero, mul_zero, sub_zero]
    exact (field_C h.base).mono (add_sub_cancel_right ..).le
  · exact good_nmono (h.offsets m hm0) m hx hq

private theorem good_id (h : M.Weight p H) : Good M 1 p (M.field H) :=
  (good h (k := 0) (q := 0) (fun _ hk => (Nat.not_lt_zero _ hk).elim)
    (by rw [neg_zero]; exact Est.ident.map _) le_rfl).mono (by est)

theorem Weight.field_pre (h : M.Weight p H) {k : ℕ}
    (hcut : ∀ m : Index D.d, m.degree < k → H.coeff m = 0)
    (hx : Est M.scale (-q) (x.toG.map (snd ..))) (hq : 0 ≤ q) :
    Est M.scale (p - q * ((k - 1 : ℕ) : ℝ)) ((M.field H).pre x) :=
  (good h hcut hx hq).all

theorem Weight.field (h : M.Weight p H) : Est M.scale p (M.field H) := by
  simpa only [pre_id] using (good_id h).all

theorem Weight.field_fst (h : M.Weight p H) :
    Est M.scale (p - 0.9889) ((M.field H).map (fst ..)) := by
  have g := (good_id h).base
  rw [pre_id] at g
  exact g

theorem Weight.field_at_zero (h : M.Weight p H) :
    ∀ᶠ z in (ADom.local l D.phaseDom).filter, z.2.1.q = 0 →
      ∃ c : ℝ, ((M.field H).rep z.1 z.2).1 = c • z.2.1.yawField := by
  filter_upwards [(good_id h).direction, ((M.field H).rep_ok.mapL (fst ..)).rep_eq] with z hz e
  rw [e] at hz
  exact hz

open scoped FastCLM in
theorem est_phase (M : Model D l) :
    Est M.scale 4 (M.tensor.phase D.d M.s).tensor :=
  (M.est_tensor.phase (M.est_s.mono (by est)) M.est_s_inv D.d (by est) (by est)).mono (by est)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
