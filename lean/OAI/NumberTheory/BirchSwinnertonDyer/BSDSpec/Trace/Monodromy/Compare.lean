module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Probe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Monodromy

/-!
# From invariant dimensions to the connected group

A criterion for `GroupMatch`, using traces of pairs of tests.
Recover compact forms from joint law with character tags. Algebraize.
This part is independent of Galois representations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P7.MON Filter Topology
open MeasureTheory Function
open scoped RepNotation

variable {n : Type} [Fintype n] [DecidableEq n]
variable {M N : Subgroup (GL n ℂ)}

/-- Occurrence of a one-dimensional character. -/
def HasLine {G : Type} [Group G] (V : Rho G) (χ : G →* ℂ) : Prop :=
  ∃ f : (Rho.line χ).ρ →ᵣ V.ρ, f ≠ 0

/-- The tests. -/
structure Test (R : Rho M → Rho N → Prop) where
  left : Rho M
  right : Rho N
  pair : R left right

/-- Equality of characters of all tests at two points (on either side). -/
def Related (R : Rho M → Rho N → Prop) (a b : M ⊕ N) : Prop :=
  ∀ V W, R V W → Sum.elim V.char W.char a = Sum.elim V.char W.char b

/-- If all test characters agree then so do these spectra. -/
def Sees (R : Rho M → Rho N → Prop) (V : Rho M) (W : Rho N) : Prop :=
  ∀ a b, Related R a b → Sum.elim V.roots W.roots a = Sum.elim V.roots W.roots b

/-- Each one-dimensional character on the left occurring in a test forms itself a test
together with some character on the other side. -/
def HasTags (R : Rho M → Rho N → Prop) : Prop :=
  ∀ V W, R V W → ∀ χ, HasLine V χ → ∃ ψ, R (.line χ) (.line ψ)

/-- Comparison criterion (see `groupMatch`). -/
structure Tests (R : Rho M → Rho N → Prop) : Prop where
  regular : ∀ {V W}, R V W → V.Regular ∧ W.Regular
  triv : R (.triv M) (.triv N)
  tprod : ∀ {V W X Y}, R V W → R X Y → R (V.tprod X) (W.tprod Y)
  dual : ∀ {V W}, R V W → R V.dual W.dual
  invDim : ∀ {V W}, R V W → V.invDim = W.invDim
  tags : HasTags R
  tags' : HasTags (swap R)
  sees : Sees R (Rho.ofGL M.subtype) (Rho.ofGL N.subtype)

variable {R : Rho M → Rho N → Prop}

lemma Sees.char {V W} (h : Sees R V W) {a b} (he : Related R a b) :
    Sum.elim V.char W.char a = Sum.elim V.char W.char b := by
  have := congrArg Multiset.sum (h a b he)
  cases a <;> cases b <;> simp only [Sum.elim_inl, Sum.elim_inr, ← Rho.sum_roots] <;> exact this

lemma Sees.swap {V W} (h : Sees R V W) : Sees (swap R) W V := by
  intro a b he
  have := h a.swap b.swap (fun X Y hXY => by
    cases a <;> cases b <;> exact he Y X hXY)
  cases a <;> cases b <;> exact this

lemma Tests.swap (h : Tests R) : Tests (swap R) where
  regular p := (h.regular p).symm
  triv := h.triv
  tprod a b := h.tprod a b
  dual a := h.dual a
  invDim p := (h.invDim p).symm
  tags := h.tags'
  tags' := h.tags
  sees := h.sees.swap

section
variable {G : Type} [Group G]
variable {V : Rho M} {d : G →* M} {χ : G →* ℂ}

lemma HasLine.get {W : Rho G} (h : HasLine W χ) :
    ∃ f : (Rho.line χ).ρ →ᵣ W.ρ, Injective f := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, (injective_iff_map_eq_zero f).mpr fun x hx => ?_⟩
  by_contra hx'
  refine hf (DFunLike.ext _ _ fun y => ?_)
  change ℂ at x y
  rw [← show (y / x) • x = y from div_mul_cancel₀ _ hx', map_smul f, hx]
  simp

lemma HasLine.of_injective {W : Rho G} (f : (Rho.line χ).ρ →ᵣ W.ρ) (hf : Injective f) :
    HasLine W χ :=
  ⟨f, by rintro rfl; exact (one_ne_zero (α := ℂ)) (hf rfl)⟩

private lemma line_surj (ρ : Representation ℂ M ℂ) : ∃ η, (Rho.line η).ρ = ρ := by
  have he (g : M) (x : ℂ) : ρ g x = ρ g 1 * x := by
    simpa [mul_comm] using map_smul (ρ g) x 1
  refine ⟨{
    toFun g := ρ g 1
    map_one' := by rw [map_one ρ]; rfl
    map_mul' g h := by rw [map_mul]; exact he _ _
  }, MonoidHom.ext fun g => LinearMap.ext fun x => (he g x).symm⟩

lemma HasLine.lift (h : HasLine (V.pull d) χ)
    (hd : ZDense M (Set.range d)) (hv : V.Regular) :
    ∃ η : M →* ℂ, η.comp d = χ ∧ (Rho.line η).Regular ∧ HasLine V η := by
  obtain ⟨f, hf⟩ := h.get
  obtain ⟨ρ, hr, eq, hf'⟩ := hv.lift hd (Rho.line χ) f.toLinearMap hf (fun _ _ => f.comm ..)
  obtain ⟨η, rfl⟩ := line_surj ρ
  refine ⟨η, MonoidHom.ext fun g => ?_, hr, .of_injective (.mk f.toLinearMap
    (fun g => LinearMap.ext (hf' g))) hf⟩
  have : η (d g) * 1 = χ g * 1 := LinearMap.congr_fun (DFunLike.congr_fun eq g) (1 : ℂ)
  simpa using this

end

variable (C : Capsule M) (D : Capsule N)

/-- Joint observation of a test on both compact forms. -/
def observe (i : Test R) : C.K ⊕ D.K → ℂ :=
  Sum.elim (i.left.pull C.incl).char (i.right.pull D.incl).char

lemma observe_related {x y} (eq : ∀ i : Test R, observe C D i x = observe C D i y) :
    Related R (Sum.map C.incl D.incl x) (Sum.map C.incl D.incl y) := by
  intro V W h
  cases x <;> cases y <;> exact eq ⟨V, W, h⟩

lemma Tests.joint (h : Tests R) : Probe (observe (R := R) C D) where
  cont i :=
    (Rho.continuous_char_of_coeff _ (C.live (h.regular i.pair).1)).sumElim
      (Rho.continuous_char_of_coeff _ (D.live (h.regular i.pair).2))
  one := ⟨⟨_, _, h.triv⟩, by rintro (_ | _) <;> simp [observe]⟩
  mul i j := ⟨⟨_, _, h.tprod i.pair j.pair⟩, by rintro (_ | _) <;> simp [observe]⟩
  star' i := by
    refine ⟨⟨_, _, h.dual i.pair⟩, ?_⟩
    rintro (x | x) <;> simp only [observe, Sum.elim_inl, Sum.elim_inr, Rho.pull_dual]
    · exact (C.live (h.regular i.pair).1).conj_char x
    · exact (D.live (h.regular i.pair).2).conj_char x

include D in
lemma Tests.probes (h : Tests R) : C.Probes (Test.left (R := R)) := by
  have hp := h.joint C D
  refine {
    regular := fun i => (h.regular i.pair).1
    good := {
      cont := fun i => (hp.cont i).comp continuous_inl
      one := hp.one.imp fun _ he x => he (.inl x)
      mul := fun i j => (hp.mul i j).imp fun _ he x => he (.inl x)
      star' := fun i => (hp.star' i).imp fun _ he x => he (.inl x)
    }
    isolates := fun x hx => C.one_of_trace ?_
  }
  exact h.sees.char (observe_related C D (R := R) (x := .inl x) (y := .inl 1) hx)

/-- Character tags. -/
structure Tag (R : Rho M → Rho N → Prop) where
  left : M →* ℂ
  right : N →* ℂ
  pair : R (.line left) (.line right)

def Tag.swap (i : Tag R) : Tag (Function.swap R) :=
  ⟨i.right, i.left, i.pair⟩

def tagLeft (h : Tests R) (i : Tag R) : C.K →ₜ* ℂ :=
  ⟨i.left.comp C.incl, by
    refine (Rho.continuous_char_of_coeff _ (C.live (h.regular i.pair).1)).congr fun x => ?_
    exact Rho.char_line _ (C.incl x)⟩

def tagRight (h : Tests R) (i : Tag R) : D.K →ₜ* ℂ :=
  tagLeft D h.swap i.swap

include D in
lemma Tests.surjective_left (h : Tests R) : Surjective (tagLeft C h) := by
  intro χ
  have : Nontrivial (Rho.line χ.toMonoidHom) := inferInstanceAs (Nontrivial ℂ)
  obtain ⟨i, hi⟩ := (h.probes C D).hit (Live.line χ)
  obtain ⟨η, eq, _, hη⟩ := HasLine.lift hi C.dense (h.regular i.pair).1
  obtain ⟨ψ, hp⟩ := h.tags _ _ i.pair η hη
  exact ⟨⟨η, ψ, hp⟩, DFunLike.ext _ _ fun x => DFunLike.congr_fun eq x⟩

include C in
lemma Tests.surjective_right (h : Tests R) : Surjective (tagRight D h) := by
  intro χ
  obtain ⟨i, hi⟩ := h.swap.surjective_left D C χ
  exact ⟨i.swap, hi⟩

def profile (h : Tests R) : C.K ⊕ D.K → (ℂ → ℂ) × (Tag R → ℂ) :=
  Sum.elim (Compact.profile (tagLeft C h)) (Compact.profile (tagRight D h))

private lemma profile_fst (x : C.K) (z : ℂ) :
    (z • (1 : Matrix n n ℂ) - x.val.val).det =
      (((Rho.ofGL M.subtype).roots (C.incl x)).map (z - ·)).prod := by
  rw [C.spectra, ← Algebra.algebraMap_eq_smul_one]
  rw [show algebraMap _ _ z = Matrix.scalar n z from rfl, ← Matrix.eval_charpoly]
  exact (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (Matrix.charpoly_monic _) _

lemma Tests.profile_eq (h : Tests R) (x y : C.K ⊕ D.K)
    (he : Related R (Sum.map C.incl D.incl x) (Sum.map C.incl D.incl y)) :
    profile C D h x = profile C D h y := by
  apply Prod.ext
  · funext z
    have e := congrArg (fun Λ => (Λ.map (z - ·)).prod) (h.sees _ _ he)
    cases x <;> cases y <;>
      simp only [profile, Sum.elim_inl, Sum.elim_inr, Compact.profile, profile_fst] <;>
      exact e
  · funext i
    have e := he _ _ i.pair
    cases x <;> cases y <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Rho.char_line] at e <;>
      exact e

lemma Capsule.integral_char [MeasurableSpace C.K] [BorelSpace C.K]
    {V : Rho M} (hv : V.Regular) :
    (∫ x, V.char (C.incl x) ∂(haarProb C.K)) = V.invDim := by
  rw [← hv.invDim_eq C.dense]
  exact Rho.integral_char _ _ (C.live hv)

section

variable [MeasurableSpace C.K] [BorelSpace C.K] [MeasurableSpace D.K] [BorelSpace D.K]

lemma Tests.law (h : Tests R)
    (f : C.K ⊕ D.K → ℂ) (hc : Continuous f)
    (he : ∀ x y, Related R (Sum.map C.incl D.incl x) (Sum.map C.incl D.incl y) → f x = f y) :
    ∫ x, f (.inl x) ∂(haarProb C.K) = ∫ y, f (.inr y) ∂(haarProb D.K) := by
  let L : C(C.K ⊕ D.K, ℂ) →L[ℂ] ℂ :=
    (average (haarProb C.K)).comp (ContinuousMap.compCLM _ _ ⟨_, continuous_inl⟩) -
    (average (haarProb D.K)).comp (ContinuousMap.compCLM _ _ ⟨_, continuous_inr⟩)
  refine sub_eq_zero.mp ((h.joint C D).zero L ?_ ⟨f, hc⟩
    (fun x y eq => he x y (observe_related C D eq)))
  intro i
  exact sub_eq_zero.mpr ((C.integral_char (h.regular i.pair).1).trans
    ((congrArg _ (h.invDim i.pair)).trans (D.integral_char (h.regular i.pair).2).symm))

lemma Tests.profile_law (h : Tests R)
    (F : ((ℂ → ℂ) × (Tag R → ℂ)) → ℂ) (hf : Continuous F) :
    ∫ x, F (Compact.profile (tagLeft C h) x) ∂(haarProb C.K) =
      ∫ y, F (Compact.profile (tagRight D h) y) ∂(haarProb D.K) := by
  have hc : Continuous (profile C D h) :=
    (Compact.continuous_profile _).sumElim (Compact.continuous_profile _)
  exact h.law C D (F ∘ profile C D h) (hf.comp hc)
    (fun x y eq => congrArg F (h.profile_eq C D x y eq))

lemma Capsule.integral_norm {V : Rho M} (hv : V.Regular) :
    (∫ x, star (V.char (C.incl x)) * V.char (C.incl x) ∂(haarProb C.K)) = V.homDim V := by
  rw [Rho.homDim_eq_invDim, ← C.integral_char (hv.dual.tprod hv)]
  congr 1
  funext x
  rw [Rho.char_tprod]
  have h := C.live hv
  have e := h.conj_char x
  rw [← Rho.pull_dual, Rho.char_pull, Rho.char_pull] at e
  rw [e]

end

include C in
private lemma irred_iff :
    (Rho.ofGL M.subtype).Irred ↔
      (Rho.ofGL M.subtype).homDim (Rho.ofGL M.subtype) = 1 := by
  rw [Rho.irred_iff, ← (Rho.semisimple_iff _).mp C.reductive.2]

include C D in
lemma Tests.irred (h : Tests R) : (Rho.ofGL M.subtype).Irred ↔ (Rho.ofGL N.subtype).Irred := by
  borelize (↥C.K)
  borelize (↥D.K)
  let f := (Sum.elim (Rho.ofGL M.subtype).char (Rho.ofGL N.subtype).char).comp (Sum.map C.incl D.incl)
  have hc : Continuous f :=
    ((continuous_of_mem_reg (Rho.regular_ofGL M).char_mem).sumElim
      (continuous_of_mem_reg (Rho.regular_ofGL N).char_mem)).comp
      (C.regular.continuous.sumMap D.regular.continuous)
  have eq := (C.integral_norm (Rho.regular_ofGL M)).symm.trans
    ((h.law C D (fun x => star (f x) * f x) (hc.star.mul hc) (fun _ _ he =>
      congrArg (fun z => star z * z) (h.sees.char he))).trans
      (D.integral_norm (Rho.regular_ofGL N)))
  rw [irred_iff C, irred_iff D, Nat.cast_injective eq]

/-- An isomorphism of compact forms that matches defining traces yields
conjugacy. `Agrees` is just the trace condition. -/
def Agrees (e : C.K ≃ₜ* D.K) : Prop :=
  ∀ x : C.K, Matrix.trace (e x).val.val = Matrix.trace x.val.val

lemma Tests.recover (h : Tests R) :
    ∃ e : C.K ≃ₜ* D.K, (Rho.ofGL M.subtype).Irred → Agrees C D e := by
  borelize (↥C.K)
  borelize (↥D.K)
  obtain ⟨e, he⟩ := Compact.recover _ _ C.unitary D.unitary _ _
    (h.surjective_left C D) (h.surjective_right C D)
    (haarProb _) (haarProb _) (h.profile_law C D)
  refine ⟨e, fun hi x => ?_⟩
  exact he (C.scalarOnly hi) (D.scalarOnly ((h.irred C D).mp hi)) x

/-- Extend the isomorphism regularly: algebraize the matrix
representation, then use density for the range condition. -/
lemma Tests.extend (h : Tests R) (e : C.K ≃ₜ* D.K) :
    ∃ d : M →* N, RegularMap d ∧ ∀ x, d (C.incl x) = D.incl (e x) := by
  let V := (Rho.ofGL N.subtype).pull (D.incl.comp e.toMulEquiv.toMonoidHom)
  have hc : Live V := fun x f =>
    (D.live (Rho.regular_ofGL N) x f).comp e.continuous
  obtain ⟨σ, hr, eq⟩ := (h.probes C D).algebraize hc
  let b := Pi.basisFun ℂ n
  let ρ := (Rho.of σ).toGL b
  have hρ (x) : ρ (C.incl x) = (D.incl (e x) : GL n ℂ) := by
    apply Units.ext
    rw [Rho.toGL_apply]
    exact (congrArg (LinearMap.toMatrix b b) (DFunLike.congr_fun eq x)).trans
      (Rho.toMatrix_ofGL N.subtype (D.incl (e x)))
  have mem (g : M) : ρ g ∈ N := by
    apply D.closed
    intro f hf hz
    refine C.dense _ (hr.toGL_le b (regGL_comp ρ hf)) ?_ g
    rintro _ ⟨x, rfl⟩
    rw [hρ]
    exact hz _ (D.incl (e x)).property
  exact ⟨ρ.codRestrict N mem, .of_le (hr.toGL_le b), fun x => Subtype.ext (hρ x)⟩

private lemma extension_leftInverse (e : C.K ≃ₜ* D.K)
    {d : M → N} (hd : RegularMap d) (h : ∀ x, d (C.incl x) = D.incl (e x))
    {d' : N → M} (hd' : RegularMap d') (h' : ∀ x, d' (D.incl x) = C.incl (e.symm x)) :
    LeftInverse d' d := by
  intro g
  apply Subtype.ext
  apply Units.ext
  ext i j
  have r := reg_entry M i j
  exact congrFun (C.dense.ext_range (hd'.comp hd _ r) r
    (fun x => by simp only [h, h', e.symm_apply_apply])) g

theorem Tests.algebraize (h : Tests R) (e : C.K ≃ₜ* D.K) :
    ∃ φ : M ≃* N, RegularMap φ ∧ RegularMap φ.symm ∧
      (∀ x, φ (C.incl x) = D.incl (e x)) ∧
      (Agrees C D e → ∃ P : GL n ℂ, ∀ g : M, (φ g : GL n ℂ) = P * (g : GL n ℂ) * P⁻¹) := by
  obtain ⟨d, hd, hde⟩ := h.extend C D e
  obtain ⟨d', hd', hde'⟩ := h.swap.extend D C e.symm
  let φ : M ≃* N := {
    d with
    invFun := d'
    left_inv := extension_leftInverse C D e hd hde hd' hde'
    right_inv := extension_leftInverse D C e.symm hd' hde' hd hde
  }
  refine ⟨φ, hd, hd', hde, fun hi => ?_⟩
  have hw := (Rho.regular_ofGL N).pull hd
  have eq := C.dense.ext_range hw.char_mem (Rho.regular_ofGL M).char_mem
    (fun x => by rw [Rho.char_pull, hde, D.trace_incl, C.trace_incl]; exact hi x)
  obtain ⟨f⟩ := Rho.Semisimple.iso_of_char_eq C.reductive.2 (hw.semisimple C.reductive) eq.symm
  let a := Matrix.GeneralLinearGroup.toLin (n := n) (R := ℂ)
  obtain ⟨P, hP⟩ := a.surjective (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine ⟨P, fun g => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply a.injective
  rw [map_mul, map_mul, hP]
  exact Units.ext (f.isIntertwining' g).symm

/-- Package the data for comparison. -/
structure Comparison (M N : Subgroup (GL n ℂ)) where
  C : Capsule M
  D : Capsule N
  R : Rho M → Rho N → Prop
  tests : Tests R

/-- From test comparisons to connected-group isomorphism. -/
theorem groupMatch (h : Nonempty (Comparison M N)) : GroupMatch M N := by
  obtain ⟨C, D, R, h⟩ := h.some
  obtain ⟨e, he⟩ := h.recover C D
  obtain ⟨φ, hu, hv, _, hc⟩ := h.algebraize C D e
  exact ⟨h.irred C D, φ, hu, hv, fun hi => hc (he hi)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy
