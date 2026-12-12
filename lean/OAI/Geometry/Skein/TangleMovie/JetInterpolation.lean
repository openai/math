import OAI.Geometry.Skein.TangleMovie.SurfaceJets

/-!
Polynomials in affine forms prescribe the time derivative and the first three spatial derivatives
independently at finitely many chart points.
-/

/-! Finite-dimensional smooth spaces sufficing for interpolation. -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev AffineForm := ℝ×SpaceTime →L[ℝ] ℝ

abbrev AffineForm.eval (x : AffineForm) : SpaceTime→ℝ := fun v => x (1, v)

def AffineForm.subtractConst (a : Covector) (t : ℝ) : AffineForm :=
   (-t) • .fst ℝ ℝ SpaceTime + a ∘L .snd ℝ ℝ SpaceTime

lemma AffineForm.eval_subtractConst (a : Covector) (t : ℝ) :
    (subtractConst a t).eval = fun x => a x - t := by
  funext; simp [eval, subtractConst]; ring

lemma AffineForm.contDiff_eval (x : AffineForm) : ContDiff ℝ ∞ x.eval :=
  x.contDiff.comp (contDiff_const.prodMk contDiff_id)

inductive PolynomialDegree : ℕ→(SpaceTime→E)→Prop
  | const (d:ℕ) (e:E) : PolynomialDegree d (fun _=>e)
  | add {d:ℕ} {f g:SpaceTime→E} (h:PolynomialDegree d f) (k:PolynomialDegree d g) :
      PolynomialDegree d (fun p => f p+g p)
  | affine_smul {d:ℕ} (l:AffineForm) {f:SpaceTime→E} (e: PolynomialDegree d f) :
      PolynomialDegree (d+1) (fun p => l.eval p • f p)

namespace PolynomialDegree
variable {d e : ℕ} {f g : SpaceTime→E}

lemma succ (h : PolynomialDegree d f) : PolynomialDegree (d+1) f := by
  have t := affine_smul (.fst ℝ ℝ SpaceTime) h
  unfold AffineForm.eval at t
  simpa using t

lemma mono (h : PolynomialDegree d f) (i : d ≤ e) : PolynomialDegree e f :=
  Nat.le_induction h (fun _ _ => succ) _ i

lemma add_max (h : PolynomialDegree d f) (k : PolynomialDegree e g) :
    PolynomialDegree (max d e) (fun p => f p+g p) :=
  add (h.mono (le_max_left ..)) (k.mono (le_max_right ..))

lemma smooth (h : PolynomialDegree d f) : ContDiff ℝ ∞ f := by
  induction h with
  | const => exact contDiff_const
  | add _ _ a b => exact a.add b
  | affine_smul l _ a => exact l.contDiff_eval.smul a

lemma const_smul (c : ℝ) (h : PolynomialDegree d f) : PolynomialDegree d (fun p => c • f p) := by
  induction h with
  | const => exact const _ _
  | add _ _ a b => simpa only [smul_add] using add a b
  | affine_smul l _ a => simpa only [smul_comm c] using affine_smul l a

lemma smul {b : SpaceTime→ℝ} (h : PolynomialDegree d f) (k : PolynomialDegree e b) :
    PolynomialDegree (d+e) (fun p => b p • f p) := by
  induction k with
  | const e c => exact (h.const_smul c).mono (by omega)
  | add _ _ a b => simpa only [←add_smul] using add a b
  | affine_smul l _ a => simpa only [smul_assoc, add_assoc] using affine_smul l a

lemma affine (l : AffineForm) : PolynomialDegree 1 l.eval := by
  simpa using affine_smul l (const 0 (1 : ℝ))

lemma mul {b g : SpaceTime→ℝ} (h : PolynomialDegree d b) (k : PolynomialDegree e g) :
    PolynomialDegree (d+e) (fun p => b p*g p) := by
  simpa only [smul_eq_mul, mul_comm] using smul h k

end PolynomialDegree

structure PolynomialFamily (d : ℕ) (Θ E : Type)
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eval : Θ→SpaceTime→E
  smooth : ContDiff ℝ ∞ (uncurry eval)
  add (x y) : eval (x+y) = eval x+eval y
  smul (r : ℝ) (x) : eval (r • x) = r • eval x
  represents {f : SpaceTime→E} : PolynomialDegree d f → ∃ θ, eval θ = f

namespace PolynomialFamily

variable (E) in
private def constant : PolynomialFamily 0 E E where
  eval := fun θ _ => θ
  smooth := contDiff_fst
  add _ _ := rfl
  smul _ _ := rfl
  represents := by
    intro f h
    generalize q : (0 : ℕ) = u at h
    induction h with
    | const => exact ⟨_,rfl⟩
    | add _ _ a b =>
      obtain ⟨x, rfl⟩ := a q; obtain ⟨y, rfl⟩ := b q
      exact ⟨_, rfl⟩
    | affine_smul => cases q

variable {Θ : Type} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {d : ℕ}

private def succ (p : PolynomialFamily d Θ E) : PolynomialFamily (d+1) (ℝ×SpaceTime→L[ℝ]Θ) E where
  eval := fun θ x => p.eval (θ (1, x)) x
  smooth := p.smooth.comp ((contDiff_fst.clm_apply (contDiff_const.prodMk contDiff_snd)).prodMk contDiff_snd)

  add _ _ := funext fun _ => congrFun (p.add _ _) _
  smul _ _ := funext fun _ => congrFun (p.smul _ _) _
  represents := by
    intro f h
    generalize q : d+1 = u at h
    induction h with
    | const n c =>
      obtain ⟨x, e⟩ := p.represents (PolynomialDegree.const d c)
      exact ⟨ContinuousLinearMap.smulRight (.fst ℝ ℝ SpaceTime) x, funext fun _ => by
        simp [e]⟩
    | add _ _ a b =>
      obtain ⟨x, rfl⟩ := a q; obtain ⟨y, rfl⟩ := b q
      exact ⟨x+y, funext fun _ => congrFun (p.add _ _) _⟩
    | affine_smul l i =>
      obtain rfl := Nat.succ.inj q
      obtain ⟨x, rfl⟩ := p.represents i
      exact ⟨l.smulRight x, funext fun _ => congrFun (p.smul _ _) _⟩

variable (E) [FiniteDimensional ℝ E] in
lemma exists_family (n : ℕ) :
    ∃ (Ω : Type) (_ : NormedAddCommGroup Ω) (_ : NormedSpace ℝ Ω),
      FiniteDimensional ℝ Ω ∧ Nonempty (PolynomialFamily n Ω E) := by
  induction n with
  | zero => exact ⟨E,inferInstance,inferInstance,inferInstance,⟨constant E⟩⟩
  | succ d h =>
    obtain ⟨T, i, j, k, ⟨p⟩⟩ := h
    exact ⟨_, _, _, inferInstance, ⟨p.succ⟩⟩

end PolynomialFamily

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

/-! ## Interpolating jets in linear patches -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

local notation "Sm" => SmoothNear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : FramedSurface} {v : TransversePlane}

lemma smoothAt_chart {c : GenericProjection.SurfaceChart W} (e : v ∈ c.domain) :
    Sm c.parametrization v :=
  (c.isOpen_domain.eventually_mem e).mono fun _ d => c.smooth_parametrization _ d

lemma smoothAt_comp_chart {f : SpaceTime→E} (h : ContDiff ℝ ∞ f)
    {c : GenericProjection.SurfaceChart W} (e : v ∈ c.domain) : Sm (f ∘ c.parametrization) v :=
  (smoothAt_chart e).mono fun _ d => h.comp_contDiffAt _ d

private lemma degree_cubic_model (L : SurfaceFrame) (x : Jet E) (w : TransversePlane) :
    PolynomialDegree 3 (x.model w ∘ L) := by
  have s := PolynomialDegree.affine (.subtractConst (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L L) w.1)
  rw [AffineForm.eval_subtractConst] at s
  have t := PolynomialDegree.affine (.subtractConst (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L L) w.2)
  rw [AffineForm.eval_subtractConst] at t
  have y :=
    ((((PolynomialDegree.const 0 x.1).add_max ((PolynomialDegree.const 0 x.2.1).smul s)).add_max
    ((PolynomialDegree.const 0 x.2.2.1).smul t)).add_max ((PolynomialDegree.const 0 ((1/2 : ℝ) • x.2.2.2.1)).smul
      (t.mul t))).add_max ((PolynomialDegree.const 0 ((1/6 : ℝ) • x.2.2.2.2)).smul ((t.mul t).mul t))
  exact y

private lemma interpolate_jet (x : Jet E) {c : GenericProjection.SurfaceChart W} (l : c.Linear)
    (e : v ∈ c.domain) :
    ∃ f : SpaceTime→E, PolynomialDegree 3 f ∧ jet (f ∘ c.parametrization) v = x := by
  obtain ⟨L, h⟩ := l
  exact ⟨_, degree_cubic_model L x v, (jet_congr
     ((c.isOpen_domain.eventually_mem e).mono fun _ z => congrArg (x.model v)
       (show L _ = _ from h ▸ c.left_inv _ z))).trans (x.jet_model)⟩

private lemma separate_jet {p q : SpaceTime} (d : p ≠ q) :
    ∃ f : SpaceTime→ℝ, PolynomialDegree 4 f ∧ f p ≠ 0 ∧
      ∀ (w : TransversePlane) (c : GenericProjection.SurfaceChart W), w ∈
        c.domain→c.parametrization w = q→jet (f ∘ c.parametrization) w = 0 := by
  obtain ⟨l, h⟩ : ∃ l : Covector, l p ≠ l q :=
    by_contra fun z => d
      (let t := fun m => of_not_not ((not_exists.mp z) m)
       Prod.ext (t dt) (Prod.ext (t dx) (Prod.ext (t dy) (t dz))))
  have a := PolynomialDegree.affine (.subtractConst l (l q))
  rw [AffineForm.eval_subtractConst] at a
  refine ⟨_, (a.mul a).mul (a.mul a), by simpa [sub_eq_zero] , ?_⟩
  intro w c u r
  exact jet_fourth_power (smoothAt_comp_chart a.smooth u) (by rw [r, sub_self])

private lemma separate_jets {p : SpaceTime} {s : Finset SpaceTime} (d : p ∉ s) :
    ∃ f : SpaceTime→ℝ, PolynomialDegree (4*s.card) f ∧ f p ≠ 0 ∧
      ∀ (w : TransversePlane) (c : GenericProjection.SurfaceChart W), w ∈
        c.domain→c.parametrization w ∈ s→jet (f ∘ c.parametrization) w = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>1,PolynomialDegree.const _ 1,one_ne_zero,by simp⟩
  | @insert q s u h =>
    obtain ⟨f, k, e, v⟩ := h (fun x => d (Finset.mem_insert_of_mem x))
    obtain ⟨g, i, y, r⟩ := separate_jet (W := W)
      (show p ≠ q from fun w => d (w.symm ▸ Finset.mem_insert_self q s))
    refine ⟨_, (k.mul i).mono (by rw [Finset.card_insert_of_notMem u];omega), mul_ne_zero e y, ?_⟩
    intro w c a b
    apply (jet_mul (smoothAt_comp_chart k.smooth a) (smoothAt_comp_chart i.smooth a)).trans
    rcases Finset.mem_insert.mp b with m|m
    · rw [r _ _ a m]; simp
    rw [v _ _ a m]; simp

private lemma interpolate_vanishing_jets [FiniteDimensional ℝ E]
    {ψ : SpaceTime→ℝ} (h : ContDiff ℝ ∞ ψ)
    (x : Jet E) {c : GenericProjection.SurfaceChart W} (l : c.Linear) (e : v ∈ c.domain)
      (y : ψ (c.parametrization v) ≠ 0)
    {s : Finset SpaceTime} (r : c.parametrization v ∉ s) :
    ∃ f : SpaceTime→E, PolynomialDegree (3+4*s.card) f ∧
      jet ((fun p => ψ p • f p) ∘ c.parametrization) v = x ∧
      ∀ (w : TransversePlane) (d : GenericProjection.SurfaceChart W), w ∈
        d.domain→d.parametrization w ∈ s→jet ((fun p => ψ p • f p) ∘ d.parametrization) w = 0 := by
  obtain ⟨g, i, a, j⟩ := separate_jets (W := W) r
  obtain ⟨b, w⟩ := Jet.surjective_act (jet (ψ ∘ c.parametrization) v) y x
  obtain ⟨u, m⟩ := Jet.surjective_act (jet (g ∘ c.parametrization) v) a b
  obtain ⟨f, t, o⟩ := interpolate_jet u l e
  refine ⟨_, t.smul i, ?_, ?_⟩
  · apply (jet_smul (smoothAt_comp_chart h e)
      (smoothAt_smul (smoothAt_comp_chart i.smooth e) (smoothAt_comp_chart t.smooth e))).trans
    simp_rw [jet_smul (smoothAt_comp_chart i.smooth e) (smoothAt_comp_chart t.smooth e), o]
    dsimp at m; rwa [m]
  intro z d h₀ t₀
  apply (jet_smul (smoothAt_comp_chart h h₀)
      (smoothAt_smul (smoothAt_comp_chart i.smooth h₀) (smoothAt_comp_chart t.smooth h₀))).trans

  simp_rw [jet_smul (smoothAt_comp_chart i.smooth h₀) (smoothAt_comp_chart t.smooth h₀),
    j _ _ h₀ t₀]
  simp

lemma interpolate_jets [FiniteDimensional ℝ E] {k : ℕ}
    {ψ : SpaceTime→ℝ} (h : ContDiff ℝ ∞ ψ)
    (c : Fin k→GenericProjection.SurfaceChart W) (v : Fin k→TransversePlane) (x : Fin k→Jet E)
    (l : ∀i, (c i).Linear) (e : ∀i, v i ∈ (c i).domain)
    (y : ∀i, ψ ((c i).parametrization (v i)) ≠ 0) (d : Injective fun i => (c i).parametrization
        (v i)) :
    ∃ f : SpaceTime→E, PolynomialDegree (4*k) f ∧
      ∀ i, jet ((fun p => ψ p • f p) ∘ (c i).parametrization) (v i) = x i := by
  induction k with
  | zero => exact ⟨_,PolynomialDegree.const _ 0,fun i=>nomatch i⟩
  | succ k ih =>
    let j : Fin k→ Fin k.succ := Fin.succ
    let p := fun i => (c i).parametrization (v i)
    obtain ⟨f, t, w⟩ := ih (c ∘ j) (v ∘ j) (x ∘ j)
      (fun i => l _) (fun i => e _) (fun i => y _) ((show Injective p from d).comp (show Injective j from Fin.succ_injective _))
    have r : p 0 ∉ Finset.univ.image (p ∘ j) := fun i =>
      let ⟨u, _, q⟩ := Finset.mem_image.mp i
      u.succ_ne_zero (d q)

    let J (f : SpaceTime→E) i := jet ((fun p => ψ p • f p) ∘ (c i).parametrization) (v i)
    obtain ⟨g, u, b, o⟩ := interpolate_vanishing_jets h (x 0-J f 0) (l 0) (e 0) (y 0) r
    rw [Finset.card_image_of_injective _ ((show Injective p from d).comp
          (show Injective j from Fin.succ_injective _))] at u
    simp only [Finset.card_univ, Fintype.card_fin] at u
    refine ⟨_, (t.add_max u).mono (by omega), fun i => ?_⟩
    have z : J (fun p => f p+g p) i = J f i+J g i := by
      have m := jet_add (smoothAt_comp_chart (h.smul t.smooth) (e i))
        (smoothAt_comp_chart (h.smul u.smooth) (e i))
      simpa [J, comp_def, smul_add] using! m
    refine z.trans ?_
    refine Fin.cases ?_ (fun v => ?_) i
    · exact (congrArg (J f 0+·) b).trans (by abel)
    rw [show J f v.succ = x v.succ from w v,
        show J g v.succ = 0 from o _ _ (e _) (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩), add_zero]

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
