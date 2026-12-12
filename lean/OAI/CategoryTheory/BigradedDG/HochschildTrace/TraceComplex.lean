import OAI.CategoryTheory.BigradedDG.HochschildTrace.TwoSidedBar

/-!
Hochschild chains of the graph bimodule of an endofunctor. Contracting the outer factors of a
two-sided bar chain gives a trace chain.
-/

/-! The Hochschild chain and open-chain pairing. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

variable (F : DGFunctor C C)

abbrev homComplex (x y : C) : BasedComplex where
  B := BasisIndex x y
  degree := basisIndexWt
  d t := coordinates (differential (basisHom t))
  degreeD t := coordinates_homogeneous.mp (basisHom_homogeneous t).differential
  dd t := by
    rw [basisHom_roll _ (fun f => coordinates (differential f)), differential_twice, map_zero] <;> simp

lemma homComplex_d (a : hom x y) :
    barD (G := homComplex x y) (coordinates a) = coordinates (differential a) := by
  exact basisHom_roll a (fun f => coordinates (differential f)) (by simp) (by simp)

lemma generatorHom_closedHom (C : BasedCompletion A) (a : A.A i j) :
    ClosedHom (intShift (A.q a)) (generatorHom C a) :=
  ⟨generatorHom_homogeneous .., (C.concentrated _).closed (C.concentrated _) _⟩

lemma generatorHom_map (a : A.A i j) (b : A.A j k)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (m : hom (F (C.generator k)) (F (C.generator i)) → V)
    (lin : IsLinear m) :
    (⨍ₘ u ← A.comp a b, m (F.map (generatorHom C u))) =
      m (F.map (generatorHom C a) ◆ F.map (generatorHom C b)) := by
  rw [generatorHom_roll C a b (fun f => m (F.map f)), map_comp] <;> simp [lin.1, lin.2]

abbrev graphBimodule : Bimodule A A where
  G i j := homComplex (C.generator j) (F (C.generator i))
  L a t := coordinates (F.map (generatorHom C a) ◆ basisHom t)
  R t b := coordinates (basisHom t ◆ generatorHom C b)
  degreeL a t := coordinates_homogeneous.mp (((generatorHom_homogeneous _ a).map F).comp (basisHom_homogeneous t))
  degreeR t b := coordinates_homogeneous.mp ((basisHom_homogeneous t).comp (generatorHom_homogeneous _ b))
  dL a t := by
    change barD (G := homComplex ..) (coordinates _) = ⨍ₘ u ← coordinates _, coordinates _
    rw [homComplex_d, basisHom_roll _ (fun f => coordinates (F.map (generatorHom C a) ◆ f)),
      differential_comp ((generatorHom_homogeneous _ a).map F), ((generatorHom_closedHom C a).map F).closed]
      <;> simp
  dR t b := by
    change barD (G := homComplex ..) (coordinates _) = ⨍ₘ u ← coordinates _, coordinates _
    rw [homComplex_d, basisHom_roll _ (fun f => coordinates (f ◆ generatorHom C b)),
      (generatorHom_closedHom _ b).open_right (basisHom_homogeneous t)] <;> simp
  oneL t := by simp
  oneR t := by simp
  LL a b t := by
    rw [generatorHom_map F a b (fun f => coordinates (f ◆ basisHom t)),
      basisHom_roll _ (fun f => coordinates (F.map (generatorHom C a) ◆ f)), comp_assoc]
    all_goals simp [IsLinear]
  RR t a b := by
    rw [basisHom_roll _ (fun f => coordinates (f ◆ generatorHom C b)),
      generatorHom_roll C a b (fun f => coordinates (basisHom t ◆ f)), comp_assoc] <;> simp
  LR a t b := by
    rw [basisHom_roll _ (fun f => coordinates (f ◆ generatorHom C b)),
      basisHom_roll _ (fun f => coordinates (F.map (generatorHom C a) ◆ f)), comp_assoc] <;> simp

abbrev traceComplex := Hochschild.bar (graphBimodule F)

abbrev Chains := Coefficients (traceComplex F)

abbrev Trace := (traceComplex F).H

abbrev Coefficient (i j : I) := hom (C.generator i) (F (C.generator j))

variable (p : Path A i j)

def barWord : Coefficient F i j →ₗ[ℂ] Chains F :=
  extendL (fun t => ⌜Hochschild.w (P := graphBimodule F) t p⌝) ∘ₗ coordinates.toLinearMap

/-- Signed symbol (commute head to front of tensor product). -/
def signedWord : Coefficient F i j →ₗ[ℂ] Chains F :=
  HochschildTrace.barWord F p ∘ₗ scaleDegrees (koszulSign p.degree)

lemma barWord_def (a : Coefficient F i j) :
    HochschildTrace.barWord F p a = ⨍ₘ t ← coordinates a, ⌜Hochschild.w t p⌝ := rfl

lemma barWord_basisHom (t : (graphBimodule F).G j i) :
    HochschildTrace.barWord F p (basisHom t) = ⌜Hochschild.w t p⌝ := by
  rw [barWord_def, coordinates_basisHom, extend_basisVec]

lemma signedWord_def {a : Coefficient F i j} (h : Homogeneous w a) :
    signedWord F p a = koszulSign p.degree w • HochschildTrace.barWord F p a := by
  rw [signedWord, LinearMap.comp_apply, scaleDegrees_homogeneous _ h, map_smul]

lemma barWord_gen (t : (graphBimodule F).G j i) :
    ⌜Hochschild.w t p⌝ = koszulSign p.degree (basisIndexWt t) • signedWord F p (basisHom t) := by
  rw [signedWord_def _ _ (basisHom_homogeneous t), smul_smul, koszulSign_sq, one_smul,
      barWord_basisHom]

lemma signedWord_degree {a : Coefficient F i j} (h : Homogeneous w a) :
    (traceComplex F).IsHomogeneous (w+p.degree) (signedWord F p a) := by
  rw [signedWord_def _ _ h, barWord_def]
  exact BasedComplex.IsHomogeneous.smul _ (BasedComplex.IsHomogeneous.extend fun t
      ht => BasedComplex.IsHomogeneous.basisVec
    (congrArg (· + p.degree) (coordinates_homogeneous.mp h t ht)))

@[elab_as_elim] lemma chains_ind {motive : Chains F → Prop} (d : Chains F)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v))
    (piece : ∀ {i j w} (p : Path A i j) (a : Coefficient F i j), Homogeneous w a →
        motive (signedWord F p a)) :
    motive d := by
  induction d using coefficients_ind' with
  | zero => assumption
  | add => apply add <;> assumption
  | ket z c =>
    cases z with
    | w t r => rw [barWord_gen F,smul_smul,←map_smul]; exact piece _ _ ((basisHom_homogeneous t).smul _)

@[elab_as_elim] lemma chains_homogeneous {motive : Chains F → Prop} (d : Chains F)
    (c : (traceComplex F).IsHomogeneous v d)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v))
    (piece : ∀ {i j w} (p : Path A i j) (a : Coefficient F i j), Homogeneous w a →
      w+p.degree = v → motive (signedWord F p a)) :
    motive d := by
  refine SupportedOn.ind c motive zero add ?_
  intro z cz c
  cases z with
  | w t r => rw [barWord_gen F,smul_smul,←map_smul]; exact piece _ _ ((basisHom_homogeneous t).smul _) cz

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

private def liftBasisWord (m : ∀ {i j}, Path A i j → Coefficient F i j → V) :
    traceComplex F → V
  | .w t r => koszulSign r.degree (basisIndexWt t) • m r (basisHom t)

def liftWord (m : ∀ {i j}, Path A i j → Coefficient F i j → V) :=
  extendL (liftBasisWord F m)

lemma liftWord_signedWord (m : ∀ {i j}, Path A i j → Coefficient F i j → V)
    (lin : IsLinear (m p)) (a : Coefficient F i j) :
    liftWord F m (signedWord F p a) = m p a := by
  induction a using basisHom_ind with
  | zero =>
    have : m p 0 = 0 := by simpa using lin.2 0 0
    simp [this]
  | add => simp [*,lin.1]
  | smul => simp [*,lin.2]
  | twig t =>
    rw [signedWord_def _ _ (basisHom_homogeneous t), map_smul, barWord_basisHom, liftWord,
        extendL_apply, extend_basisVec,
      liftBasisWord, smul_smul, koszulSign_sq, one_smul]

end

def actCoefficient (a : hom x (F y)) (b : hom (C.generator i) x) (d : hom y (C.generator j)) :
    Coefficient F i j := F.map d ◆ a ◆ b

lemma actFace_wrap (t : (graphBimodule F).G j i) (f : BarFace A i j) :
    BarFace.act t f = coordinates (actCoefficient F (basisHom t) (generatorHom C f.l)
        (generatorHom C f.r)) := by
  change (⨍ₘ b ← coordinates _, coordinates (F.map _ ◆ basisHom b)) = _
  rw [basisHom_roll _ (fun u => coordinates (F.map (generatorHom C f.r) ◆ u))]
  · rfl
  all_goals simp

def actFace (a : Coefficient F i j) (f : BarFace A i j) :=
  actCoefficient F a (generatorHom C f.l) (generatorHom C f.r)

lemma barWord_barD (a : Coefficient F i j) :
    barD (HochschildTrace.barWord F p a) =
      p.sign • HochschildTrace.barWord F p (differential a) + ⨍ₘ f ← BarFace.internal p,
        HochschildTrace.barWord F f.word (actFace F a f) := by
  induction a using basisHom_ind with
  | zero => simp [actFace,actCoefficient]
  | add u v l r =>
    rw [map_add, map_add, l, r, differential_add, map_add, smul_add, add_add_add_comm]
    simp -proj only [actFace, actCoefficient, add_comp, comp_add, map_add, extend_fadd]
  | smul c u ih =>
    rw [map_smul, map_smul, ih, smul_add, differential_smul, map_smul, smul_comm c p.sign]
    simp -proj only [actFace, actCoefficient, smul_comp, comp_smul, map_smul, extend_fsmul]
  | twig t =>
    rw [barWord_basisHom, extendL_apply, extend_basisVec]
    refine (BarFace.diff (P := graphBimodule F) p t).trans ?_
    exact congrArg (HAdd.hAdd _) (extend_congr fun f _ => by rw [actFace_wrap]; rfl)

lemma paritySign_path : paritySign p.degree = p.sign := by
  change sign (-_) = _
  exact paritySign_neg ((p.len, 0) : Degree)

lemma signedWord_barD {a : Coefficient F i j} (h : Homogeneous w a) :
    barD (signedWord F p a) =
      signedWord F p (differential a) + paritySign w • (⨍ₘ f ← BarFace.internal p,
          signedWord F f.word (actFace F a f)) := by
  rw [signedWord_def _ _ h, map_smul, barWord_barD, smul_add, smul_smul,
      signedWord_def _ _ h.differential,
    koszulSign_add', koszulSign_up', paritySign_path]
  apply congrArg (HAdd.hAdd _)
  rw [←extend_fsmul, ←extend_fsmul]
  refine extend_congr fun f hf => ?_
  have c : Homogeneous (intShift (A.q f.r) + (w + intShift (A.q f.l))) (actFace F a f) :=
    ((generatorHom_homogeneous C f.r).map F).comp (h.comp (generatorHom_homogeneous C f.l))
  have e : koszulSign p.degree w = koszulSign (-homShift+f.word.degree) w := by
    unfold koszulSign Path.degree
    congr 2
    change - (p.len : ℤ) = -1 + - (f.word.len : ℤ)
    rw [BarFace.length p f hf]; omega
  rw [signedWord_def _ _ c, smul_smul, e, koszulSign_add, koszulSign_neg, koszulSign_up]; simp

def contract (a : hom x (F y)) : BarChains x y →ₗ[ℂ] Chains F :=
  liftSimplex fun q b c => signedWord F q (actCoefficient F a b c)

lemma contract_simplex (a : hom x (F y)) (b : hom (C.generator i) x) (d : hom y (C.generator j)) :
    contract F a (simplex p b d) = signedWord F p (actCoefficient F a b d) :=
  liftSimplex_simplex _ _ _ _ (by simp [IsLinear, actCoefficient])
    (by simp [IsLinear, actCoefficient])

lemma contract_pathSimplex (a : Coefficient F i j) :
    contract F a (pathSimplex C p) = signedWord F p a := by simp [pathSimplex,contract_simplex,actCoefficient]

lemma contract_actEnds {x' y' : C} (a : hom x (F y)) (t : BarChains x' y')
    (b : hom x' x) (d : hom y y') :
    contract F a (actEnds b d t) = contract F (F.map d ◆ a ◆ b) t := by
  induction t using barChains_induction with
  | atom => simp [contract_simplex,actCoefficient]
  | _ => simp [*]

@[scoped simp] lemma contract_add (a b : hom x (F y)) (t : BarChains x y) :
    contract F (a+b) t = contract F a t + contract F b t := by
  induction t using barChains_induction with
  | atom => simp [contract_simplex,actCoefficient]
  | add _ _ l r => rw [map_add,map_add,map_add,l,r]; exact add_add_add_comm ..
  | zero => simp

@[scoped simp] lemma contract_smul (a : hom x (F y)) (c : ℂ) (t : BarChains x y) :
    contract F (c • a) t = c • contract F a t := by
  induction t using barChains_induction with
  | atom => simp [contract_simplex,actCoefficient]
  | add => simp [*,smul_add]
  | zero => simp

@[scoped simp] lemma contract_zero (t : BarChains x y) : contract F 0 t = 0 := by
  simpa using contract_smul F 0 0 t

lemma contract_degree {a : hom x (F y)} {t : BarChains x y}
    (h : Homogeneous w a) (c : (barComplex x y).IsHomogeneous v t) :
    (traceComplex F).IsHomogeneous (w+v) (contract F a t) := by
  refine gradedBarChains_induction t c ?_ ?_ ?_
  · rw [map_zero]; exact BasedComplex.IsHomogeneous.zero
  · intro _ _ l r; rw [map_add]; exact BasedComplex.IsHomogeneous.add l r
  · rintro _ _ w' v' q b d cb cd rfl
    rw [contract_simplex, show w + (w' + q.degree + v') = v' + (w+w') + q.degree by abel]
    exact signedWord_degree _ _ ((cd.map F).comp (h.comp cb))

@[elab_as_elim] lemma homogeneousHom_ind {motive : hom x y → Prop} (a : hom x y)
    (sx : Concentrated x) (sy : Concentrated y)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (lane : ∀ {q} (u : hom x y), Homogeneous (intShift q) u → motive u) : motive a := by
  induction a using hom_induction with
  | add => apply add <;> assumption
  | @piece v u h =>
    by_cases e : v.1 = 0
    · exact lane _ (h.retag (show v = intShift v.2 from Prod.ext e rfl))
    · rw [sx.vanish sy e h]
      exact lane (q := 0) _ Homogeneous.zero

@[elab_as_elim] lemma simplex_ind {motive : BarChains x y → Prop} (t : BarChains x y)
    (sx : Concentrated x) (sy : Concentrated y)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v))
    (lane : ∀ {i j q r} (p : Path A i j) (b : hom (C.generator i) x) (d : hom y (C.generator j)),
      Homogeneous (intShift q) b → Homogeneous (intShift r) d → motive (simplex p b d)) : motive t := by
  refine barChains_induction t zero add ?_
  intro _ _ p b d
  refine homogeneousHom_ind b (C.concentrated _) sx (fun _ _ l r => by rw [simplex_add1]; exact add _ _ l r) ?_
  intro q u hu
  exact homogeneousHom_ind d sy (C.concentrated _) (fun _ _ l r => by rw [simplex_add2]; exact add _ _ l r)
    (fun _ hd => lane _ _ _ hu hd)

lemma actCoefficient_d {a : hom x (F y)} (h : Homogeneous w a)
    (sx : Concentrated x) (sy : Concentrated y) {q}
    (b : hom (C.generator i) x) {d : hom y (C.generator j)} (cd : Homogeneous (intShift q) d) :
    differential (actCoefficient F a b d) = actCoefficient F (differential a) b d := by
  simp [actCoefficient, differential_comp (cd.map F), differential_comp h,
    (C.concentrated _).closed sx, sy.closed (C.concentrated _)]

lemma contract_barD {a : hom x (F y)} (h : Homogeneous w a)
    (sx : Concentrated x) (sy : Concentrated y) (t : BarChains x y) :
    barD (contract F a t) = contract F (differential a) t + paritySign w • contract F a
      (barD t) := by
  refine simplex_ind t sx sy ?_ ?_ ?_
  · simp
  · intro _ _ l r
    rw [map_add, map_add, l, r, map_add, map_add, map_add, smul_add]
    exact add_add_add_comm ..
  · intro i j q r p b d cb cd
    have c : Homogeneous (intShift r + (w + intShift q)) (actCoefficient F a b d) :=
      (cd.map F).comp (h.comp cb)
    rw [contract_simplex, signedWord_barD F _ c, actCoefficient_d F h sx sy b cd,
      contract_simplex, barD_simplex, extend_post, paritySign_add, paritySign_add, paritySign_qp, paritySign_qp, mul_one, one_mul]
    simp -proj only [contract_simplex, actFace, actCoefficient, map_comp, comp_assoc]

@[elab_as_elim] lemma contract_ind {motive : Chains F → Prop} (d : Chains F)
    (zero : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v))
    (fused : ∀ {x y : C} {w}, Concentrated x → Concentrated y →
      ∀ (a : hom x (F y)), Homogeneous w a → ∀ t, motive (contract F a t)) :
    motive d := by
  refine chains_ind F d zero add ?_
  intro _ _ _ p a c
  rw [←contract_pathSimplex]
  exact fused (C.concentrated _) (C.concentrated _) _ c _

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
