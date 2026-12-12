import OAI.Algebra.ArcAlgebra.GradedCategory
import OAI.CategoryTheory.BigradedDG.HochschildTrace.TangleAction

/-!
A presentation by a planar matching identifies its morphism spaces with diagram classes and realizes
the strand dots.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

open OAI.Algebra.ArcAlgebra
set_option backward.isDefEq.respectTransparency false

variable [HasMultiplicativeFiltration] {n : ℕ} {C : BasedCompletion (dyckCategory n)} {x y z : C}

structure MatchingPresentation (x : C) where
  matching : Dyck n
  iso : ShiftedIso 0 x (C.generator matching)

abbrev generatorPresentation (C : BasedCompletion (dyckCategory n)) (a : Dyck n) :
    MatchingPresentation (C.generator a) := ⟨a, .refl _⟩

abbrev MatchingPresentation.word (X : MatchingPresentation x) := X.matching.val

variable (X : MatchingPresentation x) (Y : MatchingPresentation y) (Z : MatchingPresentation z)
variable {f g : Raw} {q r : ℤ}

include X in
lemma MatchingPresentation.concentrated : Concentrated x := (C.concentrated _).agree (q := 0) X.iso

def diagramEquiv : ArrowCoefficients n X.word Y.word ≃ₗ[ℂ] hom y x where
  toFun v := X.iso.i ◆ C.homEquiv v ◆ Y.iso.p
  invFun a := C.homEquiv.symm (X.iso.p ◆ a ◆ Y.iso.i)
  left_inv _ := by simp only [comp_assoc]; rw [Y.iso.left_inv, comp_id, more% X.iso.left_inv]
                   exact C.homEquiv.symm_apply_apply _
  right_inv _ := by
    dsimp only
    rw [LinearEquiv.apply_symm_apply]
    simp only [comp_assoc]
    rw [Y.iso.right_inv, comp_id, more% X.iso.right_inv]
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma diagramEquiv_e (v : ArrowCoefficients n X.word Y.word) :
    diagramEquiv X Y v = X.iso.i ◆ C.homEquiv v ◆ Y.iso.p := rfl

lemma diagramEquiv_degreeIff (v : ArrowCoefficients n X.word Y.word) (w) :
    Homogeneous w (diagramEquiv X Y v) ↔ SupportedOn v (fun a => intShift a.Q = w) := by
  change _ ↔ SupportedOn v (fun a => intShift ((dyckCategory n).q (i := X.matching)
        (j := Y.matching) a) = w)
  rw [← C.degreeIff, diagramEquiv_e]
  constructor
  · intro h
    have := X.iso.closed_p.homogeneous.comp (h.comp Y.iso.closed_i.homogeneous)
    simp only [comp_assoc] at this
    rw [Y.iso.left_inv, comp_id, more% X.iso.left_inv] at this
    exact this.retag (by abel)
  · intro h
    exact (X.iso.closed_i.homogeneous.comp (h.comp Y.iso.closed_p.homogeneous)).retag (by abel)

lemma diagramEquiv_pair (u : ArrowCoefficients n X.word Y.word)
    (v : ArrowCoefficients n Y.word Z.word) :
    diagramEquiv X Z (⨍ₘ a ← u, ⨍ₘ b ← v, composeBasis a b) =
      diagramEquiv X Y u ◆ diagramEquiv Y Z v := by
  induction u using coefficients_ind with
  | zero => simp
  | add => simp [*]
  | smul => simp [*]
  | ket a =>
    rw [extend_basisVec]
    induction v using coefficients_ind with
    | zero => simp
    | add => simp [*]
    | smul => simp [*]
    | ket b =>
      simp only [extend_basisVec, diagramEquiv_e, comp_assoc]
      rw [more% Y.iso.left_inv, C.map_comp (i := X.matching) (j := Y.matching)
          (k := Z.matching) a b, comp_assoc]

def diagramHom (q : ℤ) : Raw →ₗ[ℂ] hom y x :=
  (diagramEquiv X Y).toLinearMap ∘ₗ gradedCoefficients n X.word Y.word q

lemma diagramHom_e :
    diagramHom X Y q f = diagramEquiv X Y (gradedCoefficients n X.word Y.word q f) := rfl

lemma diagramHom_homogeneous : Homogeneous (intShift q) (diagramHom X Y q f) := by
  rw [diagramHom_e, diagramEquiv_degreeIff]
  exact on_gradedCoefficients.mono fun a h => congrArg intShift h

lemma diagramHom_full {a : hom y x} (c : Homogeneous (intShift q) a) :
    ∃ f, Filtered n X.word Y.word q f ∧ diagramHom X Y q f = a := by
  obtain ⟨v, rfl⟩ := (diagramEquiv X Y).surjective a
  rw [diagramEquiv_degreeIff] at c
  have h := c.mono (q := fun a => a.Q = q) fun _ e => congrArg Prod.snd e
  exact ⟨_, filtered_expandBasis (h.mono fun _ e => le_of_eq e),
    by rw [diagramHom_e,gradedCoefficients_expandBasis h]⟩

@[elab_as_elim]
lemma raw_ind {motive : hom y x → Prop} (a : hom y x)
    (add : ∀ b c, motive b → motive c → motive (b+c))
    (raw : ∀ q f, Filtered n X.word Y.word q f → motive (diagramHom X Y q f)) : motive a := by
  induction a using hom_induction with
  | add => apply add <;> assumption
  | @piece w u c =>
    have : Homogeneous (intShift w.2) u := by
      by_cases h : w.1 = 0
      · exact c.retag (Prod.ext h rfl)
      · rw [Y.concentrated.vanish X.concentrated h c]
        exact Homogeneous.zero
    obtain ⟨_, hf, rfl⟩ := diagramHom_full X Y this
    exact raw _ _ hf

lemma diagramHom_pair (hf : Filtered n X.word Y.word q f) (hg : Filtered n Y.word Z.word r g) :
    diagramHom X Y q f ◆ diagramHom Y Z r g = diagramHom X Z (q+r) (f*g) := by
  rw [diagramHom_e, diagramHom_e, diagramHom_e, ←diagramEquiv_pair, composeBasis_m hf hg]

lemma diagramHom_zero (hf : Filtered n X.word Y.word q f) :
    diagramHom X Y q f = 0 ↔ Filtered n X.word Y.word (q-1) f := by
  rw [diagramHom_e, (diagramEquiv X Y).map_eq_zero_iff]
  exact ⟨hf.low_of_gradedCoefficients, fun h => h.gradedCoefficients_zero (by omega)⟩

lemma diagramHom_id :
    diagramHom X X 0 (baseFunction n X.word X.word) = id x := by
  rw [diagramHom_e, gradedCoefficients_unit X.matching.balanced, diagramEquiv_e,
      C.map_one X.matching, id_comp, X.iso.right_inv]

lemma diagramHom_via :
    X.iso.i ◆ diagramHom (generatorPresentation C X.matching) (generatorPresentation C Y.matching) q
      f ◆ Y.iso.p =
      diagramHom X Y q f := by
  simp [diagramHom_e, diagramEquiv_e, generatorPresentation, ShiftedIso.refl]

/-- A linear map on raw symbols induced by a q-shifted filtered map. -/
lemma induceDiagramMap
    {m : ℕ} {D : BasedCompletion (dyckCategory m)} {u v : D} (U : MatchingPresentation u)
      (V : MatchingPresentation v)
    (L : Raw →ₗ[ℂ] Raw) (s : ℤ)
    (law : ∀ q f, Filtered n X.word Y.word q f → Filtered m U.word V.word (q+s) (L f)) :
    ∃ M : hom y x →ₗ[ℂ] hom v u,
      ∀ {q f}, Filtered n X.word Y.word q f →
        M (diagramHom X Y q f) = diagramHom U V (q+s) (L f) := by
  let h (a : BasisArrow n X.word Y.word) := diagramHom U V (a.Q+s) (L a.basisFunction)
  refine ⟨Finsupp.linearCombination ℂ h ∘ₗ (diagramEquiv X Y).symm.toLinearMap, ?_⟩
  intro q f hf
  simp only [diagramHom_e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    ← extend_eq]
  apply transfer h (diagramHom U V (q+s) ∘ₗ L) _ _ hf
  · intro a eq; subst q; rfl
  · intro g hg
    simp only [LinearMap.comp_apply, diagramHom_e]
    rw [(law _ _ hg).gradedCoefficients_zero (show _ < q+s by omega), map_zero]

variable (k : ℕ)

def dotLabel (n k : ℕ) (w : Word) := colorSign k * baseFunction n w w

omit [HasMultiplicativeFiltration] in
lemma dotLabel_degree {w} : Filtered n w w 2 (dotLabel n k w) := Filtered.self.dot k

omit [HasMultiplicativeFiltration] in
lemma dotLabel_mul {v w} (h : Filtered n v w q f) :
    dotLabel n k v * f = colorSign k * f := by rw [dotLabel,mul_assoc,h.left_id]

private lemma existsDot (C : BasedCompletion (dyckCategory n)) (k : ℕ) :
    ∃ d : CentralDot C.cat, ∀ i, d.dot (C.generator i) =
      diagramHom (generatorPresentation C i) (generatorPresentation C i) 2
        (dotLabel n k i.val) := by
  let m (i) :=
    diagramHom (generatorPresentation C i) (generatorPresentation C i) 2 (dotLabel n k i.val)
  have c (i) : Homogeneous (intShift 2) (m i) := diagramHom_homogeneous ..
  obtain ⟨d, cd, atv⟩ := install (F := idFunctor C) (G := idFunctor C) m c (by
    intro i j a
    change m j ◆ a = a ◆ m i
    induction a using raw_ind (generatorPresentation C j) (generatorPresentation C i) with
    | add => simp [*]
    | raw q f hf =>
      dsimp only [m]
      rw [diagramHom_pair _ _ _ (dotLabel_degree k) hf, diagramHom_pair _ _ _ hf
          (dotLabel_degree k),
        mul_comm f, dotLabel_mul _ hf, dotLabel_mul _ hf.swap, add_comm])
  exact ⟨⟨d, cd.closedHom (PreservesConcentration.idFunctor C)
        (PreservesConcentration.idFunctor C)⟩, atv⟩

def dot (C : BasedCompletion (dyckCategory n)) (k : ℕ) := (existsDot C k).choose

lemma existsDot_matchingPresentation :
    (dot C k).dot x = diagramHom X X 2 (dotLabel n k X.word) := by
  rw [←diagramHom_via, ← (existsDot C k).choose_spec X.matching, ← dot,
    ← more% ((dot C k).dot_natural X.iso.i), X.iso.right_inv, comp_id]

lemma dot_act (hf : Filtered n X.word Y.word q f) :
    (dot C k).dot x ◆ diagramHom X Y q f = diagramHom X Y (q+2) (colorSign k * f) := by
  rw [existsDot_matchingPresentation X, diagramHom_pair _ _ _ (dotLabel_degree k) hf,
      dotLabel_mul _ hf, add_comm]

open OAI.Geometry.Skein.Lee

include X in
lemma dot_nil :
    (dot C k).dot x ◆ (dot C k).dot x = 0 := by
  nth_rw 2 [existsDot_matchingPresentation X]
  rw [dot_act _ _ _ (dotLabel_degree k), dotLabel, ←mul_assoc]
  have h : colorSign k * colorSign k = 1 := funext fun _ => Geometry.Skein.Lee.sign_sq _
  rw [h, one_mul, diagramHom_e, (show Filtered n X.word X.word 0
        _ from .self).gradedCoefficients_zero (by decide),
    map_zero]

omit [HasMultiplicativeFiltration] in
private lemma exists_constantColor (n : ℕ) (t : Bool) :
    ∃ p, (∀ i : Dyck n, AdmissibleLabel n i.val p) ∧ ∀ k, k < 2*n → color p k = t := by
  let p : Word := fun k => if k < 2*n then alternate k t else false
  have cols (k) (h : k < 2*n) : color p k = t := by
    simp only [color, p, ite_eq_left h, alternate]; split <;> simp
  refine ⟨p, ?_, cols⟩
  intro i
  rw [admissibleLabel_dyckPath i.mem]
  obtain ⟨A, eq⟩ := PlanarMatching.exists_of i.mem
  refine ⟨A, eq, fun _ h => ite_eq_right (not_lt.mpr h), ?_⟩
  intro k
  by_cases h : k < 2*n
  · rw [cols k h, cols _ (A.bound h)]
  · rw [(A.fixed k).mpr (by omega)]

omit [HasMultiplicativeFiltration] in
private lemma scalarLowestDegree {v w} (h : Filtered n v w q f) (le : q ≤ extendedWidth n v w + 1) :
    ∃ a : ℂ, f = a • baseFunction n v w := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | add _ _ l r =>
    obtain ⟨a, rfl⟩ := l le
    obtain ⟨b, rfl⟩ := r le
    exact ⟨a+b, by rw [add_smul]⟩
  | smul c _ ih =>
    obtain ⟨a, rfl⟩ := ih le
    exact ⟨c*a, by rw [smul_smul]⟩
  | base => exact ⟨1,by simp⟩
  | dot _ hf => exact ⟨0,by rw [hf.low (by omega)]; simp⟩

lemma dot_dotGenerated (C : BasedCompletion (dyckCategory n)) : DotGenerated (dot C) := by
  intro i j
  let T := generatorPresentation C j
  let S := generatorPresentation C i
  have h : Filtered n T.word S.word (extendedWidth n T.word S.word) _ := .base le_rfl
  refine ⟨extendedWidth n T.word S.word, diagramHom T S _ (baseFunction n T.word S.word),
    diagramHom_homogeneous _ _, ?_, ?_, ?_, ?_⟩
  · rw [Ne, diagramHom_zero _ _ h]
    intro low
    obtain ⟨p, hp, _⟩ := exists_constantColor n true
    have := low.bound (baseFunction_ne.mpr (show CommonLabel n T.word S.word p from ⟨hp j, hp i⟩))
    omega
  · intro b c
    obtain ⟨f, hf, rfl⟩ := diagramHom_full T S c
    obtain ⟨a, rfl⟩ := hf.span_of_minimal_degree le_rfl
    exact ⟨a, map_smul ..⟩
  · intro b c
    have c' : Homogeneous (intShift (-2+extendedWidth n T.word S.word)) b := c
    obtain ⟨_, hf, rfl⟩ := diagramHom_full T S c'
    rw [hf.low (by omega), map_zero]
  · intro P top add smul dot b
    have nil : P 0 := by simpa using smul 0 top
    induction b using raw_ind T S with
    | add => apply add <;> assumption
    | raw q f hf =>
      induction hf with
      | zero => rwa [map_zero]
      | add => rw [map_add]; apply add <;> assumption
      | smul => rw [map_smul]; apply smul; assumption
      | base le =>
        rcases le.eq_or_lt with e | lt
        · rwa [←e]
        · rw [diagramHom_e, h.gradedCoefficients_zero lt, map_zero]
          exact nil
      | dot d hf ih =>
        rw [← dot_act _ _ _ hf]
        exact dot d ih

lemma dot_alive (C : BasedCompletion (dyckCategory n)) {l r' : ℕ} (hl : l < 2*n) (hr : r' < 2*n)
    (i j : Dyck n) :
    ∃ a : hom (C.generator i) (C.generator j), ((dot C l).dot _ + (dot C r').dot _) ◆ a ≠ 0 := by
  let T := generatorPresentation C j
  let S := generatorPresentation C i
  have h : Filtered n T.word S.word (extendedWidth n T.word S.word) _ := .base le_rfl
  refine ⟨diagramHom T S (extendedWidth n T.word S.word) (baseFunction n T.word S.word), ?_⟩
  rw [add_comp, dot_act _ _ _ h, dot_act _ _ _ h, ←map_add, Ne,
    diagramHom_zero _ _ ((h.dot l).add (h.dot r'))]
  intro low
  obtain ⟨c, eq⟩ := scalarLowestDegree low (by omega)
  rw [←add_mul] at eq
  have test (t) : Geometry.Skein.Lee.sign t + Geometry.Skein.Lee.sign t = c := by
    obtain ⟨p, hp, col⟩ := exists_constantColor n t
    have e := congrFun eq p
    rw [Pi.mul_apply, Pi.add_apply, colorSign, colorSign, col _ hl, col _ hr,
      Pi.smul_apply, smul_eq_mul] at e
    exact mul_right_cancel₀ (baseFunction_ne.mpr (show CommonLabel n T.word S.word p from
      ⟨hp j, hp i⟩)) e
  have := (test true).trans (test false).symm
  norm_num at this

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
