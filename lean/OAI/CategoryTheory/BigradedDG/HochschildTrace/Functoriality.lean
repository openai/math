import OAI.CategoryTheory.BigradedDG.HochschildTrace.BarLifts
import OAI.CategoryTheory.BigradedDG.HochschildTrace.TraceComplex

/-!
A functor and an intertwining transformation induce a map on Hochschild trace. Cyclic permutation
identifies the trace maps associated to an adjunction.
-/

/-! Horizontal transfer and its homotopy invariance. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

def classMap {G : BasedComplex} : Coefficients G →ₗ[ℂ] G.H := G.chain.onto.exists_extend.choose

lemma classMap_class {G : BasedComplex} {t : Coefficients G} (h : barD t = 0) :
    classMap t = G.cls t h :=
  DFunLike.congr_fun G.chain.onto.exists_extend.choose_spec ⟨t, h⟩

lemma classMap_zero {G : BasedComplex} {t : Coefficients G} (h : barD t = 0) :
    classMap t = 0 ↔ ∃ r, barD r = t := by rw [classMap_class h]; exact BasedComplex.cls_zero

@[scoped simp] lemma classMap_barD {G : BasedComplex} (t : Coefficients G) :
    classMap (barD t) = 0 :=
  (classMap_zero (barD_sq t)).mpr ⟨t, rfl⟩

lemma classMap_gr {G : BasedComplex} {t : Coefficients G} (h : barD t = 0)
    (c : G.IsHomogeneous w t) :
    Morita.Homogeneous w (classMap t) := by rw [classMap_class h]; exact BasedComplex.gr_cls c

def cycleRep {G : BasedComplex} : G.H →ₗ[ℂ] Coefficients G :=
  (Morita.representatives G.chain).toLinearMap

@[scoped simp] lemma barD_cycleRep {G : BasedComplex} (t : G.H) : barD (cycleRep t) = 0 :=
  (Morita.representatives G.chain).closed t

@[scoped simp] lemma classMap_cycleRep {G : BasedComplex} (t : G.H) :
    classMap (cycleRep t) = t := by
  rw [classMap_class (barD_cycleRep t)]
  exact (Morita.representatives G.chain).class_eq t

lemma cycleRep_at {G : BasedComplex} {t : G.H} (g : Morita.Homogeneous w t) :
    G.IsHomogeneous w (cycleRep t) :=
  BasedComplex.mem_grade.mp ((Morita.representatives G.chain).degree g)

section
variable (F : DGFunctor C C)

private def coefficientSign : Chains F →ₗ[ℂ] Chains F :=
  liftWord F (fun p a => signedWord F p (scaleDegrees paritySign a))

private lemma coefficientSign_contract {a : hom x (F y)} (c : Homogeneous w a) (sx : Concentrated x)
    (sy : Concentrated y)
    (t : BarChains x y) :
    coefficientSign F (contract F a t) = paritySign w • contract F a t := by
  refine simplex_ind t sx sy (by simp) (fun _ _ l r => by rw [map_add, map_add, l, r, smul_add]) ?_
  intro i j q r p b d cb cd
  have h : Homogeneous (intShift r + (w + intShift q)) (actCoefficient F a b d) :=
    (cd.map F).comp (c.comp cb)
  rw [contract_simplex, coefficientSign, liftWord_signedWord, scaleDegrees_homogeneous _ h, map_smul]; simp
  simp [IsLinear]

end

variable {J K : Type} {B : PositiveCategory J} {R : PositiveCategory K} {D : BasedCompletion B}
  {E : BasedCompletion R}
variable {U V : DGFunctor C D}
variable {F : DGFunctor C C} {G : DGFunctor D D}

def mapCoefficient (U V : DGFunctor C D) (α : U ◇ F ⇉ₛ G ◇ V)
    (a : hom x (F y)) : hom (U x) (G (V y)) :=
  app α y ◆ U.map a

def mapChains (M : BarTransformation U V) (α : U ◇ F ⇉ₛ G ◇ V) : Chains F →ₗ[ℂ] Chains G :=
  liftWord F (fun p a => contract G (mapCoefficient U V α a) (M.map (pathSimplex C p)))

lemma mapChains_signedWord (M : BarTransformation U V) (α : U ◇ F ⇉ₛ G ◇ V)
    (p : Path A i j) (a : Coefficient F i j) :
    mapChains M α (signedWord F p a) = contract G (mapCoefficient U V α a)
      (M.map (pathSimplex C p)) :=
  liftWord_signedWord _ _ _ (by simp [IsLinear, mapCoefficient]) _

lemma mapChains_add (M : BarTransformation U V) (α β : U ◇ F ⇉ₛ G ◇ V) (d : Chains F) :
    mapChains M (α+β) d = mapChains M α d + mapChains M β d := by
  induction d using chains_ind F with
  | zero => simp
  | add _ _ l r => rw [map_add,map_add,map_add,l,r,add_add_add_comm]
  | piece p a =>
    rw [mapChains_signedWord, mapChains_signedWord, mapChains_signedWord]
    unfold mapCoefficient
    rw [show app (α+β) _ = app α _ + app β _ from rfl, add_comp, contract_add]

lemma mapChains_nil (M : BarTransformation U V) (d : Chains F) :
    mapChains (G := G) M 0 d = 0 := by
  have := mapChains_add (G := G) M 0 0 d
  simpa using this

variable {α : U ◇ F ⇉ₛ G ◇ V}

lemma mapChains_degree {M : BarTransformation U V} (ℓ : M.PreservesDegree) (h : Homogeneous w α)
    {d : Chains F} (c : (traceComplex F).IsHomogeneous v d) :
    (traceComplex G).IsHomogeneous (w+v) (mapChains M α d) := by
  refine chains_homogeneous F d c ?_ ?_ ?_
  · rw [map_zero]; exact BasedComplex.IsHomogeneous.zero
  · intro _ _ l r; rw [map_add]; exact BasedComplex.IsHomogeneous.add l r
  · rintro _ _ _ p a ca rfl
    rw [mapChains_signedWord, ←add_assoc]
    exact contract_degree G ((h.app _).comp (ca.map U)) (ℓ (pathSimplex_degree p C))

lemma mapChains_contract (M : BarTransformation U V) (h : Homogeneous w α)
    (a : hom x (F y)) (sx : Concentrated x) (sy : Concentrated y) (t : BarChains x y) :
    mapChains M α (contract F a t) = contract G (mapCoefficient U V α a) (M.map t) := by
  refine simplex_ind t sx sy (by simp) (fun _ _ l r => by simp [l, r]) ?_
  intro i j q r p b d cb cd
  have e := h.comm cd
  rw [koszulSign_qp', one_smul] at e
  change app α _ ◆ U.map (F.map d) = G.map (V.map d) ◆ app α _ at e
  rw [contract_simplex, mapChains_signedWord, M.map_simplex, contract_actEnds]
  unfold mapCoefficient actCoefficient
  rw [map_comp, map_comp, more% e, comp_assoc]

lemma mapChains_barD {M : BarTransformation U V} (c : M.CommutesWithD)
    (su : PreservesConcentration U) (sv : PreservesConcentration V) (h : Homogeneous w α)
    (d : Chains F) :
    barD (mapChains M α d) = mapChains M (differential α) d + paritySign w • mapChains M α
      (barD d) := by
  refine contract_ind F d (by simp) ?_ ?_
  · intro _ _ l r
    rw [map_add, map_add, l, r, map_add, map_add, map_add, smul_add]
    exact add_add_add_comm ..
  · intro x y v sx sy a ca t
    have fee : Homogeneous (w+v) (mapCoefficient U V α a) := (h.app _).comp (ca.map U)
    have eq : differential (mapCoefficient U V α a) =
        mapCoefficient U V (differential α) a + paritySign w • mapCoefficient U V α (differential a) := by
      unfold mapCoefficient; rw [differential_comp (h.app y), differential_map]; rfl
    rw [mapChains_contract M h a sx sy, contract_barD G fee (su.obj sx) (sv.obj sy), eq,
      mapChains_contract M h.differential a sx sy, contract_barD F ca sx sy, map_add, map_smul,
      mapChains_contract M h _ sx sy, mapChains_contract M h _ sx sy, c, contract_add, contract_smul,
      paritySign_add, mul_smul, smul_add, add_assoc]

lemma mapChains_closedHom {M : BarTransformation U V} (c : M.CommutesWithD)
    (su : PreservesConcentration U) (sv : PreservesConcentration V)
    (h : ClosedHom w α) (d : Chains F) :
    barD (mapChains M α d) = paritySign w • mapChains M α (barD d) := by
  rw [mapChains_barD c su sv h.homogeneous, h.closed, mapChains_nil, zero_add]

lemma mapChains_agree (P Q : BarTransformation U V) (su : PreservesConcentration U)
    (sv : PreservesConcentration V)
    (cp : P.CommutesWithD) (cq : Q.CommutesWithD)
    (e : ∀ {x y} (t : BarChains x y), augmentation (P.map t) = augmentation (Q.map t))
    (h : ClosedHom w α) {d : Chains F} (cy : barD d = 0) :
    classMap (mapChains P α d) = classMap (mapChains Q α d) := by
  obtain ⟨H, rule⟩ := P.compare Q cp cq e
  let S := mapChains H α ∘ₗ coefficientSign F
  have fs {x y} {v} {a : hom x (F y)} (sx : Concentrated x) (sy : Concentrated y)
      (ca : Homogeneous v a)
      (t : BarChains x y) :
      S (contract F a t) = paritySign v • contract G (mapCoefficient U V α a) (H.map t) := by
    unfold S
    rw [LinearMap.comp_apply, coefficientSign_contract _ ca sx sy,
      map_smul, mapChains_contract _ h.homogeneous _ sx sy]
  have ht (r : Chains F) :
      barD (S r) + paritySign w • S (barD r) = paritySign w • (mapChains P α r - mapChains Q α r) := by
    refine contract_ind F r (by simp) ?_ ?_
    · intro _ _ l r
      simp only [map_add, smul_add]
      rw [add_add_add_comm, l, r, ←smul_add]
      congr 1
      abel
    · intro x y v sx sy a ca t
      have fee : Homogeneous (w+v) (mapCoefficient U V α a) := (h.homogeneous.app _).comp (ca.map U)
      have eq :
          differential (mapCoefficient U V α a) = paritySign w • mapCoefficient U V α
            (differential a) := by
        unfold mapCoefficient
        rw [differential_comp (h.homogeneous.app y), (h.app y).closed, differential_map, zero_comp,
            zero_add]
      rw [mapChains_contract _ h.homogeneous _ sx sy, mapChains_contract _ h.homogeneous _ sx sy,
        ←map_sub, ←rule, map_add, fs sx sy ca, map_smul,
        contract_barD G fee (su.obj sx) (sv.obj sy), eq, contract_smul,
        contract_barD F ca sx sy, map_add, map_smul, fs sx sy ca.differential, fs sx sy ca]

      rw [paritySign_add w, mul_comm (paritySign w) (paritySign v), paritySign_add, paritySign_up,
        smul_add, smul_add,
        smul_smul (paritySign v) (paritySign v * paritySign w), ←mul_assoc, paritySign_sq, one_mul,
        smul_smul (paritySign v) (paritySign v), paritySign_sq, one_smul]
      simp only [mul_neg, mul_one, neg_smul, smul_neg]
      rw [smul_comm (paritySign v) (paritySign w), smul_add]
      abel
  have e := congrArg classMap (ht d)
  rw [cy, map_zero, smul_zero, add_zero, classMap_barD, map_smul, map_sub] at e
  apply sub_eq_zero.mp
  rw [← one_smul ℂ (_ - _), ←paritySign_sq w, mul_smul, ←e, smul_zero]

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Transfer maps on Hochschild homology. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

variable {J K : Type} {B : PositiveCategory J} {R : PositiveCategory K} {D : BasedCompletion B}
  {E : BasedCompletion R}
variable {U V : DGFunctor C D}

/-- Transfer along U (static), threading a square. -/
def mapTrace (F : DGFunctor C C) (G : DGFunctor D D) (U : DGFunctor C D)
    (α : U ◇ F ⇉ₛ G ◇ U) : Trace F →ₗ[ℂ] Trace G :=
  classMap ∘ₗ mapChains (BarLift.std U).toBarTransformation α ∘ₗ cycleRep

variable {F : DGFunctor C C} {G : DGFunctor D D} {H : DGFunctor E E}
variable {α : U ◇ F ⇉ₛ G ◇ U}

lemma mapTrace_add (α β : U ◇ F ⇉ₛ G ◇ U) (n : Trace F) :
    mapTrace F G U (α+β) n = mapTrace F G U α n + mapTrace F G U β n := by
  simp only [mapTrace, LinearMap.comp_apply]
  rw [mapChains_add, map_add]

lemma mapTrace_differential (su : PreservesConcentration U) (h : Homogeneous w α) (n : Trace F) :
    mapTrace F G U (differential α) n = 0 := by
  have e := mapChains_barD (BarLift.std U).commutesWithD su su h (cycleRep n)
  rw [barD_cycleRep, map_zero, smul_zero, add_zero] at e
  rw [mapTrace, LinearMap.comp_apply, LinearMap.comp_apply, ←e, classMap_barD]

lemma mapTrace_boundary (su : PreservesConcentration U) (h : Boundary w α) (n : Trace F) :
    mapTrace F G U α n = 0 := by
  obtain ⟨a, c, e⟩ := h
  rw [←e, mapTrace_differential su c]

lemma BarLift.rotateTrace (m : BarLift U) (su : PreservesConcentration U) (h : ClosedHom w α)
    {d : Chains F} (cy : barD d = 0) : barD (mapChains m.toBarTransformation α d) = 0 := by
  rw [mapChains_closedHom m.commutesWithD su su h, cy, map_zero, smul_zero]

lemma mapTrace_gr (su : PreservesConcentration U) (h : ClosedHom w α) {n : Trace F}
    (g : Morita.Homogeneous v n) :
    Morita.Homogeneous (w+v) (mapTrace F G U α n) :=
  classMap_gr ((BarLift.std U).rotateTrace su h (barD_cycleRep _))
    (mapChains_degree (BarLift.std U).preservesDegree h.homogeneous (cycleRep_at g))

lemma BarLift.mapTrace_classMap (m : BarLift U) (su : PreservesConcentration U) (h : ClosedHom w α)
    {d : Chains F} (cy : barD d = 0) :
    mapTrace F G U α (classMap d) = classMap (mapChains m.toBarTransformation α d) := by
  unfold mapTrace
  simp only [LinearMap.comp_apply]
  rw [mapChains_agree _ m.toBarTransformation su su (BarLift.std U).commutesWithD m.commutesWithD
    (fun t => ((BarLift.std U).augmentation_comm t).trans (m.augmentation_comm t).symm) h (barD_cycleRep _)]
  rw [←sub_eq_zero, ←map_sub, ←map_sub]
  obtain ⟨b, e⟩ := (classMap_zero (t := cycleRep (classMap d) - d)
    (by rw [map_sub,barD_cycleRep,cy,sub_self])).mp (by rw [map_sub,classMap_cycleRep,sub_self])
  rw [←e, ← one_smul ℂ (mapChains _ _ (barD _)), ←paritySign_sq w, mul_smul,
    ←mapChains_closedHom m.commutesWithD su su h, map_smul, classMap_barD, smul_zero]

lemma mapTrace_comp {W : DGFunctor D E} {β : W ◇ G ⇉ₛ H ◇ W}
    (sW : PreservesConcentration W) (su : PreservesConcentration U) (hb : ClosedHom v β)
      (ha : ClosedHom w α)
    (n : Trace F) :
    mapTrace G H W β (mapTrace F G U α n) =
      mapTrace F H (W ◇ U) (β ⋘ₛ U ◆ W ⋙ₛ α) n := by
  let m := BarLift.std U
  let l := BarLift.std W
  let γ : (W ◇ U) ◇ F ⇉ₛ H ◇ W ◇ U := β ⋘ₛ U ◆ W ⋙ₛ α
  have hc : ClosedHom (v+w) γ := (hb.whiskerSource U).comp (ha.whiskerTarget W)
  have eq (d : Chains F) :
      mapChains l.toBarTransformation β (mapChains m.toBarTransformation α d) =
        mapChains (l.compFunctor m).toBarTransformation γ d := by
    refine contract_ind F d (by simp) (fun _ _ p q => by simp [p, q]) ?_
    intro x y _ sx sy a _ t
    rw [mapChains_contract _ ha.homogeneous a sx sy, mapChains_contract _ hb.homogeneous _
        (su.obj sx) (su.obj sy),
      mapChains_contract _ hc.homogeneous a sx sy]
    unfold mapCoefficient
    rw [map_comp, ←comp_assoc]
    rfl
  rw [←classMap_cycleRep n, m.mapTrace_classMap su ha (barD_cycleRep n),
    l.mapTrace_classMap sW hb (m.rotateTrace su ha (barD_cycleRep n)), eq,
    ←(l.compFunctor m).mapTrace_classMap (sW.compFunctor su) hc (barD_cycleRep _)]

lemma mapTrace_slide {r : U ⇉ₛ V} {q} {b : V ◇ F ⇉ₛ G ◇ U}
    (su : PreservesConcentration U) (sv : PreservesConcentration V) (c : Homogeneous (intShift q) r)
      (h : ClosedHom w b)
    (n : Trace F) :
    mapTrace F G U (b ◆ r ⋘ₛ F) n = mapTrace F G V (G ⋙ₛ r ◆ b) n := by
  let m := BarLift.std U
  let l := BarLift.std V
  obtain ⟨P, Q, cp, cq, vp, vq, e⟩ := BarLift.compare_lifts c m l
  let bU : U ◇ F ⇉ₛ G ◇ U := b ◆ r ⋘ₛ F
  let bV : V ◇ F ⇉ₛ G ◇ V := G ⋙ₛ r ◆ b
  have cu : Homogeneous (w+intShift q) bU := h.homogeneous.comp (c.whiskerSource F)
  have cv : Homogeneous (intShift q+w) bV := (c.whiskerTarget G).comp h.homogeneous
  have left (d : Chains F) :
      mapChains P b d = mapChains m.toBarTransformation bU d := by
    refine contract_ind F d (by simp) (fun _ _ p s => by simp [p, s]) ?_
    intro x y _ sx sy a _ t
    rw [mapChains_contract _ h.homogeneous a sx sy, mapChains_contract _ cu a sx sy, vp,
        contract_actEnds]
    unfold mapCoefficient
    rw [map_id, id_comp, comp_assoc, ←c.natQ a, ←comp_assoc]
    rfl
  have right (d : Chains F) :
      mapChains Q b d = mapChains l.toBarTransformation bV d := by
    refine contract_ind F d (by simp) (fun _ _ p s => by simp [p, s]) ?_
    intro x y _ sx sy a _ t
    rw [mapChains_contract _ h.homogeneous a sx sy, mapChains_contract _ cv a sx sy, vq,
        contract_actEnds]
    unfold mapCoefficient
    rw [comp_id, ←comp_assoc]
    rfl
  have eq := mapChains_agree P Q sv su cp cq e h (barD_cycleRep n)
  rw [left, right] at eq
  exact eq

lemma classMap_contract {a : hom x (F y)} (ha : ClosedHom w a)
    (sx : Concentrated x) (sy : Concentrated y)
    {t r : BarChains x y} (ct : barD t = 0) (cr : barD r = 0)
    (e : augmentation t = augmentation r) :
    classMap (contract F a t) = classMap (contract F a r) := by
  obtain ⟨u, eq⟩ := exact_of_augmentation_zero (s := t-r) (by rw [map_sub, ct, cr, sub_self])
    (by rw [map_sub, e, sub_self])
  have h := congrArg classMap (contract_barD F ha.homogeneous sx sy u)
  rw [classMap_barD, ha.closed, contract_zero, zero_add, map_smul, eq, map_sub, map_sub] at h
  rw [← sub_eq_zero, ←one_smul ℂ (_ - _), ←paritySign_sq w, mul_smul, ←h, smul_zero]

/-- A length zero class (defined even without cycle condition). -/
def traceClass (F : DGFunctor C C) : hom x (F x) →ₗ[ℂ] Trace F where
  toFun a := classMap (contract F a (expandId (id x)))
  map_add' a b := by rw [contract_add,map_add]
  map_smul' c a := by rw [contract_smul,map_smul];rfl

lemma traceClass_at (sx : Concentrated x) {a : hom x (F x)} (ha : ClosedHom w a) :
    Morita.Homogeneous w (traceClass F a) := by
  have g := contract_degree F ha.homogeneous (expandId_homogeneous (Homogeneous.id x))
  rw [add_zero] at g
  exact classMap_gr (by rw [contract_barD F ha.homogeneous sx sx,ha.closed,contract_zero,
    expandId_barD, map_zero, smul_zero, zero_add]) g

lemma traceClass_boundary (sx : Concentrated x) {a : hom x (F x)} (ha : Boundary w a) :
    traceClass F a = 0 := by
  obtain ⟨b, c, e⟩ := ha
  have eq := congrArg classMap (contract_barD F c sx sx (expandId (id x)))
  rw [classMap_barD, expandId_barD, map_zero, smul_zero, add_zero, e] at eq
  exact eq.symm

lemma traceClass_turn (sx : Concentrated x) (sy : Concentrated y)
    {a : hom x (F y)} (ha : ClosedHom w a) (b : hom y x) :
    traceClass F (a ◆ b) = traceClass F (F.map b ◆ a) := by
  let t := actEnds b (id y) (expandId (id y))
  let r := actEnds (id x) b (expandId (id x))
  have eq := classMap_contract ha sx sy (t := t) (r := r)
    (by unfold t; rw [←actEnds_barD, expandId_barD, map_zero])
    (by unfold r; rw [←actEnds_barD, expandId_barD, map_zero])
    (by simp [t, r, augmentation_actEnds])
  unfold t r at eq
  rw [contract_actEnds, contract_actEnds, map_id, id_comp, comp_id] at eq
  exact eq

lemma traceClass_vertex {a : Coefficient F i i} (ha : ClosedHom w a) :
    traceClass F a = classMap (signedWord F .nil a) := by
  rw [← contract_pathSimplex]
  exact classMap_contract ha (C.concentrated _) (C.concentrated _) (expandId_barD (id _))
    (by rw [pathSimplex, barD_nil]) (by simp [pathSimplex])

lemma mapTrace_traceClass (su : PreservesConcentration U) (h : ClosedHom w α) (sx : Concentrated x)
    {a : hom x (F x)} (ha : ClosedHom v a) :
    mapTrace F G U α (traceClass F a) = traceClass G (app α x ◆ U.map a) := by
  let m := BarLift.std U
  have cy : barD (contract F a (expandId (id x))) = 0 := by
    rw [contract_barD F ha.homogeneous sx sx, ha.closed, contract_zero, expandId_barD, map_zero,
        smul_zero, zero_add]
  change mapTrace F G U α (classMap (contract F a (expandId (id x)))) = _
  rw [m.mapTrace_classMap su h cy, mapChains_contract _ h.homogeneous _ sx sx]
  have c : ClosedHom (w+v) (mapCoefficient U U α a) := (h.app x).comp (ha.map U)
  change _ = classMap (contract G (mapCoefficient U U α a) (expandId (id _)))
  exact classMap_contract c (su.obj sx) (su.obj sx)
    (by rw [m.commutesWithD, expandId_barD, map_zero])
    (expandId_barD (id _)) (by rw [m.augmentation_comm, expandId_augmentation, expandId_augmentation, map_id])

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

section
variable {F G H : DGFunctor C C}

def mapTransChains (a : F ⇉ₛ G) : Chains F →ₗ[ℂ] Chains G :=
  mapChains (BarLift.id _).toBarTransformation (F := F) (G := G) a

def mapTrans (a : F ⇉ₛ G) : Trace F →ₗ[ℂ] Trace G :=
  mapTrace F G (idFunctor C) a

lemma mapTrans_add (a b : F ⇉ₛ G) (n : Trace F) :
    mapTrans (a+b) n = mapTrans a n + mapTrans b n := mapTrace_add (F := F) (G := G)
      (U := idFunctor C) _ _ _

lemma mapTrans_sub (a b : F ⇉ₛ G) (n : Trace F) :
    mapTrans (a-b) n = mapTrans a n - mapTrans b n :=
  eq_sub_iff_add_eq.mpr (by rw [←mapTrans_add, sub_add_cancel])

lemma mapTransChains_add (a b : F ⇉ₛ G) (n : Chains F) :
    mapTransChains (a+b) n = mapTransChains a n + mapTransChains b n :=
  mapChains_add (F := F) (G := G) (BarLift.id C).toBarTransformation _ _ _

lemma mapTransChains_nil (n : Chains F) : mapTransChains (0 : F ⇉ₛ G) n = 0 :=
  mapChains_nil (BarLift.id C).toBarTransformation _

lemma mapTransChains_neg (a : F ⇉ₛ G) (n : Chains F) :
    mapTransChains (-a) n = -mapTransChains a n :=
  eq_neg_of_add_eq_zero_left (by rw [←mapTransChains_add, neg_add_cancel, mapTransChains_nil])

lemma mapTransChains_signedWord (a : F ⇉ₛ G) (p : Path A i j) (b : Coefficient F i j) :
    mapTransChains a (signedWord F p b) = signedWord G p (app a _ ◆ b) := by
  rw [mapTransChains, mapChains_signedWord, ←contract_pathSimplex]
  rfl

lemma mapTransChains_id (n : Chains F) : mapTransChains (idTrans F) n = n := by
  induction n using chains_ind F with
  | piece p a =>
    rw [mapTransChains_signedWord]
    exact congrArg (signedWord F p) (id_comp a)
  | _ => simp [*]

lemma mapTransChains_comp (b : G ⇉ₛ H) (a : F ⇉ₛ G) (n : Chains F) :
    mapTransChains (b ◆ a) n = mapTransChains b (mapTransChains a n) := by
  induction n using chains_ind F with
  | piece p c =>
    rw [mapTransChains_signedWord, mapTransChains_signedWord, mapTransChains_signedWord]
    exact congrArg (signedWord H p) (comp_assoc ..)
  | _ => simp [*]

variable {a : F ⇉ₛ G}

lemma mapTransChains_barD (h : Homogeneous w a) (n : Chains F) :
    barD (mapTransChains a n) = mapTransChains (differential a) n + paritySign w • mapTransChains a
      (barD n) :=
  mapChains_barD (F := F) (G := G) (BarLift.id C).commutesWithD (PreservesConcentration.idFunctor C)
    (PreservesConcentration.idFunctor C) h n

lemma mapTransChains_closedHom (h : ClosedHom w a) (n : Chains F) :
    barD (mapTransChains a n) = paritySign w • mapTransChains a (barD n) := by
  rw [mapTransChains_barD h.homogeneous, h.closed, mapTransChains_nil, zero_add]

lemma mapTransChains_closed (h : ClosedHom w a) {n : Chains F} (c : barD n = 0) :
    barD (mapTransChains a n) = 0 := by rw [mapTransChains_closedHom h,c,map_zero,smul_zero]

lemma mapTransChains_homogeneous (h : Homogeneous w a) {n : Chains F}
    (c : (traceComplex F).IsHomogeneous v n) :
    (traceComplex G).IsHomogeneous (w+v) (mapTransChains a n) := mapChains_degree
      (BarLift.id C).preservesDegree h c

lemma mapTrans_classMap (h : ClosedHom w a) {n : Chains F} (c : barD n = 0) :
    mapTrans a (classMap n) = classMap (mapTransChains a n) := (BarLift.id C).mapTrace_classMap
      (PreservesConcentration.idFunctor C) h c

lemma mapTrans_id (n : Trace F) : mapTrans (idTrans F) n = n := by
  have h : ClosedHom 0 (idTrans F) := ClosedHom.id _
  rw [←classMap_cycleRep n, mapTrans_classMap h (barD_cycleRep n), mapTransChains_id]

lemma mapTrans_comp {b : G ⇉ₛ H} (g : ClosedHom v b) (h : ClosedHom w a) (n : Trace F) :
    mapTrans (b ◆ a) n = mapTrans b (mapTrans a n) := by
  rw [←classMap_cycleRep n, mapTrans_classMap (g.comp h) (barD_cycleRep n), mapTransChains_comp,
    mapTrans_classMap h (barD_cycleRep n), mapTrans_classMap g (mapTransChains_closed h (barD_cycleRep n))]

lemma mapTrans_boundary (h : Boundary w a) (n : Trace F) :
    mapTrans a n = 0 := mapTrace_boundary (PreservesConcentration.idFunctor C) h n

lemma mapTrans_gr (h : ClosedHom w a) {n : Trace F} (g : Morita.Homogeneous v n) :
    Morita.Homogeneous (w+v) (mapTrans a n) := mapTrace_gr (PreservesConcentration.idFunctor C) h g

lemma mapTrans_traceClass (h : ClosedHom w a) (sx : Concentrated x)
    {b : hom x (F x)} (g : ClosedHom v b) :
    mapTrans a (traceClass F b) = traceClass G (app a x ◆ b) :=
  mapTrace_traceClass (F := F) (G := G) (PreservesConcentration.idFunctor C) h sx g

end

section
variable {J K : Type} {B : PositiveCategory J} {R : PositiveCategory K} {D : BasedCompletion B}
  {E : BasedCompletion R}
variable {U V : DGFunctor C D}
variable {F F' : DGFunctor C C} {G G' : DGFunctor D D}

lemma mapTrace_mapTrans (su : PreservesConcentration U) {α : U ◇ F' ⇉ₛ G ◇ U} (h : ClosedHom w α)
    {a : F ⇉ₛ F'} (c : ClosedHom v a) (n : Trace F) :
    mapTrace F' G U α (mapTrans a n) = mapTrace F G U (α ◆ U ⋙ₛ a) n :=
  mapTrace_comp (F := F) (G := F') (H := G) su (PreservesConcentration.idFunctor C) h c n

lemma mapTrans_mapTrace (su : PreservesConcentration U) {b : G ⇉ₛ G'} (c : ClosedHom v b)
    {α : U ◇ F ⇉ₛ G ◇ U} (h : ClosedHom w α) (n : Trace F) :
    mapTrans b (mapTrace F G U α n) = mapTrace F G' U (b ⋘ₛ U ◆ α) n :=
  mapTrace_comp (F := F) (G := G) (H := G') (PreservesConcentration.idFunctor D) su c h n

lemma mapTrace_same {q : ℤ} (r : ShiftedNatIso (intShift q) V U) (su : PreservesConcentration U)
    (sv : PreservesConcentration V)
    {a : U ◇ F ⇉ₛ G ◇ U} (h : ClosedHom w a) {b : V ◇ F ⇉ₛ G ◇ V}
    (e : G ⋙ₛ r.i ◆ a = b ◆ r.i ⋘ₛ F) (n : Trace F) :
    mapTrace F G U a n = mapTrace F G V b n := by
  have m :=
    mapTrace_slide (F := F) (G := G) su sv r.closed_i.homogeneous
      (h.comp (r.closed_p.whiskerSource F)) n
  rw [comp_assoc, ←whiskerSource_comp, r.left_inv, whiskerSource_id, comp_id, ←comp_assoc, e,
      comp_assoc,
    ←whiskerSource_comp, r.right_inv, whiskerSource_id, comp_id] at m
  exact m

end

variable {F G H : DGFunctor C C}

lemma DeformationRetract.mapTrans_back (r : FunctorRetract w F G) (n : Trace F) :
    mapTrans r.i (mapTrans r.p n) = n := by
  have e := mapTrans_boundary r.homotopy n
  rw [mapTrans_sub, mapTrans_comp r.closed_i r.closed_p, sub_eq_zero] at e
  exact e.symm.trans (mapTrans_id n)

lemma DirectSum.mapTrans_span (b : DirectSum (asFunctorObj F) (asFunctorObj G) (asFunctorObj H) w)
    (n : Trace H) :
    mapTrans b.i (mapTrans b.p n) + mapTrans b.j (mapTrans b.q n) = n := by
  rw [←mapTrans_comp b.inclusion_closed b.sp, ←mapTrans_comp b.sj b.sq, ←mapTrans_add, b.span]
  exact mapTrans_id _

lemma boundaryOfZeroClass {d : Chains F} (c : barD d = 0) (g : (traceComplex F).IsHomogeneous w d)
    (h : classMap d = 0) :
    ∃ r, (traceComplex F).IsHomogeneous (w-homShift) r ∧ barD r = d := by
  rw [classMap_class c] at h
  exact BasedComplex.cls_zero_at g h

lemma mapTransChains_pure {a : F ⇉ₛ G} (c : Homogeneous 0 a) {n : Chains F}
    (g : (traceComplex F).IsHomogeneous w n) :
    (traceComplex G).IsHomogeneous w (mapTransChains a n) := by have := mapTransChains_homogeneous c g; rwa [zero_add] at this

namespace ConeData
variable {a : F ⇉ₛ G} (b : ConeData a (asFunctorObj H))

lemma exact_i {n : Trace G} (g : Morita.Homogeneous w n) (h : mapTrans b.i n = 0) :
    ∃ m : Trace F, Morita.Homogeneous w m ∧ mapTrans a m = n := by
  rw [←classMap_cycleRep n, mapTrans_classMap b.inclusion_closed (barD_cycleRep n)] at h
  obtain ⟨z, cz, dz⟩ :=
    boundaryOfZeroClass (mapTransChains_closed b.inclusion_closed (barD_cycleRep n))
    (mapTransChains_pure b.deg_i (cycleRep_at g)) h
  have c : barD (mapTransChains b.q z) = 0 := by
    rw [mapTransChains_closedHom b.sq, dz, ←mapTransChains_comp, b.qi, mapTransChains_nil,
        smul_zero]
  have eq := congrArg classMap (mapTransChains_barD b.deg_p z)
  rw [classMap_barD, b.dp, mapTransChains_neg, mapTransChains_comp, dz, paritySign_zero, one_smul,
      ←mapTransChains_comp b.p b.i, b.pi]
    at eq
  have cz' := mapTransChains_homogeneous b.sq.homogeneous cz
  rw [show homShift + (w-homShift) = w by abel] at cz'
  refine ⟨_, classMap_gr c cz', ?_⟩
  change 0 = classMap (-mapTransChains a (mapTransChains b.q z) + mapTransChains (idTrans G)
      (cycleRep n)) at eq
  rw [mapTransChains_id, map_add, map_neg, classMap_cycleRep] at eq
  rw [mapTrans_classMap b.sf c]
  exact (neg_add_eq_zero.mp eq.symm)

lemma exact_first {n : Trace F} (g : Morita.Homogeneous w n) (h : mapTrans a n = 0) :
    ∃ m : Trace H, Morita.Homogeneous (w-homShift) m ∧ mapTrans b.q m = n := by
  rw [←classMap_cycleRep n, mapTrans_classMap b.sf (barD_cycleRep n)] at h
  obtain ⟨z, cz, dz⟩ := boundaryOfZeroClass (mapTransChains_closed b.sf (barD_cycleRep n))
    (mapTransChains_pure b.sf.homogeneous (cycleRep_at g)) h
  have c : barD (mapTransChains b.j (cycleRep n) - mapTransChains b.i z) = 0 := by
    rw [map_sub, mapTransChains_barD b.deg_j, b.dj, barD_cycleRep, map_zero, smul_zero, add_zero,
      mapTransChains_closedHom b.inclusion_closed, dz, paritySign_zero, one_smul, mapTransChains_comp, sub_self]
  have cj := mapTransChains_homogeneous b.deg_j (cycleRep_at g)
  rw [show -homShift+w = w-homShift by abel] at cj
  refine ⟨_, classMap_gr c (cj.sub (mapTransChains_pure b.deg_i cz)), ?_⟩
  rw [mapTrans_classMap b.sq c, map_sub, ←mapTransChains_comp, ←mapTransChains_comp, b.qj, b.qi,
      mapTransChains_nil, sub_zero]
  change classMap (mapTransChains (idTrans F) (cycleRep n)) = _
  rw [mapTransChains_id, classMap_cycleRep]

end ConeData

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Cycling a static strand is invertible. The kernel rule at a crossing. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

variable {J : Type} {B : PositiveCategory J} {D : BasedCompletion B}

lemma mapTrace_at (F : DGFunctor C C) (G : DGFunctor D D) {U : DGFunctor C D}
    (su : PreservesConcentration U) {α : U ◇ F ⇉ₛ G ◇ U}
    (h : ClosedHom 0 α) {n : Trace F} (g : Morita.Homogeneous w n) :
    Morita.Homogeneous w (mapTrace F G U α n) := by
  have := mapTrace_gr su h g; rwa [zero_add] at this

section
variable (U : DGFunctor C D) (T : DGFunctor D C)

def rotateTrace :
    Trace (T ◇ U) →ₗ[ℂ] Trace (U ◇ T) :=
  mapTrace (T ◇ U) (U ◇ T) U (idTrans (U ◇ T ◇ U))

variable {U} {V : DGFunctor D C} {q : ℤ}
variable (P : ShiftedAdjunction V U q)

private def cyclicInterchange : V ◇ U ◇ T ⇉ₛ T ◇ U ◇ V :=
  T ⋙ₛ P.unit ◆ P.counit ⋘ₛ T

private lemma cyclicInterchange_closed : ClosedHom 0 (cyclicInterchange T P) :=
  ((P.unit_closed.whiskerTarget T).comp (P.counit_closed.whiskerSource T)).retag (by rw [←intShift_add]; simp [intShift])

variable (su : PreservesConcentration U) (sv : PreservesConcentration V)
include su sv

private lemma rotateTrace_left (n : Trace (T ◇ U)) :
    mapTrace (U ◇ T) (T ◇ U) V (cyclicInterchange T P) (rotateTrace U T n) = n := by
  let F := T ◇ U
  have s : ClosedHom 0 (idTrans (U ◇ F)) := ClosedHom.id _
  rw [rotateTrace, mapTrace_comp sv su (cyclicInterchange_closed T P) s]
  change mapTrace F F (V ◇ U) (_ ◆ V ⋙ₛ (@id _ (asFunctorObj (U ◇ F)))) n = n
  erw [whiskerTarget_id, comp_id (cyclicInterchange T P ⋘ₛ U), cyclicInterchange,
      whiskerSource_comp]
  let b : F ⇉ₛ F ◇ V ◇ U := T ⋙ₛ P.unit ⋘ₛ U
  have sb : ClosedHom (intShift q) b := (P.unit_closed.whiskerSource U).whiskerTarget T
  change mapTrace F F (V ◇ U) (b ◆ P.counit ⋘ₛ F) n = n
  have h : F ⋙ₛ P.counit ◆ b = idTrans F := by
    change T ⋙ₛ (U ⋙ₛ P.counit) ◆ T ⋙ₛ (P.unit ⋘ₛ U) = _
    rw [←whiskerTarget_comp, P.cap_triangle, idTrans]
    exact whiskerTarget_id T U
  rw [mapTrace_slide (F := F) (G := F) (sv.compFunctor su) (PreservesConcentration.idFunctor C)
      P.counit_closed.homogeneous sb,
    h]
  exact mapTrans_id n

private lemma rotateTrace_right (n : Trace (U ◇ T)) :
    rotateTrace U T (mapTrace (U ◇ T) (T ◇ U) V (cyclicInterchange T P) n) = n := by
  let F := U ◇ T
  have s : ClosedHom 0 (idTrans (U ◇ T ◇ U)) := ClosedHom.id _
  rw [rotateTrace, mapTrace_comp (H := F) su sv s (cyclicInterchange_closed T P)]
  rw [idTrans, whiskerSource_id, id_comp, cyclicInterchange, whiskerTarget_comp]
  let b : U ◇ V ◇ F ⇉ₛ F := U ⋙ₛ P.counit ⋘ₛ T
  have sb : ClosedHom (intShift (-q)) b := (P.counit_closed.whiskerSource T).whiskerTarget U
  change mapTrace F F (U ◇ V) (F ⋙ₛ P.unit ◆ b) n = n
  have h : b ◆ P.unit ⋘ₛ F = idTrans F := by
    change (U ⋙ₛ P.counit) ⋘ₛ T ◆ (P.unit ⋘ₛ U) ⋘ₛ T = _
    rw [←whiskerSource_comp, P.cap_triangle, idTrans]
    exact whiskerSource_id T U
  rw [←mapTrace_slide (F := F) (G := F) (PreservesConcentration.idFunctor D)
      (su.compFunctor sv) P.unit_closed.homogeneous sb, h]
  exact mapTrans_id n

include P in
lemma rotateTrace_lift {n : Trace (U ◇ T)} (g : Morita.Homogeneous w n) :
    ∃ m, Morita.Homogeneous w m ∧ rotateTrace U T m = n :=
  ⟨_, mapTrace_at _ _ sv (cyclicInterchange_closed T P) g, rotateTrace_right T P su sv _⟩

include P in
lemma rotateTrace_injective : Function.Injective (rotateTrace U T) :=
  Function.LeftInverse.injective (rotateTrace_left T P su sv)

end

namespace TwistData
variable (K : TwistData C.cat D.cat) (F : DGFunctor D D)

abbrev capCup := K.cap ◇ F ◇ K.cup

def traceCounit : Trace (K.capCup F) →ₗ[ℂ] Trace F :=
  mapTrace (K.capCup F) F K.cup (K.cupAdj.counit ⋘ₛ (F ◇ K.cup))

private def whiskeredCone :
    ConeData (K.cupAdj.counit ⋘ₛ F) (asFunctorObj (K.twist ◇ F)) :=
  K.cone.map (precompose F)

variable (su : PreservesConcentration K.cup)
include su

lemma traceCounit_mapTrans {G : DGFunctor C C} {a : G ⇉ₛ K.capCup F}
    (h : ClosedHom w a) (n : Trace G) :
    K.traceCounit F (mapTrans a n) =
      mapTrace G F K.cup (K.cupAdj.counit ⋘ₛ (F ◇ K.cup) ◆ K.cup ⋙ₛ a) n :=
  mapTrace_mapTrans (F' := K.capCup F) su (K.cupAdj.counit_closed.whiskerSource (F ◇ K.cup)) h _

lemma traceCounit_rotateTrace (n : Trace (K.capCup F)) :
    mapTrans (K.cupAdj.counit ⋘ₛ F) (rotateTrace K.cup (K.cap ◇ F) n) = K.traceCounit F n := by
  erw [rotateTrace, mapTrans_mapTrace (F := K.capCup F) (G := K.cup ◇ K.cap ◇ F) (G' := F) su
    (K.cupAdj.counit_closed.whiskerSource F) (show ClosedHom 0 (idTrans (K.cup ◇ K.capCup F)) from ClosedHom.id _)]
  erw [idTrans, comp_id]
  rfl

lemma kernel (sv : PreservesConcentration K.cap) {n : Trace F} (g : Morita.Homogeneous w n)
    (h : mapTrans (K.entrance ⋘ₛ F) n = 0) :
    ∃ m, Morita.Homogeneous w m ∧ K.traceCounit F m = n := by
  obtain ⟨t, c, e⟩ := (K.whiskeredCone F).exact_i g h
  obtain ⟨m, cm, d⟩ := rotateTrace_lift (K.cap ◇ F) K.capAdj su sv c
  refine ⟨m, cm, (K.traceCounit_rotateTrace F su m).symm.trans ?_⟩
  erw [d]
  exact e

lemma detect (sv : PreservesConcentration K.cap)
    (lo : ∀ m : Trace (K.twist ◇ F), Morita.Homogeneous (w-homShift) m → m = 0)
    {n : Trace (K.capCup F)} (g : Morita.Homogeneous w n) (h : K.traceCounit F n = 0) : n = 0 := by
  rw [←K.traceCounit_rotateTrace F su] at h
  have c : Morita.Homogeneous w (rotateTrace K.cup (K.cap ◇ F) n) :=
    mapTrace_at _ _ su (show ClosedHom 0 (idTrans _) from ClosedHom.id _) g
  obtain ⟨t, ct, e⟩ := (K.whiskeredCone F).exact_first c h
  apply rotateTrace_injective (K.cap ◇ F) K.capAdj su sv
  erw [←e, lo t ct, map_zero, map_zero]

end TwistData

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
