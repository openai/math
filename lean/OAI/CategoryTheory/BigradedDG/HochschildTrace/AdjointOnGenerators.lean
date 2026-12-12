import OAI.CategoryTheory.BigradedDG.HochschildTrace.MatrixComplexes

/-!
A graded functor on generators extends to matrix complexes. Representing the corresponding Hom
spaces on generators produces a right adjoint.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

variable {I J : Type} {A : PositiveCategory I} {B : PositiveCategory J} {C : BasedCompletion A}
  {D : BasedCompletion B}
variable {w : Degree} {x y z : C}

structure GeneratorFunctor (C : BasedCompletion A) (D : BasedCompletion B) where
  obj : I → D
  concentrated_obj : ∀ i, Concentrated (obj i)
  mapLinear : ∀ {i j}, hom (C.generator i) (C.generator j) →ₗ[ℂ] hom (obj i) (obj j)
  map_degree : ∀ {i j w} {a : hom (C.generator i) (C.generator j)}, Homogeneous w a → Homogeneous w (mapLinear a)
  map_id : ∀ i, mapLinear (id (C.generator i)) = id _
  map_comp : ∀ {i j k} (a : hom (C.generator j) (C.generator k)) (b : hom (C.generator i) (C.generator j)),
    mapLinear (a ◆ b) = mapLinear a ◆ mapLinear b

namespace GeneratorFunctor

structure ImagePresentation (S : GeneratorFunctor C D) (x : C) where
  src : Presentation C.generator x
  dest : D
  f : Decomposition dest (fun k => S.obj (src.label k)) src.degree

variable {S : GeneratorFunctor C D}
variable (r : ImagePresentation S z) (s : ImagePresentation S y) (t : ImagePresentation S x)

def lift : hom x y →ₗ[ℂ] hom t.dest s.dest where
  toFun a := ∑ l, (∑ k, s.f.i k ◆ S.mapLinear (s.src.decomposition.p k ◆ a ◆ t.src.decomposition.i l)) ◆ t.f.p l
  map_add' := by
    intros
    simp only [add_comp, comp_add, map_add, Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [smul_comp, comp_smul, map_smul, ←Finset.smul_sum, RingHom.id_apply]

lemma matrix_coeff (a : hom x y) (k l) :
    s.f.p k ◆ lift s t a ◆ t.f.i l = S.mapLinear (s.src.decomposition.p k ◆ a ◆
        t.src.decomposition.i l) := by
  change _ ◆ (∑ _, _ ◆ _) ◆ _ = _
  rw [t.f.toEntries, s.f.ofEntries]

lemma lift_degree {a : hom x y} (h : Homogeneous w a) : Homogeneous w (lift s t a) :=
  Homogeneous.sum fun l =>
    ((Homogeneous.sum (w := w+t.src.degree l) fun k =>
      ((s.f.deg_i k).comp (S.map_degree
        ((s.src.decomposition.deg_p k).comp (h.comp (t.src.decomposition.deg_i l))))).retag (by abel)).comp
          (t.f.deg_p l)).retag (by abel)

lemma lift_id : lift t t (id x) = id (t.dest) := by
  apply t.f.hom_ext; intro l; apply t.f.ext_hom; intro k
  rw [matrix_coeff, id_comp, id_comp]
  by_cases h : k = l
  · subst l
    rw [t.src.decomposition.proj_incl, S.map_id, t.f.proj_incl]
  rw [t.src.decomposition.proj_incl_ne h, map_zero, t.f.proj_incl_ne h]

lemma lift_comp (a : hom y z) (b : hom x y) :
    lift r s a ◆ lift s t b = lift r t (a ◆ b) := by
  apply t.f.hom_ext; intro l; apply r.f.ext_hom; intro k
  rw [matrix_coeff, comp_assoc, ←s.f.openL (lift s t b ◆ _), comp_sum, comp_sum]
  simp only [matrix_coeff, more% (matrix_coeff r s a k)]
  simp only [←S.map_comp, comp_assoc, ←map_sum]
  congr 1
  rw [←comp_sum, ←comp_sum, s.src.decomposition.openL]

lemma existsImagePresentation (S : GeneratorFunctor C D) (x) :
    ∃ t : ImagePresentation S x, D.objD t.dest = lift t t (C.objD x) := by
  let m := C.presentation x
  obtain ⟨u, ⟨f⟩⟩ := D.decomposition (fun k => S.obj (m.label k)) m.degree
  let t : ImagePresentation S x := ⟨m, u, f⟩
  obtain ⟨z, i, p, ci, cp, r, l, c⟩ := D.changeDifferential (lift_degree t t (C.degree_objD x))
    (by rw [lift_comp, C.objD_sq, map_zero])
  let t' : ImagePresentation S x := ⟨m, z, t.f.ofIso i p ci cp r l⟩
  refine ⟨t', t'.f.hom_ext fun k => t'.f.ext_hom fun j => ?_⟩
  rw [matrix_coeff]
  change (t.f.p j ◆ p) ◆ D.objD z ◆ i ◆ t.f.i k = _
  rw [comp_assoc, more% c, more% r, matrix_coeff]

private def singletonDecomposition (x : C) : Decomposition x (fun _ : Unit => x) (fun _ => 0) :=
  ⟨_, _, fun _ => Homogeneous.id _, fun _ => (Homogeneous.id _).retag (by simp),
   fun _ => id_comp _, fun ne => (ne (Subsingleton.elim ..)).elim, by simp⟩

private abbrev generatorImage (S : GeneratorFunctor C D) (i : I) :
    ImagePresentation S (C.generator i) :=
  ⟨⟨Unit, fun _ => i, fun _ => 0, singletonDecomposition (C.generator i)⟩, S.obj i,
      singletonDecomposition (S.obj i)⟩

private lemma generatorImage_eq {i j} (S : GeneratorFunctor C D)
    (a : hom (C.generator i) (C.generator j)) :
    lift (generatorImage S j) (generatorImage S i) a = S.mapLinear a := by
  have e := matrix_coeff (generatorImage S j) (generatorImage S i) a () ()
  change id _ ◆ _ ◆ id _ = S.mapLinear (id _ ◆ a ◆ id _) at e
  simpa using e

lemma differential_lift (a : hom x y) (ct : D.objD t.dest = lift t t (C.objD x))
    (cs : D.objD s.dest = lift s s (C.objD y)) :
    differential (lift s t a) = lift s t (differential a) := by
  induction a using hom_induction
  case add => simp [*]
  case piece h =>
    rw [D.commutator (lift_degree s t h), C.commutator h, ct, cs, lift_comp, lift_comp, map_sub,
        map_smul]

lemma extend (S : GeneratorFunctor C D) : ∃ (U : DGFunctor C D)
    (r : ∀ i, ShiftedIso 0 (U (C.generator i)) (S.obj i)),
    PreservesConcentration U ∧ ∀ {i j} (a : hom (C.generator i) (C.generator j)),
      U.map a ◆ (r i).i = (r j).i ◆ S.mapLinear a := by
  choose t c using S.existsImagePresentation
  let U : DGFunctor C D := {
    obj x := (t x).dest
    mapLinear x y := lift (t y) (t x)
    map_degree h := lift_degree _ _ h
    map_id _ := lift_id _
    map_comp _ _ _ _ _ := (lift_comp ..).symm
    map_d _ _ a := differential_lift _ _ a (c _) (c _)
  }
  have cu (i) :
      D.objD (generatorImage S i).dest = lift (generatorImage S i) (generatorImage S i)
        (C.objD (C.generator i)) := by
    rw [(C.concentrated _).objD, map_zero]
    exact (S.concentrated_obj i).objD
  let r (i) : ShiftedIso 0 (U (C.generator i)) (S.obj i) := {
    i := lift (t (C.generator i)) (generatorImage S i) (id _)
    p := lift (generatorImage S i) (t (C.generator i)) (id _)
    closed_i := ⟨lift_degree _ _ (Homogeneous.id _), by rw [differential_lift _ _ _ (cu i) (c _), differential_id, map_zero]⟩
    closed_p := ⟨(lift_degree _ _ (Homogeneous.id _)).retag (by simp),
      by rw [differential_lift _ _ _ (c _) (cu i),differential_id,map_zero]⟩
    left_inv := by rw [lift_comp,id_comp,lift_id]
    right_inv := by rw [lift_comp,id_comp,lift_id]
  }
  refine ⟨U, r, fun i => (S.concentrated_obj i).agree (q := 0) (r i), ?_⟩
  intro i j a
  rw [←generatorImage_eq S a]
  change lift _ _ _ ◆ lift _ _ _ = lift _ _ _ ◆ _
  rw [lift_comp, lift_comp, comp_id, id_comp]

end GeneratorFunctor

def GradedSum.ofIso {t : C} (b : GradedSum x y z w) {i' : hom z t} {p' : hom t z}
    (ci' : Homogeneous 0 i') (cp' : Homogeneous 0 p')
    (sub : p' ◆ i' = id z) (all : i' ◆ p' = id t) :
    GradedSum x y t w where
  i := i' ◆ b.i
  j := i' ◆ b.j
  p := b.p ◆ p'
  q := b.q ◆ p'
  deg_i := (ci'.comp b.deg_i).retag (by abel)
  deg_j := (ci'.comp b.deg_j).retag (by abel)
  deg_p := (b.deg_p.comp cp').retag (by abel)
  deg_q := (b.deg_q.comp cp').retag (by abel)
  pi := by simp [more% sub,b.pi]
  qj := by simp [more% sub,b.qj]
  qi := by simp [more% sub,b.qi]
  pj := by simp [more% sub,b.pj]
  span := by
    simp only [comp_assoc]
    rw [←comp_add, more% b.span]
    exact all

private lemma exists_coneData {f : hom x y} (h : ClosedHom 0 f)
    (b : GradedSum y x z (-homShift)) (di : differential b.i = 0) (dj : differential b.j =
        b.i ◆ f) :
    Nonempty (ConeData f z) := by
  have ap := congrArg differential b.pi
  have bp := congrArg differential b.pj
  have aq := congrArg differential b.qi
  have bq := congrArg differential b.qj
  simp [differential_comp b.deg_p, differential_comp b.deg_q, di, dj, more% b.qi,
      more% b.pi] at ap bp aq bq
  refine ⟨⟨b, h, di, dj, b.hom_ext (by simp [aq]) (by simp [bq]),
    b.hom_ext (by simp [ap,b.qi]) ?_⟩⟩
  rw [neg_comp, comp_assoc, b.qj, comp_id]
  exact eq_neg_of_add_eq_zero_left bp

lemma BasedCompletion.cone (C : BasedCompletion A) {x y : C} {f : hom x y} (h : ClosedHom 0 f) :
    ∃ z, Nonempty (ConeData f z) := by
  obtain ⟨u, ⟨b⟩⟩ := C.gradedSum y x (-homShift)
  have cf : C.objD y ◆ f = f ◆ C.objD x := by
    have e := C.commutator h.homogeneous
    rw [h.closed, paritySign_zero, one_smul] at e
    exact sub_eq_zero.mp e.symm
  let v := b.i ◆ f - b.j ◆ C.objD x
  let d := b.i ◆ C.objD y ◆ b.p + v ◆ b.q
  have cv : Homogeneous 0 v := ((b.deg_i.comp h.homogeneous).retag (by abel)).sub
    ((b.deg_j.comp (C.degree_objD x)).retag (by abel))
  have cd : Homogeneous homShift d :=
    ((b.deg_i.comp ((C.degree_objD y).comp b.deg_p)).retag (by abel)).add
    ((cv.comp b.deg_q).retag (by abel))
  have di : d ◆ b.i = b.i ◆ C.objD y := by simp [d,b.pi,b.qi]
  have dj : d ◆ b.j = v := by simp [d,b.pj,b.qj]
  have dv : d ◆ v = 0 := by
    unfold v
    rw [comp_sub, more% di, more% dj, cf]
    simp [v, C.objD_sq]
  obtain ⟨z, i, p, ci, cp, s, a, e⟩ := C.changeDifferential cd (b.hom_ext
    (by rw [comp_assoc, di, more% di, C.objD_sq, comp_zero, zero_comp])
    (by rw [comp_assoc,dj,dv,zero_comp]))
  refine ⟨z, exists_coneData h (b.ofIso ci cp s a) ?_ ?_⟩
  · change differential (i ◆ b.i) = _
    rw [C.commutator (ci.comp b.deg_i), more% e, di]
    simp
  · change differential (i ◆ b.j) = (i ◆ b.i) ◆ f
    rw [C.commutator (ci.comp b.deg_j), more% e, dj, zero_add, paritySign_neg, paritySign_up]
    simp [v]

lemma scaleDegrees_paritySign_comp (a : hom y z) (b : hom x y) :
    scaleDegrees paritySign (a ◆ b) = scaleDegrees paritySign a ◆ scaleDegrees paritySign b := by
  induction a using hom_induction
  case add => simp [*]
  case piece ha =>
    induction b using hom_induction
    case add => simp [*]
    case piece hb =>
      rw [scaleDegrees_homogeneous _ (ha.comp hb), scaleDegrees_homogeneous _ ha,
          scaleDegrees_homogeneous _ hb, smul_comp, comp_smul,
        smul_smul, paritySign_add]

lemma basedCompletion_cone {F G : DGFunctor C D} {f : F ⇉ₛ G} (h : ClosedHom 0 f) :
    ∃ Z : DGFunctor C D, Nonempty (ConeData f (asFunctorObj Z)) := by
  choose z t' using fun x => D.cone (h.app x)
  let t (x) := (t' x).some
  let l {x y : C} : hom x y →ₗ[ℂ] hom (z x) (z y) := {
    toFun a := (t y).i ◆ G.map a ◆ (t x).p +
               (t y).j ◆ F.map (scaleDegrees paritySign a) ◆ (t x).q
    map_add' := by intros; simp; abel
    map_smul' := by intros; simp [smul_add]
  }
  have li {x y} (a : hom x y) :
      l a ◆ (t x).i = (t y).i ◆ G.map a := by simp [l,(t x).pi,(t x).qi]
  have lj {x y} (a : hom x y) :
      l a ◆ (t x).j = (t y).j ◆ F.map (scaleDegrees paritySign a) := by simp [l,(t x).pj,(t x).qj]
  have lc {x y w} {a : hom x y} (ha : Homogeneous w a) : Homogeneous w (l a) := by
    have hy : Homogeneous w (scaleDegrees paritySign a) := by rw [scaleDegrees_homogeneous _ ha]; exact ha.smul _
    exact (((t y).deg_i.comp ((ha.map G).comp (t x).deg_p)).retag (by abel)).add
      (((t y).deg_j.comp ((hy.map F).comp (t x).deg_q)).retag (by abel))
  have ld {x y} (a : hom x y) : differential (l a) = l (differential a) := by
    induction a using hom_induction
    case add => simp [*]
    case piece w u ha =>
      apply (t x).toGradedSum.hom_ext
      · rw [li, ←(t x).inclusion_closed.open_right (lc ha), li, (t y).inclusion_closed.open_left,
            differential_map]
      · have e := congrArg differential (lj u)
        rw [scaleDegrees_homogeneous _ ha, fmap_smul, comp_smul, differential_comp (lc ha),
            (t x).dj, more% (li u),
          differential_smul, differential_comp (t y).deg_j, (t y).dj, differential_map, comp_assoc,
          h.homogeneous.comm ha, koszulSign_zero, one_smul, paritySign_neg, paritySign_up] at e
        rw [lj, scaleDegrees_homogeneous _ ha.differential, fmap_smul, comp_smul, paritySign_add,
            paritySign_up]
        apply add_right_cancel (e.trans ?_)
        rw [add_comm _ (paritySign w • ((t y).i ◆ _)), smul_add, smul_smul]
  let Z : DGFunctor C D := {
    obj := z
    mapLinear _ _ := l
    map_degree := lc
    map_d _ _ := ld
    map_id x := (t x).toGradedSum.hom_ext
      (by rw [li, map_id, comp_id, id_comp])
      (by rw [lj, scaleDegrees_homogeneous _ (Homogeneous.id _), paritySign_zero, one_smul, map_id, comp_id, id_comp])
    map_comp x y u a b := (t x).toGradedSum.hom_ext
      (by rw [comp_assoc, li, li, map_comp, more% (li a)])
      (by rw [comp_assoc, lj, lj, scaleDegrees_paritySign_comp, map_comp, more% (lj a)])
  }
  exact ⟨Z, ⟨{
    i := fun x => (t x).i
    p := fun x => (t x).p
    j := fun x => (t x).j
    q := fun x => (t x).q
    deg_i := ⟨fun x => (t x).deg_i, fun {_ _ _ a} _ =>
      by rw [koszulSign_zero,one_smul]; exact (li a).symm⟩
    deg_j := ⟨fun x => (t x).deg_j, fun {x y w a} ha => by
      change _ = koszulSign _ w • (l a ◆ (t x).j)
      rw [lj, scaleDegrees_homogeneous _ ha, fmap_smul, comp_smul, koszulSign_neg, koszulSign_up, smul_smul, paritySign_sq, one_smul]⟩
    deg_p := ⟨fun x => (t x).deg_p, fun {x y w a} _ => by
      change (t y).p ◆ l a = _
      rw [koszulSign_zero, one_smul]
      simp [l, more% (t y).pi, more% (t y).pj]⟩
    deg_q := ⟨fun x => (t x).deg_q, fun {x y w a} ha => by
      change (t y).q ◆ l a = _
      rw [neg_neg, koszulSign_up]
      simp [l, more% (t y).qi, more% (t y).qj, scaleDegrees_homogeneous _ ha]⟩
    sf := h
    pi := funext fun x => (t x).pi
    qj := funext fun x => (t x).qj
    qi := funext fun x => (t x).qi
    pj := funext fun x => (t x).pj
    span := funext fun x => (t x).span
    di := funext fun x => (t x).di
    dj := funext fun x => (t x).dj
    dp := funext fun x => (t x).dp
    dq := funext fun x => (t x).dq
  }⟩⟩

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Static adjoints by vertex tests. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

open Function

section
variable {C : DGCategory} {x y z : C}

def Invertible (a : hom x y) := ∃ b : hom y x, b ◆ a = id x ∧ a ◆ b = id y

lemma ShiftedIso.two_i {w} (r : ShiftedIso w x y) : Invertible r.i := ⟨_, r.left_inv, r.right_inv⟩

lemma ShiftedIso.two_p {w} (r : ShiftedIso w x y) : Invertible r.p := ⟨_, r.right_inv, r.left_inv⟩

namespace Invertible

lemma map {a : hom x y} (h : Invertible a) {D : DGCategory} (F : DGFunctor C D) :
    Invertible (F.map a) := by
  obtain ⟨b, s, t⟩ := h
  exact ⟨F.map b, by rw [←map_comp, s, map_id], by rw [←map_comp, t, map_id]⟩

lemma comp {a : hom y z} {b : hom x y} (ha : Invertible a) (hb : Invertible b) :
    Invertible (a ◆ b) := by
  obtain ⟨c, s, t⟩ := ha
  obtain ⟨d, p, q⟩ := hb
  exact ⟨d ◆ c, by rw [comp_assoc, more% s, p], by rw [comp_assoc, more% q, t]⟩

lemma post {a : hom x y} (h : Invertible a) (z : C) :
    Bijective (fun b : hom z x => a ◆ b) := by
  obtain ⟨c, s, t⟩ := h
  exact ⟨fun v u e => by change a ◆ v = a ◆ u at e; rw [←id_comp v,←s,comp_assoc,e,more% s],
    fun b => ⟨c ◆ b, more% t b⟩⟩

lemma pre {a : hom x y} (h : Invertible a) (z : C) :
    Bijective (fun b : hom y z => b ◆ a) := by
  obtain ⟨c, s, t⟩ := h
  refine ⟨?_, fun b => ⟨b ◆ c, by simp [s]⟩⟩
  intro u v e
  change u ◆ a = v ◆ a at e
  rw [←comp_id u, ←t, more% e, t, comp_id]

end Invertible
end

variable {I J : Type} {A : PositiveCategory I} {B : PositiveCategory J} {C : BasedCompletion A}
  {D : BasedCompletion B}
variable {x z : C} {y : D} {w : Degree} {U : DGFunctor C D} {R : DGFunctor D C}

lemma Invertible.homogeneous_inv {a : hom x z} (h : Invertible a) {p : hom z x} (s : a ◆ p = id z)
    (ca : Homogeneous w a) : Homogeneous (-w) p :=
  reflectsDegree_of_injective (h.post z).1 (comp_add _) (fun c => ca.comp c)
    (by rw [s]; exact (Homogeneous.id _).retag (by abel))

lemma Invertible.inv {a : hom x z} (h : Invertible a) (ca : ClosedHom w a) :
    ∃ r : ShiftedIso w z x, r.i = a := by
  obtain ⟨p, s, t⟩ := _root_.id h
  have cp := h.homogeneous_inv t ca.homogeneous
  have d : differential p = 0 :=
    (h.pre _).1 (by beta_reduce; rw [←ca.open_right cp, s, differential_id, zero_comp])
  exact ⟨⟨a, p, ca, ⟨cp, d⟩, s, t⟩, rfl⟩

lemma vertex_shiftedNatIso {G : DGFunctor C D} {m : U ⇉ₛ G} {q : ℤ}
    (hu : PreservesConcentration U) (hg : PreservesConcentration G) (h : Homogeneous (intShift q) m)
    (hit : ∀ i, Invertible (app m (C.generator i))) :
    ∃ r : ShiftedNatIso (intShift q) G U, r.i = m := by
  choose a l r using fun i => hit i
  obtain ⟨p, hp, e⟩ := install (q := -q) (F := G) (G := U) a
    (fun i => ((hit i).homogeneous_inv (r i) (h.app _)).retag (by ext <;> simp))
    (by
      intro i j b
      apply ((hit j).post _).1
      beta_reduce
      rw [more% r, more% (h.natQ b), r, comp_id])
  refine ⟨⟨m, p, h.closedHom hu hg, (hp.closedHom hg hu).retag (by ext <;> simp),
    ((hp.comp h).retag ?_).trans_ext (Homogeneous.id _) ?_,
    ((h.comp hp).retag ?_).trans_ext (Homogeneous.id _) ?_⟩, rfl⟩
  · ext <;> simp
  · intro i
    change app p _ ◆ _ = _
    rw [e, l]; rfl
  · ext <;> simp
  · intro i
    change app m _ ◆ app p _ = _
    rw [e, r]; rfl

def Universal (U : DGFunctor C D) {x : C} {y : D} (f : hom (U x) y) :=
  ∀ z : C, Bijective (fun a : hom z x => f ◆ U.map a)

namespace Universal
variable {f : hom (U x) y}

lemma post_injective (r : Universal U f) {a b : hom z x} (e : f ◆ U.map a = f ◆ U.map b) :
    a = b := (r z).1 e

lemma lift (r : Universal U f) (g : hom (U z) y) :
    ∃ a : hom z x, f ◆ U.map a = g := (r z).2 g

lemma homogeneous (r : Universal U f) (h : Homogeneous w f) {a : hom z x} {v}
    (t : Homogeneous (w+v) (f ◆ U.map a)) : Homogeneous v a :=
  reflectsDegree_of_injective (r z).1 (by simp) (fun c => h.comp (c.map U)) t

lemma of_vertex
    (h : ∀ i, Bijective (fun a : hom (C.generator i) x => f ◆ U.map a)) :
    Universal U f := by
  intro u
  let t := (C.presentation u).decomposition
  constructor
  · intro a b e
    beta_reduce at e
    apply t.hom_ext
    intro k
    apply (h _).1
    beta_reduce
    rw [map_comp, map_comp, more% e]
  intro b
  choose g hg using fun k => (h _).2 (b ◆ U.map (t.i k))
  beta_reduce at hg
  refine ⟨∑ k, g k ◆ t.p k, ?_⟩
  beta_reduce
  simp only [fmap_sum, map_comp, comp_sum, more% hg]
  rw [←comp_sum]
  change b ◆ (∑ k, (t.map U).i k ◆ (t.map U).p k) = _
  rw [(t.map U).span, comp_id]

lemma change (h : Universal U f) {a : hom z x} :
    Universal U (f ◆ U.map a) ↔ Invertible a := by
  constructor
  · intro r
    obtain ⟨b, e⟩ := r.lift f
    have s :=
      h.post_injective (a := a ◆ b) (b := id _) (by rw [map_comp, map_id, comp_id, ←comp_assoc, e])
    exact ⟨b, r.post_injective (by rw [map_comp, map_id, comp_id, comp_assoc, more% e]), s⟩
  intro ha u
  have e : (fun b : hom u z => (f ◆ U.map a) ◆ U.map b) =
      (fun t => f ◆ U.map t) ∘ (fun b => a ◆ b) := by
    ext; rw [comp_assoc, comp_apply, map_comp]
  rw [e]
  exact (h u).comp (ha.post u)

lemma post (h : Universal U f) {y' : D} {b : hom y y'} (hb : Invertible b) :
    Universal U (b ◆ f) := by
  intro z
  simp only [comp_assoc]
  exact (hb.post _).comp (h z)

end Universal

def counitApp (e : U ◇ R ⇉ₛ idFunctor D) (y : D) : hom (U (R y)) y := app e y

lemma counitApp_natural {e : U ◇ R ⇉ₛ idFunctor D} {q} (h : Homogeneous (intShift q) e)
    {y y' : D} (a : hom y y') :
    counitApp e y' ◆ U.map (R.map a) = a ◆ counitApp e y := h.natQ a

lemma all_universal {e : U ◇ R ⇉ₛ idFunctor D} {q} (h : Homogeneous (intShift q) e)
    (r : ∀ i, Universal U (counitApp e (D.generator i)))
    (y : D) : Universal U (counitApp e y) := by
  intro u
  let t := (D.presentation y).decomposition
  constructor
  · intro a b eq
    beta_reduce at eq
    apply (t.map R).ext_hom
    intro k
    change R.map (t.p k) ◆ _ = R.map (t.p k) ◆ _
    apply (r _).post_injective
    rw [map_comp, map_comp, more% (counitApp_natural h (t.p k)),
        more% (counitApp_natural h (t.p k)), eq]
  intro b
  choose g hg using fun k => (r _).lift (t.p k ◆ b)
  refine ⟨∑ k, R.map (t.i k) ◆ g k, ?_⟩
  beta_reduce
  rw [fmap_sum, comp_sum]
  refine Eq.trans ?_ (t.openL b)
  exact Finset.sum_congr rfl fun _ _ => by rw [map_comp,more% (counitApp_natural h (t.i _)),hg]

lemma pair_universal {q} (hu : PreservesConcentration U) (hr : PreservesConcentration R)
    {e : U ◇ R ⇉ₛ idFunctor D} (h : Homogeneous (intShift (-q)) e)
    (rv : ∀ i, Universal U (counitApp e (D.generator i))) :
    ∃ P : ShiftedAdjunction U R q, P.counit = e := by
  have r := all_universal h rv
  choose a ha using fun x => (r (U x)).lift (id (U x))
  let m : idFunctor C ⇉ₛ R ◇ U := a
  have cm : Homogeneous (intShift q) m := by
    constructor
    · intro x
      exact (r (U x)).homogeneous (h.app (U x)) (a := a x)
        (by rw [ha]; exact (Homogeneous.id _).retag (by ext <;> simp))
    intro x z w f _
    rw [koszulSign_qp, one_smul]
    change a z ◆ f = R.map (U.map f) ◆ a x
    apply (r _).post_injective
    rw [map_comp, map_comp, more% (counitApp_natural h (U.map f)), more% ha, ha, comp_id]
  exact ⟨{
    unit := m
    counit := e
    unit_closed := cm.closedHom (PreservesConcentration.idFunctor _) (hr.compFunctor hu)
    counit_closed := h.closedHom (hu.compFunctor hr) (PreservesConcentration.idFunctor _)
    cup_triangle := funext ha
    cap_triangle := funext fun y => (r y).post_injective (a := R.map (counitApp e y) ◆ a _)
      (b := id _) (by rw [map_comp, more% (counitApp_natural h (counitApp e y)), ha, map_id])
  }, rfl⟩

lemma exists_rightAdjoint (hu : PreservesConcentration U)
    (rep : ∀ i : J, ∃ (x : C) (f : hom (U x) (D.generator i)),
      Concentrated x ∧ Homogeneous 0 f ∧ Universal U f) :
    ∃ R : DGFunctor D C, PreservesConcentration R ∧ Nonempty (ShiftedAdjunction U R 0) := by
  choose v f s c r using rep
  choose g hg using fun {i j} (b : hom (D.generator i) (D.generator j)) =>
    (r j).lift (b ◆ f i)
  let S : GeneratorFunctor D C := {
    obj := v
    concentrated_obj := s
    mapLinear := {
      toFun := g
      map_add' _ _ := (r _).post_injective (by simp [hg])
      map_smul' _ _ := (r _).post_injective (by simp [hg])
    }
    map_degree {i j w a} h := (r j).homogeneous (c j) (a := g a)
      (by rw [hg]; exact (h.comp (c i)).retag (by abel))
    map_id i := (r i).post_injective (a := g (id _)) (by simp [hg])
    map_comp {i j k} a b := (r k).post_injective (a := g (a ◆ b)) (b := g a ◆ g b)
      (by rw [hg, map_comp, more% hg, hg, comp_assoc])
  }
  obtain ⟨R, d', sR, hd⟩ := S.extend
  let d : ∀ i, ShiftedIso 0 (R (D.generator i)) (v i) := d'
  have t {i j} (b : hom (D.generator i) (D.generator j)) :
      (d j).p ◆ R.map b = g b ◆ (d i).p := by
    have hd' : R.map b ◆ (d i).i = (d j).i ◆ g b := hd b
    apply ((d i).two_i.pre _).1
    beta_reduce
    rw [comp_assoc, comp_assoc, (d i).left_inv, comp_id, hd', more% (d j).left_inv]
  obtain ⟨e, h, eq⟩ := install (q := -0) (F := U ◇ R) (G := idFunctor D)
    (fun i => f i ◆ U.map (d i).p)
    (fun i => ((c i).comp ((d i).closed_p.homogeneous.map U)).retag (by decide))
    (fun {i j} b => by
      change _ ◆ U.map (R.map b) = b ◆ _
      rw [comp_assoc, ←map_comp, t, map_comp, more% hg])
  obtain ⟨P, _⟩ := pair_universal hu sR h (fun i => by
    rw [counitApp, eq]
    exact (r i).change.mpr (d i).two_p)
  exact ⟨R, sR, ⟨P⟩⟩

namespace ShiftedAdjunction

variable {q : ℤ} (P : ShiftedAdjunction U R q)

def ε (y : D) : hom (U (R y)) y := counitApp P.counit y

def η (x : C) : hom x (R (U x)) := app P.unit x

lemma unitApp_closed (x : C) : ClosedHom (intShift q) (P.η x) := P.unit_closed.app x

lemma counitApp_closed (y : D) : ClosedHom (intShift (-q)) (P.ε y) := P.counit_closed.app y

lemma zig (x : C) : P.ε (U x) ◆ U.map (P.η x) = id _ := congrFun P.cup_triangle x

lemma zag (y : D) : R.map (P.ε y) ◆ P.η (R y) = id _ := congrFun P.cap_triangle y

lemma incoming (a : hom x z) : P.η z ◆ a = R.map (U.map a) ◆ P.η x :=
  P.unit_closed.homogeneous.natQ a

lemma outgoing {y' : D} (b : hom y y') :
    P.ε y' ◆ U.map (R.map b) = b ◆ P.ε y :=
  P.counit_closed.homogeneous.natQ b

def mate (g : hom (U x) y) : hom x (R y) :=
  R.map g ◆ P.η x

lemma unmate (g : hom (U x) y) : P.ε y ◆ U.map (P.mate g) = g := by
  rw [mate, map_comp, more% (P.outgoing g), P.zig, comp_id]

lemma match_eq (a : hom x (R y)) : P.mate (P.ε y ◆ U.map a) = a := by
  rw [mate, map_comp, comp_assoc, ←P.incoming, more% P.zag]

lemma universal (y : D) : Universal U (P.ε y) :=
  fun _ => ⟨post_counit_bijective, fun g => ⟨_, P.unmate g⟩⟩
  where
  post_counit_bijective {x : C} : Injective (fun a : hom x (R y) => P.ε y ◆ U.map a) := by
    intro a b h
    beta_reduce at h
    rw [←P.match_eq a, h, P.match_eq]

lemma mate_homogeneous {g : hom (U x) y} (c : Homogeneous w g) :
    Homogeneous (w+intShift q) (P.mate g) := (c.map R).comp (P.unitApp_closed x).homogeneous

lemma mate_closedHom {g : hom (U x) y} (c : ClosedHom w g) :
    ClosedHom (w+intShift q) (P.mate g) := (c.map R).comp (P.unitApp_closed x)

lemma mate_iff {g : hom (U x) y} : Universal U g ↔ Invertible (P.mate g) := by
  simpa only [P.unmate] using (P.universal y).change (a := P.mate g)

end ShiftedAdjunction

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
