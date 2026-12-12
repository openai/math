import OAI.CategoryTheory.BigradedDG.HochschildTrace.CupCapTwists

/-!
Central dots and pointed endofunctors on complexes. Compatible isomorphisms of successive factors
give an isomorphism of their composites.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

variable {C : DGCategory} {x y z : C} {w : Degree}
variable {D : DGCategory} {E : DGCategory}

def ScalarEnd (x : C) :=
  ∀ {q : Degree}, q.2 ≤ 0 → ∀ {a : hom x x}, Homogeneous q a →
    ∃ c : ℂ, (q ≠ 0 → c = 0) ∧ a = c • id x

lemma ScalarEnd.agree (hx : ScalarEnd x) (r : ShiftedIso w y x) : ScalarEnd y := by
  intro q e a ca
  obtain ⟨c, hc, eq⟩ := hx e
    ((r.closed_p.homogeneous.comp (ca.comp r.closed_i.homogeneous)).retag (by abel))
  refine ⟨c, hc, ?_⟩
  calc a
    _ = r.i ◆ (r.p ◆ a ◆ r.i) ◆ r.p := by
      simp only [comp_assoc, r.right_inv, more% r.right_inv, comp_id]
    _ = _ := by simp [eq,r.right_inv]

lemma ScalarEnd.low (hx : ScalarEnd x)
    (b : GradedSum x x y (intShift 2))
    {q : Degree} (e : q.2 ≤ 0) {f : hom x y} (ca : Homogeneous q f) :
    ∃ c : ℂ, (q ≠ 0 → c = 0) ∧ f = c • b.i := by
  obtain ⟨c, hc, p⟩ := hx e ((b.deg_p.comp ca).retag (by abel))
  have h : (-(intShift 2)+q).2 < 0 := by simpa using show -2+q.2 < 0 by omega
  obtain ⟨d, hd, t⟩ := hx h.le (b.deg_q.comp ca)
  have ne : -(intShift 2) + q ≠ 0 := by intro e; rw [e] at h; exact absurd h (lt_irrefl _)
  refine ⟨c, hc, ?_⟩
  rw [←id_comp f, ←b.span]
  simp [p, t, hd ne]

abbrev ScalarNatEnd (F : DGFunctor E C) := ScalarEnd (asFunctorObj F)

lemma ScalarEnd.whiskerTarget_cup {F : DGFunctor E C} (h : ScalarNatEnd F) (K : TwistData C D) :
    ScalarNatEnd (K.cup ◇ F) := by
  intro q e a ca
  obtain ⟨c, hc, eq⟩ := h.low (K.loop.toGradedSum.map (precompose F)) e
    ((K.cupAdj.homogeneous_mateTrans (V := F) (W := K.cup ◇ F) ca).retag (by change q + 0 = _; abel))
  have eq' : K.cupAdj.mateTrans (V := F) (W := K.cup ◇ F) a = c • (K.cupAdj.unit ⋘ₛ F) := by
    rw [K.unit_eq_inclusion]
    exact eq

  refine ⟨c, hc, ?_⟩
  rw [← K.cupAdj.unmateTrans_mateTrans (V := F) (W := K.cup ◇ F) ca, eq',
      ShiftedAdjunction.unmateTrans, whiskerTarget_smul, comp_smul]
  congr 1
  change (K.cupAdj.counit ⋘ₛ K.cup) ⋘ₛ F ◆ (K.cup ⋙ₛ K.cupAdj.unit) ⋘ₛ F = _
  rw [←whiskerSource_comp, K.cupAdj.cup_triangle]
  exact rfl

lemma ScalarEnd.in_cap {F : DGFunctor C E} (h : ScalarNatEnd F) (K : TwistData C D) :
    ScalarNatEnd (F ◇ K.cap) := by
  intro q e a ca
  let v : F ⇉ₛ (F ◇ K.cap) ◇ K.cup :=
    a ⋘ₛ K.cup ◆ F ⋙ₛ K.cupAdj.unit
  have cv : Homogeneous q v :=
    ((ca.whiskerSource K.cup).comp (K.cupAdj.unit_closed.homogeneous.whiskerTarget F)).retag (by change q + 0 = _; abel)
  obtain ⟨c, hc, eq⟩ := h.low (K.loop.toGradedSum.map (postcompose F)) e cv

  have eq' : v = c • (F ⋙ₛ K.cupAdj.unit) := by rw [K.unit_eq_inclusion]; exact eq
  refine ⟨c, hc, ?_⟩
  let z := (F ◇ K.cap) ⋙ₛ K.cupAdj.counit
  have can : z ◆ (F ⋙ₛ K.cupAdj.unit) ⋘ₛ K.cap = idTrans (F ◇ K.cap) := by
    change F ⋙ₛ (K.cap ⋙ₛ K.cupAdj.counit) ◆ F ⋙ₛ K.cupAdj.unit ⋘ₛ K.cap = _
    rw [←whiskerTarget_comp, K.cupAdj.cap_triangle]
    exact whiskerTarget_id ..
  have sw : z ◆ a ⋘ₛ K.cup ⋘ₛ K.cap = a ◆ z :=
    (ca.interchange' K.cupAdj.counit_closed.homogeneous).symm
  have back : z ◆ v ⋘ₛ K.cap = a := by
    unfold v
    rw [whiskerSource_comp, more% sw, can]
    exact comp_id _
  rw [←back, eq', whiskerSource_smul, comp_smul, can]

lemma ScalarEnd.counit_unique {F : DGFunctor E D} (K : TwistData C D)
    (h : ScalarNatEnd (K.cap ◇ F))
    {q : Degree} (e : q.2 ≤ 0) {g : K.cup ◇ K.cap ◇ F ⇉ₛ K.cup ◇ K.cap ◇ F}
    (c : Homogeneous q g) (tap : K.cupAdj.counit ⋘ₛ F ◆ g = 0) : g = 0 := by
  obtain ⟨k, _, rfl⟩ := h.whiskerTarget_cup K e c
  rw [comp_smul, comp_id] at tap
  have eq : k • idTrans (K.cap ◇ F) = 0 := by
    have keep : K.cap ⋙ₛ (K.cupAdj.counit ⋘ₛ F) ◆ K.cupAdj.unit ⋘ₛ (K.cap ◇ F) =
        idTrans (K.cap ◇ F) := by
      change (K.cap ⋙ₛ K.cupAdj.counit) ⋘ₛ F ◆ K.cupAdj.unit ⋘ₛ K.cap ⋘ₛ F = _
      rw [←whiskerSource_comp, K.cupAdj.cap_triangle]
      exact rfl
    rw [←keep, ←smul_comp, ←whiskerTarget_smul, tap, whiskerTarget_zero, zero_comp]
  rw [←whiskerTarget_id, ←whiskerTarget_smul]
  change K.cup ⋙ₛ (k • idTrans (K.cap ◇ F)) = _
  rw [eq, whiskerTarget_zero]

lemma ScalarEnd.fibre_zero {F : DGFunctor E D} (K : TwistData C D) (h : ScalarNatEnd (K.cap ◇ F))
    (e : w.2 ≤ 0) (hw : w ≠ 0) {a : K.cup ◇ (K.cap ◇ F) ⇉ₛ F}
    (c : Homogeneous w a) : a = 0 := by
  obtain ⟨k, hk, v⟩ := h e ((K.cupAdj.homogeneous_mateTrans (V := K.cap ◇ F) (W := F) c).retag
    (by change w+0 = _; abel))
  rw [← K.cupAdj.unmateTrans_mateTrans (V := K.cap ◇ F) (W := F) c, v, hk hw, zero_smul]
  simp [ShiftedAdjunction.unmateTrans]

lemma ConeData.j_detect {t : C} {f : hom x y} (b : ConeData f z)
    {a : hom t z} (ha : ClosedHom w a)
    (cold : ∀ g : hom t y, Homogeneous w g → g = 0)
    (small : ∀ g : hom t x, Homogeneous (homShift+w) g → f ◆ g = 0 → g = 0) : a = 0 := by
  have pa := cold _ ((b.deg_p.comp ha.homogeneous).retag (by abel))
  have e := congrArg differential pa
  rw [ha.open_right b.deg_p, b.dp, neg_comp, comp_assoc, differential_zero, neg_eq_zero] at e
  have q := small _ ((b.deg_q.comp ha.homogeneous).retag (by abel)) e
  exact b.toGradedSum.ext_hom (by rw [pa, comp_zero]) (by rw [q, comp_zero])

lemma ScalarEnd.twist_detectsEnd {F : DGFunctor E D} (K : TwistData C D)
    (h : ScalarNatEnd (K.cap ◇ F)) {q : ℤ} (e : q ≤ 0)
    {a : K.twist ◇ F ⇉ₛ K.twist ◇ F}
    (c : ClosedHom (intShift q) a) (van : a ◆ K.entrance ⋘ₛ F = 0) : a = 0 := by
  let b := K.cone.map (precompose F)
  have aj : ClosedHom (intShift q + -homShift) (a ◆ b.j) := by
    refine ⟨c.homogeneous.comp b.deg_j, ?_⟩
    rw [differential_comp c.homogeneous, c.closed, b.dj, ←comp_assoc]
    rw [show a ◆ b.i = 0 from van]
    simp

  have eq : (intShift q + -homShift).2 ≤ 0 := by simpa
  have neq : intShift q + -homShift ≠ 0 := by intro z; exact absurd (congrArg Prod.fst z) (by simp)
  refine b.toGradedSum.hom_ext ?_ ?_
  · rw [zero_comp]; exact van
  · rw [zero_comp]
    exact b.j_detect aj
      (fun _ => h.fibre_zero K eq neq)
      (fun _ => h.counit_unique K (show (homShift+(intShift q + -homShift)).2 ≤ 0 by simpa))

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {C D E : DGCategory}

lemma idTrans_closed (U : DGFunctor C D) : ClosedHom 0 (idTrans U) := ClosedHom.id _

def ShiftedIso.symmZero {x y : C} (r : ShiftedIso 0 x y) : ShiftedIso 0 y x :=
  r.symm.reTag (by abel)

def ShiftedIso.transZero {x y z : C} (r : ShiftedIso 0 x y) (s : ShiftedIso 0 y z) :
    ShiftedIso 0 x z :=
  (r.trans s).reTag (by abel)

def IsClosedIso {x y : C} (a : hom y x) := ∃ r : ShiftedIso 0 x y, r.i = a

lemma IsClosedIso.id (x : C) : IsClosedIso (id x) := ⟨ShiftedIso.refl x, rfl⟩

lemma IsClosedIso.comp {x y z : C} {a : hom y x} {b : hom z y}
    (ha : IsClosedIso a) (hb : IsClosedIso b) : IsClosedIso (a ◆ b) := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, rfl⟩ := hb
  exact ⟨r.transZero s, rfl⟩

lemma IsClosedIso.whiskerTarget {U V : DGFunctor C D} {a : U ⇉ₛ V} (h : IsClosedIso a)
    (F : DGFunctor D E) :
    IsClosedIso (F ⋙ₛ a) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.postcompose F, rfl⟩

lemma IsClosedIso.whiskerSource {U V : DGFunctor C D} {a : U ⇉ₛ V} (h : IsClosedIso a)
    (F : DGFunctor E C) :
    IsClosedIso (a ⋘ₛ F) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r.precompose F, rfl⟩

lemma IsClosedIso.closedHom {x y : C} {a : hom y x} (h : IsClosedIso a) : ClosedHom 0 a := by
  obtain ⟨r, rfl⟩ := h
  exact r.closed_i

structure PointedEndofunctor (C : DGCategory) where
  functor : DGFunctor C C
  unit : idFunctor C ⇉ₛ functor
  closed_unit : ClosedHom 0 unit

abbrev TwistData.pointedEndofunctor (K : TwistData C D) : PointedEndofunctor D :=
  ⟨K.twist, K.entrance, K.entrance_closed⟩

namespace PointedEndofunctor
variable {U V : DGFunctor C D}

def DetectsEnd (B : PointedEndofunctor D) (V : DGFunctor C D) :=
  ∀ {q : ℤ}, q ≤ 0 → ∀ {a : B.functor ◇ V ⇉ₛ B.functor ◇ V},
    ClosedHom (intShift q) a → a ◆ B.unit ⋘ₛ V = 0 → a = 0

lemma detectsEnd (K : TwistData E D) (h : ScalarNatEnd (K.cap ◇ V)) :
    DetectsEnd K.pointedEndofunctor V :=
  fun l _ c => ScalarEnd.twist_detectsEnd K h l c

def Intertwines (A : PointedEndofunctor C) (B : PointedEndofunctor D)
    (a : U ◇ A.functor ⇉ₛ B.functor ◇ U) :=
  IsClosedIso a ∧ a ◆ U ⋙ₛ A.unit = B.unit ⋘ₛ U

lemma Intertwines.idFunctor (A : PointedEndofunctor C) :
    Intertwines (U := idFunctor C) A A (idTrans A.functor) :=
  ⟨IsClosedIso.id _, id_comp A.unit⟩

variable {A : PointedEndofunctor C} {B : PointedEndofunctor D}
variable {a : U ◇ A.functor ⇉ₛ B.functor ◇ U} {b : V ◇ A.functor ⇉ₛ B.functor ◇ V}

lemma Intertwines.compFunctor {F : PointedEndofunctor E} {W : DGFunctor D E}
    {d : W ◇ B.functor ⇉ₛ F.functor ◇ W}
    (g : Intertwines B F d) (h : Intertwines A B a) :
    Intertwines (U := W ◇ U) A F (d ⋘ₛ U ◆ W ⋙ₛ a) := by
  refine ⟨(g.1.whiskerSource U).comp (h.1.whiskerTarget W), ?_⟩
  change _ ◆ W ⋙ₛ (U ⋙ₛ A.unit) = _
  rw [comp_assoc, ←whiskerTarget_comp, h.2]
  change _ ◆ (W ⋙ₛ B.unit) ⋘ₛ U = _
  rw [←whiskerSource_comp, g.2]
  rfl

lemma Intertwines.test (g : Intertwines A B b) (k : B.DetectsEnd V)
    {q : ℤ} (l : q ≤ 0) {u v : V ◇ A.functor ⇉ₛ B.functor ◇ V}
    (cu : ClosedHom (intShift q) u) (cv : ClosedHom (intShift q) v)
    (eq : u ◆ V ⋙ₛ A.unit = v ◆ V ⋙ₛ A.unit) : u = v := by
  obtain ⟨⟨r, rfl⟩, e⟩ := g
  have c := k l (((cu.sub cv).comp r.closed_p).retag (by abel))
    (by rw [←e, comp_assoc, more% r.left_inv, sub_comp, eq, sub_self])
  have m := comp_congr_left c r.i
  rwa [comp_assoc, r.left_inv, comp_id, zero_comp, sub_eq_zero] at m

lemma Intertwines.comp_intertwines (g : Intertwines A B b) (h : Intertwines A B a)
    (k : B.DetectsEnd V)
    {v w : Degree} {q : ℤ} (e : w+v = intShift q) (l : q ≤ 0)
    {i : V ⇉ₛ U} {p : U ⇉ₛ V}
    (ci : ClosedHom v i) (cp : ClosedHom w p) :
    B.functor ⋙ₛ p ◆ a ◆ i ⋘ₛ A.functor = B.functor ⋙ₛ (p ◆ i) ◆ b := by
  refine g.test k l (((cp.whiskerTarget B.functor).comp
    (h.1.closedHom.comp (ci.whiskerSource A.functor))).retag (by rw [zero_add,e]))
    ((((cp.comp ci).whiskerTarget B.functor).comp g.1.closedHom).retag (by rw [add_zero, e])) ?_
  have x := ci.homogeneous.swap A.closed_unit.homogeneous
  rw [koszulSign_zero', one_smul] at x
  change _ = U ⋙ₛ A.unit ◆ i at x
  have y : B.unit ⋘ₛ U ◆ i = B.functor ⋙ₛ i ◆ B.unit ⋘ₛ V :=
    B.closed_unit.homogeneous.interchange_zero ci.homogeneous
  erw [comp_assoc, comp_assoc, x, more% h.2, y]
  erw [comp_assoc (B.functor ⋙ₛ (p ◆ i)), g.2, whiskerTarget_comp, comp_assoc]

lemma Intertwines.shiftedIso (g : Intertwines A B b) (h : Intertwines A B a) (k : B.DetectsEnd V)
    {w : Degree} (r : ShiftedNatIso w V U) :
    B.functor ⋙ₛ r.i ◆ a = b ◆ r.i ⋘ₛ A.functor := by
  have c := g.comp_intertwines h k (q := 0) (by change _ = 0; abel) le_rfl r.closed_p r.closed_i
  have e := comp_congr_left c (r.i ⋘ₛ A.functor)
  rwa [comp_assoc, comp_assoc, ←whiskerSource_comp, r.right_inv, r.left_inv, whiskerTarget_id,
      whiskerSource_id,
    comp_id, id_comp] at e

lemma Intertwines.low (g : Intertwines A B b) (h : Intertwines A B a) (k : B.DetectsEnd V)
    (m : DirectSum (asFunctorObj V) (asFunctorObj V) (asFunctorObj U) (intShift 2)) :
    B.functor ⋙ₛ m.i ◆ b = a ◆ m.i ⋘ₛ A.functor := by
  apply (m.toGradedSum.map (postcompose B.functor)).ext_hom
  · change B.functor ⋙ₛ m.p ◆ _ = B.functor ⋙ₛ m.p ◆ _
    rw [g.comp_intertwines h k (q := 0) rfl le_rfl m.inclusion_closed m.sp, whiskerTarget_comp,
        comp_assoc]
  · change B.functor ⋙ₛ m.q ◆ _ = B.functor ⋙ₛ m.q ◆ _
    rw [g.comp_intertwines h k (q := -2) rfl (by decide) m.inclusion_closed m.sq,
        whiskerTarget_comp, comp_assoc]

lemma Intertwines.high (g : Intertwines A B b) (h : Intertwines A B a) (k : B.DetectsEnd V)
    (m : DirectSum (asFunctorObj V) (asFunctorObj V) (asFunctorObj U) (intShift 2)) :
    B.functor ⋙ₛ m.q ◆ a = b ◆ m.q ⋘ₛ A.functor := by
  apply (m.toGradedSum.map (precompose A.functor)).hom_ext
  · change _ ◆ m.i ⋘ₛ A.functor = _ ◆ m.i ⋘ₛ A.functor
    rw [comp_assoc, g.comp_intertwines h k (q := -2) rfl (by decide) m.inclusion_closed m.sq,
      comp_assoc, ←whiskerSource_comp, m.qi, whiskerSource_zero, whiskerTarget_zero, zero_comp, comp_zero]
  · change _ ◆ m.j ⋘ₛ A.functor = _ ◆ m.j ⋘ₛ A.functor
    rw [comp_assoc, g.comp_intertwines h k (q := 0) rfl le_rfl m.sj m.sq,
      comp_assoc, ←whiskerSource_comp, m.qj, whiskerSource_id, whiskerTarget_id, id_comp, comp_id]

end PointedEndofunctor

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Advancing through crossings. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {C D E : DGCategory} {h : ℕ}

abbrev PointedSequence (C : DGCategory) := ℕ → PointedEndofunctor C

namespace PointedSequence

def run (A : PointedSequence C) : ℕ → DGFunctor C C
  | 0 => idFunctor C
  | h+1 => (A h).functor ◇ A.run h

def transition (A : PointedSequence C) (h : ℕ) : run A h ⇉ₛ run A (h+1) :=
  (A h).unit ⋘ₛ run A h

lemma transition_degree (A : PointedSequence C) (h) : ClosedHom 0 (transition A h) :=
  (A h).closed_unit.whiskerSource (run A h)

def DetectsEnd (B : PointedSequence D) (h : ℕ) (U : DGFunctor C D) :=
  ∀ i, i < h → (B i).DetectsEnd U

end PointedSequence

structure SequenceMap (A : PointedSequence C) (B : PointedSequence D) (U : DGFunctor C D) where
  component : ∀ i, U ◇ (A i).functor ⇉ₛ (B i).functor ◇ U

namespace SequenceMap
open PointedSequence
variable {A : PointedSequence C} {B : PointedSequence D} {F : PointedSequence E}
variable {U V : DGFunctor C D} {W : DGFunctor D E}

def identity (A : PointedSequence C) : SequenceMap A A (idFunctor C) where
  component i := idTrans (A i).functor

def compFunctor (d : SequenceMap B F W) (p : SequenceMap A B U) : SequenceMap A F (W ◇ U) where
  component i := d.component i ⋘ₛ U ◆ W ⋙ₛ p.component i

def Compatible (p : SequenceMap A B U) (h : ℕ) :=
  ∀ i, i < h → (A i).Intertwines (B i) (p.component i)

def iterated (p : SequenceMap A B U) : ∀ h, U ◇ run A h ⇉ₛ run B h ◇ U
  | 0 => idTrans U
  | h+1 => (B h).functor ⋙ₛ p.iterated h ◆ p.component h ⋘ₛ run A h

variable {p : SequenceMap A B U} {q : SequenceMap A B V} {d : SequenceMap B F W}

lemma compatible_identity (A : PointedSequence C) (h) : (identity A).Compatible h :=
  fun _ _ => PointedEndofunctor.Intertwines.idFunctor _

lemma Compatible.compFunctor (f : d.Compatible h) (g : p.Compatible h) :
    (d.compFunctor p).Compatible h :=
  fun i l => (f i l).compFunctor (g i l)

lemma Compatible.lower (g : p.Compatible (h+1)) : p.Compatible h :=
  fun i l => g i (by omega)

lemma Compatible.top (g : p.Compatible (h+1)) :
    (A h).Intertwines (B h) (p.component h) := g _ (by omega)

lemma Compatible.isClosedIso (g : p.Compatible h) : IsClosedIso (p.iterated h) := by
  induction h with
  | zero => exact IsClosedIso.id _
  | succ h ih =>
    exact ((ih g.lower).whiskerTarget (B h).functor).comp (g.top.1.whiskerSource (run A h))

lemma Compatible.closedHom (g : p.Compatible h) : ClosedHom 0 (p.iterated h) :=
  g.isClosedIso.closedHom

lemma Compatible.transition (g : p.Compatible (h+1)) :
    p.iterated (h+1) ◆ U ⋙ₛ transition A h = transition B h ⋘ₛ U ◆ p.iterated h := by
  rw [iterated, comp_assoc]
  change _ ◆ _ ◆ (U ⋙ₛ (A h).unit) ⋘ₛ run A h = _
  rw [←whiskerSource_comp, g.top.2]
  exact ((B h).closed_unit.homogeneous.interchange_zero g.lower.closedHom.homogeneous).symm

lemma square {r : U ⇉ₛ V}
    (s : ∀ i, i < h → (B i).functor ⋙ₛ r ◆ p.component i = q.component i ◆ r ⋘ₛ (A i).functor) :
    run B h ⋙ₛ r ◆ p.iterated h = q.iterated h ◆ r ⋘ₛ run A h := by
  induction h with
  | zero => exact (comp_id r).trans (id_comp r).symm
  | succ h ih =>
    rw [iterated, iterated]
    change (B h).functor ⋙ₛ (run B h ⋙ₛ r) ◆ _ = _
    rw [←comp_assoc, ←whiskerTarget_comp, ih (fun i l => s i (by omega)), whiskerTarget_comp,
      comp_assoc, comp_assoc]
    change _ ◆ ((B h).functor ⋙ₛ r) ⋘ₛ run A h ◆ _ = _
    rw [←whiskerSource_comp, s h (by omega), whiskerSource_comp]
    rfl

lemma identity_iterated (A : PointedSequence C) (h) :
    (identity A).iterated h = idTrans (run A h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [iterated, ih]
    change _ ◆ idTrans (A h).functor ⋘ₛ _ = _
    erw [idTrans, idTrans, whiskerSource_id, whiskerTarget_id, comp_id]
    rfl

lemma iterated_compFunctor (f : d.Compatible h) (g : p.Compatible h) :
    (d.compFunctor p).iterated h = d.iterated h ⋘ₛ U ◆ W ⋙ₛ p.iterated h := by
  induction h with
  | zero =>
    erw [iterated, iterated, iterated, idTrans, idTrans, idTrans, whiskerSource_id,
        whiskerTarget_id, comp_id]
    rfl
  | succ h ih =>
    rw [iterated, iterated, iterated, ih f.lower g.lower]
    change _ ◆ (d.component h ⋘ₛ U ◆ W ⋙ₛ p.component h) ⋘ₛ run A h = _
    rw [whiskerSource_comp, whiskerTarget_comp, whiskerSource_comp, whiskerTarget_comp, comp_assoc,
        comp_assoc]
    erw [more% (f.top.1.closedHom.homogeneous.interchange_zero g.lower.closedHom.homogeneous)]
    rfl

end SequenceMap

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
