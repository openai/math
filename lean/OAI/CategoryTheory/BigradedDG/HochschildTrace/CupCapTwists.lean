import OAI.CategoryTheory.BigradedDG.HochschildTrace.GradedFunctors

/-!
Graded sums and deformation retracts describe the cone of an adjunction counit. The resulting twist
acts on a cup by a shift.
-/

/-! Cone cancellation and rotation in a bigraded differential category. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

variable {C : DGCategory} {x y z t : C} {D : DGCategory} {F G : DGFunctor C D} {w v : Degree}

lemma ClosedHom.neg {a : hom x y} (h : ClosedHom w a) : ClosedHom w (-a) :=
  ⟨h.homogeneous.neg, by simp [h.closed]⟩

lemma ClosedHom.sub {a b : hom x y} (ha : ClosedHom w a) (hb : ClosedHom w b) : ClosedHom w (a-b) :=
  ⟨ha.homogeneous.sub hb.homogeneous, by simp [ha.closed, hb.closed]⟩

/-- Nullhomotopic arrow. -/
def Boundary (w : Degree) (f : hom x y) :=
  ∃ h : hom x y, Homogeneous (w-homShift) h ∧ differential h = f

lemma Boundary.map {f : hom x y} (h : Boundary w f) (F : DGFunctor C D) : Boundary w (F.map f) := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨_, hk.map F, differential_map F k⟩

lemma Boundary.comp {a : hom y z} {b : hom x y} (ha : Boundary w a) (hb : ClosedHom v b) :
    Boundary (w+v) (a ◆ b) := by
  obtain ⟨k, hk, rfl⟩ := ha
  exact ⟨_, (hk.comp hb.homogeneous).retag (by abel), hb.open_right hk⟩

lemma ClosedHom.boundary {a : hom y z} {b : hom x y} (ha : ClosedHom w a) (hb : Boundary v b) :
    Boundary (w+v) (a ◆ b) := by
  obtain ⟨k, hk, rfl⟩ := hb
  refine ⟨_, ((ha.homogeneous.comp hk).smul (paritySign w)).retag (by abel), ?_⟩
  simp [differential_comp ha.homogeneous, ha.closed, smul_smul]

lemma Boundary.zero : Boundary w (0 : hom x y) := ⟨0, Homogeneous.zero, differential_zero⟩

lemma Boundary.add {a b : hom x y} (ha : Boundary w a) (hb : Boundary w b) : Boundary w (a+b) := by
  obtain ⟨h, hh, rfl⟩ := ha
  obtain ⟨k, hk, rfl⟩ := hb
  exact ⟨_, hh.add hk, differential_add ..⟩

lemma Boundary.retag {a : hom x y} (ha : Boundary w a) (h : w = v) : Boundary v a := h ▸ ha

structure DeformationRetract (w : Degree) (x y : C) where
  i : hom y x
  p : hom x y
  closed_i : ClosedHom w i
  closed_p : ClosedHom (-w) p
  left_inv : p ◆ i = id y
  homotopy : Boundary 0 (id x - i ◆ p)

namespace DeformationRetract

variable (s : DeformationRetract w x y)

include s in
def reTag (h : w = v) : DeformationRetract v x y :=
  {s with closed_i := h ▸ s.closed_i, closed_p := h ▸ s.closed_p}

def refl (x : C) : DeformationRetract 0 x x :=
  ⟨id _, id _, ClosedHom.id _, (ClosedHom.id _).retag (neg_zero.symm), id_comp _,
   by simp; exact Boundary.zero⟩

include s in
def trans (u : DeformationRetract v y z) : DeformationRetract (w+v) x z where
  i := s.i ◆ u.i
  p := u.p ◆ s.p
  closed_i := s.closed_i.comp u.closed_i
  closed_p := (u.closed_p.comp s.closed_p).retag (by abel)
  left_inv := by rw [comp_assoc, more% s.left_inv,u.left_inv]
  homotopy := by
    have h := s.homotopy.add ((s.closed_i.boundary (u.homotopy.comp s.closed_p)).retag (by abel))
    simpa [← add_sub_assoc] using h

include s
def map (F : DGFunctor C D) : DeformationRetract w (F x) (F y) where
  i := F.map s.i
  p := F.map s.p
  closed_i := s.closed_i.map F
  closed_p := s.closed_p.map F
  left_inv := by rw [←map_comp,s.left_inv,map_id]
  homotopy := by simpa using s.homotopy.map F

lemma normalized :
    ∃ h : hom x x, Homogeneous (-homShift) h ∧ differential h = id x - s.i ◆ s.p ∧ h ◆ s.i = 0 := by
  obtain ⟨k, hk, eq⟩ := s.homotopy
  have hp : ClosedHom 0 (id x - s.i ◆ s.p) :=
    (ClosedHom.id _).sub ((s.closed_i.comp s.closed_p).retag (by abel))
  refine ⟨_, (hk.comp hp.homogeneous).retag (by abel), ?_, ?_⟩
  · rw [hp.open_right hk, eq]
    simp only [comp_sub, sub_comp, comp_id, id_comp, comp_assoc, more% s.left_inv]
    abel
  · simp only [comp_assoc, sub_comp, id_comp, s.left_inv]
    simp

end DeformationRetract

abbrev FunctorRetract (w : Degree) (F G : DGFunctor C D) :=
  DeformationRetract w (asFunctorObj F) (asFunctorObj G)

variable {E : DGCategory}

def DeformationRetract.postcompose (s : FunctorRetract w F G) (K : DGFunctor D E) :
    FunctorRetract w (K ◇ F) (K ◇ G) := s.map (HochschildTrace.postcompose K)

def DeformationRetract.precompose (s : FunctorRetract w F G) (K : DGFunctor E C) :
    FunctorRetract w (F ◇ K) (G ◇ K) := s.map (HochschildTrace.precompose K)

structure ShiftedIso (w : Degree) (x y : C) where
  i : hom y x
  p : hom x y
  closed_i : ClosedHom w i
  closed_p : ClosedHom (-w) p
  left_inv : p ◆ i = id y
  right_inv : i ◆ p = id x

namespace ShiftedIso

def refl (x : C) : ShiftedIso 0 x x :=
  ⟨id _, id _, ClosedHom.id _, (ClosedHom.id _).retag (neg_zero.symm), id_comp _, id_comp _⟩

variable (s : ShiftedIso w x y)
include s

def deformationRetract : DeformationRetract w x y :=
  { s with homotopy := by rw [s.right_inv, sub_self]; exact Boundary.zero }

def reTag (h : w = v) : ShiftedIso v x y :=
  {s with closed_i := h ▸ s.closed_i, closed_p := h ▸ s.closed_p}

def symm : ShiftedIso (-w) y x :=
  ⟨_, _, s.closed_p, s.closed_i.retag (by abel), s.right_inv, s.left_inv⟩

def trans (u : ShiftedIso v y z) : ShiftedIso (w+v) x z where
  i := s.i ◆ u.i
  p := u.p ◆ s.p
  closed_i := s.closed_i.comp u.closed_i
  closed_p := (u.closed_p.comp s.closed_p).retag (by abel)
  left_inv := by rw [comp_assoc, more% s.left_inv, u.left_inv]
  right_inv := by rw [comp_assoc, more% u.right_inv, s.right_inv]

def map (F : DGFunctor C D) : ShiftedIso w (F x) (F y) where
  i := F.map s.i
  p := F.map s.p
  closed_i := s.closed_i.map F
  closed_p := s.closed_p.map F
  left_inv := by rw [←map_comp,s.left_inv,map_id]
  right_inv := by rw [←map_comp,s.right_inv,map_id]

end ShiftedIso

abbrev ShiftedNatIso (w : Degree) (F G : DGFunctor C D) :=
  ShiftedIso w (asFunctorObj F) (asFunctorObj G)

def ShiftedIso.postcompose (s : ShiftedNatIso w F G) (K : DGFunctor D E) :
    ShiftedNatIso w (K ◇ F) (K ◇ G) := s.map (HochschildTrace.postcompose K)

def ShiftedIso.precompose (s : ShiftedNatIso w F G) (K : DGFunctor E C) :
    ShiftedNatIso w (F ◇ K) (G ◇ K) := s.map (HochschildTrace.precompose K)

/-- Graded binary coordinates x ⊕ qʷ y ≅ z. -/
structure GradedSum (x y z : C) (w : Degree) where
  i : hom x z
  j : hom y z
  p : hom z x
  q : hom z y
  deg_i : Homogeneous 0 i
  deg_j : Homogeneous w j
  deg_p : Homogeneous 0 p
  deg_q : Homogeneous (-w) q
  pi : p ◆ i = id x
  qj : q ◆ j = id y
  qi : q ◆ i = 0
  pj : p ◆ j = 0
  span : i ◆ p + j ◆ q = id z

def GradedSum.map (b : GradedSum x y z w) (F : DGFunctor C D) : GradedSum (F x) (F y) (F z) w where
  i := F.map b.i
  j := F.map b.j
  p := F.map b.p
  q := F.map b.q
  deg_i := b.deg_i.map F
  deg_j := b.deg_j.map F
  deg_p := b.deg_p.map F
  deg_q := b.deg_q.map F
  pi := by rw [←map_comp,b.pi,map_id]
  qj := by rw [←map_comp,b.qj,map_id]
  qi := by rw [←map_comp,b.qi,fmap_zero]
  pj := by rw [←map_comp,b.pj,fmap_zero]
  span := by rw [←map_comp,←map_comp,←fmap_add,b.span,map_id]

lemma GradedSum.hom_ext (b : GradedSum x y z w) {a a' : hom z t}
    (h : a ◆ b.i = a' ◆ b.i) (k : a ◆ b.j = a' ◆ b.j) : a = a' := by
  suffices a ◆ id z = a' ◆ id z by simpa
  rw [←b.span, comp_add, comp_add, more% h, more% k]

lemma GradedSum.ext_hom (b : GradedSum x y z w) {a a' : hom t z}
    (h : b.p ◆ a = b.p ◆ a') (k : b.q ◆ a = b.q ◆ a') : a = a' := by
  suffices id z ◆ a = id z ◆ a' by simpa
  rw [←b.span]; simp [h, k]

structure DirectSum (x y z : C) (w : Degree) extends GradedSum x y z w where
  di : differential i = 0
  dj : differential j = 0
  dp : differential p = 0
  dq : differential q = 0

lemma DirectSum.inclusion_closed (b : DirectSum x y z w) : ClosedHom 0 b.i := ⟨b.deg_i, b.di⟩

lemma DirectSum.sj (b : DirectSum x y z w) : ClosedHom w b.j := ⟨b.deg_j, b.dj⟩

lemma DirectSum.sp (b : DirectSum x y z w) : ClosedHom 0 b.p := ⟨b.deg_p, b.dp⟩

lemma DirectSum.sq (b : DirectSum x y z w) : ClosedHom (-w) b.q := ⟨b.deg_q, b.dq⟩

def DirectSum.map (b : DirectSum x y z w) (F : DGFunctor C D) : DirectSum (F x) (F y) (F z) w where
  toGradedSum := b.toGradedSum.map F
  di := (b.inclusion_closed.map F).closed
  dj := (b.sj.map F).closed
  dp := (b.sp.map F).closed
  dq := (b.sq.map F).closed

/-- Cone on f. -/
structure ConeData (f : hom x y) (z : C) extends GradedSum y x z (-homShift) where
  sf : ClosedHom 0 f
  di : differential i = 0
  dj : differential j = i ◆ f
  dq : differential q = 0
  dp : differential p = -(f ◆ q)

namespace ConeData
variable {f : hom x y} (b : ConeData f z)
include b

lemma inclusion_closed : ClosedHom 0 b.i := ⟨b.deg_i, b.di⟩

lemma sq : ClosedHom homShift b.q := ⟨b.deg_q.retag (by abel), b.dq⟩

lemma boundary : Boundary 0 (b.i ◆ f) := ⟨b.j, b.deg_j.retag (by abel), b.dj⟩

def map (F : DGFunctor C D) : ConeData (F.map f) (F z) where
  toGradedSum := b.toGradedSum.map F
  sf := b.sf.map F
  di := (b.inclusion_closed.map F).closed
  dq := (b.sq.map F).closed
  dj := by change differential (F.map b.j) = _; rw [differential_map,b.dj,map_comp]; rfl
  dp := by change differential (F.map b.p) = _; rw [differential_map,b.dp,fmap_neg,map_comp]; rfl

def lower (s : DirectSum y t x w) (hs : f ◆ s.i = id y) : DeformationRetract (w-homShift) z t := by
  let r := id x - s.i ◆ f
  have fr : f ◆ r = 0 := by
    unfold r; rw [comp_sub, comp_id, more% hs, sub_self]
  have qr : s.q ◆ r = s.q := by unfold r; simp [more% s.qi]
  have ri : r ◆ s.i = 0 := by unfold r; simp [hs]
  have cut : r ◆ s.j ◆ s.q = r := by
    conv => rhs; rw [←comp_id r, ←s.span, comp_add, more% ri, zero_add]
  have sr : ClosedHom 0 r := (ClosedHom.id _).sub ((s.inclusion_closed.comp b.sf).retag (by abel))
  exact {
    i := b.j ◆ r ◆ s.j
    p := s.q ◆ b.q

    closed_i := ⟨(b.deg_j.comp (sr.homogeneous.comp s.deg_j)).retag (by abel),
      by rw [(sr.comp s.sj).open_right b.deg_j,b.dj,comp_assoc,more% fr, comp_zero]⟩
    closed_p := (s.sq.comp b.sq).retag (by abel)
    left_inv := by rw [comp_assoc,more% b.qj,more% qr,s.qj]
    homotopy := by
      refine ⟨b.j ◆ s.i ◆ b.p, (b.deg_j.comp (s.deg_i.comp b.deg_p)).retag (by abel), ?_⟩
      rw [differential_comp b.deg_j, b.dj, s.inclusion_closed.open_left, b.dp, paritySign_neg,
          paritySign_up, neg_smul, one_smul,
          comp_neg, comp_neg, neg_neg, comp_assoc, more% hs, ←b.span]
      simp only [comp_assoc, more% cut]
      simp only [r, sub_comp, id_comp, comp_sub, comp_assoc]
      abel
  }

/-- f splits onto the high branch, reduction retains the low one. -/
def upper {u : C} (s : DirectSum t u y w)
    (k : hom u x) (sk : ClosedHom w k)
    (h : k ◆ s.q ◆ f = id x) (h' : s.q ◆ f ◆ k = id u) : DeformationRetract 0 z t := by
  let a := k ◆ s.q
  have sa : ClosedHom 0 a := (sk.comp s.sq).retag (by abel)
  have af : a ◆ f = id x := by unfold a;rw [comp_assoc,h]
  have ai : a ◆ s.i = 0 := by unfold a; simp [s.qi]

  let r := id y - f ◆ a
  have sr : ClosedHom 0 r := (ClosedHom.id _).sub ((b.sf.comp sa).retag (by abel))
  have rf : r ◆ f = 0 := by unfold r; simp [af]
  have ri : r ◆ s.i = s.i := by unfold r; simp [ai]
  have qr : s.q ◆ r = 0 := by unfold r a; simp [more% h']
  have ip : s.i ◆ s.p ◆ r = r := by
    conv => rhs; rw [←id_comp r, ←s.span, add_comp]
    simp [qr]
  exact {
    i := b.i ◆ s.i
    p := s.p ◆ r ◆ b.p
    closed_i := (b.inclusion_closed.comp s.inclusion_closed).retag (by abel)
    closed_p := ⟨(s.deg_p.comp (sr.homogeneous.comp b.deg_p)).retag (by abel),
      by rw [s.sp.open_left,sr.open_left,b.dp,comp_neg,more% rf]; simp⟩
    left_inv := by simp only [comp_assoc,more% b.pi,ri,s.pi]
    homotopy := by
      refine ⟨b.j ◆ a ◆ b.p, (b.deg_j.comp (sa.homogeneous.comp b.deg_p)).retag (by abel), ?_⟩
      rw [differential_comp b.deg_j, b.dj, sa.open_left, b.dp, paritySign_neg, paritySign_up,
          neg_smul, one_smul,
          comp_neg, comp_neg, neg_neg, comp_assoc, more% af, ←b.span, comp_assoc b.i s.i, more% ip]
      simp only [r, sub_comp, comp_assoc, id_comp, comp_sub]
      abel
  }

def rotate {u : C} {g : hom u t}
    (m : ConeData g y)
    (s : DeformationRetract 0 x t)
    (e : f ◆ s.i = m.i) : DeformationRetract (-homShift) z u := by
  -- Normalization produces data via choice.
  let h := s.normalized.choose
  have ch : Homogeneous (-homShift) h := s.normalized.choose_spec.1
  have dh : differential h = id x - s.i ◆ s.p := s.normalized.choose_spec.2.1
  have hs : h ◆ s.i = 0 := s.normalized.choose_spec.2.2
  let P := b.p + f ◆ h ◆ b.q
  have cP : Homogeneous 0 P :=
    b.deg_p.add ((b.sf.homogeneous.comp (ch.comp b.deg_q)).retag (by abel))
  have dP : differential P = -(m.i ◆ s.p ◆ b.q) := by
    unfold P
    rw [differential_add, b.dp, b.sf.open_left, b.sq.open_right ch, dh,
        sub_comp, id_comp, comp_sub, comp_assoc, more% e]
    abel
  let Q := m.q ◆ P
  have sQ : ClosedHom homShift Q := ⟨(m.deg_q.comp cP).retag (by abel), by
    simp [Q, differential_comp m.deg_q, m.dq, dP, more% m.qi]⟩

  let L := s.i ◆ m.p ◆ P - h ◆ b.q
  have cL : Homogeneous 0 L :=
    ((s.closed_i.homogeneous.comp (m.deg_p.comp cP)).retag (by abel)).sub
      ((ch.comp b.deg_q).retag (by abel))
  have dL : differential L = -(b.q + s.i ◆ g ◆ Q) := by
    unfold L Q
    rw [differential_sub, s.closed_i.open_left, b.sq.open_right ch, differential_comp m.deg_p, m.dp,
        dP, dh]
    simp [more% m.pi]
    abel
  have fL : f ◆ L = b.p - m.j ◆ Q := by
    have rel := more% m.span
    have cut : m.i ◆ m.p ◆ P = P - m.j ◆ Q :=
      eq_sub_of_add_eq (rel P)
    unfold L
    rw [comp_sub, more% e, cut]
    unfold P
    abel
  exact {
    i := b.i ◆ m.j - b.j ◆ s.i ◆ g
    p := Q
    closed_p := sQ.retag (by abel)
    closed_i := ⟨((b.deg_i.comp m.deg_j).retag (by abel)).sub
        ((b.deg_j.comp (s.closed_i.homogeneous.comp m.sf.homogeneous)).retag (by abel)),
      by rw [differential_sub,b.inclusion_closed.open_left,m.dj,
          (s.closed_i.comp m.sf).open_right b.deg_j, b.dj, comp_assoc, more% e, sub_self]⟩
    left_inv := by
      have h1 : P ◆ b.i = id _ := by simp [P,b.qi,b.pi]
      have h2 : P ◆ b.j ◆ s.i = 0 := by
        simp [P, more% b.pj, more% b.qj, hs]

      simp [Q, more% h1, more% h2, m.qj]
    homotopy := by
      refine ⟨_, (b.deg_j.comp cL).retag (by abel), ?_⟩
      rw [differential_comp b.deg_j, paritySign_neg, paritySign_up, dL, b.dj, comp_assoc, fL,
          ←b.span]
      simp
      abel
  }

/-- Lift a strict square, fixed here at y. -/
def bridge {x' z' : C} {f' : hom x' y} (b' : ConeData f' z') (a : hom x x') :=
  b'.i ◆ b.p + b'.j ◆ a ◆ b.q

lemma bridge_i {x' z' : C} {f' : hom x' y} (b' : ConeData f' z') (a : hom x x') :
    b.bridge b' a ◆ b.i = b'.i := by simp [bridge,b.pi,b.qi]

lemma bridge_j {x' z' : C} {f' : hom x' y} (b' : ConeData f' z') (a : hom x x') :
    b.bridge b' a ◆ b.j = b'.j ◆ a := by simp [bridge,b.pj,b.qj]

lemma closedHom_bridge {x' z' : C} {f' : hom x' y} (b' : ConeData f' z') {a : hom x x'}
    (ha : ClosedHom 0 a) (e : f' ◆ a = f) : ClosedHom 0 (b.bridge b' a) := by
  refine ⟨((b'.deg_i.comp b.deg_p).retag (by abel)).add
    ((b'.deg_j.comp (ha.homogeneous.comp b.deg_q)).retag (by abel)),?_⟩
  rw [bridge, differential_add, b'.inclusion_closed.open_left, b.dp,
      (ha.comp b.sq).open_right b'.deg_j,
      b'.dj, comp_assoc, more% e, comp_neg, neg_add_cancel]

def bridgeShiftedIso {x' z' : C} {f' : hom x' y}
    (b' : ConeData f' z') (r : ShiftedIso 0 x x') (e : f ◆ r.i = f') :
    ShiftedIso 0 z z' where
  i := b'.bridge b r.i
  p := b.bridge b' r.p
  closed_i := b'.closedHom_bridge b r.closed_i e
  closed_p := (b.closedHom_bridge b' (r.closed_p.retag (by abel)) (by rw [←e, comp_assoc, r.right_inv, comp_id])).retag
          (by abel)
  left_inv := b'.toGradedSum.hom_ext
    (by rw [comp_assoc, bridge_i, bridge_i, id_comp])
    (by rw [comp_assoc, bridge_j, more% (b.bridge_j b' _), r.left_inv, comp_id, id_comp])
  right_inv := b.toGradedSum.hom_ext
    (by rw [comp_assoc, bridge_i, bridge_i, id_comp])
    (by rw [comp_assoc, bridge_j, more% (b'.bridge_j b _), r.right_inv, comp_id, id_comp])

end ConeData

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Cups and the local crossing reductions. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

variable {C : DGCategory} {D : DGCategory} {E : DGCategory} {w v : Degree}

structure ShiftedAdjunction (U : DGFunctor C D) (R : DGFunctor D C) (q : ℤ) where
  unit : idFunctor C ⇉ₛ (R ◇ U)
  counit : (U ◇ R) ⇉ₛ idFunctor D
  unit_closed : ClosedHom (intShift q) unit
  counit_closed : ClosedHom (intShift (-q)) counit
  cup_triangle : counit ⋘ₛ U ◆ U ⋙ₛ unit = idTrans U
  cap_triangle : R ⋙ₛ counit ◆ unit ⋘ₛ R = idTrans R

/-- Cup, cap, crossing and two adjunctions. -/
structure TwistData (C : DGCategory) (D : DGCategory) where
  cup : DGFunctor C D
  cap : DGFunctor D C
  twist : DGFunctor D D
  cupAdj : ShiftedAdjunction cup cap 0
  capAdj : ShiftedAdjunction cap cup 2
  loop : DirectSum (asFunctorObj (idFunctor C)) (asFunctorObj (idFunctor C)) (asFunctorObj (cap ◇ cup)) (intShift 2)
  unit_eq_inclusion : cupAdj.unit = loop.i
  counit_eq_projection : capAdj.counit = loop.q
  cone : ConeData cupAdj.counit (asFunctorObj twist)

lemma Homogeneous.interchange {F G : DGFunctor C D} {U V : DGFunctor E C}
    {a : F ⇉ₛ G} {b : U ⇉ₛ V} {q : ℤ}
    (ha : Homogeneous (intShift q) a) (hb : Homogeneous v b) :
    a ⋘ₛ V ◆ F ⋙ₛ b = G ⋙ₛ b ◆ a ⋘ₛ U := by rw [ha.swap hb,koszulSign_qp,one_smul]

lemma Homogeneous.interchange' {F G : DGFunctor C D} {U V : DGFunctor E C}
    {a : F ⇉ₛ G} {b : U ⇉ₛ V} {q : ℤ}
    (ha : Homogeneous w a) (hb : Homogeneous (intShift q) b) :
    a ⋘ₛ V ◆ F ⋙ₛ b = G ⋙ₛ b ◆ a ⋘ₛ U := by rw [ha.swap hb,koszulSign_qp',one_smul]

lemma Homogeneous.interchange_zero {F G : DGFunctor C D} {U V : DGFunctor E C}
    {a : F ⇉ₛ G} {b : U ⇉ₛ V}
    (ha : Homogeneous 0 a) (hb : Homogeneous v b) :
    a ⋘ₛ V ◆ F ⋙ₛ b = G ⋙ₛ b ◆ a ⋘ₛ U := ha.interchange (q := 0) hb

namespace TwistData

variable (K : TwistData C D)

abbrev entrance : idFunctor D ⇉ₛ K.twist := K.cone.i

abbrev counit : K.cup ◇ K.cap ⇉ₛ idFunctor D := K.cupAdj.counit

lemma entrance_closed : ClosedHom 0 K.entrance := K.cone.inclusion_closed

lemma entrance_counit_boundary : Boundary 0 (K.entrance ◆ K.counit) := K.cone.boundary

lemma cap_null : Boundary 0 (K.cap ⋙ₛ K.entrance) := by
  have h : Boundary 0 (K.cap ⋙ₛ K.entrance ◆ K.cap ⋙ₛ K.cupAdj.counit) := by
    rw [← whiskerTarget_comp]
    exact K.entrance_counit_boundary.map (postcompose K.cap)
  rw [← comp_id (K.cap ⋙ₛ K.entrance)]
  change Boundary 0 (K.cap ⋙ₛ K.entrance ◆ idTrans K.cap)
  rw [←K.cupAdj.cap_triangle, ←comp_assoc]
  have u := h.comp (K.cupAdj.unit_closed.whiskerSource K.cap)
  exact u

def cup_deformationRetract : FunctorRetract ((intShift 2)-homShift) (K.twist ◇ K.cup) K.cup := by
  refine (K.cone.map (precompose K.cup)).lower (K.loop.map (postcompose K.cup)) ?_
  change K.cupAdj.counit ⋘ₛ K.cup ◆ K.cup ⋙ₛ K.loop.i = _
  rw [←K.unit_eq_inclusion]
  exact K.cupAdj.cup_triangle

end TwistData

namespace ShiftedAdjunction

variable {U : DGFunctor C D} {R : DGFunctor D C} {q : ℤ} (P : ShiftedAdjunction U R q)
variable {V : DGFunctor E C} {W : DGFunctor E D}

def unmateTrans (a : V ⇉ₛ R ◇ W) : U ◇ V ⇉ₛ W :=
  P.counit ⋘ₛ W ◆ U ⋙ₛ a

def mateTrans (a : U ◇ V ⇉ₛ W) : V ⇉ₛ R ◇ W :=
  R ⋙ₛ a ◆ P.unit ⋘ₛ V

lemma unmateTrans_mateTrans {a : U ◇ V ⇉ₛ W} (h : Homogeneous w a) :
    P.unmateTrans (P.mateTrans a) = a := by
  rw [unmateTrans, mateTrans, whiskerTarget_comp]
  have step : P.counit ⋘ₛ W ◆ U ⋙ₛ R ⋙ₛ a = a ◆ P.counit ⋘ₛ (U ◇ V) :=
    P.counit_closed.homogeneous.interchange h
  have finish : P.counit ⋘ₛ (U ◇ V) ◆ U ⋙ₛ (P.unit ⋘ₛ V) = idTrans (U ◇ V) := by
    change (P.counit ⋘ₛ U) ⋘ₛ V ◆ (U ⋙ₛ P.unit) ⋘ₛ V = _
    rw [←whiskerSource_comp, P.cup_triangle]; rfl
  rw [←comp_assoc, step, comp_assoc, finish]
  exact comp_id _

lemma homogeneous_mateTrans {a : U ◇ V ⇉ₛ W} (ha : Homogeneous w a) :
    Homogeneous (w+intShift q) (P.mateTrans a) := (ha.whiskerTarget R).comp
      (P.unit_closed.homogeneous.whiskerSource V)

lemma closedHom_mateTrans {a : U ◇ V ⇉ₛ W} (ha : ClosedHom w a) :
    ClosedHom (w+intShift q) (P.mateTrans a) := (ha.whiskerTarget R).comp
      (P.unit_closed.whiskerSource V)

end ShiftedAdjunction

lemma inverse_of_commute {x y : C} {f : hom x y} {g : hom y x}
    (s : ShiftedIso w x y)
    (cf : Homogeneous (-w) f) (cg : Homogeneous w g)
    (comm : ∀ a b : hom y y, Homogeneous 0 a → Homogeneous 0 b → a ◆ b = b ◆ a)
    (e : f ◆ g = id y) : g ◆ f = id x := by
  have h := comm _ _ ((s.closed_p.homogeneous.comp cg).retag (by abel))
    ((cf.comp s.closed_i.homogeneous).retag (by abel))
  rw [comp_assoc, comp_assoc, more% s.right_inv, e] at h
  calc
    _ = s.i ◆ s.p ◆ g ◆ f ◆ s.i ◆ s.p := by rw [more% s.right_inv,s.right_inv,comp_id]
    _ = _ := by rw [more% h,s.right_inv]

lemma commute_id (a b : idFunctor C ⇉ₛ idFunctor C) (ca : Homogeneous 0 a) (cb : Homogeneous 0 b) :
    a ◆ b = b ◆ a := ca.interchange_zero cb

/- If A is a shift of the identity, then so is A R→I via counit (for adjoints in two étapes).
Used below. -/
namespace TwistData

variable {K L : TwistData C D}

structure Adjacent (K L : TwistData C D) where
  adjacent : ShiftedNatIso (intShift 1) (K.cap ◇ L.cup) (idFunctor C)
  back : ShiftedNatIso (intShift 1) (L.cap ◇ K.cup) (idFunctor C)

namespace Adjacent

variable (M : Adjacent K L)
include M

def adjunctionUnit :
    { a : idFunctor C ⇉ₛ K.cap ◇ L.cup ◇ L.cap ◇ K.cup //
      ClosedHom (intShift 2) a ∧
      K.loop.q ◆ K.cap ⋙ₛ L.cupAdj.counit ⋘ₛ K.cup ◆ a = idTrans (idFunctor C) ∧
      a ◆ K.loop.q ◆ K.cap ⋙ₛ L.cupAdj.counit ⋘ₛ K.cup =
        idTrans (K.cap ◇ L.cup ◇ L.cap ◇ K.cup) } := by

  let first : L.cup ⇉ₛ K.cup := K.capAdj.mateTrans (V:=L.cup) (W:=idFunctor C) M.adjacent.p
  have hfirst := K.capAdj.closedHom_mateTrans (V := L.cup) (W := idFunctor C) M.adjacent.closed_p
  let next := L.cupAdj.mateTrans (V:=idFunctor C) (W:=K.cup) first
  have hnext := L.cupAdj.closedHom_mateTrans (V:=idFunctor C) (W:=K.cup) (a:=first) hfirst
  let a := K.cap ⋙ₛ L.cup ⋙ₛ next ◆ M.adjacent.i
  have sa : ClosedHom (intShift 2) a :=
    (((hnext.whiskerTarget L.cup).whiskerTarget K.cap).comp M.adjacent.closed_i).retag (by decide)
  have e₁ : K.loop.q ◆ K.cap ⋙ₛ first = M.adjacent.p := by
    rw [←K.counit_eq_projection]
    exact K.capAdj.unmateTrans_mateTrans (V := L.cup) (W := idFunctor C)
      M.adjacent.closed_p.homogeneous

  have e₂ : L.cupAdj.counit ⋘ₛ K.cup ◆ L.cup ⋙ₛ next = first :=
    L.cupAdj.unmateTrans_mateTrans (V := idFunctor C) (W := K.cup) hfirst.homogeneous
  have e : (K.loop.q ◆ K.cap ⋙ₛ L.cupAdj.counit ⋘ₛ K.cup) ◆ a = idTrans (idFunctor C) := by
    unfold a
    rw [comp_assoc, ←comp_assoc (K.cap ⋙ₛ _), ←whiskerTarget_comp, e₂, more% e₁,
        M.adjacent.left_inv]
  have h :=
    (K.loop.sq.comp ((L.cupAdj.counit_closed.whiskerSource K.cup).whiskerTarget K.cap)).homogeneous
  have done := inverse_of_commute
    ((M.adjacent.precompose (L.cap ◇ K.cup)).trans M.back)
    h sa.homogeneous commute_id e
  exact ⟨a, sa, (comp_assoc ..).symm.trans e, done⟩

def sandwichedTwist : FunctorRetract 0 (K.cap ◇ L.twist ◇ K.cup) (idFunctor C) :=
  ((L.cone.map (precompose K.cup)).map (postcompose K.cap)).upper K.loop M.adjunctionUnit.val
    M.adjunctionUnit.property.1 M.adjunctionUnit.property.2.2 M.adjunctionUnit.property.2.1

lemma sandwichedTwist_i :
    M.sandwichedTwist.i = K.cap ⋙ₛ L.entrance ⋘ₛ K.cup ◆ K.cupAdj.unit := by
  rw [K.unit_eq_inclusion]
  rfl

def shift : Degree := -homShift + intShift 1

def cupAlong : FunctorRetract shift (K.twist ◇ L.twist ◇ K.cup) L.cup := by
  refine DeformationRetract.trans ?_ (M.back.postcompose L.cup).deformationRetract
  refine (K.cone.map (precompose (L.twist ◇ K.cup))).rotate
    (L.cone.map (precompose K.cup)) (M.sandwichedTwist.postcompose K.cup) ?_
  change K.cupAdj.counit ⋘ₛ (L.twist ◇ K.cup) ◆ K.cup ⋙ₛ M.sandwichedTwist.i = L.entrance ⋘ₛ K.cup
  rw [sandwichedTwist_i, whiskerTarget_comp]
  have h : K.cupAdj.counit ⋘ₛ (L.twist ◇ K.cup) ◆ K.cup ⋙ₛ K.cap ⋙ₛ L.entrance ⋘ₛ K.cup =
      L.entrance ⋘ₛ K.cup ◆ K.cupAdj.counit ⋘ₛ K.cup :=
    K.cupAdj.counit_closed.homogeneous.interchange (L.entrance_closed.homogeneous.whiskerSource K.cup)
  rw [more% h, K.cupAdj.cup_triangle]
  exact comp_id _

/-- Two-slide through a cap. -/
def capAlong : FunctorRetract shift (K.cap ◇ L.twist ◇ K.twist) L.cap := by
  refine DeformationRetract.trans ?_ (M.adjacent.precompose L.cap).deformationRetract
  refine (K.cone.map (postcompose (K.cap ◇ L.twist))).rotate
    (L.cone.map (postcompose K.cap)) (M.sandwichedTwist.precompose K.cap) ?_
  change (K.cap ◇ L.twist) ⋙ₛ K.cupAdj.counit ◆ M.sandwichedTwist.i ⋘ₛ K.cap = K.cap ⋙ₛ L.entrance
  rw [sandwichedTwist_i, whiskerSource_comp]
  have h : K.cap ⋙ₛ L.entrance ◆ K.cap ⋙ₛ K.cupAdj.counit =
      (K.cap ◇ L.twist) ⋙ₛ K.cupAdj.counit ◆
      (K.cap ⋙ₛ L.entrance ⋘ₛ K.cup) ⋘ₛ K.cap :=
    (L.entrance_closed.homogeneous.whiskerTarget K.cap).interchange_zero K.cupAdj.counit_closed.homogeneous
  rw [←comp_assoc, ←h, comp_assoc, K.cupAdj.cap_triangle]
  exact comp_id _

end Adjacent
end TwistData

abbrev CentralDot (C : DGCategory) := { a : idFunctor C ⇉ₛ idFunctor C // ClosedHom (intShift 2) a }

namespace CentralDot

def source (d : CentralDot C) (F : DGFunctor C D) : F ⇉ₛ F := F ⋙ₛ d.val

def target (d : CentralDot D) (F : DGFunctor C D) : F ⇉ₛ F := d.val ⋘ₛ F

variable {F G : DGFunctor C D} {a : F ⇉ₛ G}

lemma source_comp (d : CentralDot C) (h : Homogeneous w a) :
    d.source G ◆ a = a ◆ d.source F := (h.interchange' d.property.homogeneous).symm

lemma target_comp (d : CentralDot D) (h : Homogeneous w a) :
    d.target G ◆ a = a ◆ d.target F := d.property.homogeneous.interchange h

def CommutesUpToHomotopy (d : CentralDot C) (d' : CentralDot D) (F : DGFunctor C D) :=
  Boundary (intShift 2) (d.source F - d'.target F)

lemma CommutesUpToHomotopy.compFunctor {d : CentralDot C} {d' : CentralDot D} {d'' : CentralDot E}
    {L : DGFunctor D E}
    (h : d.CommutesUpToHomotopy d' F) (k : d'.CommutesUpToHomotopy d'' L) :
      d.CommutesUpToHomotopy d'' (L ◇ F) := by
  have h' : Boundary (intShift 2) (L ⋙ₛ (d.source F - d'.target F)) := h.map (postcompose L)
  have k' : Boundary (intShift 2) ((d'.source L - d''.target L) ⋘ₛ F) := k.map (precompose F)

  rw [whiskerTarget_sub] at h'
  rw [whiskerSource_sub] at k'
  have m := h'.add k'
  have e : L ⋙ₛ d'.target F = d'.source L ⋘ₛ F := rfl
  rw [e, sub_add_sub_cancel] at m
  exact m

lemma homotopy_commutation (K : TwistData C D) (d d' : CentralDot D)
    (u : idFunctor D ⇉ₛ K.cup ◇ K.cap)
    (hu : ClosedHom (intShift 2) u)
    (e : d.val - d'.val = K.counit ◆ u)
    (e' : d.source (K.cup ◇ K.cap) - d'.target (K.cup ◇ K.cap) = u ◆ K.counit) :
    d.CommutesUpToHomotopy d' K.twist := by
  refine ⟨K.cone.j ◆ u ◆ K.cone.p,
    (K.cone.deg_j.comp (hu.homogeneous.comp K.cone.deg_p)).retag (by abel),?_⟩
  rw [differential_comp K.cone.deg_j, differential_comp hu.homogeneous, hu.closed, K.cone.dj,
      K.cone.dp,
    paritySign_neg, paritySign_up, paritySign_qp, zero_comp, one_smul, zero_add, comp_neg, comp_neg,
    neg_smul, one_smul, neg_neg]
  apply K.cone.toGradedSum.hom_ext
  · rw [sub_comp, d.source_comp K.cone.deg_i, d'.target_comp K.cone.deg_i, ←comp_sub]
    rw [show d.source (idFunctor D) - d'.target (idFunctor D) = _ from e]
    simp [K.cone.pi, K.cone.qi, TwistData.counit]
  · rw [sub_comp, d.source_comp K.cone.deg_j, d'.target_comp K.cone.deg_j, ←comp_sub, e']
    simp [K.cone.pj, K.cone.qj, TwistData.counit]

end CentralDot

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
