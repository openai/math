import OAI.CategoryTheory.DG.ComplexFamily
import OAI.CategoryTheory.DGCat.PathObject

/-!
Commuting squares between surjections of complexes form a DG category whose projections detect
invertibility in cohomology.
-/

/-!
## Strict cables of surjections of complexes

Work with small families. The cable DG category has as objects (labels of) surjections of
complexes. The fibers are complexes of strictly commuting squares. Invertibility of
homogeneous classes is jointly detected by the two projections. The second projection (to
quotient) is full, also quasi-fully faithful if all the surjections are quasi-isomorphisms.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open DGCat.PathObject.AcyclicSurjection
open DGCat.HomComplex

structure SurjectionFamily where
  I : Type
  J : Type
  q : I → J
  X : I → Cochain
  Y : J → Cochain
  p (i : I) : Hom (X i) (Y (q i))
  surj i : Function.Surjective (p i)

namespace SurjectionFamily

set_option backward.isDefEq.respectTransparency false

section

variable {V W T R S : Cochain} (p : Hom V T) (b : Hom W T)

def pair (a : Pairing R S V) (g : Pairing R S W)
    (h : ∀ x y, p (a.e x y) = b (g.e x y)) :
    Pairing R S (Pullback.obj p b) :=
  (product R S).post (Pullback.lift (Tensor.lift a) p b (Tensor.lift g)
    (Tensor.induction _ _ _ (by simp) h (by
      intro _ _ e d
      rw [CochainMap.map_add, CochainMap.map_add, e, d, CochainMap.map_add, CochainMap.map_add])))

lemma lift_class (hp : Function.Surjective p)
    (x : Morita.Cohomology V) (y : Morita.Cohomology W) (e : mapH p x = mapH b y) :
    ∃ z, mapH (Pullback.fst p b) z = x ∧ mapH (Pullback.snd p b) z = y := by

  obtain ⟨u, hu, rfl⟩ := V.surj x
  obtain ⟨v, hv, rfl⟩ := W.surj y
  rw [mapH_cl, mapH_cl, Cochain.cl_eq] at e
  obtain ⟨t, ht⟩ := e
  obtain ⟨r, rfl⟩ := hp t
  have h : p (u - V.d r) = b v := by
    rw [CochainMap.map_sub, p.commute_d, ht, sub_sub_cancel]
  obtain ⟨w, k, l⟩ := Pullback.exists_mk p b _ _ h
  have d : (Pullback.obj p b).d w = 0 := by
    apply Pullback.ext
    · rw [CochainMap.map_zero, CochainMap.commute_d, k, map_sub, V.dd, hu, sub_zero]
    · rw [CochainMap.map_zero, CochainMap.commute_d, l, hv]
  refine ⟨(Pullback.obj p b).cl _ d, ?_, ?_⟩
  · rw [mapH_cl, Cochain.cl_eq, k]
    exact ⟨-r, by rw [map_neg]; abel⟩
  · rw [mapH_cl]; exact W.cl_congr l

lemma snd_surj (hp : Function.Surjective p) :
    Function.Surjective (Pullback.snd p b) := by
  intro y
  obtain ⟨x, h⟩ := hp (b y)
  obtain ⟨w, _, l⟩ := Pullback.exists_mk p b x y h
  exact ⟨w, l⟩

lemma rep_ker {f : Hom V W} (hf : Function.Surjective f)
    {x : Morita.Cohomology V} (hx : mapH f x = 0) :
    ∃ u du, V.cl u du = x ∧ f u = 0 := by
  obtain ⟨u, d, rfl⟩ := V.surj x
  rw [mapH_cl, Cochain.cl_eq0] at hx

  obtain ⟨v, h⟩ := hx
  obtain ⟨r, rfl⟩ := hf v
  refine ⟨u - V.d r, by rw [map_sub, d, V.dd, sub_zero], ?_, ?_⟩
  · rw [Cochain.cl_eq]
    exact ⟨-r, by rw [map_neg]; abel⟩
  · rw [CochainMap.map_sub, f.commute_d, h, sub_self]

end

variable (c : SurjectionFamily)

abbrev P (i j : c.I) := post (c.X i) (c.p j)

abbrev B (i j : c.I) := pre (c.Y (c.q j)) (c.p i)

def square (i j : c.I) := Pullback.obj (c.P i j) (c.B i j)

def top {i j} : Hom (c.square i j) (space (c.X i) (c.X j)) := Pullback.fst (c.P i j) _

def bot {i j} : Hom (c.square i j) (space (c.Y (c.q i)) (c.Y (c.q j))) :=
  Pullback.snd (c.P i j) (c.B i j)

variable {i j k l : c.I}

lemma comm (z : c.square i j) (x) :
    c.p j ((ev _ _).e (c.top z) x) =
      (ev _ _).e (c.bot z) (c.p i x) := by
  rw [← ev_post, ← ev_pre]
  exact congrArg (fun y => (ev _ _).e y x) (Pullback.condition _ _ (y := z))

lemma ext {x y : c.square i j} (h : c.top x = c.top y) (g : c.bot x = c.bot y) :
    x = y := Pullback.ext h g

def mul (i j k : c.I) : Pairing (c.square j k) (c.square i j) (c.square i k) :=
  pair (c.P i k) (c.B i k)
    (((DGCat.HomComplex.comp _ _ _).arg₁ c.top).arg₂ c.top)
    (((DGCat.HomComplex.comp _ _ _).arg₁ c.bot).arg₂ c.bot)
    (fun _ _ => ev_ext' (fun _ => by
      simp only [P, B, Pairing.e_arg₁, Pairing.e_arg₂, ev_post, ev_pre,
        comp_ev, comm]))

lemma top_mul (x : c.square j k) (y : c.square i j) :
    c.top ((c.mul _ _ _).e x y) = (DGCat.HomComplex.comp _ _ _).e (c.top x) (c.top y) := rfl

lemma bot_mul (x : c.square j k) (y : c.square i j) :
    c.bot ((c.mul _ _ _).e x y) = (DGCat.HomComplex.comp _ _ _).e (c.bot x) (c.bot y) := rfl

def ident (i : c.I) : c.square i i :=
  ⟨(unit _, unit _), sub_eq_zero.mpr (show c.P i i (unit _) = c.B i i (unit _) from
    ev_ext' (fun x => by simp [P, B, ev_post, ev_pre]))⟩

lemma ident_top (i : c.I) : c.top (c.ident i) = unit _ := rfl

lemma ident_bot (i : c.I) : c.bot (c.ident i) = unit _ := rfl

abbrev dg : DG.DGCat where
  Obj := c.I
  homComplex := c.square
  comp := c.mul
  assoc' := by
    intros
    apply c.ext
    · simp only [top_mul, comp_assoc]
    · simp only [bot_mul, comp_assoc]
  units := {
    u := c.ident
    deg := fun i => kernel_grade _ ((Grading.mem_prod ..).mpr ⟨unit_degree _, unit_degree _⟩)
    d := fun i => c.ext
      (by rw [CochainMap.map_zero, CochainMap.commute_d, ident_top, unit_closed])
      (by rw [CochainMap.map_zero, CochainMap.commute_d, ident_bot, unit_closed])
    before := fun _ _ _ => c.ext
      (by rw [top_mul, ident_top, unit_comp]) (by rw [bot_mul, ident_bot, unit_comp])
    after := fun _ _ _ => c.ext
      (by rw [top_mul, ident_top, comp_unit]) (by rw [bot_mul, ident_bot, comp_unit])
  }

abbrev fst : c.dg ⟶ ComplexFamily.dg c.X where
  obj := id
  map _ _ := c.top
  map_comp := c.top_mul
  map_unit := c.ident_top

abbrev snd : c.dg ⟶ ComplexFamily.dg c.Y where
  obj := c.q
  map _ _ := c.bot
  map_comp := c.bot_mul
  map_unit := c.ident_bot

lemma surj_P (i j) : Function.Surjective (c.P i j) :=
  Chains.post_surjective _ (c.surj j)

lemma surj_snd (i j) : Function.Surjective (c.snd.map i j) :=
  snd_surj _ _ (c.surj_P i j)

lemma quasi_snd (i j) (h : (c.p j).QuasiIso) : (c.snd.map i j).QuasiIso :=
  ((boundaryLifting_iff _).mp (Pullback.boundaryLifting_snd (c.B i j) (c.P i j)
    ((boundaryLifting_iff _).mpr ⟨c.surj_P _ _, post_quasi h⟩))).2

abbrev ring := Morita.IndexedCategory.ofCategory c.dg

def tmap (z : Morita.Cohomology (c.square i j)) :
    Morita.Cohomology (c.X i) →ₗ[ℂ] Morita.Cohomology (c.X j) :=
  ComplexFamily.action (mapH c.top z)

def bmap (z : Morita.Cohomology (c.square i j)) :
    Morita.Cohomology (c.Y (c.q i)) →ₗ[ℂ] Morita.Cohomology (c.Y (c.q j)) :=
  ComplexFamily.action (mapH c.bot z)

lemma ker_mul {x : Morita.Cohomology (c.square j k)} {y : Morita.Cohomology (c.square i j)}
    (hx : mapH c.bot x = 0) (hy : mapH c.top y = 0) :
    c.ring.mul x y = 0 := by
  have sur : Function.Surjective (c.bot (i := j) (j := k)) := c.surj_snd _ _
  obtain ⟨u, du, rfl, bu⟩ := rep_ker sur hx
  obtain ⟨z, dz, rfl⟩ := (c.square i j).surj y
  rw [mapH_cl, Cochain.cl_eq0] at hy
  obtain ⟨t, ht⟩ := hy
  let v := (c.square j k).parity u
  have bv : c.bot v = 0 := by
    unfold v
    rw [Cochain.hom_parity, bu, map_zero]
  have dv : (c.square j k).d v = 0 := by
    have e := (c.square j k).parity_d u
    rw [du, map_zero] at e
    exact neg_eq_zero.mp e.symm
  let r := (DGCat.HomComplex.comp _ _ _).e (c.top v) t

  have pr : c.P i k r = c.B i k 0 := by
    refine ev_ext' (fun _ => ?_)
    simp [r, P, ev_post, comp_ev, c.comm, bv]
  obtain ⟨w, tw, bw⟩ := Pullback.exists_mk _ _ _ _ pr
  change c.top w = r at tw
  change c.bot w = 0 at bw
  change (c.mul i j k).H.e _ _ = _
  rw [Pairing.H_cl, Cochain.cl_eq0]
  refine ⟨w, c.ext ?_ ?_⟩
  · rw [CochainMap.commute_d, tw, top_mul]
    unfold r
    rw [Pairing.deriv, ht, ← CochainMap.commute_d, dv, CochainMap.map_zero,
      ← Cochain.hom_parity,
      show (c.square j k).parity v = u from Cochain.parity_twice _ _]
    simp
  · rw [CochainMap.commute_d, bw, map_zero, bot_mul, bu]
    simp

lemma tmap_mul (x : Morita.Cohomology (c.square j k)) (y : Morita.Cohomology (c.square i j)) (z) :
    c.tmap (c.ring.mul x y) z = c.tmap x (c.tmap y z) := by
  have : mapH c.top (c.ring.mul x y) =
      (DGCat.HomComplex.comp _ _ _).H.e (mapH c.top x) (mapH c.top y) := by
    obtain ⟨_, _, rfl⟩ := (c.square _ _).surj x
    obtain ⟨_, _, rfl⟩ := (c.square _ _).surj y
    rfl
  unfold tmap
  rw [this, ComplexFamily.action_comp]

lemma bmap_mul (x : Morita.Cohomology (c.square j k)) (y : Morita.Cohomology (c.square i j)) (z) :
    c.bmap (c.ring.mul x y) z = c.bmap x (c.bmap y z) := by
  have : mapH c.bot (c.ring.mul x y) =
      (DGCat.HomComplex.comp _ _ _).H.e (mapH c.bot x) (mapH c.bot y) := by
    obtain ⟨_, _, rfl⟩ := (c.square _ _).surj x
    obtain ⟨_, _, rfl⟩ := (c.square _ _).surj y
    rfl
  unfold bmap
  rw [this, ComplexFamily.action_comp]

lemma tmap_one (i : c.I) (z) : c.tmap (c.ring.one i) z = z := ComplexFamily.action_id z

lemma bmap_one (i : c.I) (z) : c.bmap (c.ring.one i) z = z := ComplexFamily.action_id z

private lemma nil_inv {I : Type} (R : Morita.IndexedCategory I) {i} (x : R.cohomHom i i)
    (h : (x - R.one i) ⋄ (x - R.one i) = 0) : Morita.IsInvertible x := by
  let g := x - R.one i
  have r : x = R.one i + g := by unfold g; abel
  change g ⋄ g = 0 at h
  rw [r]
  refine ⟨R.one i - g, ?_, ?_⟩ <;>
    simp [map_sub, map_add, Morita.cohomComp_id, Morita.id_cohomComp, h]

lemma identity_inv (x : Morita.Cohomology (c.square i i))
    (ht : ∀ z, c.tmap x z = z) (hb : ∀ z, c.bmap x z = z) :
    @Morita.IsInvertible _ c.ring _ _ x := by
  refine nil_inv c.ring x (c.ker_mul ?_ ?_)
  · rw [CochainMap.map_sub, sub_eq_zero]
    exact ComplexFamily.action_injective (LinearMap.ext (fun z =>
      (hb z).trans (c.bmap_one i z).symm))
  · rw [CochainMap.map_sub, sub_eq_zero]
    exact ComplexFamily.action_injective (LinearMap.ext (fun z =>
      (ht z).trans (c.tmap_one i z).symm))

lemma comm_H (x : Morita.Cohomology (c.square i j)) (z) :
    mapH (c.p j) (c.tmap x z) = c.bmap x (mapH (c.p i) z) := by
  have : mapH (c.P i j) (mapH c.top x) = mapH (c.B i j) (mapH c.bot x) := by
    obtain ⟨_, _, rfl⟩ := (c.square _ _).surj x
    rw [mapH_cl, mapH_cl, mapH_cl, mapH_cl]
    exact Cochain.cl_congr _ (Pullback.condition ..)

  unfold P B at this
  unfold tmap bmap
  rw [← ComplexFamily.action_post, this, ComplexFamily.action_pre]

private lemma inv_of_mul {I : Type} {R : Morita.IndexedCategory I} {i j}
    (x : R.cohomHom i j) (y : R.cohomHom j i)
    (h : Morita.IsInvertible (x ⋄ y)) (h' : Morita.IsInvertible (y ⋄ x)) :
      Morita.IsInvertible x := by
  obtain ⟨a, ha, _⟩ := h
  obtain ⟨b, _, hb⟩ := h'
  rw [Morita.cohomComp_assoc] at ha
  rw [← Morita.cohomComp_assoc] at hb
  have e : b ⋄ y = y ⋄ a := by
    rw [← Morita.cohomComp_id (b ⋄ y), ← ha, ← Morita.cohomComp_assoc, hb, Morita.id_cohomComp]
  rw [e] at hb
  exact ⟨_, ha, hb⟩

lemma inv_of_bijective {d} (x : Morita.Cohomology (c.square i j)) (hx : Morita.Homogeneous d x)
    (ht : Function.Bijective (c.tmap x))
    (hb : Function.Bijective (c.bmap x)) :
    @Morita.IsInvertible _ c.ring _ _ x := by
  obtain ⟨t, _, rt, lt⟩ := ComplexFamily.inv_action ((mapH c.top).preservesDegree hx) ht
  obtain ⟨b, _, rb, lb⟩ := ComplexFamily.inv_action ((mapH c.bot).preservesDegree hx) hb
  change ∀ y, c.tmap x (ComplexFamily.action t y) = y at rt
  change ∀ y, c.bmap x (ComplexFamily.action b y) = y at rb
  have e : mapH (c.P j i) t = mapH (c.B j i) b := by
    apply ComplexFamily.action_injective
    refine LinearMap.ext (fun z => hb.1 ?_)
    unfold P B
    rw [ComplexFamily.action_post, ComplexFamily.action_pre, rb, ← c.comm_H, rt]
  obtain ⟨y, yt, yb⟩ := lift_class _ _ (c.surj_P _ _) t b e
  have yt' : c.tmap y = ComplexFamily.action t := congrArg _ yt
  have yb' : c.bmap y = ComplexFamily.action b := congrArg _ yb
  refine inv_of_mul (R := c.ring) x y (c.identity_inv _ ?_ ?_)
    (c.identity_inv _ ?_ ?_)
  · intro z; rw [c.tmap_mul, yt', rt]
  · intro z; rw [c.bmap_mul, yb', rb]
  · intro z; rw [c.tmap_mul, yt']; exact lt z
  · intro z; rw [c.bmap_mul, yb']; exact lb z

lemma invertible_iff (s : HomogeneousClass c.dg) :
    s.Invertible ↔ (s.map c.fst).Invertible ∧ (s.map c.snd).Invertible := by

  refine ⟨fun h => ⟨h.map _, h.map _⟩, ?_⟩
  rw [ComplexFamily.invertible_iff, ComplexFamily.invertible_iff]
  exact fun h => c.inv_of_bijective s.cls s.gr h.1 h.2

end SurjectionFamily

end

end OAI.CategoryTheory.DG

/-! Strict extension of a module and its quotient by lifting into the cable dg category. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

namespace SurjectionFamily

open ComplexFamily DGModule
open DGCat.PathObject.AcyclicSurjection DGCat.HomComplex

set_option backward.isDefEq.respectTransparency false

variable {A B : DG.DGCat} {f : A ⟶ B} {M : DGModule A} {N : DGModule B}

/-- A module over A surjecting to the restriction of a module over B. -/
structure Input (f : A ⟶ B) (M : DGModule A) (N : DGModule B) where
  g : M ⟶ restrict f N
  surj a : Function.Surjective (g.app a)

namespace Input

variable (u : Input f M N)

def surjectionFamily : SurjectionFamily where
  I := A.Obj ⊕ B.Obj
  J := B.Obj
  q := Sum.elim f.obj id
  X := Sum.elim M.C N.C
  Y := N.C
  p := Sum.rec u.g.app (fun b => (N.C b).id)
  surj := by
    rintro (a|b)
    · exact u.surj a
    · exact fun y => ⟨y, rfl⟩

lemma surjectionFamily_q_surj : Function.Surjective u.surjectionFamily.q :=
  fun b => ⟨Sum.inr b, rfl⟩

lemma surjectionFamily_p_weakEq (hu : WeakEq u.g) (i : u.surjectionFamily.I) :
    (u.surjectionFamily.p i).QuasiIso := by
  rcases i with a|b
  · exact hu a
  · exact CochainMap.quasiIso_id _

def bottom : B ⟶ ComplexFamily.dg u.surjectionFamily.Y := classify N

def gTop (_ : Input f M N) (a b : A.Obj) := (classify M).map a b

def gBot (a b : A.Obj) := (f ≫ u.bottom).map a b

lemma comm (a b : A.Obj) (r : A.homComplex a b) :
    u.surjectionFamily.P (.inl a) (.inl b) (u.gTop a b r) =
      u.surjectionFamily.B (.inl a) (.inl b) (u.gBot a b r) := by
  refine ev_ext' (fun x => ?_)
  unfold P SurjectionFamily.B
  erw [ev_post, ev_pre]
  change u.g.app b ((DGCat.HomComplex.ev _ _).e (DGCat.HomComplex.curry (M.act a b) r) x) =
    (DGCat.HomComplex.ev _ _).e (DGCat.HomComplex.curry (N.act _ _) (f.map a b r)) (u.g.app a x)
  erw [ev_curry, ev_curry]
  exact u.g.linear r x

def start : A ⟶ u.surjectionFamily.dg where
  obj := Sum.inl
  map a b := Pullback.lift (u.gTop a b) _ _ (u.gBot a b) (u.comm a b)
  map_comp x y := u.surjectionFamily.ext ((classify M).map_comp x y) ((f ≫ u.bottom).map_comp x y)
  map_unit a := u.surjectionFamily.ext ((classify M).map_unit a) ((f ≫ u.bottom).map_unit a)

lemma start_snd : u.start ≫ u.surjectionFamily.snd = f ≫ u.bottom := rfl

lemma unpack_start : unpack (u.start ≫ u.surjectionFamily.fst) = M := unpack_classify M

lemma unpack_bottom : unpack u.bottom = N := unpack_classify N

private lemma cast_app {X X' Y Y' : DGModule A} (e : X = X') (e' : Y = Y')
    (k : X' ⟶ Y) (a : A.Obj) :
    HEq ((eqToHom e ≫ k ≫ eqToHom e').app a) (k.app a) := by
  subst e e'
  simp

private lemma heq_p {c : SurjectionFamily} {i j : c.I} (e : i = j) : HEq (c.p i) (c.p j) := by
  subst e; rfl

lemma extension (k : B ⟶ u.surjectionFamily.dg) (hk : f ≫ k = u.start)
    (bk : k ≫ u.surjectionFamily.snd = u.bottom) :
    ∃ (Q : DGModule B) (p : Q ⟶ N) (e : restrict f Q = M),
      (pull f).map p = eqToHom e ≫ u.g ∧
      (∀ b, Function.Surjective (p.app b)) ∧
      (WeakEq u.g → WeakEq p) := by
  let Q := unpack (k ≫ u.surjectionFamily.fst)
  have e : restrict f Q = M := by
    change unpack ((f ≫ k) ≫ u.surjectionFamily.fst) = M
    rw [hk, u.unpack_start]
  have bn : unpack (k ≫ u.surjectionFamily.snd) = N := by rw [bk, u.unpack_bottom]
  let p : Q ⟶ unpack (k ≫ u.surjectionFamily.snd) := {
    app := fun b => u.surjectionFamily.p (k.obj b)
    linear := fun r x => u.surjectionFamily.comm (k.map _ _ r) x
  }
  refine ⟨Q, p ≫ eqToHom bn, e, ?_, ?_, ?_⟩

  · have : eqToHom e.symm ≫ (pull f).map p ≫
        eqToHom (congrArg (restrict f) bn) = u.g := by
      apply Hom.ext
      intro a
      refine eq_of_heq ((cast_app _ _ _ _).trans ?_)
      exact heq_p (c := u.surjectionFamily) (congrArg (fun h => h.obj a) hk)
    rw [← this]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.map_comp,
      eqToHom_map]
  · suffices ∀ {Y : DGModule B} (h : _ = Y) b,
          Function.Surjective ((p ≫ eqToHom h).app b) from this bn
    rintro _ rfl b
    rw [eqToHom_refl, Category.comp_id]
    exact u.surjectionFamily.surj _
  · intro h
    exact WeakEq.comp (show WeakEq p from fun b => u.surjectionFamily_p_weakEq h _) (WeakEq.iso _)

end Input
end SurjectionFamily

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open DGModule ComplexFamily

set_option backward.isDefEq.respectTransparency false

variable {A B : DG.DGCat} {S : Denominators A} {f : A ⟶ B}

lemma ComplexFamily.invertsClasses_unpack {I : Type} {L : I → Cochain}
    (g : A ⟶ ComplexFamily.dg L) :
    InvertsClasses S g ↔ (unpack g).InvertsDenominators S := by
  unfold InvertsClasses DGModule.InvertsDenominators
  refine forall_congr' (fun s => forall_congr' (fun _ => ?_))
  have e : action (s.map g).cls = ((unpack g).act _ _).H.e s.cls :=
    LinearMap.ext (action_unpack _ _ _ _)
  erw [ComplexFamily.invertible_iff, e]

lemma ComplexFamily.invertsClasses_classify (M : DGModule A) :
    InvertsClasses S (classify M) ↔ M.InvertsDenominators S := by
  rw [invertsClasses_unpack, unpack_classify]

lemma DGModule.invertsDenominators_restrict (hf : InvertsClasses S f) (N : DGModule B) :
    (restrict f N).InvertsDenominators S := by
  rw [← unpack_classify N]
  exact (invertsClasses_unpack (f ≫ classify N)).mp (hf.post (classify N))

lemma LocalizingCell.extendModule (hf : LocalizingCell S f) {M : DGModule A}
    (hm : M.InvertsDenominators S) :
    ∃ N, restrict f N = M := by
  obtain ⟨k, hk⟩ := hf.extend (classify M) ((invertsClasses_classify M).mpr hm)
  refine ⟨unpack k, ?_⟩
  change unpack (f ≫ k) = M
  rw [hk, unpack_classify]

lemma SurjectionFamily.invertsClasses_iff (c : SurjectionFamily) (g : A ⟶ c.dg) :
    InvertsClasses S g ↔ InvertsClasses S (g ≫ c.fst) ∧ InvertsClasses S (g ≫ c.snd) := by
  simp only [InvertsClasses, HomogeneousClass.map_comp, c.invertible_iff, forall_and]

lemma LocalizingCell.liftModule (hf : LocalizingCell S f) {M : DGModule A}
    (hm : M.InvertsDenominators S)
    {N : DGModule B} (g : M ⟶ restrict f N) (hg : ∀ a, Function.Surjective (g.app a)) :
    ∃ (Q : DGModule B) (p : Q ⟶ N) (e : restrict f Q = M),
      (pull f).map p = eqToHom e ≫ g := by
  let u : SurjectionFamily.Input f M N := ⟨g, hg⟩
  have h : InvertsClasses S u.start := by
    rw [u.surjectionFamily.invertsClasses_iff, invertsClasses_unpack, u.unpack_start, u.start_snd]
    exact ⟨hm, hf.inverts.post u.bottom⟩
  obtain ⟨k, hk, bk⟩ := hf.liftSq u.start u.surjectionFamily.snd u.bottom u.start_snd.symm h
    u.surjectionFamily.surj_snd
  obtain ⟨Q, p, e, hp, _⟩ := u.extension k hk bk
  exact ⟨Q, p, e, hp⟩

end

end OAI.CategoryTheory.DG
