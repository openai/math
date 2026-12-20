module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.AbPush
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Edge

import OAI.NumberTheory.Transcendence.Geo.Topos.PushBCSingle
import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit
import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift

/-!
# Low-degree Leray

We use the edge/cartesian truncation machinery of `OAI.NumberTheory.Transcendence.MixedTate.Andre.Edge`;
no spectral sequence formalism needed. The split case is designed for the Brauer
group argument on a fibered surface with a section.

* `AbSh.Arrow.IsPush.injective_H_one`, `exact_lerayEdge`: for f:X→Y and A on X,
  0 → H¹(Y,f_* A) → H¹(X,A) → Γ(Y,R¹f_* A) is exact.
* If there is a section splitting the map of coefficients,
  `split_low` also gives surjectivity on the right and embeds H¹(Y,R¹f_* A)
  into H²(X,A).

For the second bullet we work in the base topos. There is a projection
m:P→D with P=Rf_* A, D the Godement resolution of f_* A and m inducing
an isomorphism on sheaf H⁰. The square with truncations in degrees ≥1
is homotopy cartesian, and truncation of D is acyclic. Thus hypercohomology of
trunc P embeds in hypercohomology of P as the kernel on D. Using
the edge Γ(H¹ P) identity (`edge_lift`) we get surjectivity. Using the
inclusion of H¹(P)[-1] into trunc P we get the desired embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {X Y : Site}

abbrev Geom.higher (f : Geom X Y) (A : AbSh X) (i : ℤ) :=
  (f.Rpush (A.single 0)).H i

def Geom.lerayEdge (f : Geom X Y) (A : AbSh X) (i : ℤ) :
    A.H i →+ (f.higher A i).Sections :=
  ((f.Rpush (A.single 0)).edge i).comp ((f.leray _).H i)

lemma Geom.lerayEdge_apply (f : Geom X Y) (A : AbSh X) (i : ℤ) (x) (p) :
    f.lerayEdge A i x p () = (f.toStalk (A.single 0) p).H i x := by
  let U := Sh.const Y Unit
  let P := f.Rpush (A.single 0)
  have e : (P.coEdge U p ()).comp (f.leray (A.single 0)) = f.toStalk (A.single 0) p := by
    change ((P.stalkRetraction p).comp (P.god.globalEval p)).comp _ = f.toStalk (A.single 0) p
    unfold P
    rw [Cx.Hom.comp_assoc, f.globalEval_leray, ← Cx.Hom.comp_assoc,
      CxSh.stalkRetraction_augment, Cx.Hom.id_comp]
  rw [← e, Cx.Hom.comp_H]
  rfl

namespace AbSh.Arrow.IsPush

variable {A : AbSh X} {B : AbSh Y} {u : B.Arrow A} {f : Geom X Y}

private lemma low (h : u.IsPush) (e : u.base = f) :
    (f.Radjoint (u.single 0) e).QisoLE 0 := by
  subst f
  exact (u.base.pushToR_qisoLE (AbSh.single.isGE A 0)).comp
    (fun p i _ => (h.single 0).qiso_adjoint p i)

private lemma stalk_zero (B : AbSh Y) (p) :
    Subsingleton (((B.single 0).stalk p).H 1) :=
  (AbSh.single.isLE B 0).H p 1 (by decide)

private lemma square (u : B.Arrow A) (e : u.base = f) (x) :
    (f.leray (A.single 0)).H 1 (u.H 1 x) =
      (f.Radjoint (u.single 0) e).rg.H 1 x :=
  f.leray_Radjoint_H (AbSh.single.boundedBelow A 0) (u.single 0) e 1 x

private lemma aux (n : ℤ) {P : CxSh Y} {Q : CxSh Y} (m : P.Hom Q)
    (z : ∀ p, Subsingleton ((P.stalk p).H (n+1))) (h : m.QisoLE n) :
    Injective (m.rg.H (n+1)) ∧ Function.Exact (m.rg.H (n+1)) (Q.edge (n+1)) := by
  have l : ∀ p j, j < n+1 → Bijective ((m.app p).H j) :=
    fun p j hj => h p j (by omega)
  constructor
  · rw [injective_iff_map_eq_zero]
    exact fun x hx => m.zero_of_edge_zero l x hx (fun p => (z p).allEq ..)
  intro y
  constructor
  · intro ey
    obtain ⟨x, -, hx⟩ := (m.edge_lift l 0 y (by
      intro p
      rw [ey]
      exact map_zero _)).exists
    exact ⟨x,hx⟩
  · rintro ⟨x,rfl⟩
    calc
      _ = (m.H (n+1)).onSection _ (P.edge (n+1) x) := m.edgeOn _ x
      _ = _ := by
        rw [show P.edge (n+1) x = 0 from Sheets.Hom.ext (funext₂ fun p _ => (z p).allEq ..)]
        exact map_zero ((m.H (n+1)).onSection (Sh.const Y Unit))

private lemma transfer {P : Type*} {Q : Type*} {T : Type*} {R : Type*} [Zero T]
    (a : P → Q) (b : Q → T) (L : R → Q) (w : P → R)
    (e : Injective a ∧ Function.Exact a b) (l : Bijective L)
    (sq : ∀ x, L (w x) = a x) :
    Injective w ∧ Function.Exact w (fun y => b (L y)) := by
  refine ⟨fun _ _ h => e.1 (by rw [← sq, ← sq, h]), fun y => (e.2 (L y)).trans ?_⟩
  exact exists_congr fun x => by rw [← sq, l.injective.eq_iff]

private lemma firstStep (h : u.IsPush) (e : u.base = f) :
    Injective (u.H 1) ∧ Function.Exact (u.H 1) (f.lerayEdge A 1) :=
  transfer ((f.Radjoint (u.single 0) e).rg.H 1) ((f.Rpush (A.single 0)).edge 1)
    ((f.leray (A.single 0)).H 1) (u.H 1)
    (aux 0 _ (stalk_zero B) (h.low e)) (f.leray_qiso (AbSh.single.boundedBelow A 0) 1)
    (square u e)

lemma injective_H_one (h : u.IsPush) : Injective (u.H 1) :=
  (h.firstStep rfl).1

lemma exact_lerayEdge (h : u.IsPush) (e : u.base = f) :
    Function.Exact (u.H 1) (f.lerayEdge A 1) :=
  (h.firstStep e).2

private lemma cxCart {A : Cx} {B : Cx} {C : Cx} {D : Cx} {t : A ⟶ₖ B}
    {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}
    (c : Cx.IsCart t l r b) (z : ∀ i, Subsingleton (D.H i)) (i) :
    ∃ u : B.H i →+ A.H i, Injective u := by
  choose p h k using fun x : B.H i =>
    (c.mid_exact x 0).mp ((z i).allEq ..)
  refine ⟨.mk' p (fun x y => c.joint_inj (sub_add_cancel i 1) (z _)
    (by rw [h,map_add,h,h]) (by rw [k,map_add,k,k,add_zero])), ?_⟩
  exact LeftInverse.injective (g := (t.H i)) h

private lemma trunc_empty {D : CxSh Y} (d : D.IsHLE 0) (i) :
    Subsingleton ((D.truncGE 1).Rsections.H i) := by
  have z : (0 : (D.truncGE 1).Hom (D.truncGE 1)).Qiso := by
    intro p j
    have s : Subsingleton (((D.truncGE 1).stalk p).H j) := by
      rcases lt_or_ge j 1 with h|h
      · exact CxSh.truncGE.isGE.H p j h
      · have := d p j (by omega)
        exact (Cx.truncGE.H_bijective (X := D.stalk p) h).surjective.subsingleton
    exact Cx.bijective_of_subsingletons _ s s
  have h := (z.rg i).injective
  rw [CxSh.Hom.rg_zero, Cx.Hom.zero_H] at h
  exact ⟨fun _ _ => h rfl⟩

private lemma incl_embedding (P : CxSh Y) :
    ∃ m : (P.H 1).H 1 →+ (P.truncGE 1).Rsections.H 2, Injective m := by
  have h : (CxSh.truncGE.incl P 1).QisoLE 1 := by
    intro p i hi
    rcases hi.eq_or_lt with rfl|l
    · exact Cx.truncGE.incl_H_bijective
    exact Cx.bijective_of_subsingletons _ ((AbSh.single.isGE _ 1).H p i l)
      (CxSh.truncGE.isGE.H p i l)
  have hi := (aux 1 _ (fun p => (AbSh.single.isLE _ _).H p 2 (by decide)) h).1
  let e := ((P.H 1).shiftEquiv (show (1:ℤ)+1 = 2 from rfl)).symm
  exact ⟨((CxSh.truncGE.incl P 1).rg.H 2).comp e.toAddMonoidHom, hi.comp e.injective⟩

private lemma split_aux {P : CxSh Y} {D : CxSh Y}
    (m : P.Hom D) (h : m.QisoLE 0) (d : D.IsHLE 0) :
    Surjective (P.edge 1) ∧ ∃ t : (P.H 1).H 1 →+ P.Rsections.H 2, Injective t := by
  have l : ∀ p j, j < 1 → Bijective ((m.app p).H j) :=
    fun p j hj => h p j (by omega)
  constructor
  · intro s
    obtain ⟨x,hx,-⟩ := (m.edge_lift l s 0
      (fun p => (d p 1 (by decide)).allEq ..)).exists
    exact ⟨x,hx⟩
  · obtain ⟨u, hu⟩ :=
      cxCart ((CxSh.truncGE.isCart_iff m 1).mpr l).rg (trunc_empty d) 2
    obtain ⟨v, hv⟩ := incl_embedding P
    exact ⟨u.comp v, hu.comp hv⟩

private lemma projection {P : CxSh Y} {Q : CxSh X}
    (w : P.Arrow Q) (e : w.base = f) (v : Q.Arrow P) (c : v.comp w = .id _)
    (h : (f.Radjoint w e).QisoLE 0) (bound : P.BoundedBelow) :
    ∃ m : (f.Rpush Q).Hom P.god, m.QisoLE 0 := by
  let a := v.god.comp (f.Rcounit Q)
  have base : a.base = .id _ := by
    change f.comp v.base = _
    rw [← e]
    exact congrArg CxSh.Arrow.base c
  refine ⟨a.vertical base, h.cancel_right ?_⟩
  have eq : (a.vertical base).comp (f.Radjoint w e) = P.augment := by
    apply CxSh.Hom.arrow_injective
    rw [CxSh.Hom.comp_arrow, CxSh.Arrow.arrow_vertical]
    unfold a
    rw [CxSh.Arrow.comp_assoc, Geom.Rcounit_Radjoint, ← CxSh.Arrow.comp_assoc,
      ← v.augment, CxSh.Arrow.comp_assoc, c, CxSh.Arrow.comp_id]
  rw [eq]
  exact (P.augment_qiso bound).qisoLE 0

private lemma god_zero (B : AbSh Y) : (B.single 0).god.IsHLE 0 := by
  intro p i hi
  have := (AbSh.single.isLE B 0).H p i hi
  exact ((B.single 0).augment_qiso (AbSh.single.boundedBelow B 0) p i).surjective.subsingleton

/-- If the edge pullback is split by a section, then:
* `H¹(A)` maps onto global sections of `R¹f_*A`;
* `H¹(R¹f_*A)` embeds in `H²(A)`.
-/
lemma split_low (h : u.IsPush) (e : u.base = f) (v : A.Arrow B) (c : v.comp u = .id B) :
    Surjective (f.lerayEdge A 1) ∧ ∃ m : (f.higher A 1).H 1 →+ A.H 2, Injective m := by
  obtain ⟨m, hm⟩ := projection (u.single 0) e (v.single 0)
    (by rw [← single_comp, c, single_id])
    (h.low e) (AbSh.single.boundedBelow B 0)
  obtain ⟨s, t, injective⟩ := split_aux m hm (god_zero B)
  have l := f.leray_qiso (AbSh.single.boundedBelow A 0)
  let b := (AddEquiv.ofBijective _ (l 2)).symm
  exact ⟨s.comp (l 1).surjective, b.toAddMonoidHom.comp t, b.injective.comp injective⟩

end AbSh.Arrow.IsPush

section BaseChange

variable {X' Y' : Site} {f : Geom X Y} {g : Geom X' Y'}
  {i : Geom Y' Y} {j : Geom X' X}
  {A : AbSh X} {A' : AbSh X'}

namespace AbSh.Arrow

/-- Arrow on higher direct images. -/
@[implicit_reducible]
def higher (a : A.Arrow A') (w : i.comp g = f.comp a.base) (n : ℤ) :
    (f.higher A n).Arrow (g.higher A' n) :=
  ((a.single 0).Rpush _ _ _ w).H n

@[simp] lemma higher_base (a : A.Arrow A') (w : i.comp g = f.comp a.base) (n : ℤ) :
    (a.higher w n).base = i := rfl

lemma higher_edge (a : A.Arrow A') (w : i.comp g = f.comp a.base) (n : ℤ)
    (x : A.H n) (p : Y'.pt) :
    (a.higher w n).app p (f.lerayEdge A n x (i p) ()) =
      g.lerayEdge A' n (a.H n x) p () := by
  rw [Geom.lerayEdge_apply, Geom.lerayEdge_apply]
  have h := Cx.Hom.congr_H ((a.single 0).toStalk w p) x
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H] at h
  exact h

lemma IsPull.higher {a : A.Arrow A'} (ha : a.IsPull)
    {w : i.comp g = f.comp a.base} (bc : Geom.BaseChange w (A.single 0)) (n) :
    (a.higher w n).IsPull :=
  fun p => bc.arrow (a.single 0) rfl (ha.single 0) p n

end AbSh.Arrow

lemma Geom.Vanishes.lerayEdge_zero {w : i.comp g = f.comp j}
    {n : ℤ} {x : A.H n} (h : j.Vanishes x) (bc : Geom.BaseChange w (A.single 0))
    (p : Y'.pt) :
    f.lerayEdge A n x (i p) () = 0 := by
  apply ((j.isPull_pullAbArrow A).higher bc n p).1
  rw [map_zero, AbSh.Arrow.higher_edge, h.apply _ rfl, map_zero]
  rfl

lemma AbSh.Arrow.IsPush.vanishes_iff {w : i.comp g = f.comp j}
    {B : AbSh Y} {u : B.Arrow A} (h : u.IsPush) (e : u.base = f)
    (bc : Geom.PushBaseChange w (A.single 0)) (x : B.H 1) :
    j.Vanishes (u.H 1 x) ↔ i.Vanishes x := by
  obtain ⟨v, -, hv, sq⟩ := h.base_change _ (j.isPull_pullAbArrow A)
    _ (i.isPull_pullAbArrow B) e rfl rfl bc
  rw [Geom.Vanishes, Geom.Vanishes, ← AddMonoidHom.comp_apply,
    ← comp_H, ← sq, comp_H, AddMonoidHom.comp_apply]
  exact map_eq_zero_iff _ hv.injective_H_one

end BaseChange
end OAI.NumberTheory.Transcendence
