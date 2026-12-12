import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.DGGrothendieck
import OAI.CategoryTheory.DG.Denominators
import OAI.CategoryTheory.DGCat.PathObject

/-!
The DG path object compares functors by homotopy equivalences and lifts compatible transformations.
-/

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! ## Loose paths -/

namespace Descent

open DGCat.PathObject

variable {A B C : DG.DGCat}
variable {x y z : A.Obj}

abbrev Path (A : DG.DGCat) : DGCat := mappingPath (𝟙 A)

namespace Path

abbrev src : Path A ⟶ A := source (𝟙 A)

abbrev dst : Path A ⟶ A := target (𝟙 A)

abbrev constMap : A ⟶ Path A := inclusion (𝟙 A)

theorem const_src : constMap ≫ src = 𝟙 A := source_inclusion (𝟙 A)

theorem const_dst : constMap ≫ dst = 𝟙 A := target_inclusion (𝟙 A)

theorem srcDK : DGCat.DKEquivalence (src (A := A)) := by
  refine ⟨quasi_source _, fun y => ⟨constant _ y, ⟨?_⟩⟩⟩
  exact DGCat.HCategory.toIso (a := ⟨y⟩) (b := ⟨y⟩) (Iso.refl _)

attribute [local instance] DGCat.relativeDK

theorem constDK : DGCat.DKEquivalence (constMap (A := A)) := by
  rw [← DGCat.weakEq_dk, ← WeakEq.left (g := src) srcDK, const_src]
  exact WeakEq.iso _

theorem dstDK : DGCat.DKEquivalence (dst (A := A)) := by
  rw [← DGCat.weakEq_dk, ← WeakEq.right (f := constMap) constDK, const_dst]
  exact WeakEq.iso _

theorem dstSurj : Function.Surjective (dst (A := A)).obj :=
  fun y => ⟨constant _ y, rfl⟩

theorem dstOn (p q : (Path A).Obj) :
    Function.Surjective (dst.map p q) :=
  surjective_snd _ _

end Path

variable {f : homComplex A x y} {g : homComplex A y z}

theorem Closed.compose (hf : Closed f) (hg : Closed g) :
    Closed (f ≫ₑ g) :=
  (pre hf z).maps_cycles hg

abbrev Closed.den (hf : Closed f) : HomogeneousClass A where
  src := x
  tgt := y
  deg := 0
  cls := (homComplex A x y).cl f hf.2
  gr := (homComplex A x y).cl_G _ hf.1

theorem den_map (F : A ⟶ B) (hf : Closed f) :
    Closed.den ((F.map x y).maps_cycles hf) = hf.den.map F := rfl

private theorem pre_h (hf : Closed f) (z : A.Obj)
    (w : (Morita.IndexedCategory.ofCategory A).cohomHom y z) :
    mapH (pre hf z) w = w ⋄ hf.den.cls := by
  obtain ⟨g, hg, rfl⟩ := (homComplex A y z).surj w
  rw [Morita.IndexedCategory.mul]
  dsimp only [Closed.den]
  rw [Pairing.H_cl]
  rfl

private theorem invH_aux {I : Type} (D : Morita.IndexedCategory I) {x y : I} (v : D.cohomHom x y) :
    Morita.IsInvertible v ↔ ∀ z, Function.Bijective (fun t : D.cohomHom y z => t ⋄ v) := by
  constructor
  · rintro ⟨u, hu⟩ z
    apply Function.bijective_iff_has_inverse.mpr
    exact ⟨fun t => t ⋄ u,
      fun t => by dsimp only; rw [Morita.cohomComp_assoc,hu.1,Morita.cohomComp_id],
      fun t => by dsimp only; rw [Morita.cohomComp_assoc,hu.2,Morita.cohomComp_id]⟩
  · intro h
    obtain ⟨u, hu⟩ := (h x).2 (D.one x)
    change u ⋄ v = _ at hu
    exact ⟨u, (h y).1 (by dsimp only; rw [Morita.cohomComp_assoc, hu, Morita.cohomComp_id, Morita.id_cohomComp]), hu⟩

theorem denInv_iff (hf : Closed f) :
    hf.den.Invertible ↔ ∀ z, (pre hf z).QuasiIso := by
  refine (invH_aux (Morita.IndexedCategory.ofCategory A) hf.den.cls).trans
    (forall_congr' fun z => ?_)
  rw [quasi_iff_total, funext (pre_h hf z)]

structure HomotopyEquiv (f : homComplex A x y) : Prop where
  closed : Closed f
  invertible : closed.den.Invertible

theorem HomotopyEquiv.turn (hf : HomotopyEquiv f) :
    ∀ z, (precomp z f hf.closed).QuasiIso :=
  (denInv_iff hf.closed).mp hf.invertible

theorem HomotopyEquiv.of_path (p : (Path A).Obj) : HomotopyEquiv p.arrow :=
  ⟨p.closed, (denInv_iff p.closed).mpr p.quasi_precomp⟩

theorem HomotopyEquiv.map (hf : HomotopyEquiv f) (F : A ⟶ B) : HomotopyEquiv (F.map _ _ f) :=
  ⟨(F.map _ _).maps_cycles hf.closed, hf.invertible.map F⟩

theorem IsEqUnit.homotopyEquiv (hf : IsEqUnit f) : HomotopyEquiv f := by
  cases hf
  exact HomotopyEquiv.of_path (constant _ _)

theorem HomotopyEquiv.compose (hf : HomotopyEquiv f) (hg : HomotopyEquiv g) :
    HomotopyEquiv (f ≫ₑ g) := by
  refine ⟨hf.closed.compose hg.closed, (denInv_iff _).mpr fun w => ?_⟩
  rw [show pre (hf.closed.compose hg.closed) w =
    (pre hf.closed w).comp (pre hg.closed w) from CochainMap.eq_of_apply_eq (fun h => compose_assoc f g h)]
  exact CochainMap.quasiIso_comp _ _ (hg.turn w) (hf.turn w)

theorem IsEqUnit.cancel {g' : homComplex A y z} (hf : IsEqUnit f)
    (h : f ≫ₑ g = f ≫ₑ g') : g = g' := by
  cases hf
  rwa [unit_compose, unit_compose] at h

theorem mapHom_inj_iff {s t : B.Obj} {F : A ⟶ B}
    (a : ObjEq F x s) (b : ObjEq F y t) {f' : homComplex A x y} :
    mapHom a b f = mapHom a b f' ↔ F.map x y f = F.map x y f' := by
  cases a; cases b; rfl

theorem mapHom_eqUnit {s t : B.Obj} {F : A ⟶ B}
    (h : IsEqUnit (F.map x y f))
    (a : ObjEq F x s) (b : ObjEq F y t) : IsEqUnit (mapHom a b f) := by
  cases a; cases b; exact h

theorem map_compose (F : A ⟶ B) (f : homComplex A x y) (g : homComplex A y z) :
    F.map _ _ (f ≫ₑ g) = F.map _ _ f ≫ₑ F.map _ _ g :=
  F.map_comp _ _

theorem compose_zero (f : homComplex A x y) (z : A.Obj) :
    f ≫ₑ (0 : homComplex A y z) = 0 := by simp [compose]

theorem zero_compose (x : A.Obj) (g : homComplex A y z) :
    (0 : homComplex A x y) ≫ₑ g = 0 := by simp [compose]

namespace Path

variable {p q r : (Path A).Obj}
variable {u : homComplex (Path A) p q} {v : homComplex (Path A) q r}

abbrev homotopy (u : homComplex (Path A) p q) : homComplex A p.src q.tgt := u.2.2

theorem arrow_ext {u' : homComplex (Path A) p q}
    (h₁ : src.map _ _ u = src.map _ _ u')
    (h₂ : dst.map _ _ u = dst.map _ _ u')
    (h₃ : homotopy u = homotopy u') : u = u' :=
  Prod.ext h₁ (Prod.ext h₂ h₃)

theorem homotopy_compose (u : homComplex (Path A) p q) (v : homComplex (Path A) q r) :
    homotopy (u ≫ₑ v) =
    (show homComplex A p.src r.tgt from src.map _ _ u ≫ₑ homotopy v) +
      (show homComplex A p.src r.tgt from homotopy u ≫ₑ (homComplex A q.tgt r.tgt).parity
          (dst.map _ _ v)) := rfl

theorem homotopy_d (u : homComplex (Path A) p q) :
    homotopy ((homComplex (Path A) p q).d u) =
      -(homComplex A p.src q.tgt).d (homotopy u) +
      (show homComplex A p.src q.tgt from src.map _ _ u ≫ₑ q.arrow) -
        (show homComplex A p.src q.tgt from p.arrow ≫ₑ dst.map _ _ u) := rfl

structure VerticalCycle (u : homComplex (Path A) p q) : Prop where
  closed : Closed u
  source_unit : IsEqUnit (src.map _ _ u)
  flat : homotopy u = 0

theorem VerticalCycle.unit (p : (Path A).Obj) : VerticalCycle ((Path A).unit p) :=
  ⟨unit_closed _ _, .refl _, rfl⟩

theorem VerticalCycle.comp (hu : VerticalCycle u) (hv : VerticalCycle v) :
    VerticalCycle (u ≫ₑ v) :=
  ⟨hu.closed.compose hv.closed, hu.source_unit.compose hv.source_unit, by
    rw [homotopy_compose, hv.flat, hu.flat, compose_zero, zero_compose, add_zero]⟩

theorem VerticalCycle.square (hu : VerticalCycle u) :
    src.map _ _ u ≫ₑ q.arrow = p.arrow ≫ₑ dst.map _ _ u := by
  have h := homotopy_d u
  have e : (homComplex (Path A) p q).d u = 0 := hu.closed.2
  rw [hu.flat, map_zero, neg_zero, zero_add, e] at h
  exact sub_eq_zero.mp h.symm

theorem VerticalCycle.uniq {u' : homComplex (Path A) p q} (hu : VerticalCycle u)
    (hu' : VerticalCycle u')
    (h : dst.map _ _ u = dst.map _ _ u') : u = u' :=
  arrow_ext (hu.source_unit.uniq hu'.source_unit) h (hu.flat.trans hu'.flat.symm)

theorem VerticalCycle.target {q' : (Path A).Obj} {u' : homComplex (Path A) p q'}
    (hu : VerticalCycle u) (hu' : VerticalCycle u')
    {s t : A.Obj} (a : ObjEq dst p s) (b : ObjEq dst q t) (b' : ObjEq dst q' t)
    (h : mapHom a b u = mapHom a b' u') : q = q' := by
  cases a; cases b
  have e : q.src = q'.src := hu.source_unit.eq.symm.trans hu'.source_unit.eq
  rcases q with ⟨x, y, k, hz, turn⟩
  rcases q' with ⟨x', y', k', hz', turn'⟩
  change y' = y at b'
  change x = x' at e
  subst y'
  subst x'
  change dst.map _ _ u = dst.map _ _ u' at h
  have c : src.map _ _ u ≫ₑ k = src.map _ _ u ≫ₑ k' := by
    calc
      _ = p.arrow ≫ₑ dst.map _ _ u := hu.square
      _ = p.arrow ≫ₑ dst.map _ _ u' := congrArg (Descent.compose p.arrow) h
      _ = src.map _ _ u' ≫ₑ k' := hu'.square.symm
      _ = _ := congrArg (fun a => a ≫ₑ k') (hu'.source_unit.uniq hu.source_unit)
  have : k = k' := hu.source_unit.cancel c
  cases this
  rfl

theorem VerticalCycle.eqUnit (hu : VerticalCycle u) (h : IsEqUnit (dst.map _ _ u)) :
    IsEqUnit u := by
  have : p = q :=
    (VerticalCycle.unit p).target hu (refl _ _) (refl _ _) h.eq.symm
      (IsEqUnit.uniq (.refl _) (mapHom_eqUnit h _ _))
  cases this
  rw [hu.uniq (VerticalCycle.unit _) (h.uniq (.refl _))]
  exact .refl _

theorem VerticalCycle.cancel {v' : homComplex (Path A) q r} (hu : VerticalCycle u)
    (h : dst.map _ _ v = dst.map _ _ v')
    (k : u ≫ₑ v = u ≫ₑ v') : v = v' := by
  apply arrow_ext _ h
  · have e := congrArg homotopy k
    rw [homotopy_compose, homotopy_compose, hu.flat, zero_compose, zero_compose, add_zero,
        add_zero] at e
    exact hu.source_unit.cancel e
  · exact hu.source_unit.cancel (congrArg (fun a => src.map _ _ a) k)

def ofHomotopyEquiv (hf : HomotopyEquiv f) : (Path A).Obj :=
  ⟨x, y, f, hf.closed, hf.turn⟩

variable (F : A ⟶ B)

abbrev node (p : (Path A).Obj) : (Path B).Obj :=
  ofHomotopyEquiv ((HomotopyEquiv.of_path p).map F)

def cell (p q : (Path A).Obj) :
    Hom (homComplex (Path A) p q) (homComplex (Path B) (node F p) (node F q)) where
  map := LinearMap.prodMap (F.map p.src q.src).map
    (LinearMap.prodMap (F.map p.tgt q.tgt).map (F.map p.src q.tgt).map)
  preservesDegree := by
    intro i u hu
    have h := (homotopyPullback_grade ..).mp hu
    exact (homotopyPullback_grade ..).mpr
      ⟨(F.map _ _).preservesDegree h.1, (F.map _ _).preservesDegree h.2.1, (F.map _ _).preservesDegree h.2.2⟩
  comm u := by
    apply arrow_ext
    · exact (F.map p.src q.src).comm _
    · exact (F.map p.tgt q.tgt).comm _
    · change F.map p.src q.tgt (homotopy ((homComplex (Path A) p q).d u)) =
        homotopy ((homComplex (Path B) (node F p) (node F q)).d _)
      rw [homotopy_d, homotopy_d, CochainMap.map_sub, CochainMap.map_add,
        CochainMap.map_neg, CochainMap.commute_d, map_compose, map_compose]
      rfl

def map : Path A ⟶ Path B where
  obj := node F
  map := cell F
  map_unit p := arrow_ext (F.map_unit _) (F.map_unit _) ((F.map p.src p.tgt).map_zero)
  map_comp := by
    intro p q r v u
    apply arrow_ext
    · exact map_compose F _ _
    · exact map_compose F _ _
    · change F.map p.src r.tgt (homotopy (u ≫ₑ v)) =
        homotopy (cell F p q u ≫ₑ cell F q r v)
      rw [homotopy_compose, homotopy_compose, CochainMap.map_add, map_compose, map_compose,
          Cochain.hom_parity]
      rfl

theorem map_src : map F ≫ src = src ≫ F := mapHom_ext (fun _ => rfl) (fun _ => rfl)

theorem map_dst : map F ≫ dst = dst ≫ F := mapHom_ext (fun _ => rfl) (fun _ => rfl)

theorem VerticalCycle.map (hu : VerticalCycle u) : VerticalCycle ((map F).map _ _ u) :=
  ⟨((Path.map F).map _ _).maps_cycles hu.closed, hu.source_unit.map F, by
    change F.map p.src q.tgt (homotopy u) = _
    rw [hu.flat, CochainMap.map_zero]⟩

end Path

end Descent

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

set_option backward.isDefEq.respectTransparency false

/-! ## Postcomposition of paths -/

namespace Descent

open DGCat.PathObject

variable {A B C D : DG.DGCat}

namespace Path

variable {p : (Path A).Obj} {z : A.Obj} {f : homComplex A p.tgt z} (hf : HomotopyEquiv f)

abbrev shift (hf : HomotopyEquiv f) : (Path A).Obj :=
  ofHomotopyEquiv ((HomotopyEquiv.of_path p).compose hf)

abbrev advance (hf : HomotopyEquiv f) : homComplex (Path A) p (shift hf) :=
  (A.unit p.src, f, 0)

theorem advance_verticalCycle : VerticalCycle (advance hf) := by
  refine ⟨(mem_cycles ..).mpr ⟨unit_closed _ _, hf.closed, Submodule.zero_mem _, ?_⟩, .refl _, rfl⟩
  change _ = (A.unit p.src ≫ₑ p.arrow ≫ₑ f) - (p.arrow ≫ₑ f : homComplex A p.src z)
  rw [unit_compose, map_zero, sub_self]

theorem push_exists {r : (Path A).Obj} {M : Cochain}
    (a : M ⟶ homComplex (Path A) p r) (b : M ⟶ homComplex A z r.tgt)
    (h : ∀ m : M, dst.map p r (a m) = f ≫ₑ b m) :
    ∃ s : M ⟶ homComplex (Path A) (shift hf) r,
      (∀ m : M, dst.map _ _ (s m) = b m) ∧
      ∀ m : M, advance hf ≫ₑ s m = a m := by
  let β := (LinearMap.snd ℂ (homComplex A p.tgt r.tgt).V (homComplex A p.src r.tgt).V).comp
    ((LinearMap.snd ℂ (homComplex A p.src r.src).V _).comp a.map)
  let g : M →ₗ[ℂ] homComplex (Path A) (shift hf) r :=
    ((src.map p r).map.comp a.map).prod (b.map.prod β)
  have head (m : M) : advance hf ≫ₑ g m = a m := by
    apply arrow_ext (unit_compose _) (h m).symm
    rw [homotopy_compose, (advance_verticalCycle hf).flat, zero_compose, add_zero]
    exact unit_compose _

  refine ⟨⟨g, ?_, ?_⟩, fun _ => rfl, head⟩
  · intro i m hm
    obtain ⟨h₁, _, h₃⟩ := (homotopyPullback_grade ..).mp (a.preservesDegree hm)
    exact (homotopyPullback_grade ..).mpr ⟨h₁, b.preservesDegree hm, h₃⟩
  · intro m
    apply (advance_verticalCycle hf).cancel (b.comm m)
    rw [head]
    exact (a.comm m).trans
      ((congrArg _ (head m).symm).trans
        ((pre (advance_verticalCycle hf).closed _).comm (g m)).symm)

end Path

/-- Naturality condition (for families of closed degree-zero arrows, closedness and degree
imposed separately). -/
def Natural (F G : D ⟶ A) (u : ∀ i, homComplex A (F.obj i) (G.obj i)) : Prop :=
  ∀ ⦃i j⦄ (f : homComplex D i j),
    F.map _ _ f ≫ₑ u j = u i ≫ₑ G.map _ _ f

open Path

theorem compObjEq {F : D ⟶ A} {p : A ⟶ B} {g : D ⟶ B}
    (e : F ≫ p = g) (i : D.Obj) : ObjEq p (F.obj i) (g.obj i) := by
  cases e; rfl

theorem mapHom_compObjEq {F : D ⟶ A} {p : A ⟶ B} {g : D ⟶ B}
    (e : F ≫ p = g) {i j : D.Obj} (f : homComplex D i j) :
    mapHom (compObjEq e i) (compObjEq e j) (F.map _ _ f) = g.map _ _ f := by
  cases e; rfl

variable {F F' F'' : D ⟶ Path A} {g g' g'' : D ⟶ A}

def LiftsOverTarget (e : F ≫ dst = g) (e' : F' ≫ dst = g')
    (t : ∀ i, homComplex A (g.obj i) (g'.obj i)) : Prop :=
  ∃ u : ∀ i, homComplex (Path A) (F.obj i) (F'.obj i),
    Natural F F' u ∧ (∀ i, VerticalCycle (u i)) ∧
    ∀ i, mapHom (compObjEq e i) (compObjEq e' i) (u i) = t i

theorem LiftsOverTarget.exists_lift (e : F ≫ dst = g)
    (t : ∀ i, homComplex A (g.obj i) (g'.obj i))
    (ht : Natural g g' t) (h : ∀ i, HomotopyEquiv (t i)) :
    ∃ (F' : D ⟶ Path A) (e' : F' ≫ dst = g'), LiftsOverTarget e e' t := by
  cases e
  let q (i : D.Obj) : (Path A).Obj := shift (p := F.obj i) (h i)
  let u (i : D.Obj) : homComplex (Path A) (F.obj i) (q i) := advance (h i)
  have hu (i) : VerticalCycle (u i) := advance_verticalCycle _
  have row (i j : D.Obj) :
      ∃ s : homComplex D i j ⟶ homComplex (Path A) (q i) (q j),
        (∀ f, dst.map _ _ (s f) = g'.map _ _ f) ∧
        ∀ f, u i ≫ₑ s f = F.map _ _ f ≫ₑ u j :=
    push_exists (p := F.obj i) (h i)
      ((F.map i j : homComplex D i j ⟶ _) ≫ postcomp _ (u j) (hu j).closed)
      (g'.map i j) (fun f => ht f)
  choose s hd hs using row

  let F' : D ⟶ Path A := {
    obj := q
    map := s
    map_unit i := by
      apply (hu i).cancel
      · rw [hd, g'.map_unit]
        rfl
      · rw [hs, F.map_unit, unit_compose, compose_unit]
    map_comp := by
      intro i j k b a
      change s i k (a ≫ₑ b) = s i j a ≫ₑ s j k b
      apply (hu i).cancel
      · rw [map_compose, hd, hd, hd]
        exact map_compose g' a b
      · rw [hs, map_compose, compose_assoc, ← compose_assoc (u i), hs, compose_assoc, hs] }
  exact ⟨F', mapHom_ext (fun _ => rfl) (fun f => hd _ _ f), u,
    fun {_ _} f => (hs _ _ f).symm, hu, fun _ => rfl⟩

variable {e : F ≫ dst = g} {e' : F' ≫ dst = g'}
  {t : ∀ i, homComplex A (g.obj i) (g'.obj i)}

theorem LiftsOverTarget.uniq {e'' : F'' ≫ dst = g'}
    (h' : LiftsOverTarget e e' t) (h'' : LiftsOverTarget e e'' t) : F' = F'' := by
  obtain ⟨u, un, ug, ut⟩ := h'
  obtain ⟨v, vn, vg, vt⟩ := h''
  have eqn : F'.obj = F''.obj := funext (fun i =>
    (ug i).target (vg i) (compObjEq e i) (compObjEq e' i) (compObjEq e'' i)
      ((ut i).trans (vt i).symm))
  rcases F' with ⟨q, s, a, b⟩
  rcases F'' with ⟨q', s', a', b'⟩
  change q = q' at eqn
  cases eqn
  have eq : u = v := funext (fun i =>
    (ug i).uniq (vg i)
      ((mapHom_inj_iff (compObjEq e i) (compObjEq e' i)).mp ((ut i).trans (vt i).symm)))
  cases eq
  refine mapHom_ext (fun _ => rfl) ?_
  intro i j f
  change s i j f = s' i j f
  exact (ug i).cancel
    ((mapHom_inj_iff (compObjEq e' i) (compObjEq e' j)).mp
      ((mapHom_compObjEq e' f).trans (mapHom_compObjEq e'' f).symm))
    ((un f).symm.trans (vn f))

theorem LiftsOverTarget.unit (e : F ≫ dst = g) :
    LiftsOverTarget e e (fun i => A.unit (g.obj i)) :=
  ⟨fun i => (Path A).unit (F.obj i),
    fun {_ _} _ => (compose_unit _).trans (unit_compose _).symm,
    fun _ => .unit _, fun _ => mapHom_unit _⟩

theorem LiftsOverTarget.then {e'' : F'' ≫ dst = g''}
    {t' : ∀ i, homComplex A (g'.obj i) (g''.obj i)}
    (h : LiftsOverTarget e e' t) (k : LiftsOverTarget e' e'' t') :
    LiftsOverTarget e e'' (fun i => t i ≫ₑ t' i) := by
  obtain ⟨u, un, ug, ut⟩ := h
  obtain ⟨v, vn, vg, vt⟩ := k
  refine ⟨fun i => u i ≫ₑ v i, ?_, fun i => (ug i).comp (vg i), ?_⟩
  · intro i j f
    rw [← compose_assoc, un, compose_assoc, vn, compose_assoc]
  · intro i
    rw [mapHom_compose _ (compObjEq e' i), ut, vt]

theorem LiftsOverTarget.pre (h : LiftsOverTarget e e' t) (a : C ⟶ D) :
    LiftsOverTarget (show (a ≫ F) ≫ dst = a ≫ g by rw [Category.assoc, e])
      (show (a ≫ F') ≫ dst = a ≫ g' by rw [Category.assoc, e'])
      (fun i => t (a.obj i)) := by
  obtain ⟨u, un, ug, ut⟩ := h
  exact ⟨fun i => u (a.obj i), fun {_ _} f => un (a.map _ _ f),
    fun i => ug (a.obj i), fun i => ut (a.obj i)⟩

end Descent

end

end OAI.CategoryTheory.DG
