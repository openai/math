module

public import OAI.NumberTheory.BSD.C12.Diag.Neutral
public import OAI.NumberTheory.BSD.C12.Diag.Spec
public import OAI.NumberTheory.BSD.C12.Diag.Restricts
public import OAI.NumberTheory.BSD.C09.Chart.SubquotLink
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
import OAI.NumberTheory.BSD.Cat.Ultra.Localization
import OAI.NumberTheory.BSD.C06.Decor.Strict

/-!
# Neutral diagram calculus

The neutral data of an environment maps to diagrams:
* A map goes to a good map. While it need not lift to a sequence of maps
  between the chosen presentations, a fraction presentation suffices:
  both numerator and denominator induce obvious diagram maps.
* In particular, different presentations of the same neutral give diagrams
  related by a good identity isomorphism.
* Exactness: injections are strict embeddings, surjections strict projections.
* Compatibility with additive and tensor structure.
* Compatibility with restriction to subquotients.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.Deck

open AC

variable {G : PhaseGroup} {D : Deck G} {I : Type}

namespace Screen

section
variable (s : D.Screen I) (f : Facet)
variable {C K : I → D.A.Bundle} {x y : s.B.Bundle}
variable {l : s.tr.Link C x} {m : s.tr.Link K y}
variable (hC : ∀ i, (C i).Neutral) (hK : ∀ i, (K i).Neutral)

private theorem Rep.congr_pose {X : s.B.G.Obj} (r : s.Rep f X)
    (p : ∀ i z, (r.amb i).Pose (r.base i z).bundle)
    (h : D.SyncPose s.rate f p)
    (e : ∀ i z, r.pose i z = p i z) :
    r = { r with pose := p, sync := h } := by
  cases show r.pose = p from funext fun i => funext (e i)
  rfl

variable (l m) in
theorem plain_tens :
    (s.plain f l hC).tens (s.plain f m hK) =
      s.plain f (l.tens m) (fun i => (hC i).tens (hK i)) :=
  Rep.congr_pose s f ((s.plain f l hC).tens (s.plain f m hK)) _
    (s.plain f (l.tens m) (fun i => (hC i).tens (hK i))).sync
    (fun i _ => Bundle.Pose.full_tens_full (C i) (K i))

variable [s.Rules f]

theorem good_plain {g} (k : ∀ i, C i ⟶ᵦ K i)
    (h : l.fiber.relHom m.fiber (fun i => (k i).fiber) g) :
    (s.plain f l hC).Good (s.plain f m hK) g :=
  Rep.Good.obvious k (fun i _ => k i)
    (fun i _ => Pose.Desc.full (k i).fiber) (fun _ => h)

theorem goodIso_plain {e} (k : ∀ i, C i ≅ᵦ K i)
    (h : l.fiber.relIso m.fiber (fun i => (k i).fiber) e) :
    (s.plain f l hC).GoodIso (s.plain f m hK) e :=
  Rep.GoodIso.obvious k (fun i _ => k i)
    (fun i _ => Pose.DescIso.full (k i).fiber) (fun _ => h)

end

namespace Rep

variable {s : D.Screen I} {f : Facet} {X Y : s.B.G.Obj}
variable {r : s.Rep f X} {t : s.Rep f Y}

theorem Good.strict_semistable {g} (h : r.Good t g) {z a}
    (h₁ : (r.bundle z).Semistable a) (h₂ : (t.bundle z).Semistable a) :
    (r.form z).IsStrict (t.form z) g :=
  let k := (h.integral_bundle z).lift
  k.form_strict_iff.mpr (k.isStrict_semistable h₁ h₂)

theorem GoodIso.of_neutral [s.Rules f] {e : X ≅ₒ Y} (h : r.Good t e.hom)
    (h₁ : ∀ z, (r.bundle z).Neutral) (h₂ : ∀ z, (t.bundle z).Neutral) :
    r.GoodIso t e :=
  Embeds.goodIso ⟨h, fun z => ⟨h.strict_semistable (h₁ z) (h₂ z), e.injective⟩⟩

theorem GoodIso.rebase [s.Rules f] {e : X ≅ₒ Y} (h : r.GoodIso t e) :
    (r.rebase e).GoodIso t (.refl _) := by
  have := (r.goodIso_rebase e).symm.trans h
  rwa [Iso.symm_trans_self] at this

end Rep
end Screen

open Screen Rep

namespace Env

variable (E : D.Env I) (f : Facet)
variable {X Y : I → D.A.N.Obj} {x y : E.N.Obj}

section
variable [E.toScreen.Rules f]

private theorem good_neutOf_linked {l : E.PN.Link X x} {m : E.PN.Link Y y}
    {k : ∀ i, X i ⟶ₒ Y i} {g} (h : l.relHom m k g) :
    (E.neutOf f l).Good (E.neutOf f m) (E.view.map g) :=
  E.toScreen.good_plain f _ _ (fun i => D.A.nbMap (k i))
    (((E.compat_clearLink l).relHom (E.compat_clearLink m) h
      (fun i => D.A.nG.root_rel_map (k i))).mp (E.view.root_rel_map g))

theorem good_neutOf (l : E.PN.Link X x) (m : E.PN.Link Y y) (g : x ⟶ₒ y) :
    (E.neutOf f l).Good (E.neutOf f m) (E.view.map g) := by
  obtain ⟨_, n, _, _, hp, hk⟩ := E.ultra_PN.presents.fraction l m g
  have h := E.good_neutOf_linked f hp
  rw [AddFun.map_id] at h
  have hp' : (E.neutOf f n).Projects (E.neutOf f l) (E.view.obj x).id :=
    ⟨h, fun _ => Form.Projects.id _⟩
  exact hp'.cancel_good (E.good_neutOf_linked f hk)

theorem good_neut (g : x ⟶ₒ y) :
    (E.neut f x).Good (E.neut f y) (E.view.map g) :=
  E.good_neutOf f (E.nLink x) (E.nLink y) g

theorem goodIso_neut (e : x ≅ₒ y) :
    (E.neut f x).GoodIso (E.neut f y) (E.view.mapIso e) :=
  .of_neutral (E.good_neut f e.hom) (E.neutral_neut f _) (E.neutral_neut f _)

theorem neut_neutOf (l : E.PN.Link X x) :
    (E.neut f x).GoodIso (E.neutOf f l) (.refl _) :=
  .of_neutral
    (by
      have := E.good_neutOf f (E.nLink x) l x.id
      rw [E.view.map_id] at this
      exact this)
    (E.neutral_neut f _) (fun _ => E.B.nb_neutral _)

/-- Any bundle link compatible on fibers yields an isomorphic plain diagram. -/
theorem goodIso_plain (l : E.PN.Link X x) {B : E.B.Bundle}
    (m : E.tr.Link (fun i => D.A.nb (X i)) B) (e : E.view.Link x B.fiber)
    (h : E.sqn.Compat (fun i => D.A.nG.root (X i)) e l m.fiber) :
    (E.neut f x).GoodIso
      (E.toScreen.plain f m (fun _ => D.A.nb_neutral _)) e.iso := by
  have h' : (E.neutOf f l).GoodIso
      (E.toScreen.plain f m (fun _ => D.A.nb_neutral _)) e.iso := by
    apply E.toScreen.goodIso_plain f _ _ (fun i => .refl (D.A.nb (X i)))
    exact ((E.compat_clearLink l).relIso h l.rel_refl
      (fun i => (D.A.nG.root (X i)).rel_refl)).mp ((E.view.root x).rel_relink e.iso)
  exact (E.neut_neutOf f l).trans h'

/-- Monoidality constraints. -/
theorem neut_unit :
    (E.neut f E.N.unit).GoodIso (E.toScreen.unit f) E.view.unitIso :=
  E.goodIso_plain f E.PN.unitLink E.tr.unit E.view.unitLink E.monoidal_sqn.unit

theorem neut_tens (x y : E.N.Obj) :
    (E.neut f (x ⊗ₒ y)).GoodIso
      ((E.neut f x).tens (E.neut f y)) (E.view.tensIso x y) := by
  let l := E.nLink x
  let m := E.nLink y
  have eq : (E.neut f x).tens (E.neut f y) =
      E.toScreen.plain f ((E.clearLink l).tens (E.clearLink m))
        (fun _ => D.A.nb_neutral (_ ⊗ₒ _)) :=
    E.toScreen.plain_tens f (E.clearLink l) (E.clearLink m)
      (fun _ => D.A.nb_neutral _) (fun _ => D.A.nb_neutral _)
  rw [eq]
  refine E.goodIso_plain f (l.tens m) ((E.clearLink l).tens (E.clearLink m))
    ⟨E.view.tensIso x y⟩ ?_
  have h := E.monoidal_sqn.tens (E.compat_clearLink l) (E.compat_clearLink m)
  have left : (fun i => (D.A.nG.root (E.nSeq x i)).tens (D.A.nG.root (E.nSeq y i))) =
      (fun i => D.A.nG.root (E.nSeq x i ⊗ₒ E.nSeq y i)) :=
    funext fun _ => D.A.nG_root_tens ..
  have right : (E.view.root x).tens (E.view.root y) = ⟨E.view.tensIso x y⟩ := by
    apply AddFun.Link.ext
    apply Iso.ext_hom
    change ((E.view.obj x).id ⊗ₕ (E.view.obj y).id) ∘ₒ (E.view.tensIso x y).hom = (E.view.tensIso x y).hom
    rewrite [id_tens_id]
    rfl
  rw [left, right] at h
  exact h

theorem neut_prod (x y : E.N.Obj) :
    (E.neut f (x ×ₒ y)).GoodIso
      ((E.neut f x).prod (E.neut f y)) (E.view.prodIso x y) :=
  .of_neutral
    ((E.good_neut f (x.fst y)).prod (E.good_neut f (x.snd y)))
    (E.neutral_neut f _)
    (fun z => (E.neutral_neut f x z).prod (E.neutral_neut f y z))

theorem neut_pi {α : Type} [Finite α] (x : α → E.N.Obj) :
    (E.neut f (E.N.pi x)).GoodIso
      (Rep.pi fun i => E.neut f (x i)) (E.view.piIso x) :=
  .of_neutral
    (Good.pi fun i => E.good_neut f (eval x i))
    (E.neutral_neut f _)
    (fun z => Bundle.Neutral.pi fun i => E.neutral_neut f (x i) z)

/-! ### Exactness and arbitrary bases -/

open Function

theorem embeds_neut {g : x ⟶ₒ y} (h : Injective g) :
    (E.neut f x).Embeds (E.neut f y) (E.view.map g) :=
  ⟨E.good_neut f g, fun z => ⟨(E.good_neut f g).strict_semistable
    (E.neutral_neut f x z) (E.neutral_neut f y z), E.view.map_injective h⟩⟩

theorem projects_neut {g : x ⟶ₒ y} (h : Surjective g) :
    (E.neut f x).Projects (E.neut f y) (E.view.map g) :=
  ⟨E.good_neut f g, fun z => ⟨(E.good_neut f g).strict_semistable
    (E.neutral_neut f x z) (E.neutral_neut f y z), E.view.map_surjective h⟩⟩

theorem witness_neut (c : x.Cut) : (E.neut f x).Witness (E.view.cut c) := by
  have := (E.embeds_neut f c.incl_injective).witness_range
  rwa [← E.view.cut_range, Cut.range_incl] at this

variable {a b : E.B.G.Obj} {e : E.view.Link x a} {d : E.view.Link y b}

theorem good_neut_rel {g k} (h : e.relHom d g k) :
    ((E.neut f x).rebase e.iso).Good ((E.neut f y).rebase d.iso) k := by
  apply ((E.neut f x).goodIso_rebase e.iso).projects.cancel_good
  rw [← h.comm]
  exact ((E.neut f y).goodIso_rebase d.iso).hom.comp (E.good_neut f g)

theorem embeds_neut_rel {g k} (h : e.relHom d g k) (hg : Injective g) :
    ((E.neut f x).rebase e.iso).Embeds ((E.neut f y).rebase d.iso) k :=
  ⟨E.good_neut_rel f h,
    fun z => ⟨(E.good_neut_rel f h).strict_semistable
      ((E.neutral_neut f x z).transport e.iso)
      ((E.neutral_neut f y z).transport d.iso), h.injective hg⟩⟩

theorem projects_neut_rel {g k} (h : e.relHom d g k) (hg : Surjective g) :
    ((E.neut f x).rebase e.iso).Projects ((E.neut f y).rebase d.iso) k :=
  ⟨E.good_neut_rel f h,
    fun z => ⟨(E.good_neut_rel f h).strict_semistable
      ((E.neutral_neut f x z).transport e.iso)
      ((E.neutral_neut f y z).transport d.iso), h.surjective hg⟩⟩

theorem goodIso_neut_rel {i j} (h : e.relIso d i j) :
    ((E.neut f x).rebase e.iso).GoodIso ((E.neut f y).rebase d.iso) j :=
  ⟨E.good_neut_rel f h.hom, E.good_neut_rel f h.symm.hom⟩

theorem restricts_neut_rel {q q'} (h : e.relSubquot d q q') :
    ((E.neut f x).rebase e.iso).Restricts ((E.neut f y).rebase d.iso) q' :=
  ⟨(E.neut f q.span).rebase h.span.iso,
   E.embeds_neut_rel f h.incl q.incl_injective, E.projects_neut_rel f h.proj q.proj_surjective⟩

variable (e d)

theorem restricts_neut (q : x.Subquot y) :
    ((E.neut f x).rebase e.iso).Restricts
      ((E.neut f y).rebase d.iso) (e.subquot d q) :=
  E.restricts_neut_rel f (e.rel_subquot d q)

theorem witness_neut_rebase (c : x.Cut) :
    ((E.neut f x).rebase e.iso).Witness (e.cut c) := by
  have := (E.embeds_neut_rel f ((E.view.root c.sub).rel_map e c.incl)
    c.incl_injective).witness_range
  rw [← ((E.view.root c.sub).rel_map e c.incl).range.eq, Cut.range_incl] at this
  exact this

theorem neut_prod_rebase :
    ((E.neut f (x ×ₒ y)).rebase (e.prod d).iso).GoodIso
      (((E.neut f x).rebase e.iso).prod ((E.neut f y).rebase d.iso)) (.refl _) :=
  GoodIso.rebase ((E.neut_prod f x y).trans
    (((E.neut f x).goodIso_rebase e.iso).prod ((E.neut f y).goodIso_rebase d.iso)))

theorem neut_pi_rebase {α : Type} [Finite α] {x : α → E.N.Obj} {a : α → E.B.G.Obj}
    (e : ∀ i, E.view.Link (x i) (a i)) :
    ((E.neut f (E.N.pi x)).rebase (AddFun.Link.pi e).iso).GoodIso
      (Rep.pi fun i => (E.neut f (x i)).rebase (e i).iso) (.refl _) :=
  GoodIso.rebase ((E.neut_pi f x).trans
    (GoodIso.pi (fun i => (E.neut f (x i)).goodIso_rebase (e i).iso)))

theorem neut_unit_rebase :
    ((E.neut f E.N.unit).rebase E.view.unitLink.iso).GoodIso
      (E.toScreen.unit f) (.refl _) :=
  GoodIso.rebase (E.neut_unit f)

theorem allows_badge (g : x ⟶ₒ y) :
    (E.badge f x).Allows (E.badge f y) (E.view.map g) := by
  rw [badge, badge, Valid.allows_mark]
  exact E.good_neut f g

end

variable [DiagramAPI]

theorem neut_tens_rebase {a b : E.B.G.Obj} (e : E.view.Link x a) (d : E.view.Link y b) :
    ((E.neut f (x ⊗ₒ y)).rebase (e.tens d).iso).GoodIso
      (((E.neut f x).rebase e.iso).tens ((E.neut f y).rebase d.iso)) (.refl _) :=
  GoodIso.rebase ((E.neut_tens f x y).trans
    (((E.neut f x).goodIso_rebase e.iso).tens ((E.neut f y).goodIso_rebase d.iso)))

theorem transport_badge (e : x ≅ₒ y) :
    (E.badge f x).transport (E.view.mapIso e) = E.badge f y := by
  rw [badge, badge, Valid.transport_mark_iff]
  exact E.goodIso_neut f e

theorem badge_unit :
    (E.badge f E.N.unit).transport E.view.unitIso = E.toScreen.unitMark f := by
  rw [badge, unitMark, Valid.transport_mark_iff]
  exact E.neut_unit f

theorem badge_tens (x y : E.N.Obj) :
    (E.badge f (x ⊗ₒ y)).transport (E.view.tensIso x y) =
      (E.toScreen.tensorAs f (zero_add 0)).map (E.badge f x) (E.badge f y) := by
  rw [badge, badge, badge, tensorAs_mark, Valid.transport_mark_iff]
  exact E.neut_tens f x y

end Env
end OAI.NumberTheory.BSD.Deck
