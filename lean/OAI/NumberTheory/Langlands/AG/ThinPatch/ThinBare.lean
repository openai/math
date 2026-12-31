module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.ThinGraph
public import OAI.NumberTheory.Langlands.AG.ArrowTransport.Realize
public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Bare fpqc-sheaf descent for thin patches
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}


namespace ThinPatch

open Langlands

variable {t : Param X} {f : U ⟶ X} {p : Y ⟶ U}

structure Turn (t : Param X) (f : U ⟶ X) (p : Y ⟶ U) where
  act : Source f p ⟶ Y
  proj : act ≫ p = pb.snd _ _
  special {A : CommAlgCat.{0} k} (ha : IsField A) (z : Source f p A) (d : t.val (f.app z.1.2) = 0) :
    act.app z = z.1.1

variable (m : Turn t f p)

namespace Turn

lemma fixed {g : Z ⟶ Source f p} {i : Z ⟶ Y}
    (hz : Reduced Z) (sep : Separated p) (hp : IsoUnit (t.over f) p)
    (w : g ≫ pb.snd _ _ = i ≫ p)
    (h : ∀ A, IsField (A : CommAlgCat.{0} k) → ∀ z : Z A,
      t.val (f.app (g.app z).1.2) = 0 → (g.app z).1.1 = i.app z) :
    g ≫ m.act = i := by
  refine sep.eq_on_fields hz (by rw [Category.assoc, m.proj, w]) fun A ha z => ?_
  let := ha.toField
  by_cases d : t.val (f.app (g.app z).1.2) = 0
  · exact (m.special ha _ d).trans (h _ ha z d)
  exact (hp _ (show IsUnit (t.val _) from isUnit_iff_ne_zero.mpr d)).unique
    (congrArg (fun u => Hom.app u (g.app z)) m.proj)
    (congrArg (fun u => Hom.app u z) w.symm)

def rel (y y' : Y A) : Prop :=
  ∃ z : Source f p A, z.1.1 = y ∧ m.act.app z = y'

lemma proj_app (z : Source f p A) : p.app (m.act.app z) = z.1.2 :=
  congrArg (fun u => Hom.app u z) m.proj

lemma move (y : Y A) (v : U A) (e : f.app (p.app y) = f.app v) :
    ∃! y', m.rel y y' ∧ p.app y' = v := by
  let z : Source f p A := ⟨⟨y, v⟩, e⟩
  refine ⟨_, ⟨⟨z, rfl, rfl⟩, m.proj_app z⟩, ?_⟩
  rintro _ ⟨⟨w, h, rfl⟩, d⟩
  exact congrArg _ (Subtype.ext (Prod.ext h ((m.proj_app w).symm.trans d)))

abbrev Pair (f : U ⟶ X) (p : Y ⟶ U) :=
  pb (pb.fst (p ≫ f) f) (pb.fst (p ≫ f) f)

def slide : Pair f p ⟶ Source f p where
  app z := ⟨⟨m.act.app z.1.1, z.1.2.1.2⟩,
    show f.app (p.app _) = _ from by
      rw [m.proj_app]
      exact z.1.1.2.symm.trans ((congrArg _ z.2).trans z.1.2.2)⟩
  naturality _ _ := Subtype.ext (Prod.ext (m.act.naturality ..) rfl)

def transport (hy : Reduced Y) (h : Reduced (Pair f p))
    (sep : Separated p) (hp : IsoUnit (t.over f) p) : ArrowTransport f p where
  rel := m.rel
  move := m.move
  map := by
    rintro A B φ _ _ ⟨z, rfl, rfl⟩
    exact ⟨(Source f p).map φ z, rfl, m.act.naturality ..⟩
  refl y := by
    let g : Y ⟶ Source f p := pb.lift (𝟙 _) p (Category.id_comp _)
    have e : g ≫ m.act = 𝟙 Y := m.fixed hy sep hp rfl (by intros; rfl)
    exact ⟨g.app y, rfl, congrArg (fun u => Hom.app u y) e⟩
  swizzle := by
    have eq : m.slide ≫ m.act = pb.snd _ _ ≫ m.act := by
      refine m.fixed h sep hp (by rw [Category.assoc, m.proj]; ext; rfl) ?_
      intro B hb z d
      exact (m.special hb _ (by
        rw [(m.slide.app z).property.symm] at d
        change t.val (f.app (p.app (m.act.app _))) = _ at d
        rwa [m.proj_app] at d)).trans (z.2.trans (m.special hb z.1.2 d).symm)
    rintro A _ _ _ ⟨z, rfl, rfl⟩ ⟨w, e, rfl⟩
    let q : Pair f p A := ⟨⟨z, w⟩, e.symm⟩
    exact ⟨m.slide.app q, rfl, congrArg (fun u => Hom.app u q) eq⟩

end Turn

lemma turnOfGraph (sep : Separated (p ≫ f))
    (g : Source f p ⟶ Ambient f p) (e : g ≫ focus f p = 𝟙 _)
    (h : ∀ x, ptMap g x ∈ graph t f p) : Nonempty (Turn t f p) := by
  refine ⟨⟨g ≫ pb.snd _ _, ?_, ?_⟩⟩
  · rw [Category.assoc, (focus_pb f p).w, ← Category.assoc, e, Category.id_comp]
  intro A ha z d
  have eq : (g.app z).1.1 = z.1.1 :=
    congrArg (fun (u : Source f p ⟶ Source f p) => (Hom.app u z).1.1) e
  have l : f.app (p.app z.1.1) = f.app z.1.2 := z.2
  exact (graph_zero sep ha (t := t) (g.app z) (fun q => h (point z q))
    (by rw [eq, l, d])).symm.trans eq

lemma bare {l : ℕ} [Fact l.Prime] [ZeroCast k l] [PerfectRing k l]
    (api : HasSchemeRed k) (hx : PlotPerfect l X)
    [FpqcSheaf X] [IsPerfect l U] [IsPerfect l Y]
    (hf : Thin t f) (aff : Affine f) (hp : IsoUnit (t.over f) p)
    (rep : Representable p) (uc : UniversallyClosed p) (sep : Separated p) :
    ∃ (Z : Space k) (q : Z ⟶ X) (i : Y ⟶ Z),
      FpqcSheaf Z ∧ IsoUnit t q ∧ IsPullback i p q f := by
  have := hx.perfect
  have := aff.representable.relFpqc.dom
  have := rep.relFpqc.dom
  have hy := hx.of_rep (rep.comp aff.representable)
  have sq := pb.isPullback (p ≫ f) f
  have := sq.isPerfect l
  have := (pb.isPullback (p ≫ f) (p ≫ f)).isPerfect l
  have r := aff.representable.base sq.flip
  have hs := hy.of_rep r
  have sep' := sep.comp aff.separated
  obtain ⟨g, e, d⟩ := (branch hf sep' hp).section_exists api
    (rep.base (focus_pb f p)) (uc.base (focus_pb f p)) (sep.base (focus_pb f p)) hs
  obtain ⟨m⟩ := turnOfGraph sep' g e d
  have sq' := pb.isPullback (pb.fst (p ≫ f) f) (pb.fst (p ≫ f) f)
  have := sq'.isPerfect l
  let T := m.transport hy.reduced (hs.of_rep (r.base sq')).reduced sep hp
  obtain ⟨R⟩ := T.exists_realization aff
  refine ⟨R.Z, R.proj, R.inMap, R.fpqcSheaf, ?_, R.cartesian⟩
  intro A x h
  refine R.singleton x fun φ u w => hp u ?_
  change IsUnit (t.val (f.app u))
  rw [← w, ← t.map]
  exact h.map φ.hom

end ThinPatch
end OAI.NumberTheory.Langlands.AG
