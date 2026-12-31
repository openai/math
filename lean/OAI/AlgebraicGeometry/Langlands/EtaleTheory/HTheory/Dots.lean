module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Orientation
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geometry
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Geo.GeoPoint
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Dot geometry
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K : Type} [Field K] {X Y : Over (spec K)} {d : ℕ}

namespace Front

open NumberTheory.Langlands

variable (p : Front X d)

/-- Representing the fibre-point functor. -/
lemma spot : ∃ (Z : Over (spec K)) (g : Z ⟶ X) (_ : Etale Z.hom),
    IsPullback g.left Z.hom p.f.left p.v.left ∧
    Nonempty ((basePt K ⟶ Z) ≃ p.Dots) := by
  let Z : Over (spec K) := Over.mk (pb.snd p.f.left p.v.left)
  let g : Z ⟶ X := Over.homMk (pb.fst p.f.left p.v.left) (by
    change pb.fst p.f.left p.v.left ≫ X.hom = pb.snd p.f.left p.v.left
    rw [← Over.w p.f, ← Category.assoc,(pb.isPullback ..).w, Category.assoc,Over.w]
    rfl)
  have sq : IsPullback g.left Z.hom p.f.left p.v.left := pb.isPullback ..
  refine ⟨Z,g,p.etale,sq,?_⟩
  have h (x : basePt K ⟶ Z) : (x ≫ g) ≫ p.f = p.v := by
    apply Over.OverMorphism.ext
    rw [Category.assoc,Over.comp_left,Over.comp_left,sq.w,← Category.assoc,Over.w]
    rfl
  refine ⟨Equiv.ofBijective (fun x => ⟨_,h x⟩) ⟨?_,?_⟩⟩
  · intro x y e
    exact Over.OverMorphism.ext
      (sq.hom_ext (congrArg (fun (u : p.Dots) => u.1.left) e) (by simp))
  · intro x
    refine ⟨Over.homMk (sq.lift x.1.left (𝟙 _) (congrArg (·.left) x.2)) (sq.lift_snd ..),
      Subtype.ext (Over.OverMorphism.ext ?_)⟩
    exact sq.lift_fst ..

lemma occupied [Palette K] [IsAlgClosed K] (hx : SPD X d) (ne : Nonempty X.left.Pt) :
    Nonempty p.Dots := by
  obtain ⟨Z,g,h,sq,⟨e⟩⟩ := p.spot
  apply e.nonempty_congr.mp
  apply Geo.point h.smooth.locallyFinitePresentation.locallyFiniteType
  obtain ⟨z,-⟩ : Geo.origin K ∈ Set.range (ptMap Z.hom) := by
    rw [sq.flip.range_ptMap]
    exact Palette.surj p hx ne _
  exact ⟨z⟩

lemma locus [IsAlgClosed K] (G : Geometry K) (hx : SP X) :
    PointsLocus ((ptIdeal p.v).pull p.f.left) (Nat.card p.Dots) := by
  obtain ⟨Z,g,h,sq,⟨e⟩⟩ := p.spot
  have hp := G.projCSP _ (Nat.zero_lt_succ d)
  have pull := (G.point_defines hp.toSP p.v).pull sq.flip
  exact (Geo.locus hx g pull h.formallyUnramified (Nat.card_congr e)).2

private lemma etale_of_open {A B C D : Space ℤ} {f : B ⟶ C} {v : D ⟶ C}
    (h : Etale (pb.snd f v)) {g : A ⟶ B} (op : OpenImm g) :
    Etale (pb.snd (g ≫ f) v) := by
  let s := pb.isPullback (g ≫ f) v
  let t := pb.isPullback f v
  let a := pb.fst (g ≫ f) v
  let b := pb.snd (g ≫ f) v
  have w : (a ≫ g) ≫ f = b ≫ v := by rw [Category.assoc]; exact s.w
  let u := t.lift (a ≫ g) b w
  have r : u ≫ pb.snd f v = b := t.lift_snd ..
  have sq : IsPullback a u g (pb.fst f v) := by
    refine IsPullback.of_bot ?_ (t.lift_fst _ _ w).symm t
    rw [r]; exact s
  rw [show pb.snd _ _ = _ from r.symm]
  exact (op.base sq).etale.comp h

lemma restrict (hx : SP X) (hy : SP Y) {g : Y ⟶ X} (op : OpenImm g.left) :
    ∃ q : Front Y d, q.f = g ≫ p.f ∧ q.v = p.v := by
  have hp := Proper.of_comp (f := g.left) (by rw [Over.w]; exact hy.proper)
    hx.proper.separated
  have cl := op.immersion.closedImm hp.universallyClosed.isClosed_range
  exact ⟨⟨g ≫ p.f, cl.finiteMap.comp p.finite, p.v, etale_of_open p.etale op⟩, rfl, rfl⟩

end Front

lemma Pieces.points {ι : Type} {Y : ι → Over (spec K)} {f : ∀ i, Y i ⟶ X}
    (hf : Pieces f) :
    Function.Bijective (fun y : Σ i, (basePt K ⟶ Y i) => y.2 ≫ f y.1) := by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e : x.left ≫ (f i).left = y.left ≫ (f j).left := congrArg (·.left) h
    have : i = j := by
      by_contra n
      have e' := congrArg (fun g : (basePt K).left ⟶ X.left => ptMap g (Geo.origin K)) e
      rw [ptMap_comp,ptMap_comp] at e'
      exact Set.disjoint_left.mp (hf.disjoint n) ⟨_,e'⟩ ⟨_,rfl⟩
    subst j
    have := (hf.openImm i).mono
    rw [Over.OverMorphism.ext ((cancel_mono _).mp e)]
  · intro x
    obtain ⟨i,r⟩ := hf.cover (Geo.loc x)
    have s : Set.range (ptMap (raw x)) ⊆ Set.range (ptMap (f i).left) :=
      (Geo.range_raw x).symm ▸ Set.singleton_subset_iff.mpr r
    let g := (hf.openImm i).lift x.left s
    have e : g ≫ (f i).left = x.left := (hf.openImm i).lift_fac ..
    have w : g ≫ (Y i).hom = (basePt K).hom := by
      rw [← Over.w (f i), ← Category.assoc, e, Over.w]
    exact ⟨⟨i,Over.homMk g w⟩, Over.OverMorphism.ext e⟩

lemma dotted [Palette K] [IsAlgClosed K] : Dotted K where
  dots hx ne p := p.occupied hx ne
  restrict {ι X Y f} pieces hx hy _ p := by
    choose q hq hv using fun i => p.restrict hx (hy i) (pieces.openImm i)
    have step (i) (x : basePt K ⟶ Y i) :
        (x ≫ f i) ≫ p.f = p.v ↔ x ≫ (q i).f = (q i).v := by
      rw [hq,hv,Category.assoc]
    let g : (Σ i, (q i).Dots) → p.Dots := fun ⟨i,x⟩ => ⟨_, (step i x.1).mpr x.2⟩
    refine ⟨q, Equiv.ofBijective g ⟨?_,?_⟩, ?_, fun _ _ => rfl⟩
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      have e : (⟨i,x.1⟩ : Σ i, (basePt K ⟶ Y i)) = ⟨j,y.1⟩ :=
        pieces.points.1 (congrArg (·.1) h)
      obtain rfl : i = j := congrArg Sigma.fst e
      rw [Subtype.ext (eq_of_heq (Sigma.mk.inj e).2)]
    · intro x
      obtain ⟨⟨i,y⟩, e : y ≫ f i = x.1⟩ := pieces.points.2 x.1
      exact ⟨⟨i,y,(step _ _).mp (by rw [e]; exact x.2)⟩,Subtype.ext e⟩
    · intro i
      rw [Front.line, Front.line,hq,Over.comp_left, Pic.pull_comp]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
