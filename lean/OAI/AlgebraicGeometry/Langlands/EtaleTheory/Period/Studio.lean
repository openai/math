module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Nib
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Miniature

/-! The strokes associated to infinitesimal cohomology. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open _root_.CategoryTheory Inf HTheory

variable {p : ℕ} [Fact p.Prime]

abbrev rests (X : PageBase p) : X.left ⟶ center p := X.hom ≫ sp (generic p)

abbrev potMul (p : ℕ) [Fact p.Prime] (d : ℕ) :
    (Pot p d).Pair (Pot p d) (Pot p d) :=
  ((Inf.prod 0 d).extend.pull (hub p)).derived zariski

def Prepared (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {X : PageBase p}, SP X → ∀ d, Ready p (Pot p d) (rests X)

variable [PeriodRings] [PeriodRingModel]

structure Studio (p : ℕ) [Fact p.Prime] where
  r : Realizer p
  cmp : Inf.Comparison p
  affine : AffineAPI
  crystal : CrystalLocal p
  prepared : Prepared p

namespace Studio

variable (s : Studio p) {d e n m : ℕ}

abbrev sheet (d n) := s.r.stencil d n s.affine s.crystal

private lemma square (l : e ≤ d) (h : m ≤ n) (g : Gp p)
    {w : center p ⟶ center p} (wt : w ≫ hub p = hub p)
    (eq : swing g = w) :
    (s.sheet d n).coat.Square (s.sheet e m).coat w
      (pour w wt (unload (dvd_refl 0) l)) (s.r.wash l h g) := by
  subst w
  have hn : level p m ∣ level p n := pow_dvd_pow _ (Nat.succ_le_succ h)
  exact (s.sheet d n).square (s.sheet e m) _ wt _ _ (unload hn l)
    ((drop_comp _ _ _ _).trans (drop_comp _ _ _ _).symm)
    (s.r.nib_change l h g)

def spine (d) : Stroke s.r d (Pot p d) where
  layer n := (s.sheet d n).coat
  tick n := by
    have h1 : swing (1 : Gp p) = 𝟙 _ := congrArg sp rot_one
    have h := s.square (le_refl d) (Nat.le_succ n) 1 rfl h1
    rw [unload,drop_id,pour_id] at h
    exact h

lemma spine_cup (d) : (s.spine d).Cup (potMul p d) :=
  fun n => (s.sheet d n).mult (Inf.prod 0 d).extend _ _ (drop_comm ..) (s.r.nib_mult d n)

lemma spine_change (l : e ≤ d) (g : Gp p) :
    (s.spine d).Change (s.spine e) (swing g)
      (pour _ (swing_hub g) (unload (dvd_refl 0) l)) l g :=
  fun _ => s.square _ _ _ _ rfl

variable {X Y : PageBase p}

abbrev paint (hx : SP X) (d i) : Inf.H 0 d (overK p X) i →+ Page p d X.left i :=
  (s.spine d).paint (s.prepared hx d) i

def dictates (hx : SP X) (d i) : DR.H DR.full X i →+ Inf.H 0 d (overK p X) i :=
  (AddEquiv.ofBijective _ (s.cmp.bijective d X i hx.smooth)).symm.toAddMonoidHom.comp
    (DR.lower (DR.head_full d) X i).toAddMonoidHom

lemma cmp_dictates (hx : SP X) (d i x) :
    s.cmp.cmp d X i (s.dictates hx d i x) = DR.lower (DR.head_full d) X i x :=
  (AddEquiv.ofBijective _ (s.cmp.bijective d X i hx.smooth)).apply_symm_apply _

abbrev render (d : ℕ) {X : PageBase p} (hx : SP X) (i) : DR.H DR.full X i →+ Page p d X.left i :=
  (s.paint hx d i).comp (s.dictates hx d i)

lemma render_eq (hx : SP X) (d i x) (y : Inf.H 0 d (overK p X) i)
    (e : s.cmp.cmp d X i y = DR.lower (DR.head_full d) X i x) :
    s.render d hx i x = s.paint hx d i y :=
  congrArg (s.paint hx d i) ((s.cmp.bijective d X i hx.smooth).1
    ((s.cmp_dictates hx d i x).trans e.symm))

lemma cup (d) (hx : SP X) {i j k} (e : i+j=k) (x y) :
    s.render d hx k (DR.cup (DR.self DR.full) X e x y) =
      printCup p d X.left e (s.render d hx i x) (s.render d hx j y) := by
  let a := s.dictates hx d i x
  let b := s.dictates hx d j y
  refine (s.render_eq hx d k _ (cupH _ _ _ e a b) ?_).trans
    ((s.spine d).paint_cup (s.prepared hx d) (s.spine_cup d) e a b)
  simp only [a,b,s.cmp.cup,s.cmp_dictates]
  exact (DR.lower_cup _ _ _ _ _ _ _ _).symm

lemma natural (hx : SP X) (hy : SP Y) (l : e ≤ d)
    (g : Gp p) (f : Y.left ⟶ X.left)
    (w : f ≫ X.hom = Y.hom ≫ sp g.toRingHom) (i x) :
    printMap l g f i (s.render d hx i x) =
      s.render e hy i (DR.map DR.full g.toRingHom f w i x) := by
  have w₁ : f ≫ rests X = rests Y ≫ swing g := by
    unfold rests
    rw [← Category.assoc,w]
    rfl
  have w₂ : f ≫ overK p X = overK p Y := by
    change f ≫ rests X ≫ hub p = rests Y ≫ hub p
    rw [← Category.assoc,w₁,Category.assoc,swing_hub]
  let a := s.dictates hx d i x
  let b := dropH dvd_rfl l _ _ (mapH _ _ f w₂ i a)
  rw [s.render_eq hy e _ _ b]
  · have q := (s.spine d).paint_change (s.spine e) (s.prepared hx d)
      (s.prepared hy e) (s.spine_change l g) f w₁ i a
    erw [pour_app _ _ _ f w₁ w₂] at q
    exact q.symm
  · have z : g.toRingHom.comp (base p) = base p := RingHom.ext fun _ =>
      congrArg Subtype.val (rot_coeff g _)
    unfold b a
    rw [s.cmp.lower,s.cmp.map _ _ _ w z, s.cmp_dictates,DR.map_lower,DR.lower_comp]
    · exact hx.proper.finiteType.locallyFiniteType.representable.scheme
    · exact hy.proper.finiteType.locallyFiniteType.representable.scheme

end Studio
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
