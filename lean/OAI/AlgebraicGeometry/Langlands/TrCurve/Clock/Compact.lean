module
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Assay
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Replace
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ClockGF
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cover
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Carousel.Cover.Report
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Finite

/-!
Testing with étale covers, assuming compactifications.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {ℓ : ℕ} [Fact ℓ.Prime] {U X Y : Spc} {j : U ⟶ X}

abbrev one (ℓ : ℕ) (X : Spc) := Adic.unit ℓ etale X

structure Units (ℓ : ℕ) [Fact ℓ.Prime] (c : Clock etale Y) : Prop where
  inv : InvertibleOn Y ℓ
  ok {X : Spc} [IsScheme X] (g : X ⟶ Y) :
    Proper g → Smooth g → Low ℓ c g →
      c.Equation g (one ℓ X) (one ℓ X).id

lemma one_trace (c : Clock etale Y) :
    c.trace (one ℓ Y) (one ℓ Y).id = 1 := by
  rw [trace]
  have e : c.action (one ℓ Y) (one ℓ Y).id = (Tower.scalar ℓ).id :=
    Adic.pass_const (Tower.scalar ℓ) c.turn
  erw [e,Tower.id_Q]
  have l : Link (LinearMap.id (R := ℚ_[ℓ])) LinearMap.id
      (LinearMap.toSpanSingleton ℚ_[ℓ] _ (Tower.qOne ℓ)) := fun _ => rfl
  exact (l.trace_eq (Tower.qOne_bijective ℓ)).symm.trans (by simp)

lemma units_gf [ClockLefschetz]
    {p : ℕ} [Fact p.Prime] (ne : ℓ ≠ p)
    {k : Type} [Field k] [Finite k] [CharP k p]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω p]
    {n : ℕ} (hn : n ≠ 0) {x : spec Ω ⟶ spec k} (hx : GFFixed p n x)
    (inv : InvertibleOn (spec k) ℓ) : Units ℓ hx.clock where
  inv := inv
  ok {Z} _ g proper smooth low := by
    obtain ⟨fin,tr⟩ := ClockLefschetz.formula ne g smooth proper hn hx
    have z := low (one ℓ Z) (Adic.good_unit ..)
    specialize tr (Finset.range 3) (fun i hi => z i (by simp at hi; omega))
    let := Fintype.ofFinite (hx.clock.Fixed g)
    simp only [Equation, Adic.id_image, one_trace, finsum_eq_sum_of_fintype,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, ← tr]
    norm_num [Finset.sum_range_succ, sub_eq_add_neg]
    rfl

section
variable {I : Type 1} [Finite I] {p : etale.Pt U}
  {C : Carousel p I} {h : etale.PathBase U}

lemma cover_iso (D : C.Cover h) :
    (Permutation h C ℓ).Iso ((one ℓ D.Y).image D.f 0) := by
  have := Tower.finiteLevels_scalar ℓ
  let r : ((Permutation h C ℓ).pull D.f).Hom (one ℓ D.Y) :=
    { app := fun n =>
        letI := Tower.finiteLevels_scalar ℓ n
        D.report ((Tower.scalar ℓ).obj n)
      comm := fun _ => by ext; rfl }
  refine ⟨(Permutation h C ℓ).adjoint D.f r, fun n => ?_⟩
  let := Tower.finiteLevels_scalar ℓ n
  exact D.report_iso _

end

def Edge (g : X ⟶ Y) (j : U ⟶ X) : Prop :=
  ∃ (Z : Spc) (i : Z ⟶ X), ClosedImm i ∧
    (Set.range (ptMap j))ᶜ = Set.range (ptMap i) ∧ FiniteMap (i ≫ g)

def Compactifiable (g : X ⟶ Y) (j : U ⟶ X) : Prop :=
  ∀ (V : Spc) (f : V ⟶ U), FiniteMap f → Etale f →
    ∃ (Z : Spc) (i : V ⟶ Z) (r : Z ⟶ X),
      IsPullback i f r j ∧ FiniteMap r ∧ Smooth (r ≫ g) ∧ Edge (r ≫ g) i

variable {c : Clock etale Y} {g : X ⟶ Y}
  [IsScheme Y] [IsIso c.turn.σ] [Finite (c.Fixed g)]
  [ProperBC] [ProperAdic]

lemma Units.open_one (u : Units ℓ c) (proper : Proper g)
    (sm : Smooth g) (low : Low ℓ c g)
    (hj : OpenImm j) (edge : Edge g j) :
    c.OpenEquation g (open_border hj) (one ℓ U) (one ℓ U).id := by
  have := proper.finiteType.representable.scheme
  obtain ⟨_,_,hi,e,fin⟩ := edge
  exact (c.localize g proper u.inv hj hi e fin low (Adic.good_unit ..) (one ℓ X).id).mp
    (u.ok g proper sm low)

lemma Units.open_push (u : Units ℓ c) (proper : Proper g) (low : Low ℓ c g)
    (hj : OpenImm j) (compact : Compactifiable g j) {V : Spc}
    (f : V ⟶ U) (hf : FiniteMap f) (he : Etale f)
    (A : Adic ℓ etale U) (iso : A.Iso ((one ℓ V).image f 0)) :
    c.OpenEquation g (open_border hj) A A.id := by
  obtain ⟨Z,i,r,sq,fr,smooth,edge⟩ := compact V f hf he
  have := proper.finiteType.representable.scheme
  have hi := hj.base sq.flip
  have := c.finite_fixedComp g (finite_lift fr)
  rw [open_finite_push c g _ (open_border hi) sq fr (etChart hj.etale) _ _ iso]
  · exact u.open_one (fr.proper.comp proper) smooth
      (c.low_finite g proper u.inv low fr) hi edge
  · exact (((Adic.good_unit ..).extend hi.immersion (open_border hi)).image
      fr.proper (u.inv.pull g) 0).fg

lemma Units.open_lisse [CarouselTheory] (u : Units ℓ c) (proper : Proper g)
    (low : Low ℓ c g) (hj : OpenImm j) (compact : Compactifiable g j)
    (path : etale.PathBase U) (path' : etale.PathBase (pb (j ≫ g) c.p.x))
    (hc : c.Arithmetic) (assay : Assay ℓ c g (open_border hj))
    {L : Adic ℓ etale U} (l : L.Lisse) (good : L.Good) (a : L.Hom L) :
    c.OpenEquation g (open_border hj) L a := by
  have := proper.finiteType.representable.scheme
  have := hj.scheme
  have := path'.conn
  let z : etale.Pt (pb (j ≫ g) c.p.x) := Classical.ofNonempty
  let p := z.map (pb.fst _ _)
  refine c.open_of_lattice g proper u.inv _ hj.immersion path p ?_ l good a
  intro A l s a
  refine assay.test path path' hc
    (open_border (hj.base (c.side_pb g j))) z ?_ ?_ ?_ l (s p) a
  · intro B i
    exact Tower.Hom.Bijective.Q fun n => ProperBC.adic proper u.inv _ n c.p i
  · intro B l sp
    change B.Lisse at l
    exact ((l.good (fun q => l.sound_via (path.route p q) sp)).extend hj.immersion _).fg
  · intro I _ C
    obtain ⟨D⟩ := CarouselTheory.cover path C
    exact u.open_push proper low hj compact D.f D.finite D.etale' _ (cover_iso D)

end OAI.AlgebraicGeometry.Langlands.TrCurve.Clock
