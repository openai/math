module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Weil
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Sequence
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.FinitePt
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily
import Mathlib.FieldTheory.Finite.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Devissage
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.LES

/-!
# Trace and weights on ordinary cohomology, smooth case

This extends the arithmetic (rather than geometric) Frobenius
formula from the smooth projective case, dividing the point count
by the appropriate power of q.
-/

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization Et

noncomputable section

variable {k Ω : Type} [Field k] [Field Ω]
variable {X Y U : SchFT k} {X' Y' U' : SchFT Ω}
variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Ordinary trace formula and upper weight bound. -/
public structure SmoothTrace (X : SchFT k) (d : ℕ)
    (X' : SchFT Ω) (f : X'.X ⟶ X'.X) (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  trace : ∑ᶠ i : ℤ, (-1)^i * LinearMap.trace ℚ_[ℓ] _ (pullQ ℓ i f) =
    Nat.card X.ratPt / (Nat.card k : ℚ_[ℓ])^d
  weight (i : ℤ) [Module.Finite ℚ_[ℓ] (cohomQ X'.X ℓ i)]
      (j : ℚ_[ℓ] →+* ℂ) {z : ℂ} :
    ((pullQ ℓ i f).charpoly.map j).IsRoot z → ‖z‖^2 ≤ (Nat.card k : ℝ)^(-i)

private lemma point_scissors [Finite k]
    (t : Y ⟶ X) [IsClosedImmersion t.hom] (j : U ⟶ X) [IsOpenImmersion j.hom]
    (w : Set.range j.hom = (Set.range t.hom)ᶜ) :
    Nat.card X.ratPt = Nat.card Y.ratPt + Nat.card U.ratPt := by
  have : Finite Y.ratPt := Y.finite_pt _
  have : Finite U.ratPt := U.finite_pt _
  rw [← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim t.pt j.pt) ⟨?_,?_⟩)).symm
  · refine Sum.elim_injective.mpr ⟨t.injective_pt,j.injective_pt,fun y u e => ?_⟩
    have h := (j.mem_range_pt (t.pt y)).mp ⟨u,e.symm⟩
    rw [w] at h
    exact h ⟨y.val.support,rfl⟩
  · intro x
    by_cases h : x.val.support ∈ Set.range t.hom
    · obtain ⟨g,e⟩ := IsClosedImmersion.exists_lift_of_reduced x.val.hom t.hom (by
        rintro _ ⟨s,rfl⟩
        rw [Subsingleton.elim s (IsLocalRing.closedPoint k)]
        exact h)
      refine ⟨.inl ⟨⟨g⟩,Scheme.pt.ext ?_⟩, Subtype.ext (Scheme.pt.ext e)⟩
      change g ≫ Y.π = _
      rw [← t.over, ← Category.assoc,e]
      exact congrArg Scheme.pt.hom x.2
    · obtain ⟨u,e⟩ := (j.mem_range_pt x).mpr (w.ge h)
      exact ⟨.inr u,e⟩

public lemma pull_comp {A B C : Scheme.{0}} {i : ℤ} (f : A ⟶ B) (g : B ⟶ C)
    (x : cohomQ C ℓ i) :
    pullQ ℓ i (f ≫ g) x = pullQ ℓ i f (pullQ ℓ i g x) := by
  rw [pullQ,pullTower_comp,Deep.ATower.Hom.comp_rat]; rfl

private def rep {Z : Scheme.{0}} (h : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite Z ℓ)
    (f : Z ⟶ Z) (i : ℤ) : Action ℚ_[ℓ] where
  V := cohomQ Z ℓ i
  finite := h.finiteQ i
  op := pullQ ℓ i f

private lemma rep_iff {f : X'.X ⟶ X'.X} {d : ℕ} (h : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite X'.X ℓ) :
    SmoothTrace X d X' f ℓ ↔ Action.Result (Nat.card k) (rep h f) d (Nat.card X.ratPt) := by
  have := h.finiteQ
  exact ⟨fun r => ⟨fun i σ _ => r.weight i σ,r.trace⟩,
    fun r => ⟨r.2, fun i _ σ z => r.1 i σ z⟩⟩

open Filter in
private lemma bounded {Z : Scheme.{0}} (h : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite Z ℓ) (f : Z ⟶ Z) :
    Action.Bounded (rep h f) := by
  obtain ⟨n,hn⟩ := h.bddQ
  refine eventually_cofinite.mpr ((Set.finite_Icc 0 n).subset ?_)
  intro i hi
  exact ⟨not_lt.mp (fun h => hi (negQ h)), not_lt.mp (fun h => hi (hn i h))⟩

private def les {X Y U : Scheme.{0}} (hx : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite X ℓ)
    (hy : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite Y ℓ) (hu : OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.IsFinite U ℓ)
    {c q : ℕ} {f : X ⟶ X} {g : Y ⟶ Y} {s : U ⟶ U}
    {j : U ⟶ X} (w : j ≫ f = s ≫ j)
    (L : Fld.Gysin.Sequence ℓ c q j f g s) :
    Action.LES (Action.twist (rep hy g) q c) (rep hx f) (rep hu s) where
  a i := ⟨L.push i, fun x => (L.equiv_push i x).symm⟩
  b i := ⟨pullQ ℓ i j, fun x => by
    change pullQ ℓ i j (pullQ ℓ i f x) = pullQ ℓ i s (pullQ ℓ i j x)
    exact (pull_comp j f x).symm.trans
      ((congrArg (fun t => pullQ ℓ i t x) w).trans (pull_comp s j x))⟩
  c e := ⟨L.boundary e, fun x => (L.equiv_boundary e x).symm⟩
  ea := L.left
  eb := L.middle
  ec := L.right

variable [Finite k] [IsAlgClosed Ω] {u : k →+* Ω} {σ : Ω →+* Ω}
  (hs : ∀ x, σ x = x ^ Nat.card k) [IsIso (Sp.map σ)]
  (w : Sp.map σ ≫ Sp.map u = Sp.map u) (hl : (ℓ : k) ≠ 0)
  [Finiteness]

local notation "D" => SmoothOfRelativeDimension

omit [Finiteness] in
public lemma coprime_card {a : ℕ} (ha : (a : k) ≠ 0) : (Nat.card k).Coprime a := by
  cases nonempty_fintype k
  obtain ⟨p,_,n,hp,e⟩ := FiniteField.card' k
  rw [Nat.card_eq_fintype_card,e]
  exact (hp.coprime_iff_not_dvd.mpr (mt (CharP.cast_eq_zero_iff k p a).mpr ha)).pow_left _

include hs hl

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

private lemma scissors [Fld.Gysin.Available]
    {d e : ℕ} (hd : D d X.π) (he : D e Y.π) (hu : D d U.π) (le : e ≤ d)
    (t : Y ⟶ X) [IsClosedImmersion t.hom] (j : U ⟶ X) [IsOpenImmersion j.hom]
    (r : Set.range j.hom = (Set.range t.hom)ᶜ)
    (a : SFT.Cart (Sp.map u) X' X) (b : SFT.Cart (Sp.map u) Y' Y)
    (c : SFT.Cart (Sp.map u) U' U)
    (ry : SmoothTrace Y e Y' (b.act _ w).hom ℓ) :
    SmoothTrace X d X' (a.act _ w).hom ℓ ↔ SmoothTrace U d U' (c.act _ w).hom ℓ := by
  let t' := b.liftMap a t
  let j' := c.liftMap a j
  have wt := b.comm_liftMap a t
  have wj := c.comm_liftMap a j
  have : IsClosedImmersion t'.hom := MorphismProperty.of_isPullback wt.pb inferInstance
  have : IsOpenImmersion j'.hom := MorphismProperty.of_isPullback wj.pb inferInstance
  have r' : Set.range j'.hom = (Set.range t'.hom)ᶜ := by
    rw [Devissage.range_pullback wj.pb.flip,Devissage.range_pullback wt.pb.flip,r]
    rfl
  have dx : D d X'.π := MorphismProperty.of_isPullback a.pb hd
  have dy : D e Y'.π := MorphismProperty.of_isPullback b.pb he
  have du : D d U'.π := MorphismProperty.of_isPullback c.pb hu
  obtain ⟨sx,rx⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp dx
  obtain ⟨sy,dy⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp dy
  have := SmoothOfRelativeDimension.smooth d U'.π
  have : Smooth (t'.hom ≫ X'.π) := by rw [t'.over]; exact sy
  have hl' : (ℓ : Ω) ≠ 0 := by rw [← map_natCast u]; exact (map_ne_zero_iff u u.injective).mpr hl
  have act := (wj.act _ w).eq
  obtain ⟨L⟩ := Fld.Gysin.Available.exists_sequence ℓ hl' (d-e) _ (coprime_card hl)
    X'.π t'.hom (fun y => by rw [t'.over,rx,dy]; omega)
    j'.hom r' _ _ _ (wt.act _ w).eq act σ hs (a.act _ w).over
  have fx := Finiteness.smooth X'.π hl'
  have fy := Finiteness.smooth Y'.π hl'
  have fu := Finiteness.smooth U'.π hl'
  rw [rep_iff fy] at ry
  rw [rep_iff fx, rep_iff fu]
  exact (les fx fy fu act L).result Nat.card_pos (by omega)
    (bounded _ _) (bounded _ _) (bounded _ _) (point_scissors t j r) ry

variable [Mu.Weil] [Fld.Gysin.Available] [Resolution.Available]

public theorem smooth_act {d : ℕ} (hd : D d X.π) (a : SFT.Cart (Sp.map u) X' X) :
    SmoothTrace X d X' (a.act _ w).hom ℓ := by
  have pos : 0 < ringChar k := by
    cases nonempty_fintype k
    obtain ⟨_,hp,_⟩ := FiniteField.card k (ringChar k)
    exact hp.pos
  suffices dev : Devissage (fun X d => ∀ (X' : SchFT Ω) (a : SFT.Cart (Sp.map u) X' X),
      SmoothTrace X d X' (a.act _ w).hom ℓ) from
    dev.smooth pos hd X' a
  constructor
  · intro X d hd _ X' a
    let f := a.act _ w
    have h := Mu.Weil.arith X hd a σ hs f.hom (a.act_hom _ w) f.over hl
    refine ⟨?_, fun i _ j _ hz => (h.weight i j hz).le⟩
    have : IsProjective X'.π := IsProjective.of_isPullback a.pb inferInstance
    have dx : D d X'.π := MorphismProperty.of_isPullback a.pb hd
    have := SmoothOfRelativeDimension.smooth d X'.π
    have hl' : (ℓ : Ω) ≠ 0 := by rw [← map_natCast u]; exact (map_ne_zero_iff u u.injective).mpr hl
    let V := rep (Finiteness.smooth X'.π hl') f.hom
    have e : X.ratPt ≃ {x : Sp k ⟶ X.X // x ≫ X.π = 𝟙 _} :=
      X.sectionEquiv.trans ⟨fun x => ⟨_, x.over⟩, fun x => ⟨_, x.2⟩,fun _ => rfl,fun _ => rfl⟩
    change Action.alt V = _
    rw [Nat.card_congr e, Action.alt_range (N := 2*d)]
    · exact h.trace
    · rintro i (hi|hi)
      · exact negQ hi
      · exact Mu.Weil.high X' dx hl' (by omega)
  · intro X Y U d e hd he hu le t _ j _ r y
    let b := Y.cart (Sp.map u)
    exact ⟨fun x _ c => (scissors hs w hl hd he hu le t j r (X.cart _) b c (y _ b)).mp (x _ _),
      fun z _ a => (scissors hs w hl hd he hu le t j r a b (U.cart _) (y _ b)).mpr (z _ _)⟩

end
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
