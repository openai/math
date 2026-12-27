module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Families
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plan

/-!
# Comparing new sections to old
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2
open CategoryTheory Log

variable {A P S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P}
variable {G H : Layout A P S r} {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}
variable {D E U V Z : Twist A P S} {s t z : Set A} {h : G ≤ H}

namespace Layout

/-- Each new twist has an old upper bound. -/
def Cofinal (G H : Layout A P S r) : Prop :=
  ∀ {ι : Type} {b : Budget ι} {Ω D}, H.Fits b Ω D → ∃ U, G.Fits b Ω U ∧ D ≤ U

lemma Cofinal.on (c : G.Cofinal H) (d : H.On s D) : ∃ U, G.On s U ∧ D ≤ U := by
  obtain ⟨U, u, i⟩ := c d.spot
  exact ⟨_, u.on (), i ()⟩

lemma Cofinal.point (c : G.Cofinal H) (d : H.Good D) : ∃ U, G.Good U ∧ D ≤ U := by
  obtain ⟨U, u, i⟩ := c.on (H.on_self d)
  exact ⟨U, u.good, i⟩

lemma HasBounds.on (a : G.HasBounds) (u : G.On s U) (v : G.On s V) :
    ∃ Z, G.On s Z ∧ U ≤ Z ∧ V ≤ Z := by
  obtain ⟨_, w, i, j⟩ := a u.spot v.spot
  exact ⟨_, w.on (), i (), j ()⟩

end Layout

namespace ScalarCore

variable {W : ScalarCore G L M} {X : ScalarCore H L M}

namespace Plan

variable (T : W.Plan h)

include T in
lemma cofinal : G.Cofinal H := by
  intro _ _ _ _ d
  obtain ⟨_, u, i, _⟩ := T.exists_valid d
  exact ⟨_, u, i⟩

lemma exists_valid_on (d : H.On s D) :
    ∃ U, ∃ u : G.On s U, ∃ i : D ≤ U, ∃ p : W.here u ⟶ W.here u,
      T.Valid d.good u.good i p.raw := by
  obtain ⟨_, u, i, p, hp⟩ := T.exists_valid d.spot
  exact ⟨_, u.on (), i (), (VP.evalOver ()).map p, hp ()⟩

end Plan

namespace Eqv

variable (g : (X.restrict h).Eqv W)

def hereInc (d : H.On s D) (u : G.On s U) (i : D ≤ U) :
    X.here d ⟶ W.here u :=
  X.hereMap d (u.inc h) i ≫ g.hereApp u

@[simp] lemma raw_hereInc (d : H.On s D) (u : G.On s U) (i : D ≤ U) :
    (g.hereInc d u i).raw = g.rawInc d.good u.good i := rfl

instance (d : H.On s D) (u : G.On s U) (i : D ≤ U) :
    IsSplitMono (g.hereInc d u i) := by
  unfold hereInc
  infer_instance

lemma evalOver_inc {D U} (d : H.Fits b Ω D) (u : G.Fits b Ω U) (i : D ≤ U) (j) :
    (VP.evalOver j).map (g.inc d u i) = g.hereInc (d.on j) (u.on j) (i j) := rfl

section
variable (d : H.On s D) (e : H.On s E)
variable (u : G.On s U) (v : G.On s V)

@[simp] lemma hereInc_self :
    g.hereInc (u.inc h) u le_rfl = g.hereApp u := by
  apply Proj.Hom.raw_ext
  simp only [raw_hereInc, raw_hereApp]
  exact g.rawInc_self ..

@[reassoc]
lemma hereInc_in (i : D ≤ E) (k : E ≤ U) :
    X.hereMap d e i ≫ g.hereInc e u k = g.hereInc d u (i.trans k) := by
  apply Proj.Hom.raw_ext
  simp only [Proj.Hom.raw_comp, raw_hereInc, raw_hereMap]
  exact g.rawInc_in ..

@[reassoc]
lemma hereInc_out (i : D ≤ U) (k : U ≤ V) :
    g.hereInc d u i ≫ W.hereMap u v k = g.hereInc d v (i.trans k) := by
  apply Proj.Hom.raw_ext
  simp only [Proj.Hom.raw_comp, raw_hereInc, raw_hereMap]
  exact g.rawInc_out ..

end

section
variable {D₁ E₁ U₁ V₁ : ι → Twist A P S}
variable (d : H.Fits b Ω D₁) (e : H.Fits b Ω E₁)
variable (u : G.Fits b Ω U₁) (v : G.Fits b Ω V₁)

@[simp] lemma inc_self :
    g.inc (h.fits u) u le_rfl = g.app u := by
  apply VP.Hom.ext
  intro j
  simp only [raw_inc, raw_app]
  exact g.rawInc_self ..

@[reassoc]
lemma inc_in (i : D₁ ≤ E₁) (k : E₁ ≤ U₁) :
    X.map d e i ≫ g.inc e u k = g.inc d u (i.trans k) := by
  apply VP.Hom.ext
  intro j
  simp only [VP.Hom.raw_comp, raw_inc, raw_map]
  exact g.rawInc_in ..

@[reassoc]
lemma inc_out (i : D₁ ≤ U₁) (k : U₁ ≤ V₁) :
    g.inc d u i ≫ W.map u v k = g.inc d v (i.trans k) := by
  apply VP.Hom.ext
  intro j
  simp only [VP.Hom.raw_comp, raw_inc, raw_map]
  exact g.rawInc_out ..

end

end Eqv
end ScalarCore

namespace Scalar

variable (W : Scalar G L M)

def boxEnd (x : Forked s t z)
    (u : G.On s U) (v : G.On t V)
    (p : W.here u ⟶ W.here u) (q : W.here v ⟶ W.here v) :
    W.here (u.boxplus v x) ⟶ W.here (u.boxplus v x) :=
  inv (W.hereMul x u v _ le_rfl) ≫ (M.kron x).map p q ≫ W.hereMul x u v _ le_rfl

@[reassoc]
lemma hereMul_boxEnd (x : Forked s t z)
    (u : G.On s U) (v : G.On t V)
    (p : W.here u ⟶ W.here u) (q : W.here v ⟶ W.here v) :
    W.hereMul x u v _ le_rfl ≫ W.boxEnd x u v p q =
      (M.kron x).map p q ≫ W.hereMul x u v _ le_rfl :=
  IsIso.hom_inv_id_assoc ..

lemma boxEnd_idem (x : Forked s t z)
    (u : G.On s U) (v : G.On t V)
    (p : W.here u ⟶ W.here u) (q : W.here v ⟶ W.here v)
    (hp : p ≫ p = p) (hq : q ≫ q = q) :
    W.boxEnd x u v p q ≫ W.boxEnd x u v p q = W.boxEnd x u v p q := by
  rw [← cancel_epi (W.hereMul x u v _ le_rfl), hereMul_boxEnd_assoc, hereMul_boxEnd,
    ← Category.assoc, ← Kronecker.map_comp, hp, hq]

/-- Product criterion on a plan: the box of two valid idempotents is valid. -/
def Boxes [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] (T : W.Plan h) : Prop :=
  ∀ {s t z} (x : Forked s t z) {D E U V} (d : H.On s D) (e : H.On t E)
    (u : G.On s U) (v : G.On t V) (i : D ≤ U) (j : E ≤ V)
    (p : W.here u ⟶ W.here u) (q : W.here v ⟶ W.here v),
    T.Valid d.good u.good i p.raw → T.Valid e.good v.good j q.raw →
    T.Valid (d.boxplus e x).good (u.boxplus v x).good (Twist.boxplus_le_boxplus r i j)
      (W.boxEnd x u v p q).raw

namespace Eqv

variable {W} {X : Scalar H L M} (g : (X.restrict h).Eqv W)

@[reassoc]
lemma hereMul_inc (x : Forked s t z) {F}
    (d : H.On s D) (e : H.On t E) (f : H.On z F)
    (u : G.On s U) (v : G.On t V) (w : G.On z Z)
    (a : D.boxplus r E ≤ F) (b : U.boxplus r V ≤ Z)
    (i : D ≤ U) (j : E ≤ V) (k : F ≤ Z) :
    X.hereMul x d e f a ≫ g.hereInc f w k =
      (M.kron x).map (g.hereInc d u i) (g.hereInc e v j) ≫ W.hereMul x u v w b := by
  unfold ScalarCore.Eqv.hereInc
  rw [Kronecker.map_comp, Category.assoc, ← g.app_mul]
  exact (X.laws.mul_nat_assoc x d e f (u.inc h) (v.inc h) (w.inc h)
    a b i j k _).symm

@[reassoc]
lemma hereUnit_inc (d : H.On s D) (u : G.On s U)
    (a : Twist.base r ≤ D) (i : D ≤ U) :
    X.hereUnit d a ≫ g.hereInc d u i = W.hereUnit u (a.trans i) := by
  unfold ScalarCore.Eqv.hereInc
  rw [X.laws.unit_nat_assoc]
  exact g.app_unit ..

end Eqv
end Scalar
end BSD.P2

/-! ## Factorization lemmas for scalar descent -/

namespace BSD.Log
open CategoryTheory

section

variable {C D : Type*} [Category* C] [Category* D]
variable {X Y Z A B : C}

lemma split_left {f : X ⟶ Y} (g : Y ⟶ Z) (h : IsSplitMono (f ≫ g)) : IsSplitMono f :=
  ⟨⟨⟨g ≫ retraction (f ≫ g), by rw [← Category.assoc, IsSplitMono.id]⟩⟩⟩

variable {f : X ⟶ A} {g : Y ⟶ A}

lemma RangeLE.pre (k : X ⟶ Y) (g : Y ⟶ A) : RangeLE (k ≫ g) g :=
  ⟨k, rfl⟩

lemma RangeLE.of_map (F : C ⥤ D) [F.Faithful] [IsSplitMono g]
    (h : RangeLE (F.map f) (F.map g)) : RangeLE f g := by
  refine ⟨f ≫ retraction g, F.map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  exact h.via (by rw [← Functor.map_comp, IsSplitMono.id, F.map_id])

lemma RangeLE.of_map_idem (F : C ⥤ D) [F.Faithful] {p : A ⟶ A} (hp : p ≫ p = p)
    (h : RangeLE (F.map f) (F.map p)) : RangeLE f p := by
  apply of_idem
  apply F.map_injective
  rw [Functor.map_comp]
  exact h.idem (by rw [← Functor.map_comp, hp])

lemma SameRange.of_map_idem (F : C ⥤ D) [F.Faithful] [IsSplitMono f] {p : A ⟶ A}
    (hp : p ≫ p = p) (h : SameRange (F.map f) (F.map p)) : SameRange f p :=
  ⟨.of_map_idem F hp h.1, .of_map F h.2⟩

lemma SameRange.split_idem [Mono f] {p : A ⟶ A} (h : SameRange f p) (hp : p ≫ p = p) :
    ∃ r, f ≫ r = 𝟙 _ ∧ r ≫ f = p := by
  obtain ⟨r, hr⟩ := h.2
  exact ⟨r, by rw [← cancel_mono f, Category.assoc, hr, h.1.idem hp, Category.id_comp], hr⟩

lemma SameRange.isIso [Mono f] [Mono g] (h : SameRange f g)
    {k : X ⟶ Y} (hk : k ≫ g = f) : IsIso k := by
  obtain ⟨l, hl⟩ := h.2
  refine ⟨⟨l, ?_, ?_⟩⟩
  · rw [← cancel_mono f, Category.assoc, hl, hk, Category.id_comp]
  · rw [← cancel_mono g, Category.assoc, hk, hl, Category.id_comp]

lemma RangeLE.of_raw {R : Type*} [Ring R] {S : Subring R}
    {X Y A : RawOver S} {f : X ⟶ A} {g : Y ⟶ A} [IsSplitMono g]
    (h : RangeLE f.raw g.raw) : RangeLE f g :=
  h.of_map (RawOver.forget S)

end

section

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]
variable {C D E : Control R} (K : Kronecker C D E)
variable {X Y A : Proj C} {X' Y' A' : Proj D}
variable {f : X ⟶ A} {g : Y ⟶ A} {f' : X' ⟶ A'} {g' : Y' ⟶ A'}

lemma RangeLE.kron (h : RangeLE f g) (h' : RangeLE f' g') :
    RangeLE (K.map f f') (K.map g g') := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨_, (K.map_comp a g b g').symm⟩

lemma SameRange.kron (h : SameRange f g) (h' : SameRange f' g') :
    SameRange (K.map f f') (K.map g g') :=
  ⟨h.1.kron K h'.1, h.2.kron K h'.2⟩

lemma split_kron [IsSplitMono f] [IsSplitMono f'] : IsSplitMono (K.map f f') := by
  refine ⟨⟨⟨K.map (retraction f) (retraction f'), ?_⟩⟩⟩
  rw [← K.map_comp, IsSplitMono.id, IsSplitMono.id, K.map_id]

end

lemma split_biadd {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    (K : SharedCat.BiAdd C D E) {X Y : C} {X' Y' : D} (f : X ⟶ Y) (f' : X' ⟶ Y')
    [IsSplitMono f] [IsSplitMono f'] : IsSplitMono (K.map f f') := by
  refine ⟨⟨⟨K.map (retraction f) (retraction f'), ?_⟩⟩⟩
  rw [← K.map_comp, IsSplitMono.id, IsSplitMono.id, K.map_id]

namespace VP
variable {R : Type*} [Ring R] {L : Plot R} {ι : Type} {b : Budget ι} {S : ι → Subring R}
variable {X Y Z : VP L b S}

lemma lifts_of_comp {f : ∀ i, X.raw i ⟶ Y.raw i}
    (k : Y ⟶ Z) [IsSplitMono k] (g : X ⟶ Z)
    (h : ∀ i, f i ≫ k.raw i = g.raw i) :
    Lifts X Y f := by
  refine ⟨g ≫ retraction k, fun i => ?_⟩
  rw [Hom.raw_comp, ← h, Category.assoc, ← Hom.raw_comp, IsSplitMono.id,
    Hom.raw_id, Category.comp_id]

lemma lifts_split_of_comp {f : ∀ i, X.raw i ⟶ Y.raw i}
    (k : Y ⟶ Z) [IsSplitMono k] (g : X ⟶ Z) (hg : IsSplitMono g)
    (h : ∀ i, f i ≫ k.raw i = g.raw i) :
    LiftWith X Y f IsSplitMono := by
  rw [liftWith_iff (lifts_of_comp k g h)]
  apply split_left k
  rwa [show _ ≫ k = g from Hom.ext h]

lemma iso_of_split_and_raw (f : X ⟶ Y) (hf : IsSplitMono f)
    (hi : ∀ i, IsIso (f.raw i)) : IsIso f := by
  have : Epi f := by
    constructor
    intro _ g k h
    exact Hom.ext fun i => (cancel_epi (f.raw i)).mp (congrArg (fun m => m.raw i) h)
  exact isIso_of_epi_of_isSplitMono f

lemma LiftWith.iso {f : ∀ i, X.raw i ⟶ Y.raw i}
    (h : LiftWith X Y f IsSplitMono) (hi : ∀ i, IsIso (f i)) :
    LiftWith X Y f IsIso :=
  ⟨_, fun _ => rfl, iso_of_split_and_raw h.hom h.prop hi⟩

lemma LiftWith.iso_if {f : ∀ i, X.raw i ⟶ Y.raw i}
    (h : LiftWith X Y f IsSplitMono) {P : Prop} (hi : P → ∀ i, IsIso (f i)) :
    LiftWith X Y f (fun g => P → IsIso g) :=
  ⟨_, fun _ => rfl, fun hp => iso_of_split_and_raw h.hom h.prop (hi hp)⟩

end VP
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
