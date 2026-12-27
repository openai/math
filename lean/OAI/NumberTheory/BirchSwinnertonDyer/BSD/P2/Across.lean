module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rename
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Scalar.Extend

/-!
# Scalar extension along layout embeddings

A variant of `Scalar.extend` that also allows changing pole type.
Used here for passing from ordinary to refined null twists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Log

variable {A P P' S R : Type*} [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup P'] [PartialOrder P']
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S]
variable [Ring R] {r : P} {r' : P'}
variable {G : Layout A P S r} {H : Layout A P' S r'}
variable {L : Plot R} {M : Support A R}
variable {ι : Type} {b : Budget ι} {Ω : ι → Set A}

namespace Layout

/-- A layout inclusion which preserves live sets and reflects order. -/
structure Inclusion (G : Layout A P S r) (H : Layout A P' S r')
    extends Rename G H where
  axes_rfl : axes = .refl A
  live (D) : (twistMap D).live r' = D.live r
  le_iff {D E} : twistMap D ≤ twistMap E ↔ D ≤ E

instance : CoeFun (Inclusion G H) (fun _ => Twist A P S → Twist A P' S) :=
  ⟨fun ρ => ρ.twistMap⟩

theorem Rename.admits_same (ρ : Rename G H) (h : ρ.axes = .refl A) :
    ρ.Admits M M := by
  intro s; simp [h]

namespace Inclusion

variable (ρ : Inclusion G H)

theorem admits : ρ.Admits M M := ρ.admits_same ρ.axes_rfl

theorem injective : Function.Injective ρ :=
  fun _ _ h => le_antisymm (ρ.le_iff.mp h.le) (ρ.le_iff.mp h.ge)

def sub : Layout A P' S r' where
  Good U := ∃ D, G.Good D ∧ ρ D = U
  Fam b U := ∃ D, G.Fam b D ∧ (fun i => ρ (D i)) = U
  good := by rintro _ b _ ⟨D,h,rfl⟩ i; exact ⟨_,G.good h i,rfl⟩
  reindex := by rintro _ _ _ _ _ ⟨D,h,rfl⟩ f l; exact ⟨_,G.reindex h f l,rfl⟩
  base := ⟨_,G.base,ρ.base⟩
  finite := by rintro _ ⟨_,h,rfl⟩; rw [ρ.live]; exact G.finite h
  const := by rintro _ b _ ⟨D,h,rfl⟩; exact ⟨_,G.const b h,rfl⟩
  good_boxplus := by
    rintro _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩ t
    rw [ρ.live,ρ.live] at t
    exact ⟨_,G.good_boxplus h k t,ρ.boxplus h k t⟩
  fam_boxplus := by
    rintro _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩ t
    simp only [ρ.live] at t
    exact ⟨_,G.fam_boxplus h k t,funext fun i => ρ.boxplus (G.good h i) (G.good k i) (t i)⟩

theorem sub_le : ρ.sub ≤ H where
  good := by rintro _ ⟨_,h,rfl⟩; exact ρ.good h
  fam := by rintro _ _ _ ⟨_,h,rfl⟩; exact ρ.fam h

def out (U : Twist A P' S) : Twist A P S := by
  classical
  exact if h : ∃ D, ρ D = U then h.choose else Twist.base r

@[simp] theorem out_image (D) : ρ.out (ρ D) = D := by
  rw [out, _root_.dite_eq_left (show ∃ E, ρ E = ρ D from ⟨_,rfl⟩)]
  exact ρ.injective (Exists.choose_spec (show ∃ E, ρ E = ρ D from ⟨_,rfl⟩))

variable {U V : Twist A P' S}

theorem restore (h : ρ.sub.Good U) : ρ (ρ.out U) = U := by
  obtain ⟨_,_,rfl⟩ := h
  rw [out_image]

theorem out_live (U) : (ρ.out U).live r ⊆ U.live r' := by
  by_cases h : ∃ D, ρ D = U
  · obtain ⟨_,rfl⟩ := h
    rw [ρ.live, out_image]
  · simp [out,h]

theorem good_out (h : ρ.sub.Good U) : G.Good (ρ.out U) := by
  obtain ⟨_,h,rfl⟩ := h
  rwa [out_image]

theorem fam_out {F} (h : ρ.sub.Fam b F) :
    G.Fam b (fun i => ρ.out (F i)) := by
  obtain ⟨_,h,rfl⟩ := h
  simpa

theorem le_out (h : ρ.sub.Good U) (k : ρ.sub.Good V) (l : U ≤ V) :
    ρ.out U ≤ ρ.out V :=
  ρ.le_iff.mp (by rwa [ρ.restore h, ρ.restore k])

def outRename : Rename ρ.sub G where
  axes := .refl A
  twistMap := ρ.out
  live_image_sub U := by simpa using ρ.out_live U
  good := ρ.good_out
  fam := ρ.fam_out
  mono := ρ.le_out
  base := by rw [← ρ.base, ρ.out_image]
  boxplus := by
    rintro _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩ t
    rw [ρ.live,ρ.live] at t
    rw [← ρ.boxplus h k t, out_image, out_image, out_image]

def inRename : Rename G ρ.sub where
  good h := ⟨_,h,rfl⟩
  fam h := ⟨_,h,rfl⟩
  __ := ρ.toRename

theorem on_out {s} (h : ρ.sub.On s U) : G.On s (ρ.out U) :=
  ⟨ρ.good_out h.good,(ρ.out_live _).trans h.span⟩

theorem subFits {D} (h : G.Fits b Ω D) : ρ.sub.Fits b Ω (fun i => ρ (D i)) :=
  ⟨⟨_,h.fam,rfl⟩,fun i => (ρ.live _).symm ▸ h.span i⟩

theorem subExists {D} (h : G.Fits b Ω D) :
    ∃ U, ρ.sub.Fits b Ω U ∧ D = (fun i => ρ.out (U i)) :=
  ⟨_,ρ.subFits h,funext fun _ => (ρ.out_image _).symm⟩

theorem sub_bounds (a : G.HasBounds) : ρ.sub.HasBounds := by
  rintro _ _ _ _ _ ⟨⟨D,h,rfl⟩,t⟩ ⟨⟨E,k,rfl⟩,u⟩
  simp only [ρ.live] at t u
  obtain ⟨F,l,i,j⟩ := a ⟨h,t⟩ ⟨k,u⟩
  exact ⟨_,ρ.subFits l,fun _ => ρ.le_iff.mpr (i _),fun _ => ρ.le_iff.mpr (j _)⟩

end Inclusion
end Layout

namespace Scalar

variable (W : Scalar G L M) (ρ : Layout.Inclusion G H)

private abbrev image :=
  W.rename ρ.outRename (ρ.outRename.admits_same (M := M) rfl)

private abbrev round := (W.image ρ).rename ρ.inRename ρ.admits

private theorem roGood {D} (h : G.Good D) : G.Good (ρ.out (ρ D)) := by simpa
private theorem roOn {s D} (h : G.On s D) : G.On s (ρ.out (ρ D)) := by simpa

private theorem mapIso {D E} (d : G.Fits b Ω D) (e : G.Fits b Ω E) (h : D = E) :
    IsIso (W.map d e h.le) := by
  subst E; rw [ScalarCore.map_id]; infer_instance

private def roundEqv : (W.round ρ).Eqv W where
  rawApp d := W.rawMap (roGood ρ d) d (ρ.out_image _).le
  naturality d e h := by
    exact (W.rawMap_comp (roGood ρ d) (roGood ρ e) e (by simpa) _).trans
      (W.rawMap_comp (roGood ρ d) d e (ρ.out_image _).le h).symm
  lift_app {_ _ _ D} d := by
    have e : (fun i => ρ.out (ρ (D i))) = D := funext fun i => ρ.out_image _
    exact (W.map (e.symm ▸ d) d e.le).liftWith (mapIso W _ d e)
  app_unit d h := W.laws.unit_nat (roOn ρ d) d (by simpa) (ρ.out_image _).le
  app_mul x _ _ _ d e f h :=
    (W.laws.mul_nat x (roOn ρ d) (roOn ρ e) (roOn ρ f) d e f (by simpa) h
      (ρ.out_image _).le (ρ.out_image _).le (ρ.out_image _).le).symm

/-- Extension criterion along a layout inclusion. -/
structure Prospect where
  Valid : ∀ {D U}, H.Good D → (hU : G.Good U) → D ≤ ρ U → (W.raw hU ⟶ W.raw hU) → Prop
  idem : ∀ {D U} {d : H.Good D} {u : G.Good U} {i p}, Valid d u i p → p ≫ p = p
  id : ∀ {U} (u : G.Good U), Valid (ρ.good u) u le_rfl (𝟙 _)
  nest : ∀ {D E U V} {d : H.Good D} {e : H.Good E}
    {u : G.Good U} {v : G.Good V} {i j p q},
    Valid d u i p → Valid e v j q → D ≤ E →
    ∀ {Z} (w : G.Good Z) (a : U ≤ Z) (b : V ≤ Z),
    RangeLE (p ≫ W.rawMap u w a) (q ≫ W.rawMap v w b)
  family : ∀ {ι : Type} {b : Budget ι} {Ω D} (d : H.Fits b Ω D),
    ∃ U, ∃ u : G.Fits b Ω U, ∃ i : ∀ j, D j ≤ ρ (U j), ∃ p : W.obj u ⟶ W.obj u,
      ∀ j, Valid (d.good j) (u.good j) (i j) (p.raw j)

variable {W ρ} (T : Prospect W ρ)

namespace Prospect

/-- Criterion on products of valid idempotents. (We make
the final inequality explicit here to minimize assumptions.) -/
def Boxes : Prop :=
  ∀ {s t z} (x : Forked s t z) {D E U V} (d : H.On s D) (e : H.On t E)
    (u : G.On s U) (v : G.On t V) (i : D ≤ ρ U) (j : E ≤ ρ V)
    (k : D.boxplus r' E ≤ ρ (U.boxplus r V))
    (p : W.here u ⟶ W.here u) (q : W.here v ⟶ W.here v),
    T.Valid d.good u.good i p.raw → T.Valid e.good v.good j q.raw →
    T.Valid (d.boxplus e x).good (u.boxplus v x).good k (W.boxEnd x u v p q).raw

def Realizes {X : Scalar H L M} (e : (X.rename ρ.toRename ρ.admits).Eqv W) : Prop :=
  ∀ ⦃D U⦄ ⦃d : H.Good D⦄ ⦃u : G.Good U⦄ ⦃i p⦄,
    T.Valid d u i p → SameRange (X.rawMap d (ρ.good u) i ≫ e.rawApp u) p

private theorem valid_id {D U} (d : H.Good D) (u : G.Good U) (eq : D = ρ U) :
    T.Valid d u eq.le (𝟙 _) := by
  subst D; exact T.id u

private def toPlan : (W.image ρ).Plan ρ.sub_le where
  Valid d u i := T.Valid d (ρ.good_out u) (i.trans (ρ.restore u).ge)
  idem h := T.idem h
  id u := T.valid_id _ _ (ρ.restore u).symm
  nest {_ _ _ _ _ _ u v _ _ _ _} hp hq l _ w a b :=
    T.nest hp hq l (ρ.good_out w) (ρ.le_out u w a) (ρ.le_out v w b)
  exists_valid d := by
    obtain ⟨U,u,i,p,h⟩ := T.family d
    obtain ⟨V,v,rfl⟩ := ρ.subExists u
    exact ⟨V,v,fun j => (i j).trans (ρ.restore (v.good j)).le,p,h⟩

private theorem Boxes.general (b : T.Boxes) {s t z} (x : Forked s t z)
    {D E U V F} (eq : U.boxplus r V = F)
    (d : H.On s D) (e : H.On t E) (u : G.On s U) (v : G.On t V) (w : G.On z F)
    (i : D ≤ ρ U) (j : E ≤ ρ V) (k : D.boxplus r' E ≤ ρ F)
    (p : W.here u ⟶ W.here u) (q : W.here v ⟶ W.here v) (t : W.here w ⟶ W.here w)
    (h : W.hereMul x u v w eq.le ≫ t = (M.kron x).map p q ≫ W.hereMul x u v w eq.le)
    (hp : T.Valid d.good u.good i p.raw) (hq : T.Valid e.good v.good j q.raw) :
    T.Valid (d.boxplus e x).good w.good k t.raw := by
  subst F
  have : t = W.boxEnd x u v p q := (cancel_epi (W.hereMul x u v (u.boxplus v x) le_rfl)).mp
    (h.trans (W.hereMul_boxEnd ..).symm)
  rw [this]
  exact b x d e u v i j k p q hp hq

private theorem Boxes.toPlan [IsOrderedAddMonoid P'] [IsOrderedAddMonoid S] (b : T.Boxes) :
    (W.image ρ).Boxes T.toPlan := by
  intro s t z x D E U V d e u v i j p q hp hq
  exact Boxes.general T b x (ρ.outRename.boxplus u.good v.good (u.disjoint v x)).symm
    d e (ρ.on_out u) (ρ.on_out v) (ρ.on_out (u.boxplus v x))
    _ _ _ p q _ ((W.image ρ).hereMul_boxEnd x u v p q) hp hq

private theorem realize_eq {X : Scalar H L M}
    (g : (X.restrict ρ.sub_le).Eqv (W.image ρ))
    (h : T.toPlan.Realizes g.toEqv)
    {D U V} (d : H.Good D) (u : G.Good U) (v : ρ.sub.Good V)
    (eq : ρ.out V = U) (i : D ≤ ρ U) (j : D ≤ V) {p}
    (hp : T.Valid d u i p) :
    SameRange (X.rawMap d (ρ.sub_le.good v) j ≫
      g.rawApp v ≫ W.rawMap (ρ.good_out v) u eq.le) p := by
  subst U
  erw [ScalarCore.rawMap_id,Category.comp_id]
  exact @h D V d v j p hp

theorem extend [IsOrderedAddMonoid P'] [IsOrderedAddMonoid S]
    (a : G.HasBounds) (b : T.Boxes) :
    ∃ X : Scalar H L M, ∃ e : (X.rename ρ.toRename ρ.admits).Eqv W, T.Realizes e := by
  obtain ⟨X,g,h⟩ :=
    (W.image ρ).extend (ρ.sub_bounds a) T.toPlan (Boxes.toPlan T b)
  refine ⟨X,(g.rename ρ.inRename ρ.admits).trans (W.roundEqv ρ),?_⟩
  intro D U d u i p hp
  exact realize_eq T g h d u ⟨_,u,rfl⟩ (ρ.out_image U) i i hp

end Prospect
end Scalar
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
