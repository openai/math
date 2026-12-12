import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.GrassmannH.ModuleActions
import OAI.CategoryTheory.DG.TotalKernel.Diagonal

/-!
A degree-zero class universal for both actions represents the kernel in both variables. Tensor
products preserve this property.
-/

/-! A `TotalKernel` is a (covariant/covariant) dg kernel with two bases. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open BigradedDG (Cochain)
open GrassmannH
open Grassmann (Symmetry transform)
open Function

variable {A B : DG.DGCat}

namespace DGCat

lemma isomorphicH₀_iff_exists_invertibleClass (a b : A.Obj) :
    A.bundled.Isomorphic a b ↔ ∃ x : GrassmannHomH A a b, IsInvertibleClass x := by
  constructor
  · rintro ⟨e⟩
    change BigradedDG.Morita.CohomologyIso (BigradedDG.Morita.IndexedCategory.ofCategory A) a b at e
    exact ⟨_, invertibleClass_of_isomorphism e⟩
  · rintro ⟨x, hx⟩
    exact ⟨hx.toHIso.choose⟩

lemma EssSurjH₀.invertibleClass {F : A ⟶ B} (h : EssSurjH₀ F) (b : B.Obj) :
    ∃ (a : A.Obj) (x : GrassmannHomH B (F.obj a) b), IsInvertibleClass x := by
  obtain ⟨a, ha⟩ := h b
  exact ⟨a, (isomorphicH₀_iff_exists_invertibleClass _ _).mp ha⟩

lemma qff_via_iff (F : A ⟶ B) :
    QuasiFullyFaithful F ↔ ∀ a b, Bijective (GrassmannH.via F : GrassmannHomH A a b → _) :=
  forall_congr' fun _ => forall_congr' fun _ => (arrow_bij _).symm

end DGCat

namespace GrassmannH

structure Action (A : DG.DGCat) (M : A.Obj → Cochain) where
  act {a b : A.Obj} : GrassmannHomH A a b → GrassmannH (M a) → GrassmannH (M b)
  unit {a : A.Obj} m : act (GrassmannH.ident A a) m = m
  comp {a b c : A.Obj} (y : GrassmannHomH A b c) (x : GrassmannHomH A a b) m :
    act (y ⋄ₕ x) m = act y (act x m)
  equivariant {a b : A.Obj} (t : Symmetry) (x : GrassmannHomH A a b) m :
    transform t (act x m) = act (transform t x) (transform t m)

namespace Action

variable {M : A.Obj → Cochain} (w : GrassmannH.Action A M) {a b : A.Obj}
  {m : GrassmannH (M a)} {n : GrassmannH (M b)} {x : GrassmannHomH A a b}

lemma pure (hx : IsPure 0 x) (hm : IsPure 0 m) :
    IsPure 0 (w.act x m) := by
  rw [pure_zero_iff] at hx hm ⊢
  intro t
  rw [equivariant, hx, hm]

lemma bij (hx : IsInvertibleClass x) : Bijective (w.act x) := by
  obtain ⟨y, r, l⟩ := hx.inv
  apply bijective_iff_has_inverse.mpr
  exact ⟨w.act y,fun _ => by rw [← w.comp,l]; exact w.unit _,
    fun _ => by rw [← w.comp,r]; exact w.unit _⟩

abbrev Universal (m : GrassmannH (M a)) : Prop :=
  ∀ b, Bijective (fun x : GrassmannHomH A a b => w.act x m)

lemma universal_act (hm : w.Universal m) (hx : IsInvertibleClass x) :
    w.Universal (w.act x m) := by
  intro c
  simp_rw [← w.comp]
  exact (hm c).comp (hx.pre _)

lemma exists_iso_of_universal (hm : w.Universal m) (hn : w.Universal n)
    (pm : IsPure 0 m) (pn : IsPure 0 n) :
    ∃ x : GrassmannHomH A a b, IsInvertibleClass x ∧ w.act x m = n := by
  obtain ⟨x, rfl⟩ := (hm b).surjective n
  have px : IsPure 0 x :=
    (pure_iff_of_inj (hm b).injective
      (fun t _ => by rw [equivariant,(pure_zero_iff _).mp pm t]) x).mp pn
  refine ⟨x, invertibleClass_of_pre px ?_, rfl⟩
  intro c
  have hi : Bijective ((fun z : GrassmannHomH A a c => w.act z m) ∘ (· ⋄ₕ x)) := by
    simp_rw [Function.comp_def, w.comp]
    exact hn _
  exact hi.of_comp_left (hm c).injective

lemma bij_of_invertibleClass {c : A.Obj}
    {p : GrassmannH (M c)} (hx : IsInvertibleClass x)
    (h : Bijective (fun y : GrassmannHomH A c a => w.act y p)) :
    Bijective (fun y : GrassmannHomH A c b => w.act y p) := by
  apply ((hx.post c).of_comp_iff _).mp
  simp_rw [Function.comp_def, w.comp]
  exact (w.bij hx).comp h

lemma universal_iff {N : B.Obj → Cochain} (v : GrassmannH.Action B N)
    {F : A ⟶ B} (hF : DGCat.DKEquivalence F)
    (p : ∀ a, GrassmannH (M a) → GrassmannH (N (F.obj a)))
    (hp : ∀ a, Bijective (p a))
    (comm : ∀ {a b} (x : GrassmannHomH A a b) m,
      p b (w.act x m) = v.act (GrassmannH.via F x) (p a m)) :
    v.Universal (p a m) ↔ w.Universal m := by
  have iff (b) :
      Bijective (fun x : GrassmannHomH B _ (F.obj b) => v.act x (p a m)) ↔
        Bijective (fun x : GrassmannHomH A a b => w.act x m) := by
    rw [← ((DGCat.qff_via_iff F).mp hF.1 a b).of_comp_iff]
    simp_rw [Function.comp_def, ← comm]
    exact (hp b).of_comp_iff' _
  refine ⟨fun r b => (iff b).mp (r _), fun r y => ?_⟩
  obtain ⟨c, x, hx⟩ := hF.2.invertibleClass y
  exact v.bij_of_invertibleClass hx ((iff c).mpr (r c))

lemma universal_of_comm {N : A.Obj → Cochain} (v : GrassmannH.Action A N)
    (p : ∀ a, GrassmannH (M a) → GrassmannH (N a))
    (hp : ∀ a, Bijective (p a))
    (comm : ∀ {a b} (x : GrassmannHomH A a b) m,
      v.act x (p a m) = p b (w.act x m))
    (hm : w.Universal m) :
    v.Universal (p a m) := by
  intro b
  simp_rw [comm]
  exact (hp b).comp (hm b)

end Action
end GrassmannH

namespace TotalKernel

abbrev EnvelopeFiberH (X : TotalKernel) (a : X.base.1.Obj) (b : X.base.2.Obj) :=
  GrassmannH (X.value a b)

variable (X : TotalKernel)

def actPairH {a a' : X.base.1.Obj} {b b' : X.base.2.Obj}
    (x : GrassmannHomH X.base.1 a a') (y : GrassmannHomH X.base.2 b b') (m : X.EnvelopeFiberH a b) :
    X.EnvelopeFiberH a' b' :=
  GrassmannH.act X.kernel (GrassmannH.tensorHom x y) m

def left {a a' : X.base.1.Obj} {b : X.base.2.Obj}
    (x : GrassmannHomH X.base.1 a a') (m : X.EnvelopeFiberH a b) : X.EnvelopeFiberH a' b :=
  X.actPairH x (GrassmannH.ident _ b) m

def right {a : X.base.1.Obj} {b b' : X.base.2.Obj}
    (y : GrassmannHomH X.base.2 b b') (m : X.EnvelopeFiberH a b) : X.EnvelopeFiberH a b' :=
  X.actPairH (GrassmannH.ident _ a) y m

structure Biuniversal {a : X.base.1.Obj} {b : X.base.2.Obj} (m : X.EnvelopeFiberH a b) : Prop where
  pure : IsPure 0 m
  left (a' : X.base.1.Obj) : Bijective (fun x : GrassmannHomH X.base.1 a a' => X.left x m)
  right (b' : X.base.2.Obj) : Bijective (fun y : GrassmannHomH X.base.2 b b' => X.right y m)

structure Birepresentable : Prop where
  left (a : X.base.1.Obj) : ∃ b, ∃ m : X.EnvelopeFiberH a b, X.Biuniversal m
  right (b : X.base.2.Obj) : ∃ a, ∃ m : X.EnvelopeFiberH a b, X.Biuniversal m

variable {X} {Y Z : TotalKernel} {f : X ⟶ Y}
  {a a' a'' : X.base.1.Obj} {b b' b'' : X.base.2.Obj} {m : X.EnvelopeFiberH a b}

def mapEnvelopeH (f : X ⟶ Y) (m : X.EnvelopeFiberH a b) :
    Y.EnvelopeFiberH (f.base.1.obj a) (f.base.2.obj b) :=
  arrow (fiberHom f a b) m

def PreservesBiuniversal (f : X ⟶ Y) : Prop :=
  ∀ ⦃a b⦄ ⦃m : X.EnvelopeFiberH a b⦄, X.Biuniversal m → Y.Biuniversal (mapEnvelopeH f m)

structure DKEquivalence (f : X ⟶ Y) : Prop where
  fst : DGCat.DKEquivalence f.base.1
  snd : DGCat.DKEquivalence f.base.2
  quasi : WeakEq f.hom

lemma actPairH_ident (m : X.EnvelopeFiberH a b) :
    X.actPairH (GrassmannH.ident _ a) (GrassmannH.ident _ b) m = m := by
  unfold actPairH; rw [tensorHom_ident, GrassmannH.act_ident]

lemma actPairH_mul (x : GrassmannHomH X.base.1 a a') (y : GrassmannHomH X.base.2 b b')
    (u : GrassmannHomH X.base.1 a' a'') (v : GrassmannHomH X.base.2 b' b'')
    (m : X.EnvelopeFiberH a b) :
    X.actPairH (u ⋄ₕ x) (v ⋄ₕ y) m = X.actPairH u v (X.actPairH x y m) := by
  unfold actPairH; rw [← tensorHom_mul, GrassmannH.act_mul]

lemma left_right (x : GrassmannHomH X.base.1 a a') (y : GrassmannHomH X.base.2 b b')
    (m : X.EnvelopeFiberH a b) :
    X.left x (X.right y m) = X.actPairH x y m := by
  unfold left right
  rw [← actPairH_mul, mul_one, one_mul]

lemma right_left (y : GrassmannHomH X.base.2 b b') (x : GrassmannHomH X.base.1 a a')
    (m : X.EnvelopeFiberH a b) :
    X.right y (X.left x m) = X.actPairH x y m := by
  unfold left right
  rw [← actPairH_mul, mul_one, one_mul]

lemma commute (x : GrassmannHomH X.base.1 a a') (y : GrassmannHomH X.base.2 b b')
    (m : X.EnvelopeFiberH a b) :
    X.left x (X.right y m) = X.right y (X.left x m) := by
  rw [left_right, right_left]

lemma mapEnvelopeH_comp (f : X ⟶ Y) (g : Y ⟶ Z) (m : X.EnvelopeFiberH a b) :
    mapEnvelopeH (f ≫ g) m = mapEnvelopeH g (mapEnvelopeH f m) := by
  rw [mapEnvelopeH, fiberHom_comp]
  exact arrow_comp _ _ _

lemma mapEnvelopeH_actPairH (f : X ⟶ Y)
    (x : GrassmannHomH X.base.1 a a') (y : GrassmannHomH X.base.2 b b')
    (m : X.EnvelopeFiberH a b) :
    mapEnvelopeH f (X.actPairH x y m) =
      Y.actPairH (GrassmannH.via f.base.1 x) (GrassmannH.via f.base.2 y) (mapEnvelopeH f m) :=
  (GrassmannH.send_over_act f.hom (GrassmannH.tensorHom x y) m).trans
    (congrArg (GrassmannH.act Y.kernel · (mapEnvelopeH f m))
        (GrassmannH.via_tensorHom f.base.1 f.base.2 x y))

lemma PreservesBiuniversal.comp {g : Y ⟶ Z} (p : PreservesBiuniversal f)
    (q : PreservesBiuniversal g) :
    PreservesBiuniversal (f ≫ g) :=
  fun {_ _ _} h => by rw [mapEnvelopeH_comp]; exact q (p h)

private lemma transform_ident (t : Symmetry) (A : DG.DGCat) (a : A.Obj) :
    transform t (GrassmannH.ident A a) = GrassmannH.ident A a :=
  (pure_zero_iff _).mp (one_pure a) t

lemma mapEnvelopeH_left (f : X ⟶ Y) (x : GrassmannHomH X.base.1 a a') (m : X.EnvelopeFiberH a b) :
    mapEnvelopeH f (X.left x m) = Y.left (GrassmannH.via f.base.1 x) (mapEnvelopeH f m) := by
  unfold left; rw [mapEnvelopeH_actPairH, GrassmannH.via_ident]

lemma left_ident (m : X.EnvelopeFiberH a b) :
    X.left (GrassmannH.ident _ a) m = m := actPairH_ident m

lemma left_mul (y : GrassmannHomH X.base.1 a' a'') (x : GrassmannHomH X.base.1 a a')
    (m : X.EnvelopeFiberH a b) :
    X.left (y ⋄ₕ x) m = X.left y (X.left x m) := by
  unfold left; rw [← actPairH_mul, one_mul]

def leftAction (X : TotalKernel) (b : X.base.2.Obj) :
    GrassmannH.Action X.base.1 (fun a => X.value a b) where
  act := X.left
  unit := left_ident
  comp := left_mul
  equivariant t x m := by
    unfold left actPairH; rw [GrassmannH.transform_act, GrassmannH.transform_tensorHom, TotalKernel.transform_ident]

lemma mapEnvelopeH_right (f : X ⟶ Y) (x : GrassmannHomH X.base.2 b b') (m : X.EnvelopeFiberH a b) :
    mapEnvelopeH f (X.right x m) = Y.right (GrassmannH.via f.base.2 x) (mapEnvelopeH f m) := by
  unfold right; rw [mapEnvelopeH_actPairH, GrassmannH.via_ident]

lemma right_ident (m : X.EnvelopeFiberH a b) :
    X.right (GrassmannH.ident _ b) m = m := actPairH_ident m

lemma right_mul (y : GrassmannHomH X.base.2 b' b'') (x : GrassmannHomH X.base.2 b b')
    (m : X.EnvelopeFiberH a b) :
    X.right (y ⋄ₕ x) m = X.right y (X.right x m) := by
  unfold right; rw [← actPairH_mul, one_mul]

def rightAction (X : TotalKernel) (a : X.base.1.Obj) :
    GrassmannH.Action X.base.2 (fun b => X.value a b) where
  act := X.right
  unit := right_ident
  comp := right_mul
  equivariant t x m := by
    unfold right actPairH; rw [GrassmannH.transform_act, GrassmannH.transform_tensorHom, TotalKernel.transform_ident]

lemma Biuniversal.exists_right_iso {n : X.EnvelopeFiberH a b'} (hm : X.Biuniversal m)
    (hn : X.Biuniversal n) :
    ∃ x : GrassmannHomH X.base.2 b b', IsInvertibleClass x ∧ X.right x m = n :=
  (X.rightAction a).exists_iso_of_universal hm.right hn.right hm.pure hn.pure

lemma Biuniversal.by_left {x : GrassmannHomH X.base.1 a a'} (hm : X.Biuniversal m)
    (hx : IsInvertibleClass x) :
    X.Biuniversal (X.left x m) where
  pure := (X.leftAction b).pure hx.pure hm.pure
  left := (X.leftAction b).universal_act hm.left hx
  right := (X.rightAction a).universal_of_comm (X.rightAction a')
    (fun _ => X.left x)
    (fun b => (X.leftAction b).bij hx)
    (fun y m => (TotalKernel.commute x y m).symm)
    hm.right

lemma Biuniversal.by_right {y : GrassmannHomH X.base.2 b b'} (hm : X.Biuniversal m)
    (hy : IsInvertibleClass y) :
    X.Biuniversal (X.right y m) where
  pure := (X.rightAction a).pure hy.pure hm.pure
  right := (X.rightAction a).universal_act hm.right hy
  left := (X.leftAction b).universal_of_comm (X.leftAction b')
    (fun _ => X.right y)
    (fun a => (X.rightAction a).bij hy)
    (fun x m => TotalKernel.commute x y m)
    hm.left

lemma preservesBiuniversal_of_left (h : ∀ (a : X.base.1.Obj), ∃ a' b,
    X.base.1.bundled.Isomorphic a' a ∧
    ∃ n : X.EnvelopeFiberH a' b, X.Biuniversal n ∧ Y.Biuniversal (mapEnvelopeH f n)) :
    PreservesBiuniversal f := by
  intro a b m hm
  obtain ⟨a', b', l, n, hn, k⟩ := h a
  obtain ⟨x, hx⟩ := (DGCat.isomorphicH₀_iff_exists_invertibleClass _ _).mp l
  obtain ⟨y, hy, rfl⟩ := (hn.by_left hx).exists_right_iso hm
  rw [mapEnvelopeH_right, mapEnvelopeH_left]
  exact (k.by_left (hx.via _)).by_right (hy.via _)

lemma DKEquivalence.bij (h : DKEquivalence f) (a b) :
    Bijective (fun m : X.EnvelopeFiberH a b => mapEnvelopeH f m) :=
  (arrow_bij (fiberHom f a b)).mpr (h.quasi (a, b))

private lemma biuniversal_iff :
    X.Biuniversal m ↔ IsPure 0 m ∧ (X.leftAction b).Universal m ∧ (X.rightAction a).Universal m :=
  ⟨fun h => ⟨h.pure, h.left, h.right⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

lemma DKEquivalence.biuniversal (h : DKEquivalence f) :
    Y.Biuniversal (mapEnvelopeH f m) ↔ X.Biuniversal m := by
  rw [biuniversal_iff, biuniversal_iff]
  exact and_congr
    (pure_iff_of_inj (h.bij a b).injective (fun _ _ => GrassmannH.transform_map ..) _)
    (and_congr
      ((X.leftAction b).universal_iff (Y.leftAction (f.base.2.obj b)) h.fst
        (fun _ => mapEnvelopeH f) (fun _ => h.bij _ _) (mapEnvelopeH_left f))
      ((X.rightAction a).universal_iff (Y.rightAction (f.base.1.obj a)) h.snd
        (fun _ => mapEnvelopeH f) (fun _ => h.bij _ _) (mapEnvelopeH_right f)))

lemma DKEquivalence.preservesBiuniversal (h : DKEquivalence f) : PreservesBiuniversal f :=
  fun {_ _ _} => h.biuniversal.mpr

lemma PreservesBiuniversal.birepresentable (k : PreservesBiuniversal f) (h : X.Birepresentable)
    (i : DGCat.EssSurjH₀ f.base.1) (j : DGCat.EssSurjH₀ f.base.2) :
    Y.Birepresentable where
  left c := by
    obtain ⟨a, x, hx⟩ := i.invertibleClass c
    obtain ⟨_, _, hm⟩ := h.left a
    exact ⟨_, _, (k hm).by_left hx⟩
  right c := by
    obtain ⟨b, x, hx⟩ := j.invertibleClass c
    obtain ⟨_, _, hm⟩ := h.right b
    exact ⟨_, _, (k hm).by_right hx⟩

lemma DKEquivalence.birepresentable (h : DKEquivalence f) :
    Y.Birepresentable ↔ X.Birepresentable := by
  refine ⟨fun s => ⟨?_, ?_⟩, fun t => h.preservesBiuniversal.birepresentable t h.fst.2 h.snd.2⟩
  · intro a
    obtain ⟨c, n, hn⟩ := s.left (f.base.1.obj a)
    obtain ⟨b, _, hy⟩ := h.snd.2.invertibleClass c
    obtain ⟨z, hz, _⟩ := hy.inverse
    obtain ⟨m, e⟩ := (h.bij a b).surjective (Y.right z n)
    dsimp only at e
    exact ⟨b, m, h.biuniversal.mp (e.symm ▸ hn.by_right hz)⟩
  · intro b
    obtain ⟨c, n, hn⟩ := s.right (f.base.2.obj b)
    obtain ⟨a, _, hy⟩ := h.fst.2.invertibleClass c
    obtain ⟨z, hz, _⟩ := hy.inverse
    obtain ⟨m, e⟩ := (h.bij a b).surjective (Y.left z n)
    dsimp only at e
    exact ⟨a, m, h.biuniversal.mp (e.symm ▸ hn.by_left hz)⟩

lemma DKEquivalence.post {g : Y ⟶ Z} (h : DKEquivalence g) :
    PreservesBiuniversal (f ≫ g) ↔ PreservesBiuniversal f :=
  ⟨fun k _ _ _ hm => h.biuniversal.mp (by rw [← mapEnvelopeH_comp]; exact k hm),
    fun k => k.comp h.preservesBiuniversal⟩

/-! ## Diagonal -/

lemma represents_tensorHom {i j : A.Obj} {k l : B.Obj}
    {x : GrassmannHom A i j} {y : GrassmannHom B k l} {u : GrassmannHomH A i j}
      {v : GrassmannHomH B k l}
    (hx : Represents x u) (hy : Represents y v) :
    Represents (Grassmann.tensorHom x y) (GrassmannH.tensorHom u v) :=
  hx.pair hy

lemma class_actPairH {x : GrassmannHom X.base.1 a a'} {y : GrassmannHom X.base.2 b b'}
    {p : X.envelopeFiber a b}
    {u : GrassmannHomH X.base.1 a a'} {v : GrassmannHomH X.base.2 b b'}
    (hx : Represents x u) (hy : Represents y v) (hp : Represents p m) :
    Represents (X.actPair x y p) (X.actPairH u v m) :=
  (represents_tensorHom hx hy).act (M := X.kernel) hp

open _root_.OAI.CategoryTheory.DG.DGCat

variable {i i' j j' : A.Obj}

lemma actPairH_diag (x : GrassmannHomH A i i') (y : GrassmannHomH A j' j)
    (p : GrassmannHomH A j i) :
    (diag.obj A).actPairH x y p = x ⋄ₕ p ⋄ₕ y := by
  apply (class_actPairH (X := diag.obj A) (represents_rep x) (represents_rep y)
      (represents_rep p)).unique
  rw [actPair_diag]
  exact (represents_rep x).mul (A := BigradedDG.Morita.IndexedCategory.ofCategory A)
    ((represents_rep p).mul (A := BigradedDG.Morita.IndexedCategory.ofCategory A) (represents_rep y))

lemma left_diag (x : GrassmannHomH A i i') (p : GrassmannHomH A j i) :
    (diag.obj A).left x p = x ⋄ₕ p := by
  refine (actPairH_diag x (GrassmannH.ident A j) p).trans ?_
  rw [mul_one]

lemma right_diag (y : GrassmannHomH A j' j) (p : GrassmannHomH A j i) :
    (diag.obj A).right y p = p ⋄ₕ y := by
  refine (actPairH_diag (GrassmannH.ident A i) y p).trans ?_
  rw [one_mul]

lemma biuniversal_diag {p : GrassmannHomH A j i} :
    (diag.obj A).Biuniversal p ↔ IsInvertibleClass p := by
  constructor
  · intro h
    refine invertibleClass_of_pre h.pure fun a => ?_
    simp_rw [← left_diag]
    exact h.left a
  · intro h
    refine ⟨h.pure, fun a => ?_, fun b => ?_⟩
    · change Bijective (fun x : GrassmannHomH A i a => (diag.obj A).left x p)
      simp_rw [left_diag]
      exact h.pre _
    · change Bijective (fun y : GrassmannHomH A b j => (diag.obj A).right y p)
      simp_rw [right_diag]
      exact h.post _

lemma birepresentable_diag (A : DG.DGCat) : (diag.obj A).Birepresentable where
  left i := ⟨i, GrassmannH.ident A i, biuniversal_diag.mpr (invertibleClass_one _)⟩
  right j := ⟨j, GrassmannH.ident A j, biuniversal_diag.mpr (invertibleClass_one _)⟩

lemma mapEnvelopeH_diag (f : A ⟶ B) (p : GrassmannHomH A j i) :
    mapEnvelopeH (diag.map f) p = GrassmannH.via f p := rfl

end TotalKernel

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory
open BigradedDG (Cochain)
open Function

lemma EvenLinear.has_inverse {X Y : Cochain} {f : Grassmann X → Grassmann Y}
    (sf : EvenLinear f) (hf : Bijective f) :
    ∃ g, EvenLinear g ∧ LeftInverse g f ∧ RightInverse g f := by
  obtain ⟨g, l, r⟩ := bijective_iff_has_inverse.mp hf
  exact ⟨g, {
    add := fun _ _ => hf.injective (by rw [sf.add, r, r, r])
    smul := fun _ _ => hf.injective (by rw [sf.smul, r, r])
    wedgeMul := fun h _ => hf.injective (by rw [sf.wedgeMul h, r, r])
  }, l, r⟩

namespace GrassmannH

variable {X X' Y Y' : Cochain}

lemma tensor_pair {f : GrassmannH X → GrassmannH X'} {g : GrassmannH Y → GrassmannH Y'}
    (sf : EvenLinear f) (sg : EvenLinear g) :
    ∃ h : GrassmannH (X ⊗ Y) → GrassmannH (X' ⊗ Y'),
      EvenLinear h ∧ ∀ x y, h (pair x y) = pair (f x) (g y) := by
  let t (x : GrassmannH X) (y : GrassmannH Y) := pair (f x) (g y)

  have l y : EvenLinear (t · y) := (evenLinear_pair_left _).comp sf
  have r x : EvenLinear (t x) := (evenLinear_pair_right _).comp sg
  refine ⟨fun p => Grassmann.tensorLift t l r (Grassmann.map (μ _ _).inv p),
    (Grassmann.evenLinear_tensorLift ..).comp (Grassmann.evenLinear_map _), fun x y => ?_⟩
  dsimp only
  rw [pair, Grassmann.map_hom_inv, Grassmann.tensorLift_pair]

lemma bij_pair {f : GrassmannH X → GrassmannH X'} {g : GrassmannH Y → GrassmannH Y'}
    {h : GrassmannH (X ⊗ Y) → GrassmannH (X' ⊗ Y')}
    (sf : EvenLinear f) (sg : EvenLinear g) (sh : EvenLinear h) (bf : Bijective f)
      (bg : Bijective g)
    (e : ∀ x y, h (pair x y) = pair (f x) (g y)) :
    Bijective h := by
  obtain ⟨_, s, l, r⟩ := sf.has_inverse bf
  obtain ⟨_, s', l', r'⟩ := sg.has_inverse bg
  obtain ⟨k, sk, eq⟩ := tensor_pair s s'
  apply bijective_iff_has_inverse.mpr
  refine ⟨k, pair_ext (sk.comp sh) EvenLinear.id ?_, pair_ext (sh.comp sk) EvenLinear.id ?_⟩
  · intro x y; rw [e, eq, l, l']
  · intro x y; rw [eq, e, r, r']

variable {A B : DG.DGCat} {i j : A.Obj} {k l : B.Obj}

lemma evenLinear_tensorHom_left (y : GrassmannHomH B k l) :
    EvenLinear (fun x : GrassmannHomH A i j => tensorHom x y) :=
  evenLinear_pair_left y

lemma evenLinear_tensorHom_right (x : GrassmannHomH A i j) :
    EvenLinear (fun y : GrassmannHomH B k l => tensorHom x y) :=
  evenLinear_pair_right x

end GrassmannH

namespace TotalKernel
open GrassmannH

variable {X Y Z W : TotalKernel}
  {a a' : X.base.1.Obj} {b b' : X.base.2.Obj}
  {c c' : Y.base.1.Obj} {d d' : Y.base.2.Obj}

attribute [local irreducible] Cochain.coh

lemma evenLinear_left (m : X.EnvelopeFiberH a b) :
    EvenLinear (fun x : GrassmannHomH X.base.1 a a' => X.left x m) := by
  have h1 := (evenLinear_act_left (M := X.kernel) (a := (a, b)) (b := (a', b)) m)
  have h2 := (evenLinear_tensorHom_left (A := X.base.1) (i := a) (j := a') (ident X.base.2 b))
  have h := EvenLinear.comp h1 h2
  exact h

lemma evenLinear_right (m : X.EnvelopeFiberH a b) :
    EvenLinear (fun y : GrassmannHomH X.base.2 b b' => X.right y m) := by
  have h1 := (evenLinear_act_left (M := X.kernel) (a := (a, b)) (b := (a, b')) m)
  have h2 := (evenLinear_tensorHom_right (B := X.base.2) (k := b) (l := b') (ident X.base.1 a))
  have h := EvenLinear.comp h1 h2
  exact h

def tensorFiberH (m : X.EnvelopeFiberH a b) (n : Y.EnvelopeFiberH c d) :
    (X ⊗ Y).EnvelopeFiberH (a, c) (b, d) :=
  pair m n

private lemma class_tensorFiberH {m : X.envelopeFiber a b} {n : Y.envelopeFiber c d}
    {p : X.EnvelopeFiberH a b} {q : Y.EnvelopeFiberH c d}
    (hp : Represents m p) (hq : Represents n q) :
    Represents (tensorFiber m n) (tensorFiberH p q) :=
  hp.pair hq

lemma actPairH_tensorFiberH (x : GrassmannHomH X.base.1 a a') (y : GrassmannHomH X.base.2 b b')
    (u : GrassmannHomH Y.base.1 c c') (v : GrassmannHomH Y.base.2 d d')
    (m : X.EnvelopeFiberH a b) (n : Y.EnvelopeFiberH c d) :
    (X ⊗ Y).actPairH (tensorHom x u) (tensorHom y v) (tensorFiberH m n) =
      tensorFiberH (X.actPairH x y m) (Y.actPairH u v n) := by
  apply (class_actPairH (X := X ⊗ Y) (represents_tensorHom (represents_rep x) (represents_rep u))
    (represents_tensorHom (represents_rep y) (represents_rep v)) (class_tensorFiberH (represents_rep m) (represents_rep n))).unique
  rw [actPair_tensorFiber]
  exact class_tensorFiberH
    (class_actPairH (represents_rep x) (represents_rep y) (represents_rep m))
    (class_actPairH (represents_rep u) (represents_rep v) (represents_rep n))

lemma left_tensorFiberH (x : GrassmannHomH X.base.1 a a') (u : GrassmannHomH Y.base.1 c c')
    (m : X.EnvelopeFiberH a b) (n : Y.EnvelopeFiberH c d) :
    (X ⊗ Y).left (tensorHom x u) (tensorFiberH m n) =
      tensorFiberH (X.left x m) (Y.left u n) := by
  have h := actPairH_tensorFiberH x (ident _ b) u (ident _ d) m n
  rw [tensorHom_ident] at h; exact h

lemma right_tensorFiberH (y : GrassmannHomH X.base.2 b b') (v : GrassmannHomH Y.base.2 d d')
    (m : X.EnvelopeFiberH a b) (n : Y.EnvelopeFiberH c d) :
    (X ⊗ Y).right (tensorHom y v) (tensorFiberH m n) =
      tensorFiberH (X.right y m) (Y.right v n) := by
  have h := actPairH_tensorFiberH (ident _ a) y (ident _ c) v m n
  rw [tensorHom_ident] at h; exact h

lemma Biuniversal.tensor {m : X.EnvelopeFiberH a b} {n : Y.EnvelopeFiberH c d}
    (hm : X.Biuniversal m) (hn : Y.Biuniversal n) :
    (X ⊗ Y).Biuniversal (tensorFiberH m n) where
  pure := by
    have h := hm.pure.pair hn.pure
    rw [add_zero] at h
    exact h
  left e := bij_pair
    (evenLinear_left m) (evenLinear_left n) (evenLinear_left (a' := e) (tensorFiberH m n))
    (hm.left e.1) (hn.left e.2)
    (fun x u => left_tensorFiberH x u m n)
  right e := bij_pair
    (evenLinear_right m) (evenLinear_right n) (evenLinear_right (b' := e) (tensorFiberH m n))
    (hm.right e.1) (hn.right e.2)
    (fun y v => right_tensorFiberH y v m n)

end TotalKernel

end

end OAI.CategoryTheory.DG
