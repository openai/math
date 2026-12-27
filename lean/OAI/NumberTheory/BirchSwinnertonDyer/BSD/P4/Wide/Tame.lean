module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Category
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys

/-!
## Ordinary tameness of wide systems and morphisms

`X` is an indexed family of systems. On all moderately-sized poles
and band endpoints (this includes the place), we want estimates on
objects and structure maps. To express uniformity when further auxiliary
choices are involved, we allow arbitrary reindexing, also increasing
the size parameter. Below each tameness requirement is defined in two
steps: a `Test` for the current index and parameter, and then `Tame`
asserting this test at all reindexings.

Frames are tame if also all their splittings are. For morphisms we
separate tameness of action (at all moderately-sized endpoints,
whenever allowed) from bounds on fees.
-/

@[expose] public section
noncomputable section

universe v u₀

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound

namespace BSD.P4.Wide

variable {V I J : Type} {C : Type u₀} [Category.{v} C] [Preadditive C]
variable (T : TameSys C) (h : V → ℝ) (u : I → ℝ)

structure Splitting.Tame {A B D : I → C} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ D i}
    (splt : ∀ i, Splitting (f i) (g i)) : Prop where
  r : T.GoodMap u (fun i => (splt i).r)
  s : T.GoodMap u (fun i => (splt i).s)

/-! ### Tests (here only) -/


structure Band.Test (X : I → Band C) : Prop where
  B {k l} (mk : Moderate u k) (ml : Moderate u l) :
    T.GoodObj u (fun i => (X i).B (k i) (l i))
  tr {k l k' l'} (mk : Moderate u k) (ml : Moderate u l)
      (mk' : Moderate u k') (ml' : Moderate u l')
      (hk : ∀ i, k' i ≤ k i) (hl : ∀ i, l' i ≤ l i) :
    T.GoodMap u (fun i => (X i).tr (hk i) (hl i))

structure Band.Frame.Test {X : I → Band C} (F : ∀ i, (X i).Frame) : Prop where
  obj : Band.Test T u X
  split {k l m} (mk : Moderate u k) (ml : Moderate u l) (mm : Moderate u m)
      (hk : ∀ i, k i ≤ l i) (hl : ∀ i, l i ≤ m i) :
    Splitting.Tame T u (fun i => (F i).split (hk i) (hl i))

structure Band.MapTest {X Y : I → Band C} (f : ∀ i, X i ⟶ Y i) : Prop where
  app {k l k' l'} (mk : Moderate u k) (ml : Moderate u l)
      (mk' : Moderate u k') (ml' : Moderate u l')
      (hk : ∀ i, (f i).Allows (k i) (k' i)) (hl : ∀ i, (f i).Allows (l i) (l' i)) :
    T.GoodMap u (fun i => (f i).app (hk i) (hl i))

structure Test (X : I → Wide V C) : Prop where
  ceil : Moderate u (fun i => (X i).ceil)
  floor : Moderate u (fun i => (X i).floor)
  E {a} (ma : SmallPole h u a) (ha : ∀ i, (X i).High (a i)) :
    T.GoodObj u (fun i => (X i).E (a i))
  band {v : I → V} (mv : Moderate u (fun i => h (v i))) :
    Band.Test T u (fun i => (X i).band (v i))
  inc {a b} (ma : SmallPole h u a) (mb : SmallPole h u b)
      (ha : ∀ i, (X i).High (a i)) (hab : ∀ i, a i ≤ b i) :
    T.GoodMap u (fun i => (X i).inc (ha i) (hab i))
  read {v : I → V} {a k l} (mv : Moderate u (fun i => h (v i)))
      (ma : SmallPole h u a) (mk : Moderate u k) (ml : Moderate u l)
      (ha : ∀ i, (X i).High (a i)) (hk : ∀ i, k i ≤ -a i (v i)) :
    T.GoodMap u (fun i => (X i).read (v i) (l i) (ha i) (hk i))

structure Frame.Test {X : I → Wide V C} (F : ∀ i, (X i).Frame) : Prop where
  obj : Wide.Test T h u X
  band {v : I → V} (mv : Moderate u (fun i => h (v i))) :
    Band.Frame.Test T u (fun i => (F i).band (v i))
  bump {v : I → V} {a b} (mv : Moderate u (fun i => h (v i)))
      (ma : SmallPole h u a) (mb : SmallPole h u b)
      (ha : ∀ i, (X i).High (a i)) (hab : ∀ i, Bump (v i) (a i) (b i)) :
    Splitting.Tame T u (fun i => (F i).bump (ha i) (hab i))
  detect {v : I → V} {a b} (mv : Moderate u (fun i => h (v i)))
      (ma : SmallPole h u a) (mb : SmallPole h u b)
      (ha : ∀ i, (X i).Low (a i)) (hb : ∀ i, (X i).High (b i))
      (hab : ∀ i, Bump (v i) (a i) (b i)) :
    T.GoodMap u (fun i => ((F i).detect (ha i) (hb i) (hab i)).retraction)

structure MapTest {X Y : I → Wide V C} (f : ∀ i, X i ⟶ Y i) : Prop where
  localMap {v : I → V} (mv : Moderate u (fun i => h (v i))) :
    Band.MapTest T u (fun i => (f i).localMap (v i))
  onE {a b} (ma : SmallPole h u a) (mb : SmallPole h u b)
      (ha : ∀ i, (X i).High (a i)) (hb : ∀ i, (Y i).High (b i))
      (hab : ∀ i, (f i).Allows (a i) (b i)) :
    T.GoodMap u (fun i => (f i).onE (ha i) (hb i) (hab i))

/-! ### Tameness (all reindexings) -/

def Band.Tame (X : I → Band C) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    Band.Test T w (fun j => X (r j))

namespace Band.Tame
variable {X : I → Band C} {T u}

theorem here (hX : Band.Tame T u X) : Band.Test T u X :=
  hX id (Poly.refl _)

theorem reindex (hX : Band.Tame T u X) (r : J → I) :
    Band.Tame T (fun j => u (r j)) (fun j => X (r j)) :=
  fun _ _ s e => hX (fun k => r (s k)) e

theorem mono (hX : Band.Tame T u X) {w} (e : Poly w u) : Band.Tame T w X :=
  fun _ _ r e' => hX r (e'.trans (e.comp r))

end Band.Tame

def Band.Frame.Tame {X : I → Band C} (F : ∀ i, (X i).Frame) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    Band.Frame.Test T w (fun j => F (r j))

namespace Band.Frame.Tame
variable {X : I → Band C} {F : ∀ i, (X i).Frame} {T u}

theorem here (hF : Band.Frame.Tame T u F) : Band.Frame.Test T u F :=
  hF id (Poly.refl _)

theorem reindex (hF : Band.Frame.Tame T u F) (r : J → I) :
    Band.Frame.Tame T (fun j => u (r j)) (fun j => F (r j)) :=
  fun _ _ s e => hF (fun k => r (s k)) e

theorem mono (hF : Band.Frame.Tame T u F) {w} (e : Poly w u) : Band.Frame.Tame T w F :=
  fun _ _ r e' => hF r (e'.trans (e.comp r))

end Band.Frame.Tame

def Band.MapTame {X Y : I → Band C} (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    Band.MapTest T w (fun j => f (r j))

namespace Band.MapTame
variable {X Y : I → Band C} {f : ∀ i, X i ⟶ Y i} {T u}

theorem here (hf : Band.MapTame T u f) : Band.MapTest T u f :=
  hf id (Poly.refl _)

theorem reindex (hf : Band.MapTame T u f) (r : J → I) :
    Band.MapTame T (fun j => u (r j)) (fun j => f (r j)) :=
  fun _ _ s e => hf (fun k => r (s k)) e

theorem mono (hf : Band.MapTame T u f) {w} (e : Poly w u) : Band.MapTame T w f :=
  fun _ _ r e' => hf r (e'.trans (e.comp r))

end Band.MapTame

def Tame (X : I → Wide V C) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    Test T h w (fun j => X (r j))

namespace Tame
variable {X : I → Wide V C} {T h u}

theorem here (hX : Tame T h u X) : Test T h u X :=
  hX id (Poly.refl _)

theorem reindex (hX : Tame T h u X) (r : J → I) :
    Tame T h (fun j => u (r j)) (fun j => X (r j)) :=
  fun _ _ s e => hX (fun k => r (s k)) e

theorem mono (hX : Tame T h u X) {w} (e : Poly w u) : Tame T h w X :=
  fun _ _ r e' => hX r (e'.trans (e.comp r))

end Tame

def Frame.Tame {X : I → Wide V C} (F : ∀ i, (X i).Frame) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    Frame.Test T h w (fun j => F (r j))

namespace Frame.Tame
variable {X : I → Wide V C} {F : ∀ i, (X i).Frame} {T h u}

theorem here (hF : Frame.Tame T h u F) : Frame.Test T h u F :=
  hF id (Poly.refl _)

theorem reindex (hF : Frame.Tame T h u F) (r : J → I) :
    Frame.Tame T h (fun j => u (r j)) (fun j => F (r j)) :=
  fun _ _ s e => hF (fun k => r (s k)) e

theorem mono (hF : Frame.Tame T h u F) {w} (e : Poly w u) : Frame.Tame T h w F :=
  fun _ _ r e' => hF r (e'.trans (e.comp r))

end Frame.Tame

def MapTame {X Y : I → Wide V C} (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ⦃J : Type⦄ ⦃w : J → ℝ⦄ (r : J → I), Poly w (fun j => u (r j)) →
    MapTest T h w (fun j => f (r j))

namespace MapTame
variable {X Y : I → Wide V C} {f : ∀ i, X i ⟶ Y i} {T h u}

theorem here (hf : MapTame T h u f) : MapTest T h u f :=
  hf id (Poly.refl _)

theorem reindex (hf : MapTame T h u f) (r : J → I) :
    MapTame T h (fun j => u (r j)) (fun j => f (r j)) :=
  fun _ _ s e => hf (fun k => r (s k)) e

theorem mono (hf : MapTame T h u f) {w} (e : Poly w u) : MapTame T h w f :=
  fun _ _ r e' => hf r (e'.trans (e.comp r))

end MapTame

variable {T h u}

theorem Band.Frame.Tame.obj {X : I → Band C} {F : ∀ i, (X i).Frame}
    (hF : Band.Frame.Tame T u F) : Band.Tame T u X :=
  fun _ _ r e => (hF r e).obj

variable {X Y : I → Wide V C} {F : ∀ i, (X i).Frame} {v : I → V}

theorem Frame.Tame.obj (hF : Frame.Tame T h u F) : Wide.Tame T h u X :=
  fun _ _ r e => (hF r e).obj

theorem Tame.band (hX : Tame T h u X) (mv : Moderate u (fun i => h (v i))) :
    Band.Tame T u (fun i => (X i).band (v i)) :=
  fun _ _ r e => (hX r e).band ((mv.comp r).mono e)

theorem Frame.Tame.band (hF : Frame.Tame T h u F) (mv : Moderate u (fun i => h (v i))) :
    Band.Frame.Tame T u (fun i => (F i).band (v i)) :=
  fun _ _ r e => (hF r e).band ((mv.comp r).mono e)

theorem MapTame.localMap {f : ∀ i, X i ⟶ Y i} (hf : MapTame T h u f)
    (mv : Moderate u (fun i => h (v i))) :
    Band.MapTame T u (fun i => (f i).localMap (v i)) :=
  fun _ _ r e => (hf r e).localMap ((mv.comp r).mono e)

theorem Splitting.Tame.reindex [T.Law] {A B D : I → C} {f : ∀ i, A i ⟶ B i} {g : ∀ i, B i ⟶ D i}
    {s : ∀ i, Splitting (f i) (g i)} (hs : Splitting.Tame T u s) (r : J → I) :
    Splitting.Tame T (u ∘ r) (fun j => s (r j)) := ⟨hs.r.reindex _,hs.s.reindex _⟩

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
