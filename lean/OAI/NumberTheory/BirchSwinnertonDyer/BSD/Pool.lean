module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Test.Scout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect

/-!
# Coherence of the smaller and full motions

There is a square of transactions commuting on points (ordinary to
refined, smaller to full). Our motions are compatible along the
refinement arrows by construction, and along the growth arrow at
ordinary level also by construction. Thus the same at refined level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 P3 P4 SharedCat _root_.CategoryTheory CategoryTheory

namespace P4.Channel

private lemma transfer {I J T U : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
    [Abelian C] [Abelian D] [HasVectors C] [HasVectors D] [VectorSpan C] [VectorSpan D]
    {F : C ⥤ E} {G : D ⥤ H} {P : C ⥤ D} {L : E ⥤ H}
    [Vec.Push P] [Vec.SpanPush P]
    {τ σ : TMap T U}
    {X : Sh I T C} {Y : Sh J U D}
    {q : Channel F G P L} {t : Txn P τ X Y} (s : Txn P σ X Y)
    {r : RayData I ℝ T} {r' : RayData J ℝ U}
    {m : U → U → Prop} (g : Across.One G (Γ Y) (Γ Y) m)
    {x y h f} (a : q.See t x y f (g.app (τ x) (τ y) h))
    (rays : τ.Rays r r') (weak : r'.IsWeak Y) (span : r.SpannedHigh X)
    (eq : ∀ v, t.pt v = s.pt v)
    (k : m (σ x) (σ y)) :
    q.See s x y f (g.app _ _ k) := by
  have : τ = σ := TMap.ext fun x => congrArg Pt.deg (eq ⟨x,0⟩)
  subst σ
  have := Txn.ext_pt rays weak span eq
  subst s
  exact a


open Log

/- Growth and reduction square on raw matrices. -/
universe u
variable {L N : Type u} [Ring L] [Ring N]
  {S S' : Subring L} {H H' : Subring N} {φ : L →+* N}
  {C D : Type*} [Category.{u} C] [Category.{u} D] [Preadditive C] [Preadditive D]
  {F : Raw L ⥤ C} {G : Raw N ⥤ D} {K : C ⥤ D}
  [F.Additive] [G.Additive] [K.Additive]
  (b : F ⋙ K ≅ Raw.baseChange φ ⋙ G)

private abbrev bridge (e : ∀ x ∈ S, φ x ∈ H) :
    level F S ⋙ K ≅ RawOver.baseChange φ e ⋙ level G H :=
  Functor.isoWhiskerLeft (RawOver.forget S) b

variable (i : S ≤ S') (j : H ≤ H') (e : ∀ x ∈ S, φ x ∈ H) (e' : ∀ x ∈ S', φ x ∈ H')
  {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  {T T' U U' : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup T'] [Preorder T'] [IsOrderedAddMonoid T']
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup U'] [Preorder U'] [IsOrderedAddMonoid U']
  {τ : TMap T T'} {σ : TMap U U'} {μ : TMap T U} {ν : TMap T' U'}
  {X : Sh I T (Obj (RawOver S))} {X' : Sh J T' (Obj (RawOver S'))}
  {Y : Sh I U (Obj (RawOver H))} {Y' : Sh J U' (Obj (RawOver H'))}
  (t : Txn (Obj.change (RawOver.enlarge i)) τ X X')
  (s : Txn (Obj.change (RawOver.enlarge j)) σ Y Y')
  (m : Txn (Obj.change (RawOver.baseChange φ e)) μ X Y)
  (n : Txn (Obj.change (RawOver.baseChange φ e')) ν X' Y')
  (points : ∀ v, n.pt (t.pt v) = s.pt (m.pt v))

private abbrev diag := RawOver.baseChange φ (fun x hx => j (e x hx))

private abbrev up := t.chainChange n (diag j e) rfl _ rfl

private abbrev down := m.chainChange s (diag j e) rfl _ rfl

section

variable {L N : Type*} [Ring L] [Ring N] {S₀ : Subring L} {S₂ : Subring N} {φ : L →+* N}

private lemma top_push {S₁ : Subring L} {h : S₀ ≤ S₁}
    {k : ∀ x ∈ S₁, φ x ∈ S₂} {X : RawOver S₀} (v : Vec X) :
    v.push (RawOver.baseChange φ (fun x hx => k x (h hx))) ≍
      (v.push (RawOver.enlarge h)).push (RawOver.baseChange φ k) :=
  HEq.rfl

private lemma bottom_push {S₁ : Subring N} {h : S₁ ≤ S₂}
    {k : ∀ x ∈ S₀, φ x ∈ S₁} {X : RawOver S₀} (v : Vec X) :
    v.push (RawOver.baseChange φ (fun x hx => h (k x hx))) ≍
      (v.push (RawOver.baseChange φ k)).push (RawOver.enlarge h) :=
  HEq.rfl

end

include points

private lemma both (v) : (up i j e e' t n).pt v = (down j e s m).pt v :=
  (t.pt_chainChange n (diag j e) rfl _ rfl (top_push (h := i) (k := e')) v).trans <|
    (points v).trans
      (m.pt_chainChange s (diag j e) rfl _ rfl (bottom_push (h := j) (k := e)) v).symm

private lemma square
    {r : RayData I ℝ T} {r' : RayData J ℝ U'}
    (rays : (τ.trans ν).Rays r r') (weak : r'.IsWeak Y') (gen : r.SpannedHigh X)
    {z : U' → U' → Prop}
    (g : Across.One (Obj.change (level G H')) (Γ Y') (Γ Y') z)
    {x y f f' a h}
    (top : (span F i).See t x y f f')
    (right : (change (bridge b e')).See n (τ x) (τ y) f' (g.app _ _ h))
    (left : (change (bridge b e)).See m x y f a)
    (k) :
    (span G j).See s (μ x) (μ y) a (g.app _ _ k) := by
  let cut := bridge b (fun x hx => j (e x hx))
  have u := chain_pre (diag j e) top right rfl cut HEq.rfl
  have d := transfer (down j e s m) g u rays weak gen (both i j e e' t s m n points) k
  have v := ((span G j).atSec s (μ x)).reads ((span G j).atSec s (μ y)) a
  have p := d.unique (chain_post (diag j e) left v rfl cut HEq.rfl)
  erw [p]
  exact v

end P4.Channel

namespace P3.Mask.Test

open Log Probe SliceR

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} (S : Sense R p I)
  (lit : Ready A S)

abbrev hall (A : Finset ℝ) (S : Sense R p I) := S.withB (pool A)

abbrev hallMap : TMap (SBase p I) (SBase p (Seats A)) :=
  Twist.inflateMap (ordinary (RefinedPole p) R.ref) (seating S.B lit)

omit [R.World] [Finite I] [LinearOrder I] in
lemma hall_match {x y} (h : t.RMatch S x y) :
    t.RMatch (hall A S) (hallMap S lit x) (hallMap S lit y) := by
  obtain ⟨a,b,m,rfl,rfl⟩ := h
  exact ⟨_,_,t.onto_match S.B lit m,SBase.ofOrd_inflate ..,SBase.ofOrd_inflate ..⟩

include lit in
omit [Finite I] [LinearOrder I] in
lemma hall_sub : S.support ≤ (hall A S).support :=
  ((R.refine p).palettePlus S.n).mono (seated S.B lit).subset

abbrev hallTxn :
    Txn (Obj.change (RawOver.enlarge (hall_sub S lit)))
      (hallMap S lit) S.mat (hall A S).mat :=
  S.fplus.grow _ (seated S.B lit)

variable (U) in
abbrev hallGate :=
  Channel.span (R.gaugeFin U (p.val^S.n)) (hall_sub S lit)

abbrev crowd := t.fullMove (hall A S) (lit_pool A)


variable (U) in
private def portal :
    R.gauge U 0 ⋙ modulo U (p.val^S.n) ≅
      Raw.baseChange (R.reduce (p.val^S.n)) ⋙ R.gaugeFin U (p.val^S.n) :=
  R.gaugeMod U (dvd_zero _)

lemma hall_tracks : (hallGate U S lit).Tracks (hallTxn S lit) (hallTxn S lit)
    (t.refined S lit).Γ (t.crowd S).Γ := by
  rintro _ _ ⟨x,y,h,rfl,rfl⟩ k
  have h' := t.onto_match S.B lit h
  exact Channel.square (portal U S)
    (R.palette.mono (seated S.B lit).ord.subset) (hall_sub S lit)
    ((R.refine p).reduce_mem S.B S.n) ((R.refine p).reduce_mem (pool A) S.n)
    (entryTxn R S.B lit) (hallTxn S lit) (pointTxn S) (pointTxn (hall A S))
    ((R.refine p).point_grow S.n (seated S.B lit))
    ((Twist.inflateMap_rays _ _ _).trans (Twist.ordMap_rays _))
    ((hall A S).fplus.isSheaf _).toIsWeak
    (R.frame.isPMat (ord S)).spannedHigh
    (t.crowd S).Γ
    (t.seat_tracks S.B lit x y h h')
    (t.point_full (hall A S) (lit_pool A) _ _ h')
    (t.point_see S lit _ _ h)
    k

end P3.Mask.Test
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
