module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Arch
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.NumbersAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Alternating
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Frobenius

/-!
# Computing a trace after specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false


/-- Numerical package on geometric fields equipped with a wheel. -/
class WheelNumbers [Concrete] : Prop where
  numerical {K : Type} [Field K] [IsAlgClosed K] {ℓ : ℕ} [Fact ℓ.Prime]
    (z : Mu.Wheel (spec K) ℓ) : (theory z).Numerical
  equal {K : Type} [Field K] [IsAlgClosed K] {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime]
    (z : Mu.Wheel (spec K) ℓ) (z' : Mu.Wheel (spec K) ℓ') :
    (theory z).EqualNumbers (theory z')

attribute [local instance] etaleCohomology

variable {A K : Type} [CommRing A] [Field K] {X Y : Over (spec K)}
    [ProjectiveFacts K]

section

variable {R S : Type} [Field R] [Field S] {T : HTheory K R} {U : HTheory K S}
    {d d' : ℕ} (hx : SPD X d) (hy : SPD Y d')
    (j : X ⟶ X) {V : QC (Box X Y).left} {W : QC (Box Y X).left}
    {m n : ℕ}

include hx hy

lemma alternating_cup (hw : W.HasRank n) (ht : T.Numerical) (a b : ℕ) :
    T.alternating X Y d d' (T.ch _ V m a) (T.ch _ W n b) (T.pull j) =
      T.vol X Y d d' _ ((T.H _).cup rfl (T.ch _ V m a)
        (T.ch _ ((QC.pull (cornerMap Y j).left).obj W) n b)) := by

  have := ht.finite hx
  rw [alternating_pull (ht.pairing hx hy) (ht.pairing hy hx) _ _ _ _ _
      (even_two_mul _) (even_two_mul _),
    ht.pull_ch ht.bundles (hx.box hy).toSP (hy.box hx).toSP _ hw]

lemma alternating_equal [CharZero R] [CharZero S] (hv : V.HasRank m) (hw : W.HasRank n)
    (ht : T.Numerical) (hu : U.Numerical) (e : T.EqualNumbers U)
    {a b} (h : a+b=d+d') :
    ∃ q : ℚ,
      T.alternating X Y d d' (T.ch _ V m a) (T.ch _ W n b) (T.pull j) = q ∧
      U.alternating X Y d d' (U.ch _ V m a) (U.ch _ W n b) (U.pull j) = q := by
  simp_rw [alternating_cup hx hy j hw ht,alternating_cup hx hy j hw hu]
  exact e hx hy (hx.box hy) (boxSq ..) hv (hw.pull _) h

end

variable {F : Type} [Field F] {s : A →+* K} {t : A →+* AlgClosure F}
    {x y : Piece F}

def Rim.Turn (a : Rim s t X x.geo) (g : AbsGal F) (τ : K →+* K) : Prop :=
  ∃ h f, f ≫ X.hom = X.hom ≫ sp τ ∧
    f ≫ a.x.top = a.x.top ≫ h ∧
    (x.spin g).top ≫ a.y.top = a.y.top ≫ h


def IsPowerInverse (τ : K →+* K) : Prop :=
  ∃ p n : ℕ, p.Prime ∧ CharP K p ∧ ∀ z : K, (τ z) ^ (p^n) = z


variable [Concrete] (a : Rim s t X x.geo) (b : Rim s t Y y.geo)

omit [ProjectiveFacts K] in
lemma turn_pull (hx : SP X) (g : AbsGal F) {τ} (ht : a.Turn g τ)
    (pow : IsPowerInverse τ) :
    ∃ j : X ⟶ X, ∀ {ℓ : ℕ} [Fact ℓ.Prime] {z}
      (r : Arch (ℓ := ℓ) s t z) i u,
      RAdic.pull etale ℓ (x.spin g).top i (r.reach a i u) =
        r.reach a i (r.theoryLeft.pull j i u) := by
  obtain ⟨p,n,hp,hk,e⟩ := pow
  obtain ⟨h,f,over,ex,ey⟩ := ht
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,j,ej,-⟩ := Var.linearize p n τ e hx.var f over
  refine ⟨j,?_⟩
  intro ℓ _ z r i u
  refine (r.natural _ _ _ ex ey i u).trans (congrArg _ ?_)
  change ((H ℓ i).map f.op).hom u = ((H ℓ i).map j.left.op).hom u
  rw [ej,op_comp,Functor.map_comp,Var.map_power,Category.comp_id]

variable [FiniteDimensionality] [WheelNumbers] [IsAlgClosed K] [NumberField F]
  [ProjectiveFacts (AlgClosure F)] [Grass.API]
  (ha : a.Good x.d) (hb : b.Good y.d)
  (w : Wire x y) (u : Wire y x)
  (v : (a.box b).Lifts w.batch w.r)
  (l : (b.box a).Lifts u.batch u.r)
  {ℓ ℓ' : ℕ} [Fact ℓ.Prime] [Fact ℓ'.Prime]
  (z : Roots (AlgClosure F) ℓ) (z' : Roots (AlgClosure F) ℓ')
  (r : Arch s t z.wheel) (r' : Arch s t z'.wheel)
  (g : AbsGal F)
include ha hb

lemma arch_alt (j : X ⟶ X)
    (hj : ∀ i k, RAdic.pull etale ℓ (x.spin g).top i (r.reach a i k) =
      r.reach a i (r.theoryLeft.pull j i k)) :
    z.setting.alt w u g =
      r.theoryLeft.alternating X Y x.d y.d
        (r.theoryLeft.ch _ ((a.box b).Vx v.W) w.r w.a)
        (r.theoryLeft.ch _ ((b.box a).Vx l.W) u.r u.a)
        (r.theoryLeft.pull j) := by
  have hl : r.theoryLeft.Numerical := WheelNumbers.numerical _
  have hr := WheelNumbers.numerical z.wheel
  have := hl.finite ha.left
  have := hr.finite ha.right
  change (theory z.wheel).alternating x.geo y.geo x.d y.d
    ((theory z.wheel).ch _ w.batch w.r w.a)
    ((theory z.wheel).ch _ u.batch u.r u.a)
    (RAdic.pull etale ℓ (x.spin g).top) = _

  rw [← r.ch _ hl hr (ha.left.box hb.left).toSP (ha.right.box hb.right).toSP w.batch_rank v,
    ← r.ch _ hl hr (hb.left.box ha.left).toSP (hb.right.box ha.right).toSP u.batch_rank l]
  exact (r.tensor a b hl hr ha hb).alternating_eq (r.tensor b a hl hr hb ha)
    (r.integral a hl hr ha) (r.integral b hl hr hb) _ _ hj

include v l r r' in
theorem race {τ} (ht : a.Turn g τ) (pow : IsPowerInverse τ) :
    ∃ q : ℚ, z.setting.alt w u g = q ∧ z'.setting.alt w u g = q := by
  obtain ⟨j,hj⟩ := turn_pull a ha.left.toSP g ht pow
  simp_rw [arch_alt a b ha hb w u v l z r g j (hj r),
    arch_alt a b ha hb w u v l z' r' g j (hj r')]
  exact alternating_equal ha.left hb.left j (v.rank.pull _) (l.rank.pull _)
    (WheelNumbers.numerical _) (WheelNumbers.numerical _) (WheelNumbers.equal _ _)
    (by have := w.degree; have := u.degree; omega)

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
