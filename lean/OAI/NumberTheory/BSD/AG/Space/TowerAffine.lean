module
public import OAI.NumberTheory.BSD.AG.Space.QCS
public import OAI.NumberTheory.BSD.AG.Pos.Tower
import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Towers with affine transitions

The limiting space for a division tower on an elliptic power is
constructed elsewhere directly. Here we deduce properties of such
limits from the universal property. They commute with base change.
When all stages are affine, so is the limit, and its ring is the
direct limit. Thus if the transition maps are affine then the
projections are affine too.

We also give a lifting property (e.g. for algebraically closed
points).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG.Tower
open Function
variable {X : ℕ+ → Space} {Y : Space} (T : Tower X Y)

private structure Index where val : ℕ+

private instance : Nonempty Index := ⟨⟨1⟩⟩

private instance : Preorder Index where
  le i j := i.val ∣ j.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans

private instance : IsDirectedOrder Index :=
  ⟨fun i j => ⟨⟨i.val * j.val⟩,dvd_mul_right _ _,dvd_mul_left _ _⟩⟩

private def f (i j : Index) (h : i ≤ j) : O (X i.val) →+* O (X j.val) :=
  (T.lower i.val j.val h).reg

private instance : DirectedSystem (fun i : Index => O (X i.val))
    (fun i j h => T.f i j h) where
  map_self {_} x := congrArg (fun g => g.reg x) (T.lower_self _)
  map_map {_ _ _} hij hjk x :=
    congrArg (fun g => g.reg x) (T.lower_comp_lower hij hjk)

private abbrev L := DirectLimit (fun i : Index => O (X i.val)) T.f

private def regLift : T.L →+* O Y :=
  DirectLimit.Ring.lift _ T.f _ (fun i => (T.proj i.val).reg)
    (fun _ _ h x => congrArg (fun g => g.reg x) (T.lower_comp_proj h))

section
variable [∀ i, Affine (X i)]

private theorem affine_repr : Affine Y ∧ Bijective T.regLift := by
  let mk := DirectLimit.Ring.of _ T.f
  have : Small.{0} T.L :=
    small_of_surjective (f := fun x : Σ i : Index, O (X i.val) => mk x.1 x.2)
      (DirectLimit.induction T.f fun i x => ⟨⟨i,x⟩,rfl⟩)
  apply Affine.of_repr T.regLift
  intro Z g
  choose a ha using fun i : ℕ+ => Affine.reg_surjective (g.comp (mk ⟨i⟩))
  dsimp only at a ha
  obtain ⟨p,hp,u⟩ := T.universal a (fun i j hij => Affine.reg_injective (by
    rw [Hom.reg_comp,ha,ha]
    exact RingHom.ext fun x => congrArg g
      (DirectLimit.Ring.of_f (f := T.f) (i := ⟨i⟩) (j := ⟨j⟩) hij x)))
  refine ⟨p,?_,fun q hq => u q (fun i => Affine.reg_injective ?_)⟩
  · refine DirectLimit.Ring.hom_ext _ (fun i => ?_)
    exact (congrArg Hom.reg (hp i.val)).trans (ha i.val)
  · change q.reg.comp T.regLift = g at hq
    rw [ha,← hq]
    rfl


include T in
public theorem affine : Affine Y := T.affine_repr.1

public theorem reg_descend_affine (s : O Y) :
    ∃ i t, (T.proj i).reg t = s := by
  obtain ⟨x,rfl⟩ := T.affine_repr.2.2 s
  induction x using DirectLimit.induction with | _ i x => exact ⟨i.val,x,rfl⟩

public theorem reg_eq_affine {i : ℕ+} {s t : O (X i)}
    (h : (T.proj i).reg s = (T.proj i).reg t) :
    ∃ j hij, (T.lower i j hij).reg s = (T.lower i j hij).reg t := by
  have e : (⟦⟨⟨i⟩,s⟩⟧ : T.L) = ⟦⟨⟨i⟩,t⟩⟧ := T.affine_repr.2.1 h
  obtain ⟨j,hij,_,k⟩ := Quotient.exact e
  exact ⟨j.val,hij,k⟩

end

@[expose] public section

def AffineLower : Prop := ∀ i j h, (T.lower i j h).IsAff

theorem AffineLower.tail {T : Tower X Y} (h : T.AffineLower) (i : ℕ+) :
    (T.tail i).AffineLower := fun _ _ _ => h _ _ _

variable {Z B : Space}

/-- Augmentation over a fixed base. -/
structure Base (B : Space) where
  atLevel : ∀ i, Hom (X i) B
  atTop : Hom Y B
  lower : ∀ i j h, (atLevel i).comp (T.lower i j h) = atLevel j
  proj : ∀ i, (atLevel i).comp (T.proj i) = atTop

@[implicit_reducible] def firstBase : T.Base (X 1) where
  atLevel i := T.lower 1 i (one_dvd _)
  atTop := T.proj 1
  lower _ _ _ := T.lower_comp_lower ..
  proj _ := T.lower_comp_proj ..

@[implicit_reducible] def tailBase (n : ℕ+) : (T.tail n).Base (X n) where
  atLevel i := T.lower n (n*i) (dvd_mul_right _ _)
  atTop := T.proj n
  lower _ _ _ := T.lower_comp_lower ..
  proj _ := T.lower_comp_proj ..

namespace Base
variable {T}

theorem exists_pull (b : T.Base B)
    {X' : ℕ+ → Space} {Y' B' : Space}
    {a : ∀ i, Hom (X' i) (X i)} {c : Hom Y' Y} {d : Hom B' B}
    {u : ∀ i, Hom (X' i) B'} {v : Hom Y' B'}
    (sq : ∀ i, Cart (a i) (u i) (b.atLevel i) d)
    (sq' : Cart c v b.atTop d) :
    ∃ T' : Tower X' Y',
      (∀ i j h,
        (a i).comp (T'.lower i j h) = (T.lower i j h).comp (a j) ∧
        (u i).comp (T'.lower i j h) = u j) ∧
      (∀ i,
        (a i).comp (T'.proj i) = (T.proj i).comp c ∧
        (u i).comp (T'.proj i) = v) := by
  choose f hf kf using fun i j h =>
    (sq i).exists_lift ((T.lower i j h).comp (a j)) (u j) (by
      rw [← Hom.comp_assoc,b.lower,(sq j).comm])
  choose g hg kg using fun i =>
    (sq i).exists_lift ((T.proj i).comp c) v (by
      rw [← Hom.comp_assoc,b.proj,sq'.comm])
  refine ⟨⟨f,g,?_,?_,?_,?_⟩,fun i j h => ⟨hf i j h,kf i j h⟩,fun i => ⟨hg i,kg i⟩⟩
  · intro i
    exact (sq i).hom_ext (by rw [hf,T.lower_self]; rfl) (kf ..)
  · intro i j k h h'
    apply (sq i).hom_ext
    · rw [← Hom.comp_assoc,hf,Hom.comp_assoc,hf,hf,
        ← Hom.comp_assoc,T.lower_comp_lower]
    · rw [← Hom.comp_assoc,kf,kf,kf]
  · intro i j h
    apply (sq i).hom_ext
    · rw [← Hom.comp_assoc,hf,Hom.comp_assoc,hg,hg,
        ← Hom.comp_assoc,T.lower_comp_proj]
    · rw [← Hom.comp_assoc,kf,kg,kg]
  · intro Z x hx
    obtain ⟨y,hy,uy⟩ := T.universal (fun i => (a i).comp (x i))
      (fun i j h => by rw [← Hom.comp_assoc,← hf,Hom.comp_assoc,hx])
    obtain ⟨y',hy',ky'⟩ := sq'.exists_lift y ((u 1).comp (x 1)) (by
      rw [← b.proj 1,Hom.comp_assoc,hy,← Hom.comp_assoc,(sq 1).comm,Hom.comp_assoc])
    refine ⟨y',fun i => (sq i).hom_ext ?_ ?_,?_⟩
    · rw [← Hom.comp_assoc,hg,Hom.comp_assoc,hy',hy]
    · rw [← Hom.comp_assoc,kg,ky',← hx 1 i (one_dvd _),← Hom.comp_assoc,kf]
    · intro z hz
      change ∀ i, (g i).comp z = x i at hz
      apply sq'.hom_ext
      · rw [hy']
        exact uy _ (fun i => by rw [← Hom.comp_assoc,← hg,Hom.comp_assoc,hz])
      · rw [ky',← hz 1,← Hom.comp_assoc,kg]

theorem isAff_top (b : T.Base B) (h : ∀ i, (b.atLevel i).IsAff) :
    b.atTop.IsAff := by
  intro A _ k
  obtain ⟨T',_⟩ := b.exists_pull
    (fun i => (FP.cart k (b.atLevel i)).flip) (FP.cart k b.atTop).flip
  have _ : ∀ i, Affine (FP k (b.atLevel i)) := fun i => h i k
  exact T'.affine

abbrev levelOpen (b : T.Base B) (U : Open B) (i : ℕ+) : Open (X i) :=
  (b.atLevel i).pre U

abbrev topOpen (b : T.Base B) (U : Open B) : Open Y := b.atTop.pre U

theorem exists_preTower (b : T.Base B) (U : Open B) :
    ∃ T' : Tower (fun i => (b.levelOpen U i).space) (b.topOpen U).space,
      (∀ i j h, (b.levelOpen U i).incl.comp (T'.lower i j h) =
        (T.lower i j h).comp (b.levelOpen U j).incl) ∧
      (∀ i, (b.levelOpen U i).incl.comp (T'.proj i) =
        (T.proj i).comp (b.topOpen U).incl) := by
  obtain ⟨T',h,k⟩ := b.exists_pull (fun i => (b.atLevel i).cart_restrict U)
    (b.atTop.cart_restrict U)
  exact ⟨T',fun i j e => (h i j e).1,fun i => (k i).1⟩

def preTower (b : T.Base B) (U : Open B) :
    Tower (fun i => (b.levelOpen U i).space) (b.topOpen U).space :=
  (b.exists_preTower U).choose

theorem preTower_lower (b : T.Base B) (U : Open B) (i j) (h : i ∣ j) :
    (b.levelOpen U i).incl.comp ((b.preTower U).lower i j h) =
      (T.lower i j h).comp (b.levelOpen U j).incl :=
  (b.exists_preTower U).choose_spec.1 i j h

theorem preTower_proj (b : T.Base B) (U : Open B) (i) :
    (b.levelOpen U i).incl.comp ((b.preTower U).proj i) =
      (T.proj i).comp (b.topOpen U).incl :=
  (b.exists_preTower U).choose_spec.2 i

end Base

variable {T}

theorem AffineLower.proj (h : T.AffineLower) (i) : (T.proj i).IsAff :=
  (T.tailBase i).isAff_top (fun _ => h _ _ _)

theorem AffineLower.qcs (h : T.AffineLower) [QCS (X 1)] : QCS Y :=
  Hom.IsAff.qcs (h.proj 1)

variable (T)

theorem proj_lift (h : ∀ i j h, Surjective
    (fun f : Hom Z (X j) => (T.lower i j h).comp f))
    (k : ℕ+) (x : Hom Z (X k)) :
    ∃ y, (T.proj k).comp y = x := by
  let l : ℕ → ℕ+ := Nat.rec k (fun n r => r * ⟨n+1,Nat.succ_pos _⟩)
  have ds (n) : l n ∣ l (n+1) := dvd_mul_right _ _
  let y : ∀ n, Hom Z (X (l n)) :=
    Nat.rec x (fun n f => (h _ _ (ds n) f).choose)
  have e (n) : (T.lower _ _ (ds n)).comp (y (n+1)) = y n :=
    (h _ _ (ds n) (y n)).choose_spec
  have eqn (i m n) (d : i ∣ l m) (le : m ≤ n) :
      ∃ d' : i ∣ l n,
        (T.lower _ _ d).comp (y m) = (T.lower _ _ d').comp (y n) := by
    induction n, le using Nat.le_induction with
    | base => exact ⟨d,rfl⟩
    | succ n _ ih =>
      obtain ⟨d',eq⟩ := ih
      exact ⟨d'.trans (ds n),by rw [eq,← e n,← Hom.comp_assoc,T.lower_comp_lower]⟩
  have co (i : ℕ+) : ∃ n, i ∣ l n := by
    rcases i with ⟨_ | r,h⟩
    · exact (Nat.lt_irrefl _ h).elim
    exact ⟨r+1,dvd_mul_left _ _⟩
  choose s ds' using co
  let z := fun i => (T.lower _ _ (ds' i)).comp (y (s i))
  have eq (i n) (d : i ∣ l n) : z i = (T.lower _ _ d).comp (y n) := by
    obtain ⟨_,e₁⟩ := eqn i _ _ (ds' i) (le_max_left _ n)
    obtain ⟨_,e₂⟩ := eqn i _ _ d (le_max_right (s i) _)
    exact e₁.trans e₂.symm
  obtain ⟨w,hw,_⟩ := T.universal z (fun i j d => by
    rw [eq i _ (d.trans (ds' j)),eq j _ (ds' j),← Hom.comp_assoc,T.lower_comp_lower])
  refine ⟨w,?_⟩
  rw [hw k,eq k 0 (dvd_refl _)]
  change (T.lower k k _).comp x = x
  rw [T.lower_self,Hom.id_comp]

theorem proj_surjective {R : LR}
    (h : ∀ i j h, Surjective ((T.lower i j h).app (R := R))) (k : ℕ+) :
    Surjective ((T.proj k).app (R := R)) := by
  intro x
  have lift (i j h') (f : Hom (Spec R) (X i)) :
      ∃ g, (T.lower i j h').comp g = f := by
    obtain ⟨z,hz⟩ := h i j h' (f (RingHom.id R))
    exact ⟨test z,test_ext _ _ (by rw [Hom.comp_apply,test_id]; exact hz)⟩
  obtain ⟨y,e⟩ := T.proj_lift lift k (test x)
  exact ⟨y (RingHom.id R),(Hom.congr_app e _).trans (test_id x)⟩

end
end OAI.NumberTheory.BSD.AG.Tower
