module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change

/-!
# Etching a splice

Using étale coordinates with a buffered clearance schedule
(one pin duration replacing each original pin; the two are cofinal).
We give a spindle membership test at these clearances.

This allows the new pins to be in a submonoid that preserves matching,
here the submonoid of ordinary pin durations. The pins from the net
of the splice itself need not preserve matching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut
universe u v

variable {C : Type} [Preorder C] {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {I : Type}

namespace P3.Patch

namespace Net
variable (N V : Net I T)

/-- The new pins of V may be longer than the original pins. -/
structure Buffer : Prop where
  ge : ∀ i, N.c i ≤ V.c i
  bounded : ∀ i, ∃ k : ℕ, V.c i ≤ k • N.c i

/-- Dominance between cost vectors. -/
def Lower (k l : I → ℕ) : Prop := ∀ i, k i • N.c i ≤ l i • V.c i

variable {N V}

lemma Buffer.lower (h : N.Buffer V) (k) : N.Lower V k k :=
  fun _ => nsmul_le_nsmul_right (h.ge _) _

lemma Buffer.absorb (h : N.Buffer V) (k) : ∃ l, k ≤ l ∧ V.Lower N k l := by
  choose d hd using h.bounded
  refine ⟨fun i => d i * k i + k i,fun i => Nat.le_add_left _ _,fun i => ?_⟩
  refine (nsmul_le_nsmul_right (hd i) _).trans ?_
  rw [← mul_nsmul]
  exact nsmul_le_nsmul_left zero_le (Nat.le_add_right ..)

lemma Buffer.bounded_mul (h : N.Buffer V) (i) (n : ℕ) :
    ∃ k : ℕ, n • V.c i ≤ k • N.c i :=
  let ⟨_,_,j⟩ := h.absorb (fun _ => n)
  ⟨_,j i⟩

variable [Finite I] {k l : I → ℕ}

lemma Lower.cost (h : N.Lower V k l) : N.cost k ≤ V.cost l :=
  Finset.sum_le_sum fun i _ => h i

lemma Buffer.cost (h : N.Buffer V) (k) : N.cost k ≤ V.cost k :=
  (h.lower k).cost

lemma Lower.off (h : N.Lower V k l) (A : Finset I) : N.off A k ≤ V.off A l := by
  classical
  let := Fintype.ofFinite I
  rw [off_eq,off_eq]
  exact Finset.sum_le_sum fun i _ => h i

lemma Lower.next (h : N.Lower V k l) (i : I) :
    Cut.diff h.cost + k i • N.c i = l i • V.c i + Cut.diff (h.off {i}) := by
  apply add_right_cancel (b := N.off {i} k)
  rw [add_assoc,one_add_off,Cut.diff_add,add_assoc,Cut.diff_add,one_add_off]

end Net

variable [Finite I] {N V : Net I T}
  {P : Type*} [Category.{u} P] [Preadditive P]
  {F G : T ⥤ C ⥤ Obj P} {s : Type} [Fintype s] [DecidableEq s]

namespace Splice

section
variable {u : Skylight N F} {v : Skylight N G} {B : Grid I N.P s}
  (η : Splice u v B)
  (b : N.Buffer V) {k l : I → ℕ}

/-- Clearing after buffering. -/
def etch (hk : B.Clears k) (a : s) : Sat G F (V.cost k) :=
  (η.out k hk a).relax (b.cost _)

lemma relax_etch (h : k ≤ l) (hk : B.Clears k) (a : s) :
    (η.etch b hk a).relax (V.cost_mono h) = η.etch b (hk.mono h) a := by
  rw [etch,etch,← η.relax_out h]
  rfl

variable (r : Obj P ⥤ AddCommGrpCat.{u})

open P4.Rigid

/-- Output readout. -/
def score (hk : B.Clears k) (x : test G r) : s → test F r :=
  testCol (η.etch b hk) r x

lemma score_apply (hk : B.Clears k) (x) (a) :
    η.score b r hk x a = testMap (η.etch b hk a) r x := rfl

lemma score_out (hk : B.Clears k) (x) :
    η.score b r hk x =
      (test F r).advance (Cut.diff (b.cost k)) (η.testOut k hk r x) := by
  unfold score etch
  rw [testCol_relax]
  rfl

lemma advance_score (h : k ≤ l) (e : V.cost k ≤ N.cost l) (hk : B.Clears k) (x) :
    (test F r).advance (Cut.diff e) (η.score b r hk x) =
      η.testOut l (hk.mono h) r x := by
  unfold testOut
  rw [← funext (η.relax_out h hk)]
  change _ = testCol (fun a => (η.etch b hk a).relax e) _ _
  rw [testCol_relax]
  rfl

variable [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]

def Sees : Prop :=
  ∀ k hk, Space.IsPatch (u.test r) B k (η.testOut k hk r)

lemma sees_eval (t : TestAb P) : η.Sees (Obj.eval t) :=
  fun _ _ => η.patch ..

lemma score_injective (hr : η.Sees r) (hk : B.Clears k) :
    Function.Injective (η.score b r hk) := by
  obtain ⟨l,h,e⟩ := b.absorb k
  intro x y eq
  have z := congrArg ((test F r).advance (Cut.diff e.cost)) eq
  rw [advance_score _ _ _ h,advance_score _ _ _ h] at z
  exact (hr l (hk.mono h)).injective z

end

end Splice

section Smooth
variable {p : Nat.Primes} {n : ℕ} {c : I → Cut T}

namespace Skylight

open P4.Rigid Space

variable (u : Skylight ⟨phasePeriod p n, c⟩ F)
  (r : Obj P ⥤ AddCommGrpCat.{u})
  [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
  (B : Grid I (phasePeriod p n) s)

local notation "X" => Patch.test F r

/-- A spindle witness with the given pin amounts. -/
def Fits (i : I) (V : Net I T) (k : I → ℕ) (x : s → X) (v : s → (X).compAt (c i)) : Prop :=
  (u.sheenDesk i r).spindle.Joins ((B i).val.map CL.simple)
    (batch ((X).toComp (c i)).toAddMonoidHom x)
    (((X).compAt (c i)).advance (k i • V.c i) v)

def Lands (i : I) (V : Net I T) (k : I → ℕ) (x : s → X) : Prop := ∃ v, u.Fits r B i V k x v

variable {u r B} {i : I} {k l : I → ℕ} {x : s → Patch.test F r}

lemma Fits.advance {v}
    (h : u.Fits r B i V k x v) (m : V.Lower N k l) :
    u.Fits r B i N l ((X).advance (Cut.diff m.cost) x)
      (((X).compAt (c i)).advance (Cut.diff (m.off {i})) v) := by
  unfold Fits
  rw [batch_advance,← advance_add,← m.next i,advance_add]
  exact (u.sheenDesk i r).joins_shift h _

lemma Lands.advance (h : u.Lands r B i V k x) (m : V.Lower N k l) :
    u.Lands r B i N l ((X).advance (Cut.diff m.cost) x) :=
  let ⟨_,hv⟩ := h
  ⟨_,hv.advance m⟩

omit [Finite I]

lemma fits_net (hk : B.Clears k) (v) :
    u.Fits r B i ⟨phasePeriod p n,c⟩ k x v ↔
      ((u.test r).desk i).cleared (hk i) v = ((X).toComp (c i)).arr s x :=
  ((u.sheenDesk i r).joins_cleared _ (u.sheenDesk_simple i r)
    (hk i) _ _).trans eq_comm

lemma lands_net (hk : B.Clears k) :
    u.Lands r B i ⟨phasePeriod p n,c⟩ k x ↔
      (u.test r).Pass hk i x :=
  exists_congr fun v => fits_net hk v

end Skylight

namespace Splice

open P4.Rigid

variable {u : Skylight ⟨phasePeriod p n, c⟩ F} {v : Skylight ⟨phasePeriod p n, c⟩ G}
  {B : Grid I (phasePeriod p n) s}
  (η : Splice u v B)
  (b : Net.Buffer ⟨phasePeriod p n,c⟩ V)
  {r : Obj P ⥤ AddCommGrpCat.{u}}
  [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive]
  {k : I → ℕ}

lemma lands_score (hr : η.Sees r) (hk : B.Clears k) (x) (i) :
    u.Lands r B i V k (η.score b r hk x) := by
  rw [score_out]
  exact ((Skylight.lands_net hk).mpr ((hr k hk).pass i x)).advance (b.lower k)

lemma score_range (hr : η.Sees r) (hk : B.Clears k) (x : s → test F r)
    (h : ∀ i, u.Lands r B i V k x) : ∃ y, η.score b r hk y = x := by
  obtain ⟨l,m,e⟩ := b.absorb k
  obtain ⟨y,hy⟩ := ((hr l (hk.mono m)).range _).mpr
    (fun i => (Skylight.lands_net (hk.mono m)).mp ((h i).advance e))
  refine ⟨y,batch_inj (Space.injective_shift_mono (b := _)
    (a := Cut.diff e.cost) ?_ ((u.test r).box.cost l)) ?_⟩
  · exact le_self_add.trans (Cut.diff_add e.cost).le
  · exact (η.advance_score b r m e.cost hk y).trans hy

end Splice
end Smooth

namespace Grid

open P4.Rigid

variable {p : Nat.Primes} {n : ℕ}

/-- Phase grids with transitions at day matches. -/
def Carries (J : Slope) (B B' : Grid I (phasePeriod p n) s) : Prop :=
  ∀ i, ∃ (x y : Rotation p n s) (K : Calendar p),
    (B i).val = x.grid.val ∧ (B' i).val = y.grid.val ∧
    ∀ u v j, Day.Meets J (K.day u) (K.day v) j →
      x.Carries y (K.day u) (K.day v) j

end Grid
end P3.Patch

namespace P4.Across
open Rigid

variable {V : Net I T} {R : T → T → Prop}

def Shiftable (R : T → T → Prop) (V : Net I T) : Prop :=
  ∀ ⦃x y⦄, R x y → ∀ i, R (x + V.c i) (y + V.c i)

variable {x y : T}

lemma Shiftable.subcost (m : Shiftable R V) (h : R x y) (A k) :
    R (x + V.subcost A k) (y + V.subcost A k) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa
  | @insert i A hi ih =>
    rw [Net.subcost_insert _ hi,add_comm (k i • V.c i)]
    have t (z : Cut T) (n : ℕ) :
        R (x+z) (y+z) → R (x+(z+n • V.c i : Cut T)) (y+(z+n • V.c i : Cut T)) := by
      intro a
      induction n with
      | zero => simpa
      | succ n b =>
        rw [succ_nsmul,← add_assoc]
        simpa [add_assoc] using m b i
    exact t _ _ ih

variable [Finite I]

lemma Shiftable.cost (m : Shiftable R V) (h : R x y) (k) :
    R (x + V.cost k) (y + V.cost k) :=
  m.subcost h _ k

lemma Shiftable.off (m : Shiftable R V) (h : R x y) (A k) :
    R (x + V.off A k) (y + V.off A k) := by
  classical
  let := Fintype.ofFinite I
  rw [V.off_eq]
  exact m.subcost h _ _

namespace Sunrise

variable {P : Type*} [Category.{u} P] [Preadditive P]
  {F G H : Sh I T (Obj P)}
  {D : Type*} [Category* D] [Abelian D]
  {L : Obj P ⥤ D} [L.Additive] [PreservesFiniteColimits L]
  {t : Across.One (charts I L) F F R}
  {p : Nat.Primes} {n : ℕ} {J : Slope} {c : I → Cut T}
  {s : Type} [Fintype s] [DecidableEq s]
  {u : Skylight ⟨phasePeriod p n,c⟩ F} (z : t.Sunrise u J)
  (b : Net.Buffer ⟨phasePeriod p n,c⟩ V) (m : Shiftable R V)
  (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits (L ⋙ r)]
  [PreservesFiniteColimits (L ⋙ r)] [(L ⋙ r).Additive]
  (i : I) (j : Chart I) (h : R x y) (k : I → ℕ)

local notation "filt" => L ⋙ r

include z

omit [Finite I] [Fintype s] [DecidableEq s] [(L ⋙ r).Additive] in
lemma toComp_batch (x₀ : s → test F (filt)) :
    let f := batch ((test F (filt)).toComp (c i)).toAddMonoidHom
    f (batch (t.peak r j h) x₀) = batch (t.summit r j h (z.tall i)) (f x₀) :=
  funext fun _ => (t.summit_toComp r j h (z.tall i) _).symm

lemma paired_cost :
    ((u.sheenDesk i (filt)).beam (b.bounded_mul i (k i))).Paired
      (t.summit r j (m.cost h k) (z.tall i))
      (t.summit r j (m.off h {i} k) (z.tall i)) J :=
  have e (x : T) : x + V.off {i} k + (k i • V.c i : Cut T) = x + V.cost k := by
    rw [add_assoc,← V.off_add_one i]
    rfl
  z.paired r i j _ _ _ (e x) (e y)

variable {B B' : Grid I (phasePeriod p n) s}

include b

lemma lands_peak (hc : B.Carries J B') {x₀ : s → test F (filt)}
    (hx : u.Lands (filt) B i V k x₀) :
    u.Lands (filt) B' i V k (batch (t.peak r j (m.cost h k)) x₀) := by
  obtain ⟨w,w',K,hw,hw',trans⟩ := hc i
  unfold Skylight.Lands Skylight.Fits at *
  rw [hw',z.toComp_batch r i]
  rw [hw] at hx
  have pair := z.paired_cost b m r i j h k
  let beam := (u.sheenDesk i (filt)).beam (b.bounded_mul i (k i))
  exact beam.shows_iff.mp (pair.transfer K trans (beam.shows_iff.mpr hx))

variable {v : Skylight ⟨phasePeriod p n,c⟩ G} {v' : Skylight ⟨phasePeriod p n,c⟩ H}
  (η : Splice u v B) (η' : Splice u v' B')

lemma score_peak (hc : B.Carries J B')
    (hη : η.Sees (filt)) (hη' : η'.Sees (filt)) (hk : B.Clears k) (hk' : B'.Clears k)
    (a : test G (filt)) :
    ∃ a', η'.score b (filt) hk' a' =
      batch (t.peak r j (m.cost h k)) (η.score b (filt) hk a) :=
  η'.score_range b hη' hk' _ fun i =>
    z.lands_peak b m r i j h k hc (η.lands_score b hη hk a i)

lemma app_peak (hc : B.Carries J B')
    (hη : η.Sees (filt)) (hη' : η'.Sees (filt)) (hk : B.Clears k) (hk' : B'.Clears k)
    (a : (filt).obj ((G.obj x).obj j)) :
    ∃ a', ∀ l,
      (filt).map (((η'.etch b hk' l).app y _ le_rfl).app j) a' =
        r.map ((t.app _ _ (m.cost h k)).app j)
          ((filt).map (((η.etch b hk l).app x _ le_rfl).app j) a) := by
  obtain ⟨a',ha'⟩ := z.score_peak b m r j h k η η' hc hη hη' hk hk'
    (testWrite _ (filt) x j a)
  refine ⟨testRead _ (filt) y j a',fun l => ?_⟩
  have e := congrArg (testRead F (filt) (y+(V.cost k)) j) (congrFun ha' l)
  change testRead _ _ _ _ (testMap (η'.etch b hk' l) _ _) =
    testRead _ _ _ _ (t.peak r j (m.cost h k) (testMap (η.etch b hk l) _ _)) at e
  rw [testRead_map _ _ rfl,testMap_write _ _ rfl,peak_write,testRead_write] at e
  exact e

end Sunrise
end P4.Across
end BSD


/-!
# Lifting rigid operations through splices

Square rule (`TracksSat`) for motion across a pair and postcomposition
by saturations. Existence of lift satisfying the rule for given columns.
Apply the etch membership criterion to get such lifts through splices,
compatible with all common buffered clearances.
-/


namespace BSD
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut
universe u v

variable {I T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {R : T → T → Prop}

namespace P4.Across

section
variable {C D : Type*} [Category* C] [Category* D]
  {G H F F' : T ⥤ C} {L : C ⥤ D}
  (s : Across.One L G H R) (t : Across.One L F F' R)
  {d e : T}

def TracksSat (f : Sat G F d) (g : Sat H F' e) : Prop :=
  ∀ ⦃x y x' y'⦄ (h : R x y) (h' : R x' y')
    (a : x+d ≤ x') (b : y+e ≤ y'),
    s.app x y h ≫ L.map (g.app y y' b) = L.map (f.app x x' a) ≫ t.app x' y' h'

variable {s t}

lemma TracksSat.relax {f : Sat G F d} {g : Sat H F' e}
    (h : s.TracksSat t f g) {d' e'} (a : d ≤ d') (b : e ≤ e') :
    s.TracksSat t (f.relax a) (g.relax b) :=
  fun _ _ _ _ r r' _ _ => h r r' _ _

variable {A : Type*}

/-- Detect the lifted operation using a column separating at the exact fee. -/
def Detects (L : C ⥤ D) (g : A → Sat H F' e) : Prop :=
  ∀ y {U : D} (p q : U ⟶ L.obj (H.obj y)),
    (∀ i, p ≫ L.map ((g i).app y _ le_rfl) = q ≫ L.map ((g i).app y _ le_rfl)) → p = q

lemma Detects.ext {f : A → Sat G F d} {g : A → Sat H F' e}
    (sep : Detects L g) (m : ∀ ⦃x y⦄, R x y → R (x+d) (y+e))
    {s' : Across.One L G H R}
    (h : ∀ i, s.TracksSat t (f i) (g i))
    (h' : ∀ i, s'.TracksSat t (f i) (g i)) : s = s' :=
  Across.ext fun _ _ r => sep _ _ _ fun i =>
    (h i r (m r) le_rfl le_rfl).trans (h' i r (m r) le_rfl le_rfl).symm

lemma exists_lift_col (t : Across.One L F F' R)
    (f : A → Sat G F d) (g : A → Sat H F' e)
    (sep : Detects L g)
    (m : ∀ ⦃x y⦄, R x y → R (x+d) (y+e))
    (lift : ∀ x y (r : R x y),
      ∃ a : L.obj (G.obj x) ⟶ L.obj (H.obj y),
        ∀ i, a ≫ L.map ((g i).app y _ le_rfl) =
          L.map ((f i).app x _ le_rfl) ≫ t.app _ _ (m r)) :
    ∃ s : Across.One L G H R, ∀ i, s.TracksSat t (f i) (g i) := by
  choose a eq using lift
  have sq i x y x' y' r r' (h : x+d ≤ x') (k : y+e ≤ y') :
      a x y r ≫ L.map ((g i).app y _ k) =
      L.map ((f i).app x _ h) ≫ t.app _ _ r' := by
    rw [← Sat.post _ le_rfl (homOfLE k), ← Sat.post _ le_rfl (homOfLE h),
      L.map_comp,L.map_comp,← Category.assoc,eq,Category.assoc,
      Category.assoc,t.naturality h k (m r) r']
  refine ⟨⟨a,?_⟩, fun _ _ _ _ _ => sq _ _ _ _ _⟩
  intro x x' y y' h k r r'
  refine sep _ _ _ fun i => ?_
  rw [Category.assoc,eq,← Category.assoc,← L.map_comp,Sat.pre,Category.assoc,
    ← L.map_comp,Sat.pre,sq _ _ _ _ _ _ (m r') (add_le_add h le_rfl)]

end

section Assemble

variable {A : Type*} {P : Type*} [Category.{u} P] [Preadditive P]
  {X Y Z : Obj P}

private def TestsMono (g : A → (Y ⟶ Z)) : Prop :=
  ∀ (r : TestAb P) x y,
    (∀ i, (g i).hom.app r x = (g i).hom.app r y) → x = y

private lemma TestsMono.ext {g : A → (Y ⟶ Z)}
    (h : TestsMono g) {f f' : X ⟶ Y} (e : ∀ i, f ≫ g i = f' ≫ g i) :
    f = f' := by
  ext r x
  exact h r _ _ fun i =>
    ConcreteCategory.congr_hom (congrArg (Obj.eval r).map (e i)) x

private lemma TestsMono.exists {g : A → (Y ⟶ Z)} (h : TestsMono g)
    (f : A → (X ⟶ Z)) (lift : ∀ (r : TestAb P) (x : X.obj.obj r),
      ∃ y, ∀ i, (g i).hom.app r y = (f i).hom.app r x) :
    ∃ k : X ⟶ Y, ∀ i, k ≫ g i = f i := by
  choose a ha using lift
  let b (r : TestAb P) : X.obj.obj r ⟶ Y.obj.obj r :=
    AddCommGrpCat.ofHom {
      toFun := a r
      map_zero' := h r _ _ fun _ => by rw [ha,map_zero,map_zero]
      map_add' _ _ := h r _ _ fun _ => by rw [ha,map_add,map_add,ha,ha]
    }
  have e r i : b r ≫ (g i).hom.app r = (f i).hom.app r := by ext; exact ha ..
  refine ⟨⟨⟨b,?_⟩⟩,fun i => by ext; exact ha ..⟩
  intro r r' v
  have t i :
      (X.obj.map v ≫ b r') ≫ (g i).hom.app r' =
        (b r ≫ Y.obj.map v) ≫ (g i).hom.app r' := by
    rw [Category.assoc,e,Category.assoc,NatTrans.naturality,
      NatTrans.naturality,← Category.assoc,e]
  ext x
  exact h r' _ _ fun i => ConcreteCategory.congr_hom (t i) x

private lemma exists_col {X Y Z : Chart I ⥤ Obj P}
    (f : A → (X ⟶ Z)) (g : A → (Y ⟶ Z))
    (sep : ∀ c, TestsMono (fun i => (g i).app c))
    (lift : ∀ (c) (r : TestAb P) (x : (X.obj c).obj.obj r),
      ∃ y, ∀ i, ((g i).app c).hom.app r y = ((f i).app c).hom.app r x) :
    ∃ k : X ⟶ Y, ∀ i, k ≫ g i = f i := by
  choose a e using fun c =>
    (sep c).exists (fun i => (f i).app c) (lift c)
  refine ⟨⟨a,?_⟩,fun i => NatTrans.ext (funext fun c => e c i)⟩
  intro c d v
  refine (sep d).ext fun i => ?_
  rw [Category.assoc,e,Category.assoc,NatTrans.naturality,NatTrans.naturality,
    ← Category.assoc,e]

end Assemble


variable [Finite I]
  {P Q : Type*} [Category.{u} P] [Preadditive P] [Category.{u} Q] [Preadditive Q]
  {G H F : Sh I T (Obj P)}
  {V N : Net I T} {s s' : Type} [Fintype s] [DecidableEq s] [Fintype s'] [DecidableEq s']
  {L : P ⥤ Q} [L.Additive]

local notation "Lchart" => charts I (Obj.change L)

local instance pl (r : TestAb Q) :
    PreservesFiniteLimits (Obj.change L ⋙ Obj.eval r) := ⟨fun _ => inferInstance⟩
local instance pc (r : TestAb Q) :
    PreservesFiniteColimits (Obj.change L ⋙ Obj.eval r) := ⟨fun _ => inferInstance⟩

section

variable {u : Skylight N F} {v : Skylight N G} {v' : Skylight N H}
  {B : Grid I N.P s} {B' : Grid I N.P s'}
  (η : Splice u v B) (η' : Splice u v' B')
  (b : N.Buffer V)

private lemma sees (r : TestAb Q) :
    η.Sees (Obj.change L ⋙ Obj.eval r) :=
  η.sees_eval ((TestAb.restrict L).obj r)

private lemma etch_tests {k} (hk : B.Clears k) (x) (j) :
    TestsMono (fun i => ((Lchart).map ((η.etch b hk i).app x _ le_rfl)).app j) := by
  intro r a a' h
  apply testWrite_injective G (Obj.change L ⋙ Obj.eval r) x j
  apply η.score_injective b _ (sees η r) hk
  funext i
  rw [Splice.score_apply,Splice.score_apply,testMap_write _ _ rfl,testMap_write _ _ rfl]
  exact congrArg (testWrite F (Obj.change L ⋙ Obj.eval r) _ j) (h i)

lemma detects_etch {k} (hk : B.Clears k) :
    Detects (Lchart) (η.etch b hk) := by
  intro y U f g e
  refine NatTrans.ext (funext fun j => (etch_tests η (L := L) b hk y j).ext fun i =>
    NatTrans.congr_app (e i) j)

/-- Etching property of a lift, with the two grids' coordinates
identified by a type equality. -/
def Etches (e : s = s')
    (a : Across.One (charts I (Obj.change L)) G H R)
    (t : Across.One (charts I (Obj.change L)) F F R) : Prop :=
  ∀ k hk hk' i, a.TracksSat t (η.etch b (k := k) hk i) (η'.etch b (k := k) hk' (cast e i))

variable {η η' b}

lemma Etches.unique (m : Shiftable R V) {e t}
    {a a' : Across.One (charts I (Obj.change L)) G H R}
    (h : a.Etches η η' b e t) (h' : a'.Etches η η' b e t) : a = a' := by
  obtain ⟨l,hl⟩ := B.clear
  obtain ⟨l',hl'⟩ := B'.clear
  let k := l+l'
  have hk : B.Clears k := hl.mono le_self_add
  have hk' : B'.Clears k := hl'.mono le_add_self
  subst s'
  exact (detects_etch η' b hk').ext (fun _ _ q => m.cost q k) (h k hk hk') (h' k hk hk')

end

namespace Sunrise

variable {p : Nat.Primes} {n : ℕ} {c : I → Cut T}
  {u : Skylight ⟨phasePeriod p n,c⟩ F}
  {v : Skylight ⟨phasePeriod p n,c⟩ G}
  {v' : Skylight ⟨phasePeriod p n,c⟩ H}
  {B B' : Grid I (phasePeriod p n) s}
  {t : Across.One (charts I (Obj.change L)) F F R} {J : Slope}
  (z : t.Sunrise u J)
  (b : Net.Buffer ⟨phasePeriod p n,c⟩ V) (m : Shiftable R V)
  (η : Splice u v B) (η' : Splice u v' B')
  (hc : B.Carries J B')

private def Last (a : Across.One (Lchart) G H R)
    (t : Across.One (Lchart) F F R)
    (k) (hk : B.Clears k) (hk' : B'.Clears k) : Prop :=
  ∀ i, a.TracksSat t (η.etch b hk i) (η'.etch b hk' i)

include z hc m in
private lemma stage (k hk hk') : ∃ a, Last b η η' a t k hk hk' := by
  refine t.exists_lift_col _ _ (detects_etch η' b hk')
    (fun _ _ r => m.cost r k) ?_
  intro x y h
  refine exists_col
    (fun i => (Lchart).map ((η.etch b hk i).app x _ le_rfl) ≫ t.app _ _ (m.cost h k))
    (fun i => (Lchart).map ((η'.etch b hk' i).app y _ le_rfl))
    (etch_tests η' b hk' y) ?_
  intro j r a
  exact z.app_peak b m (Obj.eval r) j h k η η' hc (sees η r) (sees η' r) hk hk' a

private lemma up {a k hk hk'} (q : Last b η η' a t k hk hk') {l} (le : k ≤ l) :
    Last b η η' a t l (hk.mono le) (hk'.mono le) := by
  intro i
  rw [← η.relax_etch b le,← η'.relax_etch b le]
  exact (q i).relax ..

include m in
private lemma eq_last {a a' k l hk hk' hl hl'}
    (q : Last b η η' a t k hk hk') (q' : Last b η η' a' t l hl hl') : a = a' := by
  have q₁ := up b η η' q (l := k+l) le_self_add
  have q₂ := up b η η' q' (l := k+l) le_add_self
  exact (detects_etch η' b (hk'.mono le_self_add)).ext
    (fun _ _ h => m.cost h (k+l)) q₁ q₂

include z hc m in
theorem exists_lift :
    ∃ a : Across.One (Lchart) G H R, a.Etches η η' b rfl t := by
  obtain ⟨k,hk⟩ := B.clear
  obtain ⟨k',hk'⟩ := B'.clear
  obtain ⟨a,q⟩ := z.stage b m η η' hc (k+k') (hk.mono le_self_add) (hk'.mono le_add_self)
  refine ⟨a,fun l hl hl' => ?_⟩
  obtain ⟨a',q'⟩ := z.stage b m η η' hc l hl hl'
  rw [eq_last b m η η' q q']
  exact q'

end Sunrise
end P4.Across
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
