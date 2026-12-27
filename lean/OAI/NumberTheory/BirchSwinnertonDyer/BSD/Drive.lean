module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Across
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.CompSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Spindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Skylight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.NatDuration

/-!
# Moving on a completed space

Project to a twist/chart, apply the movement, and include back into the
total space. The resulting additives are compatible with matched shifts.
Moreover if there are cofinally many pairs of windows with matched
corners at an axis, these maps extend to the completion there. We
give compatibility with projection to windows; in particular a test to
check an intertwining ribbon `btA=dtC` for operators induced from the
tower (`t` the completed motion).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD
open P3.Patch P2 SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut

variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
universe u

namespace P3.Patch.Space
open Filter
variable {C : Type} [Preorder C] {a : Cut T} {X : Space.{u} C T}

def Tracks (u : ℕ → X) (x : X.compAt a) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in atTop, X.π [n • a] (u i) = X.ev a n x

lemma Tracks.const (a) (x : X) : Tracks (fun _ => x) (X.toComp a x) :=
  fun _ => .of_forall fun _ => rfl

lemma exists_tracks (x : X.compAt a) : ∃ u, Tracks u x := by
  choose u h using fun n => X.surjective_π _ (X.ev a n x)
  refine ⟨u, fun n => (eventually_ge_atTop n).mono fun i hi => ?_⟩
  rw [← res_ev hi, ← h i, res_π]

lemma complete_tracks (u : ℕ → X)
    (h : ∀ n : ℕ, ∃ v, ∀ᶠ i in atTop, X.π [n • a] (u i) = v) :
    ∃ x : X.compAt a, Tracks u x := by
  choose v hv using h
  refine ⟨X.compMk a v ?_, hv⟩
  intro m n le
  obtain ⟨i,hi,hi'⟩ := ((hv m).and (hv n)).exists
  rw [← hi',← hi,res_π]

namespace Tracks
variable {u v : ℕ → X} {x y : X.compAt a}

lemma unique (h : Tracks u x) (h' : Tracks u y) : x = y :=
  comp_ext fun n => let ⟨_,j,k⟩ := ((h n).and (h' n)).exists; j.symm.trans k

lemma add (h : Tracks u x) (h' : Tracks v y) : Tracks (fun i => u i + v i) (x+y) := by
  intro n
  filter_upwards [h n,h' n] with i hi hi'
  rw [map_add,map_add,hi,hi']

lemma shift (h : Tracks u x) (b : Cut T) :
    Tracks (fun i => X.shift b (u i)) ((X.compAt a).shift b x) := by
  intro n
  filter_upwards [h n] with i hi
  rw [Map.map_shift,Map.map_shift,hi]

end Tracks

lemma IsSlot.sep {Y Z : Space C T} {f : X.Map Y} {g : X.Map Z}
    {b c : Cut T} (hf : IsSlot [b] f) (hg : IsSlot [c] g) (le : c ≤ b)
    {x y : X} (h : f x = f y) : g x = g y := by
  rw [← sub_eq_zero,← map_sub,IsSlot.ker_singleton hf] at h
  rw [← sub_eq_zero,← map_sub,IsSlot.ker_singleton hg]
  obtain ⟨z,hz⟩ := h
  let d := Cut.ofLE (show c.val ≤ b.val from le)
  have e : c + d = b := Subtype.ext (add_sub_cancel ..)
  rw [← e,shift_add] at hz
  exact ⟨X.shift d z,hz⟩

lemma Tracks.slot {u : ℕ → X} {x : X.compAt a} {Y : Space C T}
    (h : Tracks u x) {f : (X.compAt a).Map Y} {b} (hf : IsSlot [b] f)
    (le : ∃ n : ℕ, b ≤ n • a) :
    ∀ᶠ i in atTop, f (X.toComp a (u i)) = f x := by
  obtain ⟨n,hn⟩ := le
  exact (h n).mono fun _ hi => (isSlot_ev ..).sep hf hn hi

lemma IsSlot.settles {Y : Space C T} {f : (X.compAt a).Map Y} {b}
    (hf : IsSlot [b] f) {n : ℕ} (le : n • a ≤ b) {u : ℕ → X} {y : Y}
    (h : ∀ᶠ i in atTop, f (X.toComp a (u i)) = y) :
    ∃ v, ∀ᶠ i in atTop, X.π [n • a] (u i) = v :=
  let ⟨_,hi⟩ := h.exists
  ⟨_, h.mono fun _ e => hf.sep (isSlot_ev ..) le (e.trans hi.symm)⟩

end P3.Patch.Space

namespace P4.Across
open P3.Patch.Space
variable {I : Type} {C D : Type*} [Category* C] [Category* D]
  {F : C ⥤ D} (r : D ⥤ AddCommGrpCat.{u})
  {X Y : Sh I T C} {R : T → T → Prop}
  (t : Across.One (charts I F) X Y R)
  (c : Chart I) {x y : T} (h : R x y)

/-- The additive map at a pair of components. -/
def peak : test X (F ⋙ r) →+ test Y (F ⋙ r) :=
  (testWrite _ _ y c).comp (((r.map ((t.app x y h).app c)).hom).comp (testRead _ _ x c))

lemma peak_def (v) :
    t.peak r c h v =
      testWrite Y (F ⋙ r) y c (r.map ((t.app x y h).app c)
        (testRead X (F ⋙ r) x c v)) := rfl

lemma peak_write (v) :
    t.peak r c h (testWrite X (F ⋙ r) x c v) =
      testWrite Y (F ⋙ r) y c (r.map ((t.app x y h).app c) v) := by
  rw [peak_def,testRead_write]

section
variable {R' : T → T → Prop} {X' Y' : Sh I T C}
    (t' : Across.One (charts I F) X' Y' R')
    {d e : T} {x' y' : T} (h' : R' x' y')

lemma peak_testMap
    (f : Sat X X' d) (g : Sat Y Y' e)
    (a : x+d = x') (b : y+e = y')
    (sq : (charts I F).map (f.app x x' a.le) ≫ t'.app _ _ h' =
      t.app _ _ h ≫ (charts I F).map (g.app y y' b.le)) (v) :
    t'.peak r c h' (testMap f (F ⋙ r) v) = testMap g (F ⋙ r) (t.peak r c h v) := by
  have sq' := congrArg r.map (NatTrans.congr_app sq c)
  rw [NatTrans.comp_app,NatTrans.comp_app,r.map_comp,r.map_comp] at sq'
  rw [peak_def,peak_def,testRead_map _ _ a,testMap_write _ _ b]
  exact congrArg (testWrite Y' (F ⋙ r) y' c)
    (ConcreteCategory.congr_hom sq' (testRead X (F ⋙ r) x c v))

lemma peak_testNat
    (h' : R' x y) (f : X ⟶ X') (g : Y ⟶ Y')
    (sq : (charts I F).map (f.app x) ≫ t'.app _ _ h' =
      t.app _ _ h ≫ (charts I F).map (g.app y)) (v) :
    t'.peak r c h' (testNat f (F ⋙ r) v) = testNat g (F ⋙ r) (t.peak r c h v) :=
  peak_testMap r t c h t' h' (Sat.ofNat f) (Sat.ofNat g) (add_zero _) (add_zero _) (by simpa) v

end

/-- Transfer an equation with two actions on each side. -/
lemma peak_quad
    (a d : X ⟶ X) (b e : Y ⟶ Y)
    (sq : (charts I F).map (a.app x) ≫ t.app _ _ h ≫ (charts I F).map (b.app y) =
      (charts I F).map (d.app x) ≫ t.app _ _ h ≫ (charts I F).map (e.app y)) (v) :
    testNat b (F ⋙ r) (t.peak r c h (testNat a (F ⋙ r) v)) =
    testNat e (F ⋙ r) (t.peak r c h (testNat d (F ⋙ r) v)) := by
  have sq' := congrArg r.map (NatTrans.congr_app sq c)
  simp only [NatTrans.comp_app,Functor.map_comp] at sq'
  rw [peak_def,peak_def,testRead_nat,testRead_nat,testNat_write,testNat_write]
  exact congrArg (testWrite Y (F ⋙ r) y c)
    (ConcreteCategory.congr_hom sq' (testRead X (F ⋙ r) x c v))

lemma peak_shift (a b : Cut T) {x' y' : T} (h' : R x' y')
    (hx : x+a=x') (hy : y+b=y') (v) :
    t.peak r c h' ((test X (F ⋙ r)).shift a v) =
      (test Y (F ⋙ r)).shift b (t.peak r c h v) := by
  have xa : x ≤ x' := hx ▸ le_add_of_nonneg_right a.2
  have yb : y ≤ y' := hy ▸ le_add_of_nonneg_right b.2
  have eq (w : Cut T) : Cut.ofLE w.2 = w := Subtype.ext (sub_zero _)
  simpa only [testMap_relax,testMap_id,eq,Map.comp_apply,Map.id_apply] using
    t.peak_testMap r c h t h' ((Sat.id _).relax a.2) ((Sat.id _).relax b.2) hx hy
      (t.naturality xa yb h h') v

variable [Abelian C] [Abelian D] [F.Additive]
  [PreservesFiniteColimits F]
  [PreservesFiniteLimits (F ⋙ r)] [PreservesFiniteColimits (F ⋙ r)]
  {p : Cut T}

/-- Two windows with matched corners and of finite depth at `p`. -/
structure Panorama (R : T → T → Prop) (p : Cut T) (x y : T) where
  src : Cut T
  tgt : Cut T
  sides : Corners R [src] [tgt] x y
  left : ∃ n : ℕ, src ≤ n • p
  right : ∃ n : ℕ, tgt ≤ n • p

def Tall (R : T → T → Prop) (p : Cut T) : Prop :=
  ∀ ⦃x y⦄, R x y → ∀ n : ℕ, ∃ w : Panorama R p x y, n • p ≤ w.tgt

open QSlot (Live killed)

variable (X) in
lemma pano_live {b} (hb : ∃ n : ℕ, b ≤ n • p) :
    Live X [p] [b] := by
  rintro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact hb.imp fun _ hn => (killed X List.mem_cons_self).mono hn

variable (X) in
lemma Panorama.liveSrc (w : Panorama R p x y) : Live X [p] [w.src] :=
  pano_live X w.left

variable (Y) in
lemma Panorama.liveTgt (w : Panorama R p x y) : Live Y [p] [w.tgt] :=
  pano_live Y w.right

local notation "filt" => F ⋙ r
local notation "srcSpace" => test X (filt)
local notation "tgtSpace" => test Y (filt)

lemma rolls (w : Panorama R p x y) {u : ℕ → srcSpace} {v : (srcSpace).compAt p}
    (hv : Tracks u v) :
    ∀ᶠ i in Filter.atTop,
      winπ Y (filt) (w.liveTgt Y) ((tgtSpace).toComp p (t.peak r c h (u i))) =
        (t.qslot _ _).peak r c w.sides (winπ X (filt) (w.liveSrc X) v) := by
  filter_upwards [hv.slot (isSlot_winπ X (filt) (w.liveSrc X)) w.left] with i hi
  rw [← hi,winπ_toComp,winπ_toComp]
  exact (t.peak_testNat r c h _ w.sides _ _ (t.π_qslot ..) _).symm

def Above (p : Cut T) (x y : T)
    (v : (srcSpace).compAt p) (z : (tgtSpace).compAt p) : Prop :=
  ∀ w : Panorama R p x y,
    winπ Y (filt) (w.liveTgt Y) z =
      (t.qslot _ _).peak r c w.sides (winπ X (filt) (w.liveSrc X) v)

include h in
lemma tracks_above {u : ℕ → srcSpace} {v : (srcSpace).compAt p} {z}
    (hv : Tracks u v) (hz : Tracks (fun i => t.peak r c h (u i)) z) :
    t.Above r c p x y v z := by
  intro w
  obtain ⟨_,hi,hi'⟩ := ((t.rolls r c h w hv).and
    (hz.slot (isSlot_winπ Y (filt) (w.liveTgt Y)) w.right)).exists
  exact hi'.symm.trans hi

variable (ht : Tall R p)
include h ht

lemma tracks_peak_exists {u : ℕ → srcSpace} {v : (srcSpace).compAt p} (hv : Tracks u v) :
    ∃ z : (tgtSpace).compAt p, Tracks (fun i => t.peak r c h (u i)) z := by
  refine complete_tracks _ fun n => ?_
  obtain ⟨w,hw⟩ := ht h n
  exact (isSlot_winπ Y (filt) (w.liveTgt Y)).settles hw (t.rolls r c h w hv)

lemma above (v : (srcSpace).compAt p) :
    ∃ z, t.Above r c p x y v z :=
  let ⟨_,hv⟩ := exists_tracks v
  let ⟨_,hz⟩ := t.tracks_peak_exists r c h ht hv
  ⟨_, t.tracks_above r c h hv hz⟩

omit [Abelian D] [F.Additive] [PreservesFiniteColimits F] in
lemma panorama_ext {z z' : (tgtSpace).compAt p}
    (eq : ∀ w : Panorama R p x y,
      winπ Y (filt) (w.liveTgt Y) z = winπ Y (filt) (w.liveTgt Y) z') :
    z = z' := by
  refine comp_ext fun n => ?_
  obtain ⟨w,hw⟩ := ht h n
  exact (isSlot_winπ ..).sep (isSlot_ev ..) hw (eq w)

/-- Completed movement. -/
def summit : (srcSpace).compAt p →+ (tgtSpace).compAt p where
  toFun v := (t.above r c h ht v).choose
  map_zero' := panorama_ext r h ht fun w => by
    rw [(t.above r c h ht _).choose_spec w, map_zero, map_zero, map_zero]
  map_add' _ _ := panorama_ext r h ht fun w => by
    rw [map_add,(t.above r c h ht _).choose_spec w,
      (t.above r c h ht _).choose_spec w,(t.above r c h ht _).choose_spec w,map_add,map_add]

lemma summit_window (w : Panorama R p x y) (v) :
    winπ Y (filt) (w.liveTgt Y) (t.summit r c h ht v) =
      (t.qslot _ _).peak r c w.sides (winπ X (filt) (w.liveSrc X) v) :=
  (t.above r c h ht _).choose_spec w

lemma tracks_summit {u : ℕ → srcSpace} {v : (srcSpace).compAt p} (hv : Tracks u v) :
    Tracks (fun i => t.peak r c h (u i)) (t.summit r c h ht v) := by
  obtain ⟨z,hz⟩ := t.tracks_peak_exists r c h ht hv
  have eq : z = t.summit r c h ht v :=
    panorama_ext r h ht fun w => (t.tracks_above r c h hv hz w).trans
      (t.summit_window ..).symm
  rwa [← eq]

lemma summit_toComp (u) :
    t.summit r c h ht ((srcSpace).toComp p u) = (tgtSpace).toComp p (t.peak r c h u) :=
  (t.tracks_summit r c h ht (.const p u)).unique (.const p _)

lemma summit_shift (a b : Cut T) {x' y' : T} (h' : R x' y')
    (hx : x+a=x') (hy : y+b=y') (v) :
    t.summit r c h' ht (((srcSpace).compAt p).shift a v) =
      ((tgtSpace).compAt p).shift b (t.summit r c h ht v) := by
  obtain ⟨u,hu⟩ := exists_tracks v
  apply (t.tracks_summit r c h' ht (hu.shift a)).unique
  simpa only [t.peak_shift r c h a b h' hx hy] using (t.tracks_summit r c h ht hu).shift b


variable (F) in
def border {ps} (hp : Live X [p] ps) (x : T) (f : TowerEnd X [p]) :=
  (charts I F).map ((TowerEnd.slot ps hp f).app x)

def Ribbon (w : Panorama R p x y)
    (a : TowerEnd X [p]) (b : TowerEnd Y [p])
    (d : TowerEnd X [p]) (e : TowerEnd Y [p]) : Prop :=
  border F (w.liveSrc X) x a ≫ (t.qslot _ _).app x y w.sides ≫ border F (w.liveTgt Y) y b =
    border F (w.liveSrc X) x d ≫ (t.qslot _ _).app x y w.sides ≫ border F (w.liveTgt Y) y e

/-- Test an intertwining equation on cofinally many windows. -/
theorem summit_ribbon [(F ⋙ r).Additive]
    {a d : TowerEnd X [p]} {b e : TowerEnd Y [p]}
    (sq : ∀ n : ℕ, ∃ w : Panorama R p x y,
      n • p ≤ w.tgt ∧ t.Ribbon w a b d e)
    (v) :
    testTower Y (filt) p b (t.summit r c h ht (testTower X (filt) p a v)) =
    testTower Y (filt) p e (t.summit r c h ht (testTower X (filt) p d v)) := by
  refine comp_ext fun n => ?_
  obtain ⟨w,hw,s⟩ := sq n
  apply (isSlot_winπ Y (filt) (w.liveTgt Y)).sep (isSlot_ev ..) hw
  simp only [winπ_testTower,summit_window _ _ _ _ _ w]
  exact (t.qslot _ _).peak_quad r c w.sides _ _ _ _ s _

end P4.Across
end BSD


/-!
# Completing a skylight action and driving a spindle

The action extends from simple phase functions to CA since z
acts nilpotently on finite slots. The resulting smooth period desk
gives a spindle; joining for the grid matrix recovers the desk formula
with simple coefficients, hence will detect the patching condition.

`Across.Sunrise`: the rigidity input over such skylights, in CA
coordinates. Via `summit_ribbon` we obtain the rigidity condition
for movement on the completion (`summit_lit`); hence we can pair
the movements there with those after moving both endpoints up by
a pin shift (`paired`).
-/


namespace BSD
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped SharedCat.Cut
universe u v

variable {C : Type} [Preorder C] {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {D : Type*} [Category* D] {F : T ⥤ C ⥤ D} {a : Cut T}

namespace P3.Patch
open QSlot

lemma NatDuration.pow_nil [Preadditive D] {f : End F} (h : NatDuration f a)
    {n : ℕ} (hn : Killed F (n • a)) : f ^ n = 0 := by
  have key (x y : T) (le : x ≤ y) (m : ℕ) (k : y - (n • a : Cut T) = x - (m • a : Cut T)) :
      (f ^ m).app x ≫ F.map (homOfLE le) = 0 := by
    induction m generalizing x with
    | zero =>
      simp only [zero_nsmul, sub_zero, show ((0 : Cut T) : T) = 0 from rfl] at k
      subst x
      simpa only [pow_zero,End.one_def,NatTrans.id_app,Category.id_comp] using hn y
    | succ m ih =>
      obtain ⟨e,he⟩ := h.factor_app x
      rw [pow_succ,End.mul_def,NatTrans.comp_app,he,inc,Category.assoc,
        Category.assoc,NatTrans.naturality_assoc,← F.map_comp,homOfLE_comp,ih,comp_zero]
      rw [k,succ_nsmul',sub_sub]
      rfl
  refine NatTrans.ext (funext fun x => ?_)
  simpa using! key x x le_rfl n rfl

lemma LevelDuration.slot_nil [Abelian D] {f : TowerEnd F [a]} (h : LevelDuration f a)
    {qs} (l : Live F [a] qs) : IsNilpotent (TowerEnd.slot qs l f) := by
  obtain ⟨n,hn⟩ := l.exists_level
  refine ⟨n,?_⟩
  rw [← map_pow,← (TowerEnd.slot qs l).map_zero]
  apply TowerEnd.slot_eq_of_res (.level F [a] n) hn
  rw [map_pow,_root_.map_zero]
  exact (h n).pow_nil (killed _ List.mem_cons_self)

end P3.Patch

namespace P3.CA

lemma joint_near {p : Nat.Primes} {n : ℕ} {R S : Type*} [Ring R] [Ring S]
    {f : CA p n →+* R} {g : CA p n →+* S}
    (hf : IsNilpotent (f (z p n))) (hg : IsNilpotent (g (z p n))) (x) :
    ∃ y, f x = f (simple y) ∧ g x = g (simple y) := by
  obtain ⟨k,hk⟩ := hf; obtain ⟨l,hl⟩ := hg
  obtain ⟨y,hy⟩ := x.exists_near (k+l)
  exact ⟨y, by simpa [map_sub,pow_add,hk,sub_eq_zero] using map_dvd f hy,
    by simpa [map_sub,pow_add,hl,sub_eq_zero] using map_dvd g hy⟩

end P3.CA

namespace P3.Patch

abbrev smooth (p : Nat.Primes) (n : ℕ) : Period where
  A := CA p n
  L := CL p n
  z := CA.z p n

variable {p : Nat.Primes} {n : ℕ} {I : Type} {c : I → Cut T}

namespace Skylight

variable [Abelian D] (s : Skylight ⟨phasePeriod p n, c⟩ F) (i : I)

lemma exists_smooth :
    ∃ f : CA p n →+* TowerEnd F [c i], ∀ x, f (CA.simple x) = s.op i x := by
  choose g hg using fun qs (l : QSlot.Live F [c i] qs) =>
    CA.exists_extend ((TowerEnd.slot _ l).comp (s.op i)) ((s.dur i).slot_nil l)
  have hn qs l : IsNilpotent (g qs l (CA.z p n)) := by
    change IsNilpotent (g qs l (CA.simple (phasePeriod p n).z))
    rw [hg]
    exact (s.dur i).slot_nil l
  refine ⟨{
    toFun x := TowerEnd.mk (fun qs l => g qs l x) (by
      intro qs rs l k e
      obtain ⟨y,j,j'⟩ := CA.joint_near (hn qs l) (hn rs k) x
      rw [j,j',hg,hg]
      exact (TowerEnd.res_slot _ _ _ l e).symm)
    map_zero' := TowerEnd.slot_ext (by simp)
    map_add' _ _ := TowerEnd.slot_ext (by simp)
    map_one' := TowerEnd.slot_ext (by simp)
    map_mul' _ _ := TowerEnd.slot_ext (by simp)
  }, fun x => TowerEnd.slot_ext fun _ _ => hg _ _ x⟩

def sheen := (s.exists_smooth i).choose

lemma sheen_simple (x) : s.sheen i (CA.simple x) = s.op i x :=
  (s.exists_smooth i).choose_spec x

lemma sheen_duration : LevelDuration (s.sheen i (CA.z p n)) (c i) := by
  rw [show CA.z p n = CA.simple (phasePeriod p n).z from rfl, sheen_simple]
  exact s.dur i

open Space

variable (r : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits r] [PreservesFiniteColimits r]
  [r.Additive]

def sheenDesk : Desk ((Patch.test F r).compAt (c i)) (c i) (smooth p n) :=
  (testWAct (s.sheen i) r).desk
    (testWAct_duration r _ (s.reg i) ⟨1,by simp⟩ (s.sheen_duration i))
    ((s.test r).box.one i)

lemma sheenDesk_simple (x) :
    (s.sheenDesk i r).act (CA.simple x) = ((s.test r).desk i).act x :=
  congrArg (testTower F r (c i)) (s.sheen_simple i x)

end Skylight

lemma smooth_incl (x : (phasePeriod p n).A) :
    CL.simple ((phasePeriod p n).incl x) = (smooth p n).incl (CA.simple x) := by
  ext q
  change CL.simple (algebraMap _ _ x) q = CL.ι (CA.simple x) q
  simp [WLoc.simple_algebraMap_apply]

namespace Space

open P4.Rigid
variable {X : Space.{u} C T} {s t : Type*}

def erase (X : Space C T) : Map X X →+* AddMonoid.End X where
  toFun := Map.toAddMonoidHom
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Shift on function vectors. -/
def advance (X : Space C T) (b : Cut T) : (s → X) →+ (s → X) :=
  batch (erase X (X.shift b))

lemma advance_apply (b : Cut T) (v : s → X) (i) : X.advance b v i = X.shift b (v i) := rfl

lemma advance_zero (v : s → X) : X.advance 0 v = v :=
  funext fun _ => X.shift_zero_apply _

lemma advance_add (b d) (v : s → X) :
    X.advance (b+d) v = X.advance b (X.advance d v) :=
  funext fun _ => X.shift_add_apply _ _ _

lemma advance_comm (b d) (v : s → X) :
    X.advance b (X.advance d v) = X.advance d (X.advance b v) := by
  rw [← advance_add,← advance_add,add_comm]

lemma batch_advance {Y : Space C T} (f : Map X Y) (b) (v : s → X) :
    batch f.toAddMonoidHom (X.advance b v) = Y.advance b (batch f.toAddMonoidHom v) :=
  funext fun _ => f.map_shift _ _


variable [Fintype t]

lemma drive_eq_action {R : Type*} [CommRing R] (ρ : R →+* Map X X)
    (M : Matrix s t R) (v : t → X) :
    drive ((erase X).comp ρ) M v = action ρ M v :=
  funext fun i => (proj_action ρ M v i).symm

lemma drive_advance {R : Type*} [CommRing R] (ρ : R →+* Map X X)
    (M : Matrix s t R) (b : Cut T) (v : t → X) :
    X.advance b (drive ((erase X).comp ρ) M v) =
      drive ((erase X).comp ρ) M (X.advance b v) :=
  batch_drive (fun _ _ _ => ((ρ _).map_shift ..).symm) v

namespace Desk

variable (d : Desk X a (smooth p n))

def spindle : Spindle p n X (X.away a) where
  a := (erase _).comp d.act
  l := (erase _).comp d.extend
  send := (X.toAway a).toAddMonoidHom
  inj := d.injective_toAway
  step r x := by
    change X.toAway a (d.act r x) = d.extend ((smooth p n).incl r) (X.toAway a x)
    rw [extend_incl,Map.away_toAway]

lemma joins_shift {M : Matrix s t (CL p n)} {x : s → X} {v : t → X}
    (h : d.spindle.Joins M x v) (b) :
    d.spindle.Joins M (X.advance b x) (X.advance b v) := by
  unfold Spindle.Joins spindle at *
  dsimp only at *
  rw [batch_advance,batch_advance,h,drive_advance]

variable (d₀ : Desk X a (phasePeriod p n))

lemma extends_smooth (h : ∀ x, d.act (CA.simple x) = d₀.act x) :
    d.extend.comp CL.simple = d₀.extend :=
  (phasePeriod p n).hom_ext fun x => by
    rw [RingHom.comp_apply,smooth_incl,extend_incl,extend_incl,h]

lemma joins_cleared (h : ∀ x, d.act (CA.simple x) = d₀.act x)
    {k : ℕ} {M : Matrix s t (phasePeriod p n).L}
    (hm : (phasePeriod p n).Clears M k)
    (x : s → X) (v : t → X) :
    d.spindle.Joins (M.map CL.simple) x (X.advance (k • a) v) ↔ x = d₀.cleared hm v := by
  rw [Spindle.Joins]
  rw [← (batch_inj d.spindle.inj).eq_iff (a := x)]
  apply iff_of_eq
  apply congrArg (_ = ·)
  change drive ((erase _).comp d.extend) _ (batch (X.toAway a).toAddMonoidHom _) = _
  rw [batch_advance,← drive_advance,drive_eq_action]
  rw [action_map,d.extends_smooth d₀ h]
  exact (d₀.toAway_cleared hm v).symm

def beam {b} (hb : ∃ k : ℕ, b ≤ k • a) : Spindle.BeamShift d.spindle where
  move := (X.shift b).toAddMonoidHom
  step r v := ((d.act r).map_shift b v).symm
  inj :=
    let ⟨_,hk⟩ := hb
    injective_shift_mono hk (injective_shift_nsmul d.reg _)

end Desk
end Space

end P3.Patch

namespace P4.Rigid

/-- Day-color equations in four-factor form. -/
inductive Bars (J : Slope) {p : Nat.Primes} (n : ℕ) :
    CA p n → CA p n → CA p n → CA p n → Prop
  | prism (s) : Bars J n (color n s) 1 1 (color n s)
  | day (u v : Day p) {out x y}
      (h : Certified p J u.times v.times out)
      (r : Related out x y) :
      Bars J n (u.light n * ca n x) (v.light n) (u.light n) (ca n y * v.light n)

variable {J : Slope} {p : Nat.Primes} {n : ℕ}

lemma lit_of_bars {X : Type*} [AddCommGroup X] {a : Engine (CA p n) X} {f : X →+ X}
    (narrow : J.hi < 1.01 * J.lo)
    (eq : ∀ α β δ ε, Bars J n α β δ ε → ∀ x, a β (f (a α x)) = a ε (f (a δ x))) :
    Lit a f J where
  color s x := by simpa using eq _ _ _ _ (.prism s) x
  off u v mis x := by
    have cert := (Day.certified_or J u v).resolve_right mis
    have h := eq _ _ _ _ (.day u v cert (x := 1) (y := 0) (by simp [Related])) x
    simpa using! h
  on {u v j} meet d x := by
    have h := eq _ _ _ _ (.day u v (meet.certified narrow) (x := d)
      (y := (Common.Hodge.AInf.phi ^ j) d) (by simp [Related])) x
    rw [map_mul,map_mul] at h
    exact h

end P4.Rigid

namespace P4.Across

open Rigid
variable {I : Type} {E : Type*} [Abelian D] [Category* E] [Abelian E]
  {L : D ⥤ E} [L.Additive] [PreservesFiniteColimits L]
  {X : Sh I T D} {R : T → T → Prop}
  {p : Nat.Primes} {n : ℕ} {c : I → Cut T}

/-- A rigid operation on the skylit sheaf. -/
structure Sunrise (t : Across.One (charts I L) X X R)
    (s : Skylight ⟨phasePeriod p n, c⟩ X) (J : Slope) : Prop where
  narrow : J.hi < 1.01 * J.lo
  panorama (i : I) {x y} (h : R x y) (m : ℕ) :
    ∃ w : Panorama R (c i) x y, m • c i ≤ w.tgt ∧
      ∀ α β δ ε, Bars J n α β δ ε →
        t.Ribbon w (s.sheen i α) (s.sheen i β) (s.sheen i δ) (s.sheen i ε)

namespace Sunrise

variable {t : Across.One (charts I L) X X R} {s : Skylight ⟨phasePeriod p n, c⟩ X}
  {J : Slope} (z : t.Sunrise s J)
  (r : E ⥤ AddCommGrpCat.{u})
  [PreservesFiniteLimits (L ⋙ r)] [PreservesFiniteColimits (L ⋙ r)] [(L ⋙ r).Additive]
  (i : I) (v : Chart I) {x y : T} (h : R x y)

include z

lemma tall : Tall R (c i) :=
  fun _ _ h m => (z.panorama i h m).imp (fun _ => And.left)

lemma summit_lit :
    Lit (s.sheenDesk i (L ⋙ r)).spindle.a (t.summit r v h (z.tall i)) J := by
  refine lit_of_bars z.narrow fun α β δ ε bar m => ?_
  exact t.summit_ribbon r v h (z.tall i)
    (a := s.sheen i α) (b := s.sheen i β) (d := s.sheen i δ) (e := s.sheen i ε)
    (fun k => (z.panorama i h k).imp fun _ e => ⟨e.1,e.2 _ _ _ _ bar⟩) m

lemma paired {x' y' : T} (h' : R x' y') {b} (hb : ∃ k : ℕ, b ≤ k • c i)
    (hx : x+b=x') (hy : y+b=y') :
    ((s.sheenDesk i (L ⋙ r)).beam hb).Paired
      (t.summit r v h' (z.tall i)) (t.summit r v h (z.tall i)) J :=
  ⟨z.summit_lit ..,t.summit_shift r v h _ b b h' hx hy⟩

end Sunrise
end P4.Across
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
