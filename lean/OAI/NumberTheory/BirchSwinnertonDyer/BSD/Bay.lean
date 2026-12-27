module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WalkData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Concrete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.CompSlot

/-!
# A tested seam, its completion, and the realization calculus

A `Bay` fixes a compact seam and two distinct endpoints.
Our `Lake` will mean the completion at x (paying endpoint)
of a test of the scalar pond at this seam. It maps to every
tested pond in `Wade`, and these outputs jointly detect elements.

A Flow is an operator on every Lake. It realizes a Sat map if
it descends to the relevant tested ponds. We can check identities
in Flow, then descend even though ponds may be arbitrary quotients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Patch.Space
open SharedCat _root_.CategoryTheory CategoryTheory Limits Function
variable {C : Type} [Preorder C] {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {ps qs : List (Cut T)}
variable {X : Space C T} {Y : Space C T} {Z : Space C T}

lemma IsSlot.cancel_left {f : Map X Y} {g : Map Y Z} (h : IsSlot ps f)
    (k : IsSlot qs (g.comp f)) : IsSlot qs g := by
  apply h.comp_iff.mp
  refine ⟨k.degree,k.surjective,fun x => ?_⟩
  constructor
  · exact fun hx => rel_mono (List.subset_append_left ..) ((k.ker _).mp hx)
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_rel_append x).mp hx
    rw [map_add,(k.ker _).mpr hu,Map.comp_apply,(h.ker _).mpr hv,map_zero,add_zero]

universe u

lemma isSlot_test_res {D : Type*} [Category* D] [Abelian D]
    (F : T ⥤ C ⥤ D) (r : D ⥤ AddCommGrpCat.{u})
    [PreservesFiniteLimits r] [PreservesFiniteColimits r] (e : QSlot.Restr F ps qs) :
    IsSlot qs (testNat (QSlot.res F ps qs e) r) := by
  apply (test_isSlot F r ps).cancel_left
  rw [← testNat_comp,QSlot.π_res]
  exact test_isSlot ..

end BSD.P3.Patch.Space

namespace BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}

namespace Sense
open Patch Space

structure Bay [R.World] [Finite I] [LinearOrder I] (_S : Sense R p I) (x y : I) (E : Cut Seam) : Prop where
  ne : x ≠ y
  compact : E.val.Compact

namespace Bay

variable (b : S.Bay x y E)

abbrev edge (_b : S.Bay x y E) : Cut (SBase p I) :=
  seamCut x y E

abbrev base := S.pond [b.edge]

abbrev sys : PhaseActions.EdgeSystem.{0} S.phaseActs b.ne :=
  R.edgeSystem 0 p S.n S.B b.ne

variable (r : TestAb S.P)

/-- Used to anchor the types for defeq and typeclasses. -/
abbrev wAct (S : Sense R p I) (r : TestAb S.P) (x : I) :
    WAct (test S.mat (Obj.eval r)) (S.unet.c x) (PhInt p S.n) :=
  testWAct (S.phaseActs.act x) (Obj.eval r)

abbrev kit (_b : S.Bay x y E) (r : TestAb S.P) :
    EdgeKit (seamCut x y) (physPin p x) (physPin p y) (wAct S r x) (wAct S r y) :=
  _b.sys.kit (Obj.eval r)

abbrev bed := test b.base (Obj.eval r)

abbrev Lake := (b.bed r).compAt (S.unet.c x)

lemma cofinal : (b.bed r).Cofinal (S.unet.c x) (S.unet.c y) :=
  ((b.kit r).cofinal E b.compact).surj (testSlot S.mat _ _) (bijective_testSlot ..).2

lemma rev : (b.bed r).Cofinal (S.unet.c y) (S.unet.c x) :=
  ((b.kit r).revCofinal E b.compact).surj (testSlot S.mat _ _) (bijective_testSlot ..).2

variable (w : S.Wade x y E ps)

lemma restr (w : S.Wade x y E ps) : QSlot.Restr S.mat [b.edge] ps := by
  intro d hd
  rw [List.mem_singleton.mp hd]
  exact w.seam

abbrev pondTest (S : Sense R p I) (ps) (r : TestAb S.P) :=
  test (S.pond ps) (Obj.eval r)

abbrev outlet (w : S.Wade x y E ps) : Map (b.bed r) (pondTest S ps r) :=
  testNat (QSlot.res _ _ _ (b.restr w)) (Obj.eval r)

lemma isSlot_outlet (w : S.Wade x y E ps) : IsSlot ps (b.outlet r w) :=
  isSlot_test_res ..

/-- Projection from completion to any live pond. -/
def out (w : S.Wade x y E ps) : Map (b.Lake r) (pondTest S ps r) :=
  (testSlot_complete _ _ w.left).desc (b.outlet r w)

lemma isSlot_out : IsSlot ps (b.out r w) := by
  obtain ⟨d,hd⟩ := w.live _ List.mem_cons_self
  exact (b.isSlot_outlet r w).desc_of_nil (test_shift_zero _ (Obj.eval r) _ hd)

lemma out_toComp (v) : b.out r w ((b.bed r).toComp (S.unet.c x) v) = b.outlet r w v :=
  Complete.desc_toComp ..

lemma outlet_π (v) : b.outlet r w (testNat (QSlot.π S.mat [b.edge]) _ v) =
    testNat (QSlot.π S.mat ps) _ v := by
  rw [outlet, ← Map.comp_apply, ← testNat_comp, QSlot.π_res]

lemma res_out (e : QSlot.Restr S.mat ps qs) (v) :
    testNat (QSlot.res _ _ _ e) _ (b.out r w v) = b.out r (w.res e) v := by
  rw [← Map.comp_apply]
  apply Map.congr_fun
  apply (testSlot_complete _ _ (w.res e).left).separated.hom_ext
  intro u
  rw [Map.comp_apply,out_toComp,out_toComp,outlet,← Map.comp_apply,
    ← testNat_comp,QSlot.res_comp]

variable {r} {s : TestAb S.P}

abbrev leMap (h : r ⟶ s) : Map (b.Lake r) (b.Lake s) :=
  (testLE b.base (evalMap h)).compAt _

lemma out_le (h : r ⟶ s) (v) :
    b.out s w (b.leMap h v) = testLE (S.pond ps) (evalMap h) (b.out r w v) := by
  rw [← Map.comp_apply,← Map.comp_apply]
  apply Map.congr_fun
  apply (testSlot_complete _ _ w.left).separated.hom_ext
  intro u
  rw [Map.comp_apply,leMap,Map.compAt_toComp,out_toComp,Map.comp_apply,out_toComp]
  exact testNat_le ..

variable (r)

lemma subRestr (a : S.Bay x y E') (l : E' ≤ E) : QSlot.Restr S.mat [b.edge] [a.edge] := by
  intro d hd
  rw [List.mem_singleton.mp hd]
  exact (QSlot.killed _ List.mem_cons_self).mono (Twist.pair_mono x y l)

abbrev subMap (a : S.Bay x y E') (l : E' ≤ E) : Map (b.Lake r) (a.Lake r) :=
  (testNat (QSlot.res _ _ _ (b.subRestr a l)) _).compAt _

lemma out_sub (a : S.Bay x y E') (l : E' ≤ E) (w' : S.Wade x y E' ps) (v) :
    a.out r w' (b.subMap r a l v) = b.out r w v := by
  rw [← Map.comp_apply]
  apply Map.congr_fun
  apply (testSlot_complete _ _ w.left).separated.hom_ext
  intro u
  rw [Map.comp_apply,subMap,Map.compAt_toComp,out_toComp,out_toComp,outlet,
    ← Map.comp_apply,← testNat_comp,QSlot.res_comp]

lemma killed_bed : (b.bed r).shift b.edge = 0 :=
  test_shift_zero _ _ _ (QSlot.killed _ List.mem_cons_self)

lemma killed : (b.Lake r).shift b.edge = 0 := by
  rw [Lake,← Map.compAt_shift,killed_bed,Map.compAt_zero]

/-- Although a Wade is a categorical, not a test-dependent condition,
we can use joint windows to detect elements. The y-depth chosen for
a given x-depth need not be uniform in the test. -/
lemma lake_ext {v v' : b.Lake r}
    (h : ∀ ps (w : S.Wade x y E ps), b.out r w v = b.out r w v') : v = v' := by
  refine comp_ext (fun m => ?_)
  obtain ⟨n,hn⟩ := b.cofinal r m
  let ps := [b.edge, m • S.unet.c x, n • S.unet.c y]
  have w : S.Wade x y E ps :=
    ⟨by
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl
      · exact ⟨m,QSlot.killed _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exact ⟨n,QSlot.killed _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩,
    QSlot.killed _ List.mem_cons_self⟩
  let ev := (b.bed r).ev (S.unet.c x) m
  have hk : ∀ d ∈ ps, ∀ u, ev ((b.Lake r).shift d u) = 0 := by
    intro d hd u
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · rw [killed,Map.zero_apply,map_zero]
    · exact (isSlot_ev ..).kill List.mem_cons_self u
    · rw [ev.map_shift,hn]; rfl
  rw [← (b.isSlot_out r w).desc_apply ev hk, ← (b.isSlot_out r w).desc_apply ev hk v', h ps w]

/-! ## Realization calculus -/

variable {r} {d d' : SBase p I}

abbrev Flow := ∀ r, Map (b.Lake r) (b.Lake r)

def shift (p : Cut (SBase p I)) : b.Flow := fun r => (b.Lake r).shift p

def Natural (f : b.Flow) : Prop :=
  ∀ {r s} (h : r ⟶ s) v, b.leMap h (f r v) = f s (b.leMap h v)

def Realizes (w : S.Wade x y E ps) (f : b.Flow)
    (A : Sat (S.pond ps) (S.pond ps) d) : Prop :=
  ∀ r v, b.out r w (f r v) = testMap A _ (b.out r w v)

abbrev Models (w : S.Wade x y E ps) (f : b.Flow) (a : End (S.pond ps)) :=
  b.Realizes w f (Sat.ofNat a)

variable {b} {f g : b.Flow}

lemma natural_of_realizes (d : SBase p I)
    (hr : ∀ ps (w : S.Wade x y E ps), ∃ A : Sat (S.pond ps) (S.pond ps) d, b.Realizes w f A) :
    b.Natural f := by
  intro r s h v
  refine b.lake_ext s fun ps w => ?_
  obtain ⟨A,hA⟩ := hr ps w
  rw [out_le,hA,hA,out_le,testMap_le]

lemma natural_of_models
    (hr : ∀ ps (w : S.Wade x y E ps), ∃ a, b.Models w f a) : b.Natural f :=
  natural_of_realizes 0 fun ps w =>
    let ⟨_,h⟩ := hr ps w
    ⟨_,h⟩

lemma Natural.exists_realizes (hn : b.Natural f) (hd : ∀ r, (f r).Degree d)
    (w : S.Wade x y E ps) : ∃ A : Sat (S.pond ps) (S.pond ps) d, b.Realizes w f A := by
  let g r := (b.isSlot_out r w).desc ((b.out r w).comp (f r)) fun _ hc v => by
    rw [Map.map_shift,(b.isSlot_out r w).shift hc]
    rfl
  have hg r v : g r (b.out r w v) = b.out r w (f r v) := IsSlot.desc_apply ..
  have ht : TestDegree g d := by
    constructor
    · exact fun r => IsSlot.degree_desc _ ((b.isSlot_out r w).degree.zero_comp (hd r)) _
    · intro r s h v
      obtain ⟨u,rfl⟩ := (b.isSlot_out r w).surjective v
      rw [← out_le,hg,hg,← hn,out_le]
  exact ⟨ofTestMap g ht, fun r v => by rw [testMap_ofTestMap,hg]⟩

namespace Realizes

variable {w} {A A' : Sat (S.pond ps) (S.pond ps) d} {a : End (S.pond ps)}

lemma eq_of_out (hf : b.Realizes w f A) (hg : b.Realizes w g A')
    (h : ∀ r v, b.out r w (f r v) = b.out r w (g r v)) : A = A' := by
  refine testMap_ext fun r => Map.ext fun v => ?_
  obtain ⟨u,rfl⟩ := (b.isSlot_out r w).surjective v
  rw [← hf,← hg,h]

lemma eq (hf : b.Realizes w f A) (hg : b.Realizes w g A') (h : f = g) : A = A' :=
  hf.eq_of_out hg fun _ _ => h ▸ rfl

lemma add (hf : b.Realizes w f A) (hg : b.Realizes w g A') :
    b.Realizes w (f + g) (A + A') := by
  intro r v
  rw [Pi.add_apply,Map.add_apply,map_add,hf,hg,testMap_add,Map.add_apply]

lemma sub (hf : b.Realizes w f A) (hg : b.Realizes w g A') :
    b.Realizes w (f - g) (A - A') := by
  intro r v
  rw [Pi.sub_apply,Map.sub_apply,map_sub,hf,hg]
  exact (Map.congr_fun (map_sub (testMapAdd (Obj.eval r)) A A') _).symm

lemma zero : b.Realizes w 0 (0 : Sat (S.pond ps) (S.pond ps) d) := by
  intro r v
  rw [Pi.zero_apply,Map.zero_apply,map_zero,testMap_zero,Map.zero_apply]

lemma sum {ι : Type*} {s : Finset ι} {f : ι → b.Flow}
    {A : ι → Sat (S.pond ps) (S.pond ps) d} (h : ∀ i, b.Realizes w (f i) (A i)) :
    b.Realizes w (∑ i ∈ s, f i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

lemma nsmul (hf : b.Realizes w f A) (n : ℕ) : b.Realizes w (n • f) (n • A) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add hf

lemma append (hf : b.Realizes w f A) (hg : b.Models w g a) :
    b.Realizes w (g * f) (A.append a) := by
  intro r v
  rw [Pi.mul_apply,Map.mul_apply,hg r _,hf,testMap_ofNat,testMap_append,Map.comp_apply]

lemma prepend (hf : b.Realizes w f A) (hg : b.Models w g a) :
    b.Realizes w (f * g) (A.prepend a) := by
  intro r v
  rw [Pi.mul_apply,Map.mul_apply,hf,hg r _,testMap_ofNat,testMap_prepend,Map.comp_apply]

lemma append_comm (hf : b.Realizes w f A) (hg : b.Models w g a) (c : Commute g f) :
    A.append a = A.prepend a :=
  (hf.append hg).eq (hf.prepend hg) c.eq

lemma relax (hf : b.Realizes w f A) (l : d ≤ d') :
    b.Realizes w (b.shift (Cut.ofLE l) * f) (A.relax l) := by
  intro r v
  rw [Pi.mul_apply,Map.mul_apply,shift,Map.map_shift,hf,testMap_relax,Map.comp_apply]

lemma fee (hf : b.Models w f a) (P : Cut (SBase p I)) :
    b.Realizes w (b.shift P * f) ((Sat.ofNat a).relax P.2) := by
  simpa only [show Cut.ofLE P.2 = P from Subtype.ext (sub_zero _)] using relax hf P.2

lemma res (hf : b.Realizes w f A) (e : QSlot.Restr S.mat ps qs)
    {A' : Sat (S.pond qs) (S.pond qs) d} (hf' : b.Realizes (w.res e) f A') :
    A.append (QSlot.res _ _ _ e) = A'.prepend (QSlot.res _ _ _ e) := by
  refine testMap_ext fun r => Map.ext fun v => ?_
  obtain ⟨u,rfl⟩ := (b.isSlot_out r w).surjective v
  rw [testMap_append,testMap_prepend,Map.comp_apply,Map.comp_apply,
    ← hf,res_out,res_out,hf']

lemma restrict {a : S.Bay x y E'} {w' : S.Wade x y E' ps} {g : a.Flow}
    (hf : b.Realizes w f A) (hg : a.Realizes w' g A') (l : E' ≤ E)
    (h : ∀ r v, b.subMap r a l (f r v) = g r (b.subMap r a l v)) : A = A' := by
  refine testMap_ext fun r => Map.ext fun v => ?_
  obtain ⟨u,rfl⟩ := (b.isSlot_out r w).surjective v
  rw [← hf,← out_sub b r w a l w',← out_sub b r w a l w',h,hg]

end Realizes

end Bay
end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
