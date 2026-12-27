module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Objects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotPort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackRel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WeaveHas

/-!
# Naturality of the ordinary comparisons

Restrict to a gate. The two comparisons (growth, hitching) commute
with ordinary operations satisfying `TestOps`. Use the matrix tests
in [Coherence](../../P4/Coherence.lean), including
[conjugation by a unit weave](../../P4/WeaveHas.lean).
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

section
universe h
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
variable {X X₁ : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z Z₁ W W₁ : Sh K V (Obj R)}
variable {F : Obj P ⥤ Obj R} {σ : TMap T V}

def Screen (x : Txn F σ X Z) (x' : Txn F σ X₁ Z₁)
    (ps : List (Cut T)) (qs : List (Cut V))
    (f : QSlot X ps ⟶ QSlot X₁ ps) (g : QSlot Z qs ⟶ QSlot Z₁ qs) : Prop :=
  ∃ y : Txn F σ (QSlot X ps) (QSlot Z qs), ∃ y' : Txn F σ (QSlot X₁ ps) (QSlot Z₁ qs),
    x.NatRel y (QSlot.π X ps) (QSlot.π Z qs) ∧
    x'.NatRel y' (QSlot.π X₁ ps) (QSlot.π Z₁ qs) ∧ y.NatRel y' f g

lemma Screen.nil {x : Txn F σ X Z} {x' : Txn F σ X₁ Z₁}
    {f : X ⟶ X₁} {g : Z ⟶ Z₁} (h : Screen x x' [] [] f g) : x.NatRel x' f g := by
  obtain ⟨y,y',a,b,c⟩ := h
  intro t
  erw [QSlot.π_nil,QSlot.π_nil] at a b
  change Txn F σ X Z at y
  change Txn F σ X₁ Z₁ at y'
  change x.NatRel y (𝟙 _) (𝟙 _) at a
  change x'.NatRel y' (𝟙 _) (𝟙 _) at b
  have i : (y.app t).hom = (x.app t).hom := by simpa using a t
  have j : (y'.app t).hom = (x'.app t).hom := by simpa using b t
  rw [← i,← j]
  exact c t

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V}

private lemma freeze {S : Stack μ.day τ X Y Z} {S' : Stack μ.day τ X₁ Y Z₁}
    {u : U} {y : Q} (r : RepAt Y u y) (hy : Concentrated Y u)
    {f : X ⟶ X₁} {g : Z ⟶ Z₁} (h : S.NatRel S' f (𝟙 _) g)
    (e : Z ≅ W) (e' : Z₁ ≅ W₁) {j : W ⟶ W₁} (m : g ≫ e'.hom = e.hom ≫ j) :
    ((S.rightRep r hy).trans (Txn.ofIso e)).NatRel
      ((S'.rightRep r hy).trans (Txn.ofIso e')) f j := by
  intro t
  let q := (r.freezeRight μ).inv
  have k : ((μ.day.right _).map ((Γmap f).app t)) ≫ (S'.app t u).hom =
      (S.app t u).hom ≫ (Γmap g).app (τ t u) := by
    have a := h t u
    rw [Γmap_id,NatTrans.id_app] at a
    exact a
  change (Obj.change (μ.right _)).map _ ≫
    (q.app _ ≫ (S'.app t u).hom) ≫ (Γmap e'.hom).app (τ t u) =
    ((q.app _ ≫ (S.app t u).hom) ≫ (Γmap e.hom).app (τ t u)) ≫ (Γmap j).app (τ t u)
  simp only [Category.assoc]
  erw [q.naturality_assoc, ← Category.assoc _ (S'.app t u).hom, k, Category.assoc (S.app t u).hom]
  simp only [← NatTrans.comp_app,← Γmap_comp,m]

end
variable {α β I J K : Type} [Finite I] [LinearOrder I]
variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
variable {C : Context} {P : Primary} {a b : Budget α} {a' b' : Budget β}
variable {A : α → AxBlock ℝ I} {B : α → AxBlock ℝ J} {D : α → AxBlock ℝ K}
variable {x : I} {c : α → ℝ} {e : I ↪ K} {f : J ↪ K}
variable {w v : α → Wrd I}

section
variable {R : Realization} [R.World] {S : Station R A (.ord a I)} [S.Standard]
variable {r q : α → Wrd I} {h : ∀ i, WOp (w i) (v i)} {ps : List (Cut (OTb a I))}

private theorem conjugate (hh : S.Has ps 0 h)
    (hr : S.Valid r) (hq : S.Valid q)
    (u : ∀ i, WW.Weave (r i) (w i)) (z : ∀ i, WW.Weave (q i) (v i)) :
    S.eval0 ps (fun i => (h i).viaWeave (u i) (z i)) ≫ QSlot.map ps (S.weaveMap z) =
      QSlot.map ps (S.weaveMap u) ≫ S.eval0 ps h := by
  let l := hh.src.via_weave hr (fun i => (u i).symm)
  let z' := fun i => (z i).symm
  let m := hh.tgt.via_weave hq z'
  let s := l.has_weave hh.src u
  let t := hh.tgt.has_weave m z'
  unfold WOp.viaWeave
  have i : S.weaveMap z' ≫ S.weaveMap z = 𝟙 _ := (S.weaveIso hq hh.tgt.valid z).inv_hom_id
  rw [(s.comp0 hh).eval0_comp t, s.eval0_comp hh,
    ← (S.weave hr hh.src.valid u).has.evalX0_qslot l hh.src,
    ← (S.weave hh.tgt.valid hq z').has.evalX0_qslot hh.tgt m,
    Category.assoc]
  change (QSlot.map ps (S.weaveMap u) ≫ S.eval0 ps h) ≫
    QSlot.map ps (S.weaveMap z') ≫ QSlot.map ps (S.weaveMap z) = _
  rw [← QSlot.map_comp,i,QSlot.map_id,Category.comp_id]

end

structure TestOps (C : Context) (a b : Budget α) (A : α → AxBlock ℝ I) (D : α → AxBlock ℝ K)
    (e : I ↪ K) (ps : List (Cut (OTb a I))) (qs : List (Cut (OTb b K)))
    (h : ∀ i, WOp (w i) (v i)) (j : ∀ i, WOp (refit w e i) (refit v e i)) : Prop where
  here : (C.model.station a A).Has ps 0 h
  there : (C.model.station b D).Has qs 0 j
  test (s : Sonde C.R b D) : ∃ z, (s.atIndex s.i : Sonde C.R a A).Zoned (.ord a I) ps h z ∧
    s.Zoned (.ord b K) qs j (z.reaxis e) ∧
    ∀ l, (j s.i).testMat s.p s.n l = (h s.i).testMat s.p s.n (l ∘ e)

variable {h : ∀ i, WOp (w i) (v i)} {j : ∀ i, WOp (refit w e i) (refit v e i)}
variable {ps : List (Cut (OTb a I))}

lemma TestOps.of_works {r : Gate a I} {s : Gate b K}
    (here : (C.model.station a A).Works r 0 h)
    (there : (C.model.station b D).Works s 0 j)
    (hkey : ∀ i, (r.key i).reaxis e = s.key i)
    (m : ∀ i p l, (j i).mat p l = (h i).mat p (l ∘ e)) :
    TestOps C a b A D e (r.cuts (.ord a I)) (s.cuts (.ord b K)) h j :=
  ⟨here.has,there.has, fun t => ⟨_,here.zoned _,by simpa [hkey] using there.zoned t,
    fun _ => by simp only [WOp.testMat,m]⟩⟩

namespace Stretch
variable {qs : List (Cut (OTb b K))} (s : Stretch C A D e a b)
variable (ar : s.τ.Arranges ps qs)

include ar in
private theorem snippet (hw : (C.model.station a A).Slot ps w)
    (hv : (C.model.station b D).Slot qs (refit w e)) :
    ∃ y : Txn (Obj.change s.F) s.τ _ _,
      (s.txn hw.valid).NatRel y (QSlot.π _ ps) (QSlot.π _ qs) ∧
      hw.Grows id e s.sub hv y := by
  let p := C.model.catalog.fits_grow hw.valid id s.rate e s.sub s.ok
  refine ⟨_,Txn.natRel_π _ (p.descends hw.regScan hv.regScan ar),?_⟩
  exact fun t => ⟨_,p.qslot hw.regScan hv.regScan ar t⟩

include ar in
theorem screen (t : TestOps C a b A D e ps qs h j) :
    Screen (s.txn t.here.src.valid) (s.txn t.here.tgt.valid) ps qs
      ((C.model.station a A).eval0 ps h) ((C.model.station b D).eval0 qs j) := by
  obtain ⟨y,ay,by'⟩ := s.snippet ar t.here.src t.there.src
  obtain ⟨z,az,bz⟩ := s.snippet ar t.here.tgt t.there.tgt
  refine ⟨y,z,ay,az,Txn.Rel.nat ?_⟩
  refine Txn.rel_pt (growPort C.R id s.rate e s.sub w).rays t.there.tgt.scan.pm.toIsWeak
    t.here.src.scan.pm.spannedHigh t.here.tgt.scan.pm.spannedHigh fun v => ?_
  refine (Pt.eq_of_le (t.here.pt_grow_le t.there by' bz (fun i => ?_) (by simp) v) ?_).ge
  · obtain ⟨_,u,k,m⟩ := t.test i
    exact ⟨_,u,k,fun _ _ => m _⟩
  · simp

end Stretch

namespace Hitch
open scoped Kronecker
variable {qs : List (Cut (OTb a K))}
variable (s : Hitch C A B D e f) (g : Guest C a B) (ar : (joinTw C.R a e f).Arranges ps [] qs)

private abbrev mask (w : α → Wrd I) (e : I ↪ K) (i) :
    WW.Weave (pair w e i) (refit w e i) := .rUnit _

omit [Finite I] [LinearOrder I] [Finite K] [LinearOrder K] in
private lemma testMat (i : α) (p : Nat.Primes) (n : ℕ) (l : K → GQ) :
    ((j i).viaWeave (mask w e i) (mask v e i)).testMat p n l =
      (j i).testMat p n l ⊗ₖ 1 := by
  rw [WOp.testMat,WOp.mat_viaWeave]
  ext r q
  have h : r.2 = q.2 := by rfl
  simp [WOp.testMat,Matrix.kroneckerMap_apply,Matrix.one_apply,h]
  rfl

private abbrev pad (_g : Guest C a B) := (C.model.station a B).slotNil _g.valid

include ar in
private theorem piece (hw : (C.model.station a A).Slot ps w)
    (hv : (C.model.station a D).Slot qs (pair w e)) :
    ∃ y : Stack s.μ.day (joinTw C.R a e f) (QSlot _ ps) (GuestRoom C a B) (QSlot _ qs),
      (s.stack g hw.valid).NatRel y (QSlot.π _ ps) (𝟙 _) (QSlot.π _ qs) ∧
      hw.Stacks e f s.h s.k s.sep (pad g) hv y := by
  let p := C.model.catalog.fits_stack hw.valid g.valid e f s.h s.k s.sep hv.valid
  let e := Stack.natRel_π _ (p.descends hw.regScan (pad g).regScan hv.regScan ar)
  rw [QSlot.π_nil] at e
  exact ⟨_,e,fun i => ⟨_,p.qslot hw.regScan (pad g).regScan hv.regScan ar i⟩⟩

include ar in
theorem screen (t : TestOps C a a A D e ps qs h j) :
    Screen (s.txn g t.here.src.valid) (s.txn g t.here.tgt.valid) ps qs
      ((C.model.station a A).eval0 ps h) ((C.model.station a D).eval0 qs j) := by
  let u := s.pair_valid t.here.src.valid
  let v' := s.pair_valid t.here.tgt.valid
  let q := t.there.viaWeave u v' (mask w e) (mask v e)
  obtain ⟨y,ay,by'⟩ := s.piece g ar t.here.src q.src
  obtain ⟨z,az,bz⟩ := s.piece g ar t.here.tgt q.tgt
  let r := s.weave t.here.src.valid
  let r' := s.weave t.here.tgt.valid
  refine ⟨_,_,freeze g.read g.conc ay r (QSlot.mapIso qs r) (QSlot.π_map ..),
    freeze g.read g.conc az r' (QSlot.mapIso qs r') (QSlot.π_map ..),
    freeze g.read g.conc ?_ _ _ (conjugate t.there u v' (mask w e) (mask v e))⟩
  have id : (Sat.id (GuestRoom C a B)).nat = 𝟙 _ := by rw [← Sat.ofNat_id, Sat.nat_ofNat]
  rw [← id]
  let p := stackPort C.R a e f s.h s.k s.sep w (fun _ => 1)
  refine Stack.Rel.nat (Stack.rel_pt p.left p.right q.tgt.scan.pm.toIsWeak
    t.here.src.scan.pm.spannedHigh (pad g).scan.pm.spannedHigh
    t.here.tgt.scan.pm.spannedHigh (pad g).scan.pm.spannedHigh fun i l => ?_)
  rw [Sat.pt_id]
  refine (Pt.eq_of_le
    (t.here.pt_stack_left_le (pad g) q by' bz (fun s => ?_) (by simp) i l) ?_).ge
  · obtain ⟨_,a,b,m⟩ := t.test s
    exact ⟨_,a,b.viaWeave _ _,fun l _ => by rw [testMat,m]⟩
  · simp

end Hitch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
