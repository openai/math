module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ESeed
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue

/-! # Leray–Hirsch comparison -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory GAlg

variable {S : Site} {X Y U : Spc} {ι κ : Type 1} {d : ι → ℕ} {n : ℕ}

namespace Coeff

open NumberTheory.Langlands

variable {A A' : Coeff Y} {B B' : Coeff X} (f : X ⟶ Y)

/-- Transpose along adjunction. -/
def carry (g : (A.pull f).Hom B) : A.Hom (B.push f) :=
  (g.push f).comp (A.intoPush f)

lemma carry_nat (g : (A.pull f).Hom B) (g' : (A'.pull f).Hom B')
    (a : A.Hom A') (b : B.Hom B') (h : b.comp g = g'.comp (a.pull f)) :
    (b.push f).comp (carry f g) = (carry f g').comp a := by
  ext U u i x
  let p := AG.Space.pb.fst f u
  change ((b.comp g).app p).f i (((A.intoPush f).app u).f i x) = _
  rw [h]
  exact congrArg ((g'.app p).f i) (a.res _ (AG.Space.pb.condition f u).symm i x).symm

lemma carry_at (g : (A.pull f).Hom B) (i x) :
    (carry f g).atX.f i x =
      (B.pushX f).f i (g.atX.f i ((A.ρ f).f i x)) := by
  change (g.push f).atX.f i ((A.intoPush f).atX.f i x) = _
  rw [intoPush_atX]
  exact (g.pushX f ..).symm

lemma carry_atH (g : (A.pull f).Hom B) (i x) :
    (carry f g).atX.H i x =
      (B.pushX f).H i (g.atX.H i ((A.ρ f).H i x)) := by
  induction x using A.Ob.induction
  simp only [Cx.Hom.H_cls]
  exact (B.push f).Ob.cls_congr (carry_at ..)

end Coeff

namespace Coeff.Pair

variable {A B C : Coeff X} (p : A.Pair B C) (z : ∀ i, B.Ob.cycles (d i))

def slotMap (z : ∀ i, B.Ob.cycles (d i)) : SlotMap d A C where
  app u _ s := ((p.app u).cup s.eq).flip ((B.ρ u).f _ (z s.i))
  comm u _ s x := by
    change (C.val u).d _ ((p.app u).cup s.eq x ((B.ρ u).f _ (z s.i))) = _
    rw [Cx.Pair.d_cup,(B.ρ u).cocycle (z s.i).2,map_zero,smul_zero,add_zero]
    rfl
  natural u g _ s x := by
    change (C.r u g).f _ ((p.app u).cup s.eq x ((B.ρ u).f _ (z s.i))) = _
    rw [p.natural,B.r_ρ]
    rfl

variable [Finite ι]

def fold (z : ∀ i, B.Ob.cycles (d i)) : (A.slot d).Hom C :=
  (p.slotMap z).fold

lemma fold_put (u : U ⟶ X) (s : Slot d n) (x) :
    ((p.fold z).app u).f n ((A.val u).put s x) =
      (p.app u).cup s.eq x ((B.ρ u).f _ (z s.i)) :=
  SlotMap.fold_put ..

lemma fold_putH (s : Slot d n) (x) :
    (p.fold z).atX.H n (A.Ob.putH s x) =
      p.atX.H s.eq x (B.Ob.π _ (z s.i)) := by
  induction x using A.Ob.induction with
  | cls x h =>
    rw [Cx.putH_cls,Cx.Hom.H_cls]
    change _ = p.atX.H s.eq _ (B.Ob.cls (z s.i) (z s.i).2)
    erw [Cx.Pair.H_cls]
    refine C.Ob.cls_congr ((p.fold_put z _ s x).trans ?_)
    rw [B.ρ_id]

variable {p} {A' B' C' : Coeff X} {p' : A'.Pair B' C'}
    {a : A.Hom A'} {b : B.Hom B'} {c : C.Hom C'}

lemma Comm.fold (h : p.Comm p' a b c) (z' : ∀ i, B'.Ob.cycles (d i))
    (hz : ∀ i, b.atX.f (d i) (z i).1 = (z' i).1) :
    c.comp (p.fold z) = (p'.fold z').comp (a.slot d) := by
  apply put_ext
  intro U u n s x
  change (c.app u).f n (((p.fold z).app u).f n _) =
    ((p'.fold z').app u).f n (((a.app u).slot d).f n _)
  rw [Cx.Hom.slot_put,fold_put,fold_put,h]
  congr 1
  exact (b.natural (𝟙 X) u (d s.i) (z s.i)).symm.trans
    (congrArg ((B'.ρ u).f (d s.i)) (hz s.i))

variable (p)

lemma fold_reindex [Finite κ] (r : κ → ι) :
    (p.fold z).comp (A.reindex d r) =
      p.fold (d := d ∘ r) (fun j => z (r j)) := by
  apply put_ext
  intro U u n s x
  change ((p.fold z).app u).f n (((A.reindex d r).app u).f n _) = _
  rw [reindex_put,fold_put,fold_put]
  rfl

end Coeff.Pair

def GAlg.atFiber (A : ℕ → Sort*) (v : ∀ i, A (d i)) (i : Fiber d n) : A n :=
  i.2 ▸ v i

lemma GAlg.atFiber_self (A : ℕ → Type*) (v : ∀ i, A (d i)) (i) :
    atFiber A v ⟨i,rfl⟩ = v i := rfl

namespace Residue

open Sh

variable (S) (m l : ℕ)

abbrev res (X : Spc) := (residue S X m).resolved
abbrev dp (f : X ⟶ Y) := (residue S X m).dp f
abbrev cocycles (X : Spc) (d : ι → ℕ) :=
  ∀ i, (res S m X).Ob.cycles (d i)

variable {S m l}

def classes (z : cocycles S m X d) (i) : alg S m X (d i) :=
  (res S m X).Ob.π _ (z i)

variable (f : X ⟶ Y) [Finite ι] (z : cocycles S m X d)

def comparison (f : X ⟶ Y) (z : cocycles S m X d) :
    ((res S m Y).slot d).Hom (dp S m f) :=
  Coeff.carry f ((residueMul S X m).resolved.fold z)

def toPre (S : Site) (m : ℕ) (f : X ⟶ Y) (n) :
    alg S m X n →+ (dp S m f).Ob.H n :=
  (residue S X m).toPre f n

lemma toPre_bijective (S : Site) (m : ℕ) (f : X ⟶ Y) (n) :
    Function.Bijective (toPre S m f n) :=
  (residue S X m).toPre_bijective f n

lemma comparison_putH (s : Slot d n) (x) :
    (comparison f z).atX.H n ((res S m Y).Ob.putH s x) =
      toPre S m f n
        ((alg S m X).cup s.eq (pull S m f s.j x) (classes z s.i)) := by
  let p := (residueMul S X m).resolved
  refine (Coeff.carry_atH (A := (res S m Y).slot d) f (p.fold z) n _).trans ?_
  have h : (((res S m Y).slot d).ρ f).H n ((res S m Y).Ob.putH s x) =
      (res S m X).Ob.putH s (pull S m f s.j x) :=
    ((res S m Y).ρ f).slot_putH s x
  rw [h]
  exact congrArg ((res S m X).pushX f |>.H n) (p.fold_putH z s _)

lemma comparison_sum (x : ∀ s : Slot d n, alg S m Y s.j) :
    (comparison f z).atX.H n (∑ s, (res S m Y).Ob.putH s (x s)) =
      toPre S m f n (expand (pull S m f) d (classes z) n x) := by
  rw [expand_apply,map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => comparison_putH ..

lemma comparison_unit (i : Fiber d n) :
    (comparison f z).atX.H n ((res S m Y).Ob.putH i.slot (alg S m Y).one) =
      toPre S m f n (atFiber (alg S m X) (classes z) i) := by
  rcases i with ⟨i,rfl⟩
  erw [comparison_putH]
  congr 1
  exact (congrArg (fun x => (alg S m X).cup (Nat.zero_add (d i)) x (classes z i))
    (pull S m f).map_one).trans ((alg S m X).one_cup ..)

lemma comparison_seed (i : Fiber d n) :
    ((comparison f z).coh S n).gamma
      (((residue S Y m).seed i).gamma (residueUnit S Y m)) =
      (residue S X m).edge f n (atFiber (alg S m X) (classes z) i) := by
  rw [seed_globalize]
  exact (((comparison f z).H n).globalize S _).trans
    (congrArg (((dp S m f).H n).globalize S) (comparison_unit f z i))

lemma comparison_reindex [Finite κ] (r : κ → ι) :
    (comparison f z).comp ((res S m Y).reindex d r) =
      comparison f (d := d ∘ r) (fun j => z (r j)) := by
  let p := (residueMul S X m).resolved
  exact (Coeff.carry_nat f
    (A := (res S m Y).slot (d ∘ r)) (A' := (res S m Y).slot d)
    (B := res S m X) (B' := res S m X)
    (p.fold (d := d ∘ r) (fun j => z (r j))) (p.fold z)
    ((res S m Y).reindex d r) (res S m X).id (p.fold_reindex z r).symm).symm

lemma comparison_nat (z' : cocycles S l X d)
    (a : (residue S Y m).Hom (residue S Y l))
    (h : (residueMul S Y m).Comm (residueMul S Y l) a a a)
    (hz : ∀ i, (a.pull f).R.f (d i) (z i).1 = (z' i).1) :
    ((a.pull f).dp f).comp (comparison f z) =
      (comparison f z').comp (a.resolved.slot d) := by
  let b := (a.pull f).resolved
  let p := (residueMul S X m).resolved
  let p' := (residueMul S X l).resolved
  have e : p.Comm p' b b b := by
    intro U u
    have g : ((residueMul S Y m).pull (u ≫ f)).Comm
        ((residueMul S Y l).pull (u ≫ f)) (a.pull _) (a.pull _) (a.pull _) :=
      fun q => h (q.map _)
    exact g.R
  exact Coeff.carry_nat f
    (A := (res S m Y).slot d) (A' := (res S l Y).slot d)
    (B := res S m X) (B' := res S l X)
    (p.fold z) (p'.fold z') (a.resolved.slot d) b (e.fold z z' hz)

omit [Finite ι] in
lemma exists_classes (v : ∀ i, alg S m X (d i)) :
    ∃ z : cocycles S m X d, classes z = v := by
  have h (i) (x : (res S m X).Ob.H (d i)) : ∃ c, (res S m X).Ob.π _ c = x := by
    induction x using (res S m X).Ob.induction with
    | cls x h => exact ⟨⟨x,h⟩, rfl⟩
  choose z e using fun i => h i (v i)
  exact ⟨z,funext e⟩

variable (p : S.Pt Y)

def seedTerm (m) (i : Fiber d n) :
    ZMod m →+ (((res S m Y).slot d).coh S n).pt p :=
  (((residue S Y m).seed i).pt p).comp
    ⟨⟨ULift.up,rfl⟩,fun _ _ => rfl⟩

lemma comparison_seedTerm (i : Fiber d n) :
    ((comparison f z).coh S n).pt p (seedTerm p m i 1) =
      ((residue S X m).edge f n (atFiber (alg S m X) (classes z) i)).1 p :=
  congrArg (fun x => x.1 p) (comparison_seed f z i)

variable [Fintype (Fiber d n)]

def seedSum (x : Fiber d n → ZMod m) :=
  ∑ i, seedTerm p m i (x i)

lemma seedSum_bijective :
    Function.Bijective (seedSum (d:=d) (n:=n) (m:=m) p) :=
  ((residue S Y m).seed_bijective d n p).comp
    (Equiv.piCongrRight (fun _ => (Equiv.ulift (α := ZMod m)).symm)).bijective

lemma comparison_seedSum {M : Type*} [AddCommGroup M] [Module (ZMod m) M]
    (g : ((dp S m f).coh S n).pt p →+ M) (x : Fiber d n → ZMod m) :
    g (((comparison f z).coh S n).pt p (seedSum p x)) =
      ∑ i, x i • g (((residue S X m).edge f n
        (atFiber (alg S m X) (classes z) i)).1 p) := by
  rw [seedSum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← comparison_seedTerm]
  obtain ⟨k,e⟩ := ZMod.intCast_surjective (x i)
  rw [← e, Int.cast_smul_eq_zsmul,
    show (k : ZMod m) = k • (1 : ZMod m) by simp]
  rw [map_zsmul,map_zsmul,map_zsmul]

end Residue

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
