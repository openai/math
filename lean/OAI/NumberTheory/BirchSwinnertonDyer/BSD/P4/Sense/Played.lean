module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Shallows.Writes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.OfficeAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Walk

/-!
# Playing formulas on a Wade pond

This is the derived silhouette of `Shallows.Writes` on a pond.
We transfer a cleared presentation of a Lake operator to its Sat
realization. Checking equations on presentations implies equality
on the event, **even on a pond with no regular shifts**.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}

namespace Sense
open Patch Space

variable {j : Job p ι}

lemma Walk.executes (w : S.Walk x y E ps j P) (b : S.Bay x y E) :
    b.Executes w (S.walk x y E ps j P) := by
  rw [walk,walkOffice_eq]
  exact w.officeOp_exec

namespace Bay

variable (b : S.Bay x y E)

abbrev lid (s : Set (PhasePair p)) : EdgeProfile p := E.val.roof b.compact s

abbrev Stroke (S : Sense R p I) (ps : List (Cut (SBase p I))) (P : Cut (SBase p I)) :=
  Sat (S.pond ps) (S.pond ps) P.val

variable {s : Set (PhasePair p)}

/-- Cleared presentation on an event, fee inferred from the Sat map. -/
def Played (w : S.Wade x y E ps) (m : MeasurableSet s) (r : ℚ≥0) (a : (b.lid s).R)
    {P : Cut (SBase p I)} (u : Stroke S ps P) : Prop :=
  ∃ f : b.Flow, b.Realizes w f u ∧ ∀ t, (b.sh t).Writes m P r a (f t)

abbrev Ink (w : S.Wade x y E ps) (m : MeasurableSet s) (a : (b.lid s).R)
    (u : End (S.pond ps)) :=
  b.Played w m 0 a (P := 0) (Sat.ofNat u)

variable (w : S.Wade x y E ps) (m : MeasurableSet s)

lemma ink_exists (a : (b.lid s).R) : ∃ u, b.Ink w m a u :=
  let ⟨u,h⟩ := b.roof_models w m a
  ⟨u,b.roof m a,h,fun t => (b.sh t).says_act m a⟩

lemma ink_x {u : Spume p S.n} {a : AInf p}
    (h : ∀ z ∈ s, u z.1 = WInt.map p S.n a) :
    b.Ink w m ((b.lid s).x a) (S.pondAct x w.left u) :=
  ⟨_,b.west_models w u,fun t => (b.sh t).says_x m h⟩

lemma ink_y {u : Spume p S.n} {a : AInf p}
    (h : ∀ z ∈ s, u z.2 = WInt.map p S.n a) :
    b.Ink w m ((b.lid s).y a) (S.pondAct y w.right u) :=
  ⟨_,b.east_models w u,fun t => (b.sh t).says_y m h⟩

lemma played_walk {F} (w : S.Walk x y E ps j P)
    (m : MeasurableSet s) (g : Table j b.compact s F) (i k) :
    b.Played w.toWade m g.r (g.mat i k) (S.walk x y E ps j P i k) :=
  ⟨_,(w.executes b).step i k,fun t => (b.ready w t).writes m g i k⟩

namespace Played

variable {b w m} {a c : (b.lid s).R} {u v : Stroke S ps P} {r q : ℚ≥0}

lemma compare (hu : b.Played w m r a u) (hv : b.Played w m r c v) (e : a = c) :
    u.append (S.pondPair b.ne w.live s) = v.append (S.pondPair b.ne w.live s) :=
  let ⟨_,hf,h⟩ := hu
  let ⟨_,hg,k⟩ := hv
  (hf.append (b.proj_models w s)).eq (hg.append (b.proj_models w s))
    (funext fun t => (h t).compare (k t) e)

lemma cross (hu : b.Played w m r a u) (hv : b.Played w m q c v)
    (e : (b.lid s).x (AInf.zPow p q) * a = (b.lid s).x (AInf.zPow p r) * c) :
    u.append (S.pondPair b.ne w.live s) = v.append (S.pondPair b.ne w.live s) :=
  let ⟨_,hf,h⟩ := hu
  let ⟨_,hg,k⟩ := hv
  (hf.append (b.proj_models w s)).eq (hg.append (b.proj_models w s))
    (funext fun t => (h t).cross (k t) e)

lemma add (hu : b.Played w m r a u) (hv : b.Played w m r c v) :
    b.Played w m r (a+c) (u+v) :=
  let ⟨_,hf,h⟩ := hu
  let ⟨_,hg,k⟩ := hv
  ⟨_,hf.add hg,fun t => (h t).add (k t)⟩

lemma zero : b.Played w m r 0 (0 : Stroke S ps P) :=
  ⟨0,Realizes.zero,fun _ => Shallows.Writes.zero⟩

lemma sum {ι : Type*} {I : Finset ι} {a : ι → (b.lid s).R}
    {u : ι → Stroke S ps P} (h : ∀ i, b.Played w m r (a i) (u i)) :
    b.Played w m r (∑ i ∈ I, a i) (∑ i ∈ I, u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert i I hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

lemma nsmul (hu : b.Played w m r a u) (n : ℕ) : b.Played w m r (n • a) (n • u) :=
  let ⟨_,hf,h⟩ := hu
  ⟨_,hf.nsmul n,fun t => (h t).nsmul n⟩

lemma append (hu : b.Played w m r a u) {v} (hv : b.Ink w m c v) :
    b.Played w m r (c*a) (u.append v) :=
  let ⟨_,hf,h⟩ := hu
  let ⟨_,hg,k⟩ := hv
  ⟨_,hf.append hg,fun t => (h t).left (k t)⟩

lemma prepend (hu : b.Played w m r a u) {v} (hv : b.Ink w m c v) :
    b.Played w m r (a*c) (u.prepend v) :=
  let ⟨_,hf,h⟩ := hu
  let ⟨_,hg,k⟩ := hv
  ⟨_,hf.prepend hg,fun t => (h t).right (k t)⟩

lemma scale (hu : b.Played w m r a u) (c : (b.lid s).R) :
    ∃ v : Stroke S ps P, b.Played w m r (c*a) v :=
  let ⟨_,hv⟩ := b.ink_exists w m c
  ⟨_,hu.append hv⟩

end Played

lemma played_scale (P) (r) (a : (b.lid s).R) :
    ∃ u : Stroke S ps P, b.Played w m r ((b.lid s).x (AInf.zPow p r) * a) u :=
  let ⟨v,_,hg,k⟩ := b.ink_exists w m a
  ⟨(Sat.ofNat v).relax P.2,_,Realizes.fee hg P,
    fun t => ((b.sh t).writes_shift m P r).right (k t)⟩

/-! ## Postprojection and gluing on tiles -/

section
omit [LinearOrder I]

lemma app_zero (u : Stroke S ps P) : u.append (0 : End _) = 0 :=
  Sat.ext fun _ _ _ => Limits.comp_zero

lemma app_add (u : Stroke S ps P) (e f : End (S.pond ps)) :
    u.append (e+f) = u.append e + u.append f :=
  Sat.ext fun _ _ _ => Preadditive.comp_add ..

lemma app_one (u : Stroke S ps P) : u.append (1 : End _) = u :=
  Sat.ext fun _ _ _ => Category.comp_id _

lemma zero_app (e : End (S.pond ps)) :
    (0 : Stroke S ps P).append e = 0 :=
  Sat.ext fun _ _ _ => Limits.zero_comp

lemma add_app (u v : Stroke S ps P) (e : End (S.pond ps)) :
    (u+v).append e = u.append e + v.append e :=
  Sat.ext fun _ _ _ => Preadditive.add_comp ..

lemma swap_app (u : Stroke S ps P) {e f : End (S.pond ps)} (h : Commute e f) :
    (u.append e).append f = (u.append f).append e := by
  apply Sat.ext
  intro x y l
  have eq : e.app y ≫ f.app y = f.app y ≫ e.app y :=
    congrArg (fun g => g.app y) h.symm.eq
  simp only [Sat.append_app,Category.assoc,eq]

end

lemma eq_of_tiles (u v : Stroke S ps P)
    (e : ∀ᶠ s in tiles Set.univ, u.append (S.pondPair b.ne w.live s) =
      v.append (S.pondPair b.ne w.live s)) : u = v := by
  have h := event_glue (S.pondPair b.ne w.live) .univ (fun p => u.append p = v.append p)
    (by rw [app_zero,app_zero]) (fun _ _ x y => by rw [app_add,app_add,x,y]) e
  rwa [Events.univ, app_one, app_one] at h

lemma pond_comm (s) {z : I} (l : QSlot.Live S.mat [S.unet.c z] ps) (a) :
    Commute (S.pondAct z l a) (S.pondPair b.ne w.live s) :=
  (S.phaseActs.pair_act_comm b.ne z s a ps w.live l).symm

end Bay
end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
