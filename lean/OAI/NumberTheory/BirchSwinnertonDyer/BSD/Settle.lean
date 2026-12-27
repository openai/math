module
public import OAI.NumberTheory.BirchSwinnertonDyer.TollHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Scan.ScanRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt

/-!
# Toll inversion in sensor rigs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P2 P4

variable {I α : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}

namespace Log.Toll

variable (q : Toll b)

/-- Sensed toll action. -/
def seen : CatCenter (Seen R b B) where
  app X s := q.val s.i • 𝟙 (X s)
  naturality X Y f := funext fun s => by
    change f s ≫ (q.val s.i • 𝟙 _) = (q.val s.i • 𝟙 _) ≫ f s
    simp

lemma seen_app (X : Seen R b B) (s : Sonde R b B) :
    q.seen.app X s = q.val s.i • 𝟙 _ := rfl

lemma pairs_evalOver {R : Type*} [Ring R] {L : Plot R} {S : α → Subring R} (i : α) :
    q.center.Pairs (q.val i) (VP.evalOver (L := L) (S := S) i) := by
  intro X
  apply (RawOver.forget _).map_injective
  rw [CatCenter.app_intCast, Functor.map_zsmul, CategoryTheory.Functor.map_id]
  rfl


lemma pairs_change (s : Sonde R b B) :
    q.center.Pairs (q.val s.i) s.change :=
  (q.pairs_evalOver s.i).trans (CatCenter.pairs_intCast
    ((R.refine s.p).point ((B s.i).map phy) s.n) _)

lemma pairs_saw : q.center.onObj.Pairs q.seen (saw R b B) := by
  intro X
  funext s
  have h := (q.pairs_change s).onObj X
  rw [map_intCast, CatCenter.app_intCast] at h
  exact h

end Log.Toll

namespace P4.Rig

variable {X Y : Seen R b B} (x : Rig (saw ..) X) (y : Rig (saw ..) Y)
variable (q : Toll b)

lemma ap_toll : x.ap x (q.center.onObj.app _) = q.seen.app X := by
  rw [Rig.ap_eq_iff, q.pairs_saw, q.seen.naturality]

lemma lift_toll : x.Lift x (q.seen.app X) := ⟨_,x.ap_toll q⟩


variable {x y} {P : Sonde R b B → Prop} (hp : Sonde.Hits P)
  (hx : x.Represented) (hy : y.Represented)
  {f g : x.rep ⟶ y.rep}

include hx hy hp in
lemma jointly_ap (e : ∀ s, P s → x.ap y f s = x.ap y g s) : f = g := by
  apply hp.jointly_obj hx hy
  intro s hs
  let F := CategoryTheory.Pi.eval (fun s : Sonde R b B => Obj s.sense.P) s
  have eq : F.map (x.iso.hom ≫ x.ap y f ≫ y.iso.inv) =
      F.map (x.iso.hom ≫ x.ap y g ≫ y.iso.inv) := by
    simp only [Functor.map_comp]
    rw [show F.map (x.ap y f) = F.map (x.ap y g) from e s hs]
  simpa using! eq

include hy hp in
lemma invertible_of_left
    (epi : ∀ s, P s → Epi (x.ap y f s)) (j : y.rep ⟶ x.rep)
    (eq : f ≫ j = q.center.onObj.app _) :
    q.center.onObj.Invertible f := by
  refine ⟨j, eq, jointly_ap hp hy hy ?_⟩
  intro s hs
  have := epi s hs
  rw [← cancel_epi (x.ap y f s)]
  refine congrFun (show x.ap y f ≫ y.ap y (j ≫ f) = x.ap y f ≫ y.ap y _ from ?_) s
  rw [← ap_comp, ← Category.assoc, eq, ← ap_comp, CatCenter.naturality]

/-- A toll-scaled liftable right inverse. -/
def Settles (x : Rig (saw ..) X) (y : Rig (saw ..) Y) (q : Toll b) (m : X ⟶ Y) :=
  ∃ j, y.Lift x j ∧ j ≫ m = q.seen.app Y


include hx hy hp in
lemma invertible_of_settles (mono : ∀ s, P s → Mono (x.ap y f s))
    (h : x.Settles y q (x.ap y f)) :
    q.center.onObj.Invertible f := by
  obtain ⟨_,⟨j,rfl⟩,eq⟩ := h
  have right : j ≫ f = q.center.onObj.app _ := jointly_ap hp hy hy
    fun s _ => congrFun (by rw [ap_comp y x y, eq, ap_toll]) s
  refine ⟨j, jointly_ap hp hx hx ?_,right⟩
  intro s hs
  have := mono s hs
  rw [← cancel_mono (x.ap y f s)]
  refine congrFun (show x.ap x (f ≫ j) ≫ x.ap y f = x.ap x _ ≫ x.ap y f from ?_) s
  rw [← ap_comp, Category.assoc, right, ← ap_comp, CatCenter.naturality]

lemma settles_of_invertible (h : q.center.onObj.Invertible f) :
    x.Settles y q (x.ap y f) :=
  let ⟨j,_,eq⟩ := h
  ⟨_,y.lift_ap x j,by rw [← ap_comp, eq, ap_toll]⟩

end P4.Rig


variable [Finite I] [LinearOrder I]
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable {D : Dial b I T}

namespace P4.Scan

variable {U V : Room R B D} {A B' : ∀ s : Sonde R b B, s.Room}
variable (x : Scan D U A) (y : Scan D V B')
variable {f : U ⟶ V} {q : Toll b} {P : Sonde R b B → Prop}

lemma settles (h : q.sh.Invertible f) (t : T) :
    (x.rig t).Settles (y.rig t) q ((x.rig t).ap (y.rig t) ((Γmap f).app t)) := by
  apply Rig.settles_of_invertible
  have h' := h.map q.center.onObj.onSh_pairs
  exact h'.map (F := (evaluation T _).obj t) (fun _ => rfl)

lemma invertible_of_settles (nz : ∀ i, q.val i ≠ 0)
    (hp : Sonde.Hits P)
    (m : ∀ t : T, shelf D A t ⟶ shelf D B' t)
    (ap : ∀ t, (x.rig t).ap (y.rig t) ((Γmap f).app t) = m t)
    (mono : ∀ t s, P s → Mono (m t s))
    (h : ∀ᶠ t in D.rays.high, (x.rig t).Settles (y.rig t) q (m t)) :
    q.sh.Invertible f := by
  apply q.invertible_high nz x.pm y.pm
  filter_upwards [x.represented_high, y.represented_high, h] with t hx hy ht
  apply Rig.invertible_of_settles q hp hx hy
  · rw [ap]
    exact mono t
  · rw [ap]
    exact ht

end P4.Scan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
