module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Site
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd

/-!
# A tower obtained along a given system of finite étale covers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Common

namespace BSD.P4.Interp

local notation "Ω" => DoubledBase

variable {W : Site}

/-- The tower arises via pullback (on the open). -/
structure Along (T : Tower) (D : System W) where
  target : T.O ⟶ W.U
  lift (n : ℕ+) {A : Type} [CommRing A] {f : Ω →+* A}
    (o : T.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = target.app f o) : (T.X n).pt f
  p_lift (n : ℕ+) {A : Type} [CommRing A] {f : Ω →+* A}
    (o : T.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = target.app f o) :
    (T.p n).app f (lift n o y e) = T.j.app f o
  lift_bijective (n : ℕ+) {A : Type} [CommRing A] {f : Ω →+* A} (o : T.O.pt f) :
    Function.Bijective (fun y => ⟨lift n o y.1 y.2, p_lift n o y.1 y.2⟩ :
      {y // (D.map n).app f y = target.app f o} → {x // (T.p n).app f x = T.j.app f o})
  map_lift (n : ℕ+) {A B : Type} [CommRing A] [CommRing B]
    {f : Ω →+* A} {g : Ω →+* B} (k : A →+* B) (h : k.comp f = g)
    (o : T.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = target.app f o) :
    (T.X n).map k h (lift n o y e) =
      lift n (T.O.map k h o) ((D.Y n).map k h y) (by rw [(D.map n).naturality, e, target.naturality])
  down_lift {m n : ℕ+} (h : (m : ℕ) ∣ n) {A : Type} [CommRing A] {f : Ω →+* A}
    (o : T.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = target.app f o) :
    (T.down h).app f (lift n o y e) =
      lift m o ((D.down h).app f y) (by rw [← Sch.comp_app, D.down_map, e])

namespace Along

variable {T : Tower} {D : System W} {U : DivTable T} {m n : ℕ+}
  {A : Type} [CommRing A] {f : Ω →+* A} (L : Along T D)

/-- Lift as a morphism from a fibre product. -/
def liftMap (n : ℕ+) : Sch.fiberProd L.target (D.map n) ⟶ (T.X n).toSch where
  app _ z := L.lift n z.1.1 z.1.2 z.2.symm
  naturality _ _ _ := (L.map_lift ..).symm

lemma liftMap_app (z : (Sch.fiberProd L.target (D.map n)).pt f) :
    (L.liftMap n).app f z = L.lift n z.1.1 z.1.2 z.2.symm := rfl

def liftEquiv (n : ℕ+) (o : T.O.pt f) :
    {y // (D.map n).app f y = L.target.app f o} ≃ {x // (T.p n).app f x = T.j.app f o} :=
  Equiv.ofBijective _ (L.lift_bijective n o)

lemma liftEquiv_apply (o : T.O.pt f) (y : {y // (D.map n).app f y = L.target.app f o}) :
    (L.liftEquiv n o y).1 = L.lift n o y.1 y.2 := rfl

/-- Cover label of each table index. -/
def label (i : U.Index n) : (D.Y n).pts Ω :=
  ((L.liftEquiv n (U.pt i.base)).symm ⟨i.pt, i.over⟩).val

lemma map_label (i : U.Index n) :
    (D.map n).onPts Ω (L.label i) = L.target.onPts Ω (U.pt i.base) :=
  ((L.liftEquiv n (U.pt i.base)).symm ⟨i.pt, i.over⟩).property

lemma lift_label (i : U.Index n) :
    L.lift n (U.pt i.base) (L.label i) (L.map_label i) = i.pt :=
  congrArg Subtype.val ((L.liftEquiv n (U.pt i.base)).apply_symm_apply ⟨i.pt, i.over⟩)

lemma label_eq_iff (i : U.Index n) (y : (D.Y n).pts Ω)
    (e : (D.map n).onPts Ω y = L.target.onPts Ω (U.pt i.base)) :
    L.label i = y ↔ L.lift n (U.pt i.base) y e = i.pt := by
  constructor
  · rintro rfl; exact L.lift_label i
  · intro h
    suffices (L.liftEquiv n (U.pt i.base)).symm ⟨i.pt, i.over⟩ = ⟨y, e⟩ from
      congrArg Subtype.val this
    exact (Equiv.symm_apply_eq _).mpr (Subtype.ext h.symm)

lemma label_down (h : (m : ℕ) ∣ n) (i : U.Index n) :
    L.label (i.down h) = (D.down h).onPts Ω (L.label i) := by
  have e : (D.map m).onPts Ω ((D.down h).onPts Ω (L.label i)) = _ := calc
    _ = (D.down h ≫ D.map m).onPts Ω (L.label i) := rfl
    _ = L.target.onPts Ω (U.pt i.base) := by rw [D.down_map, L.map_label]
  refine (L.label_eq_iff _ _ e).mpr ?_
  exact (L.down_lift h _ _ (L.map_label i)).symm.trans
    (congrArg ((T.down h).onPts Ω) (L.lift_label i))

end Along
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
