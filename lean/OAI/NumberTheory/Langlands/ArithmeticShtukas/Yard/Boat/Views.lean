module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Axis

/-!
# Endpoint sightings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Boat

variable (q : Boat) (w : Height)

variable {X Y Z : q.N}

/-- Specialization of an ok arrow. -/
structure SeesD (f : q.D.B.Arr X Y) (u : q.HE w X Y) : Prop where
  ok : (q.medium w).ok f
  eq : q.sp w f = u

/-- Shipping an actual family. -/
structure SeesA (g : q.Fam X Y) (u : q.HE w X Y) : Prop where
  eq : q.rise w X Y g = u

lemma seesD {f : q.D.B.Arr X Y} (h : (q.medium w).ok f) :
    q.SeesD w f (q.sp w f) :=
  ⟨h,rfl⟩

lemma seesA (X Y) (g : q.Fam X Y) :
    q.SeesA w g (q.rise w X Y g) :=
  ⟨rfl⟩

lemma seesD_zero (X Y) : q.SeesD w 0 (0 : q.HE w X Y) :=
  ⟨(q.medium w).zero, spot_eq _ (q.ep.rel_zero w)⟩

lemma seesD_id (X) : q.SeesD w (aid _) (aid (q.ev w X)) :=
  ⟨(q.medium w).id X,(q.film w).id X⟩

namespace SeesD
variable {q w} {f f' : q.D.B.Arr X Y} {u u' : q.HE w X Y}

lemma add (h : q.SeesD w f u) (k : q.SeesD w f' u') :
    q.SeesD w (f + f') (u + u') := by
  rw [← h.eq, ← k.eq]
  exact ⟨(q.medium w).add h.ok k.ok, (q.film w).add h.ok k.ok⟩

lemma neg (h : q.SeesD w f u) :
    q.SeesD w (-f) (-u) := by
  rw [← h.eq]
  exact ⟨(q.medium w).neg h.ok, spot_eq _ (q.rel w h.ok).neg⟩

lemma seq {f' : q.D.B.Arr Y Z} {u' : q.HE w Y Z}
    (h : q.SeesD w f u) (k : q.SeesD w f' u') :
    q.SeesD w (f ≫ₐ f') (u ≫ₐ u') := by
  rw [← h.eq, ← k.eq]
  exact ⟨(q.medium w).seq h.ok k.ok, q.sp_seq w h.ok k.ok⟩

lemma wr (h : q.SeesD w f u) (Z : q.N) :
    q.SeesD w (q.D.B.A.wr f Z) ((q.E.eye w).active.wr u Z) := by
  rw [← h.eq]
  exact ⟨(q.medium w).wr h.ok Z, q.sp_wr w Z h.ok⟩

lemma wl (h : q.SeesD w f u) (Z : q.N) :
    q.SeesD w (q.D.B.A.wl Z f) ((q.E.eye w).active.wl Z u) := by
  rw [← h.eq]
  exact ⟨(q.medium w).wl h.ok Z, q.sp_wl w Z h.ok⟩

lemma follows (h : q.SeesD w f u) :
    (q.wash w X).Follows (q.wash w Y) ((q.D.eye w).map f) u :=
  h.eq ▸ q.follows w h.ok

end SeesD

lemma seesA_zero (X Y) : q.SeesA w (fun _ => 0) (0 : q.HE w X Y) :=
  ⟨(congrArg (q.load w X Y) (funext fun _ => (q.A.eye w).map_zero _ _)).trans
    ((q.ferry w).zero X Y)⟩

lemma seesA_id (X) : q.SeesA w (fun _ => aid _) (aid (q.ev w X)) :=
  ⟨(congrArg (q.load w X X) (funext fun i => (q.A.eye w).map_aid (q.each X i))).trans
    ((q.ferry w).id X)⟩

namespace SeesA
variable {q w} {g g' : q.Fam X Y} {u u' : q.HE w X Y}

lemma add (h : q.SeesA w g u) (k : q.SeesA w g' u') :
    q.SeesA w (fun i => g i + g' i) (u + u') := by
  rw [← h.eq, ← k.eq]
  exact ⟨(congrArg (q.load w X Y)
    (funext fun i => (q.A.eye w).map_add (g i) (g' i))).trans ((q.ferry w).add X Y _ _)⟩

lemma neg (h : q.SeesA w g u) :
    q.SeesA w (fun i => -g i) (-u) := by
  have j := ((q.seesA w X Y (fun i => -g i)).add h).eq
  constructor
  exact eq_neg_of_add_eq_zero_left (j.symm.trans
    ((congrArg (q.rise w X Y) (funext fun i => neg_add_cancel (g i))).trans
      (q.seesA_zero w X Y).eq))

lemma seq {g' : q.Fam Y Z} {u' : q.HE w Y Z}
    (h : q.SeesA w g u) (k : q.SeesA w g' u') :
    q.SeesA w (fun i => g i ≫ₐ g' i) (u ≫ₐ u') := by
  rw [← h.eq, ← k.eq]
  exact ⟨(congrArg (q.load w X Z)
    (funext fun i => (q.A.eye w).map_seq (g i) (g' i))).trans ((q.ferry w).seq X Y Z _ _)⟩

lemma wr (h : q.SeesA w g u) (Z : q.N) :
    q.SeesA w (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z)
      (fun i => q.A.B.A.wr (g i) (q.each Z i)) ((q.E.eye w).active.wr u Z) := by
  rw [← h.eq]
  exact ⟨(congrArg (q.load w _ _)
    (funext fun i => (q.A.eye w).map_wr (g i) (q.each Z i))).trans ((q.ferry w).wr X Y _ Z)⟩

lemma wl (h : q.SeesA w g u) (Z : q.N) :
    q.SeesA w (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y)
      (fun i => q.A.B.A.wl (q.each Z i) (g i)) ((q.E.eye w).active.wl Z u) := by
  rw [← h.eq]
  exact ⟨(congrArg (q.load w _ _)
    (funext fun i => (q.A.eye w).map_wl (q.each Z i) (g i))).trans ((q.ferry w).wl X Y _ Z)⟩

end SeesA

end Boat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
