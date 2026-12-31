module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Strand

/-!
# Lifts to ambient endpoint carriers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

section
variable (g : PIT.Grade) (X Y : q.N)

abbrev DCar := Car q.gearD q.D.B.A g X Y

abbrev ACar :=
  ∀ i, Car (q.gearA i) q.A.B.A g (q.each X i) (q.each Y i)

abbrev DOver := Car q.CD.B q.D.B.A g X Y

abbrev AOver :=
  ∀ i, Car (q.CA i).B q.A.B.A g (q.each X i) (q.each Y i)

abbrev ECar := Car q.R (q.E.eye w).active g (q.endpt X) (q.endpt Y)

end

variable {g h k : PIT.Grade} {X Y Z : q.N}

/-- Sighting an ambient carrier. -/
def SawD (u : q.DOver g X Y) (c : q.ECar w g X Y) :=
  q.SeesD w u.arr c.arr

def SawA (u : q.AOver g X Y) (c : q.ECar w g X Y) :=
  q.SeesA w (X := X) (Y := Y ⊗ₒ q.coeff g) (fun i => (u i).arr) c.arr

def LiftD (f : q.DCar g X Y) (c : q.ECar w g X Y) :=
  ∃ u, q.CD.Rep f u ∧ q.SawD w u c

def LiftA (f : q.ACar g X Y) (c : q.ECar w g X Y) :=
  ∃ u, (∀ i, (q.CA i).Rep (f i) (u i)) ∧ q.SawA w u c

lemma LiftD.legal {q : Fleet} {w : Height} {X Y : q.N} {f : q.DCar g X Y} {c} (s : q.LiftD w f c) :
    (q.ink w).Legal f := by
  obtain ⟨_,s,a⟩ := s
  exact ⟨_,s,(Boat.SeesD.ok a)⟩

lemma hasD {f : q.DCar g X Y} (hf : (q.ink w).Legal f) :
    ∃ c, q.LiftD w f c := by
  obtain ⟨u,r,h⟩ := hf
  exact ⟨.mk (q.sp w u.arr), u,r,q.seesD w h⟩

omit [Wires.ExtensionKit] in
private lemma reps {b : Bench} {r : Graded b.N PIT.Grade} (s : Coat r)
    {X Y : b.N} (f : Car r b.A g X Y) :
    ∃ u, s.Rep f u := by
  refine ⟨Car.mk ((f.push s.i).arr ≫ₐ b.F.map (Y ◁ₐ s.σ g)), Car.ext ?_⟩
  rw [Car.arr_push (f := Car.mk _), Car.arr_mk, Mor.seq_assoc, ← AF.map_seq, ← wl_seq,
    s.σπ, tMap_aid, AF.map_aid, Mor.seq_aid]

lemma hasA (X Y) (f : q.ACar g X Y) : ∃ c, q.LiftA w f c := by
  choose u r using fun i => reps (q.CA i) (f i)
  let v : q.Fam X (Y ⊗ₒ q.coeff g) := fun i => (u i).arr
  exact ⟨.mk (q.rise w _ _ v), u,r,q.seesA w _ _ v⟩

lemma liftD_zero (g) (X Y) :
    q.LiftD w (0 : q.DCar g X Y) 0 :=
  ⟨0,q.CD.zero,q.seesD_zero w X (Y ⊗ₒ q.coeff g)⟩

lemma liftA_zero (g) (X Y) :
    q.LiftA w (fun _ => 0) (0 : q.ECar w g X Y) :=
  ⟨fun _ => 0, fun i => (q.CA i).zero, q.seesA_zero w X (Y ⊗ₒ q.coeff g)⟩

lemma liftD_pure {f : q.D.B.Arr X Y} {u : q.HE w X Y} (s : q.SeesD w f u) :
    q.LiftD w (.pure _ _ f) (.pure _ _ u) :=
  ⟨_,q.CD.pure _ _,s.seq ((q.link_eta Y).hom.seesD w)⟩

lemma liftA_pure {f : q.Fam X Y} {u : q.HE w X Y} (s : q.SeesA w f u) :
    q.LiftA w (X := X) (Y := Y) (fun i => .pure _ _ (f i)) (.pure _ _ u) :=
  ⟨_,fun i => (q.CA i).pure _ _,s.seq ((q.link_eta Y).hom.seesA w)⟩

variable {q w} {c d : q.ECar w g X Y}

namespace SawD
variable {u : q.DOver g X Y}

lemma sees (s : q.SawD w u c) :
    q.SeesD w (X := X) (Y := Y ⊗ₒ q.coeff g) u.arr c.arr := s

lemma act (s : q.SawD w u c) (e : h + g = k) :
    q.SeesD w (X := X ⊗ₒ q.coeff h) (Y := Y ⊗ₒ q.coeff k)
      (u.act e) (c.act e) :=
  (s.sees.wr (q.coeff h)).seq ((q.link_join Y e).seesD w)

lemma whiskL (s : q.SawD w u c) (Z : q.N) :
    q.SawD w (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y)
      (u.whiskL Z) (c.whiskL (q.endpt Z)) :=
  (s.sees.wl Z).seq ((q.link_assoc Z Y (q.coeff g)).inv.seesD w)

lemma whiskR (s : q.SawD w u c) (Z : q.N) :
    q.SawD w (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z)
      (u.whiskR Z) (c.whiskR (q.endpt Z)) :=
  ((q.link_braid X Z).hom.seesD w).seq
    ((s.whiskL Z).sees.seq (((q.link_braid Y Z).inv.wr (q.coeff g)).seesD w))

end SawD

namespace SawA
variable {u : q.AOver g X Y}

lemma sees (s : q.SawA w u c) :
    q.SeesA w (X := X) (Y := Y ⊗ₒ q.coeff g) (fun i => (u i).arr) c.arr := s

lemma act (s : q.SawA w u c) (e : h + g = k) :
    q.SeesA w (X := X ⊗ₒ q.coeff h) (Y := Y ⊗ₒ q.coeff k)
      (fun i => (u i).act e) (c.act e) :=
  (s.sees.wr (q.coeff h)).seq ((q.link_join Y e).seesA w)

lemma whiskL (s : q.SawA w u c) (Z : q.N) :
    q.SawA w (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y)
      (fun i => (u i).whiskL (q.each Z i)) (c.whiskL (q.endpt Z)) :=
  (s.sees.wl Z).seq ((q.link_assoc Z Y (q.coeff g)).inv.seesA w)

lemma whiskR (s : q.SawA w u c) (Z : q.N) :
    q.SawA w (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z)
      (fun i => (u i).whiskR (q.each Z i)) (c.whiskR (q.endpt Z)) :=
  ((q.link_braid X Z).hom.seesA w).seq
    ((s.whiskL Z).sees.seq (((q.link_braid Y Z).inv.wr (q.coeff g)).seesA w))

end SawA

namespace LiftD
variable {f f₁ : q.DCar g X Y}

lemma add : q.LiftD w f c → q.LiftD w f₁ d →
    q.LiftD w (f + f₁) (c + d)
  | ⟨_,r,h⟩,⟨_,r',h'⟩ => ⟨_,r.add r',h.sees.add h'.sees⟩

lemma neg : q.LiftD w f c → q.LiftD w (-f) (-c)
  | ⟨_,r,h⟩ => ⟨_,r.neg,h.sees.neg⟩

lemma regrade (s : q.LiftD w f c) (e : g = h) :
    q.LiftD w (f.regrade e) (c.regrade e) := by
  cases e
  exact s

lemma thenTo {f₁ : q.DCar h Y Z} {d : q.ECar w h Y Z}
    (s : q.LiftD w f c) (s' : q.LiftD w f₁ d) (e : g + h = k) :
    q.LiftD w (f.thenTo f₁ e) (c.thenTo d e) := by
  obtain ⟨_,r,s⟩ := s
  obtain ⟨_,r',s'⟩ := s'
  exact ⟨_,r.thenTo r' e,s.sees.seq (s'.act e)⟩

lemma whiskL (s : q.LiftD w f c) (Z : q.N) :
    q.LiftD w (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y)
      (f.whiskL Z) (c.whiskL (q.endpt Z)) := by
  obtain ⟨_,r,s⟩ := s
  exact ⟨_,r.whiskL _,s.whiskL Z⟩

lemma whiskR (s : q.LiftD w f c) (Z : q.N) :
    q.LiftD w (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z)
      (f.whiskR Z) (c.whiskR (q.endpt Z)) := by
  obtain ⟨_,r,s⟩ := s
  exact ⟨_,r.whiskR _,s.whiskR Z⟩

end LiftD

namespace LiftA
variable {f f₁ : q.ACar g X Y}

lemma add : q.LiftA w f c → q.LiftA w f₁ d →
    q.LiftA w (fun i => f i + f₁ i) (c + d)
  | ⟨_,r,h⟩,⟨_,r',h'⟩ => ⟨_,fun i => (r i).add (r' i),h.sees.add h'.sees⟩

lemma neg : q.LiftA w f c → q.LiftA w (fun i => -f i) (-c)
  | ⟨_,r,h⟩ => ⟨_,fun i => (r i).neg,h.sees.neg⟩

lemma regrade (s : q.LiftA w f c) (e : g = h) :
    q.LiftA w (fun i => (f i).regrade e) (c.regrade e) := by
  cases e
  exact s

lemma thenTo {f₁ : q.ACar h Y Z} {d : q.ECar w h Y Z}
    (s : q.LiftA w f c) (s' : q.LiftA w f₁ d) (e : g + h = k) :
    q.LiftA w (fun i => (f i).thenTo (f₁ i) e) (c.thenTo d e) := by
  obtain ⟨_,r,s⟩ := s
  obtain ⟨_,r',s'⟩ := s'
  exact ⟨_,fun i => (r i).thenTo (r' i) e,s.sees.seq (s'.act e)⟩

lemma whiskL (s : q.LiftA w f c) (Z : q.N) :
    q.LiftA w (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y)
      (fun i => (f i).whiskL (q.each Z i)) (c.whiskL (q.endpt Z)) := by
  obtain ⟨_,r,s⟩ := s
  exact ⟨_,fun i => (r i).whiskL _,s.whiskL Z⟩

lemma whiskR (s : q.LiftA w f c) (Z : q.N) :
    q.LiftA w (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z)
      (fun i => (f i).whiskR (q.each Z i)) (c.whiskR (q.endpt Z)) := by
  obtain ⟨_,r,s⟩ := s
  exact ⟨_,fun i => (r i).whiskR _,s.whiskR Z⟩

end LiftA

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
