module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FreightCar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.TargetGate

/-!
# Reversing strict salary steps

Using strictly matched movements inside a larger checkout.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open _root_.CategoryTheory DG
open LatticeModifications PIT Wall Lab Teller Tyrol

set_option autoImplicit false
-- Avoid expanding station-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ}

-- Match directly by the isomorphisms on generators.
private lemma matchAcross {X Y : Booth Q}
    {i h} (p : Direct X.scene Y.scene i h)
    {j g} (q : Direct X.desk.scene Y.desk.scene j g)
    (sq : i.comp Y.login = X.login.comp j)
    {V : Venue (orthant σ)} {z : Y.paid.C ⟶ V.C} {w : Y.bare.C ⟶ V.C}
    (e : (gens Y.scene).post w.h ≅ Y.seed.post z.h) :
    Nonempty ((gens X.scene).post (h ≫ w).h ≅ X.seed.post (g ≫ z).h) := by
  have eq : (Y.seed.post z.h).pre i =
      ((Y.gen.pre j).post z.h).pre X.login :=
    congrArg (fun g => (Y.gen.post z.h).pre g) sq
  exact ⟨(gens X.scene).postIso (h.hComp w)
    ≪≫ Graph.Rep.isoPost p.gen.some w.h
    ≪≫ Graph.Rep.isoPre e i
    ≪≫ eqToIso eq
    ≪≫ (Graph.Rep.isoPre
      (X.gen.postIso (g.hComp z) ≪≫ Graph.Rep.isoPost q.gen.some z.h) X.login).symm⟩

private lemma discount {C : Type*} [Category C] {X Y A B : C}
    {a : X ⟶ A} {b : Y ⟶ B} {h : X ⟶ Y} {f : A ⟶ B}
    (sq : a ≫ f = h ≫ b) (xa : IsIso a) (yb : IsIso b) (af : IsIso f) :
    ∃ _ : IsIso h, b ≫ inv f = inv h ≫ a := by
  have ih : IsIso h := by
    refine ⟨b ≫ inv f ≫ inv a, ?_, ?_⟩
    · rw [← Category.assoc, ← sq, Category.assoc,
        IsIso.hom_inv_id_assoc, IsIso.hom_inv_id]
    · rw [← cancel_mono b, Category.assoc, ← sq]
      simp
  refine ⟨ih, ?_⟩
  rw [← cancel_epi h, IsIso.hom_inv_id_assoc, ← Category.assoc,
    ← sq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

namespace TwinBooth

variable {D E : Type} [AddCommGroup D] [AddCommGroup E]
  {k : Login Q D E} {I J : Type} {M : Machine I} {N : Machine J}
  {X : TwinBooth k M} {Y : TwinBooth k N}
  {A B : Venue (orthant σ)}
variable {j : X.hedge.grove.graph.Map Y.hedge.grove.graph}

omit [Finite σ] in
private lemma boxSq :
    (j.box (.id (relief k.idle.eff))).comp Y.both.login =
      X.both.login.comp (j.box (.id _)) :=
  (Graph.Map.box_comp j (.id _) (.id _) k.key).trans
    (Graph.Map.box_comp (.id _) k.key j (.id _)).symm

/-- In both directions use the same forward isomorphisms on
generators (including as witness for `backward`'s bare existence premise).
`turn` is used only to go back, when `P` justifies it. -/
lemma StrictSpoke.spin {n : ℕ} (t : TargetLaws Q n)
    {a b} {f : A.C ⟶ B.C} (l : X.StrictSpoke Y a b j f)
    (x : (X.stall a).Certified n) (y : (Y.stall b).Certified n) (P : Prop)
    (turn : P → ∀ g, Direct X.both.desk.scene Y.both.desk.scene (j.box (.id _)) g →
      IsIso g ∧ ∃ q, (Y.both.gen.curry q).Resolves j) :
    (X.stall a).TargetSpoke (Y.stall b) f ∧
    (P → ∀ [IsIso f], (Y.stall b).TargetSpoke (X.stall a) (inv f)) := by
  obtain ⟨_,h,g,_,_,p,q,e⟩ := l
  have gate : X.both.TargetGate Y.both h g := by
    apply t.forward x.toValid y.toValid p.toPassport q.toPassport
      (matchAcross p q boxSq)
    rintro C T d v ⟨d',shift⟩
    exact ⟨d', guide_fwd X.both.gen Y.both.gen j q.gen.some shift⟩
  refine ⟨⟨h,g,gate,e⟩, ?_⟩
  intro hp hf
  obtain ⟨ig,r⟩ := turn hp g q
  obtain ⟨ih,sq⟩ := discount e x.iso y.iso hf
  refine ⟨_,_,t.backward x.toValid y.toValid gate ?_
    ⟨_, ⟨p.gen.some⟩, resolves_login Y.both.gen r k.key⟩, sq⟩
  rintro C T d v ⟨d',shift⟩
  exact ⟨d', guide_bwd X.both.gen Y.both.gen j q.gen.some r shift⟩

lemma StrictSpoke.spin_id {n : ℕ} (t : TargetLaws Q n)
    {a : X.both.bare.C ⟶ A.C} {b} (l : X.StrictSpoke Y a b j (𝟙 _))
    (x : (X.stall a).Certified n) (y : (Y.stall b).Certified n)
    (turn : ∀ g, Direct X.both.desk.scene Y.both.desk.scene (j.box (.id _)) g →
      IsIso g ∧ ∃ q, (Y.both.gen.curry q).Resolves j) :
    (Y.stall b).TargetSpoke (X.stall a) (𝟙 _) ∧
    (X.stall a).TargetSpoke (Y.stall b) (𝟙 _) := by
  obtain ⟨p,r⟩ := l.spin t x y True (fun _ => turn)
  exact ⟨by simpa using r trivial, p⟩

end TwinBooth
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
