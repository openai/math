module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

/-!
# Moving an Era price ratio

We use `Signal` (Price-Carry) at the graph representation level. Here is
an abstract criterion for a receipt to solve a new Signal after mapping
to a target which already carries one, and for the two carried profiles
to agree there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications

open CategoryTheory DG Emission

variable {G H J : Graph} {C D : Type*} [Category* C] [Category* D]
  {x y : G.Obj} {s : Signal G H} {t : Signal G J}

section
variable (s : Signal G H) (u : H.Rep C) (e : G.edge x y)

abbrev pays (p : s.paths e) (f : u.obj (s.v x) ⟶ u.obj (s.v y)) :=
  s.peg u e p ≫ f = u.map (s.num e p)

abbrev Legal :=
  ∀ {x y} (e : G.edge x y) (p : s.paths e), IsIso (s.peg u e p)

end

section
variable {u : H.Rep C} {X : G.Rep C} (c : s.Carry X u)

abbrev pullback (e : G.edge x y) :=
  (c.iso x).inv ≫ X.map e ≫ (c.iso y).hom

lemma pulls (e : G.edge x y) (p : s.paths e) :
    pays s u e p (pullback c e) :=
  c.commute e p

end

/-- Compare *each* accepted ratio with a suitable ratio in the successor.
We only ask to compare after legal status (peg invertibility in both). -/
structure Relay (s : Signal G H) (u : H.Rep C)
    (t : Signal G J) (v : J.Rep D) (F : C ⥤ D) where
  iso (x : G.Obj) : F.obj (u.obj (s.v x)) ≅ v.obj (t.v x)
  post : Legal s u → Legal t v → ∀ {x y} (e : G.edge x y) (p : s.paths e),
    ∃ q : t.paths e, ∀ f g, pays s u e p f → pays t v e q g →
      F.map f ≫ (iso y).hom = (iso x).hom ≫ g

/-- Literal transfer of peg and numerator maps. -/
structure Transmits (s : Signal G H) (u : H.Rep C)
    (t : Signal G J) (v : J.Rep D) (F : C ⥤ D) where
  iso (x : G.Obj) : F.obj (u.obj (s.v x)) ≅ v.obj (t.v x)
  sends {x y : G.Obj} (e : G.edge x y) (p : s.paths e) : ∃ q : t.paths e,
    F.map (s.peg u e p) ≫ (iso x).hom = (iso x).hom ≫ t.peg v e q ∧
    F.map (u.map (s.num e p)) ≫ (iso y).hom = (iso x).hom ≫ v.map (t.num e q)

variable {u : H.Rep C} {v : J.Rep D} {X : G.Rep C} {Y : G.Rep D} {F : C ⥤ D}

namespace Transmits

variable (a : Transmits s u t v F)

def relay : Relay s u t v F where
  iso := a.iso
  post h _ _ _ e p := by
    obtain ⟨q,r,n⟩ := a.sends e p
    refine ⟨q, fun f g hf hg => ?_⟩
    have := h e p
    rw [← cancel_epi (F.map (s.peg u e p)), ← Category.assoc, ← F.map_comp,
      hf, n, ← Category.assoc (F.map _), r, Category.assoc, hg]

include a in
lemma reflect [F.ReflectsIsomorphisms] (h : Legal t v) : Legal s u := by
  intro x y e p
  obtain ⟨q,r,_⟩ := a.sends e p
  have := h e q
  suffices IsIso (F.map (s.peg u e p)) from isIso_of_reflects_iso _ F
  rw [← Category.comp_id (F.map _), ← (a.iso x).hom_inv_id,
    ← Category.assoc, r]
  infer_instance

end Transmits

namespace Relay
variable (a : Relay s u t v F) (c : t.Carry Y v)

lemma map {e : G.edge x y} (p : s.paths e) {f}
    (h : Legal s u) (hf : pays s u e p f) :
    F.map f ≫ (a.iso y).hom = (a.iso x).hom ≫ pullback c e := by
  obtain ⟨q,r⟩ := a.post h c.isIso e p
  exact r _ _ hf (pulls ..)

section
variable (d : s.Carry X u) (full : s.Full)

abbrev app (x) : (X.post F).obj x ≅ Y.obj x :=
  (F.mapIso (d.iso x) ≪≫ a.iso x) ≪≫ (c.iso x).symm

include full in
def compares : X.post F ≅ Y :=
  Graph.Rep.isoMk (a.app c d) fun {x y} e => by
    have h := a.map c (full e).some d.isIso (pulls d e _)
    change F.map (X.map e) ≫ _ = _
    apply (cancel_epi (F.map (d.iso x).inv)).mp
    apply (cancel_mono (c.iso y).hom).mp
    simpa [app, pullback] using h

end

include a c in
/-- Underside recovery: if the successor carries and mapped seed arrows are
faithfully detected, then ratios define a carrying profile. -/
theorem recovery (full : s.Full) (legal : Legal s u)
    (faith : ∀ x y, Function.Injective (F.map (X := u.obj (s.v x)) (Y := u.obj (s.v y)))) :
    ∃ X : G.Rep C, Nonempty (s.Carry X u) := by
  have exists_pay {x y} (e : G.edge x y) (p : s.paths e) : ∃ f, pays s u e p f := by
    have := legal e p
    exact ⟨inv _ ≫ _,IsIso.hom_inv_id_assoc _ _⟩
  have choose {x y} (e : G.edge x y) : ∃ f, ∀ p, pays s u e p f := by
    obtain ⟨f,h⟩ := exists_pay e (full e).some
    refine ⟨f, fun p => ?_⟩
    obtain ⟨g,k⟩ := exists_pay e p
    suffices f = g from this.symm ▸ k
    apply faith x y
    rw [← cancel_mono (a.iso y).hom,a.map c _ legal h,a.map c _ legal k]
  refine ⟨⟨_, fun e => (choose e).choose⟩,⟨⟨fun _ => Iso.refl _,legal,?_⟩⟩⟩
  intro x y e p
  simpa [pays] using (choose e).choose_spec p

end Relay

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
