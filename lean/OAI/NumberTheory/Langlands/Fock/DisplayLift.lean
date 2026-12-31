module

public import OAI.NumberTheory.Langlands.Fock.Detect
public import OAI.NumberTheory.Langlands.Fock.InsertOne

/-!
# Lifting a rebracketing comparison through display
-/

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {C D E : Ac.{0}} {m : BiAF C C C} {o : C}

private def Raises (F : AF D C) {X Y : D} {Z : C}
    (a : Mor (F X) Z) (b : Mor (F Y) Z) : Prop :=
  ∃ e : IsoA X Y, F.map e.hom ≫ₐ b = a

section
variable (F : AF D C) (G H : AF E D)
    {K : E → C} (a : ∀ X, Mor (F (G X)) (K X)) (b : ∀ X, Mor (F (H X)) (K X))

private def pair {X Y} (x : IsoA (G X) (H X)) (y : IsoA (G Y) (H Y)) :
    IsoA (G (bip X Y)) (H (bip X Y)) :=
  (G.bipIso ..).trans ((bip.iso x y).trans (H.bipIso ..).symm)

private lemma sum_test (U : AF E C) {X Y : E} {Z} {s t : Mor (U (bip X Y)) Z}
    (l : U.map bip.inl ≫ₐ s = U.map bip.inl ≫ₐ t)
    (r : U.map bip.inr ≫ₐ s = U.map bip.inr ≫ₐ t) : s = t := by
  rw [← Mor.aid_seq s, ← Mor.aid_seq t, ← U.map_bip_total]
  rw [Mor.add_seq, Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc, l, r,
    Mor.seq_assoc _ _ t, Mor.seq_assoc _ _ t]

private lemma Raises.addClosed
    (nat : ∀ {X Y} (f : Mor X Y), ∃ g : Mor (K X) (K Y),
      Tiles (F.map (G.map f)) g (a X) (a Y) ∧ Tiles (F.map (H.map f)) g (b X) (b Y)) :
    AddClosed (fun X => Raises F (a X) (b X)) := by
  have step {X Y} (f : Mor X Y) {x y}
      (hx : F.map x ≫ₐ b X = a X)
      (sq : G.map f ≫ₐ y = x ≫ₐ H.map f) :
      F.map (G.map f) ≫ₐ F.map y ≫ₐ b Y = F.map (G.map f) ≫ₐ a Y := by
    obtain ⟨_, l, r⟩ := nat f
    unfold Tiles at *
    rw [← Mor.seq_assoc, ← F.map_seq, sq, F.map_seq, Mor.seq_assoc, r, l, ← Mor.seq_assoc, hx]
  constructor
  · have h := G.map_isZero (.zero E)
    exact ⟨h.iso (H.map_isZero (.zero E)), ((F.map_isZero h).eq_from _).trans
      ((F.map_isZero h).eq_from _).symm⟩
  · rintro X Y ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨pair G H x y, sum_test (G.seq F) (step bip.inl hx ?_) (step bip.inr hy ?_)⟩ <;>
      simp [pair, bip.iso]
  · rintro X Y i ⟨y,hy⟩
    refine ⟨(G.iso i).trans (y.trans (H.iso i).symm),
      (F.map_isIso (G.map_isIso i.inv_isIso)).cancel_left.mp (step i.inv hy ?_)⟩
    simp [AF.iso, ← Mor.seq_assoc, ← G.map_seq]
end

variable {F : AF D C} {n : BiAF C D D}
    (d : Half m o)
    (δ : BiAI (n.post F) (m.pre (.id C) F))

@[expose] public def DisplayLift (X Y : C) (Z : D) : Prop :=
  ∃ e : IsoA (n (m X Y) Z) (n X (n Y Z)),
    F.map e.hom ≫ₐ (δ.app X _).hom ≫ₐ m.map (aid X) (δ.app Y Z).hom =
      (δ.app (m X Y) Z).hom ≫ₐ (d.A X Y (F Z)).hom

namespace DisplayLift

private def one (X Y) (Z) : Mor (F (n (m X Y) Z)) (m X (m Y (F Z))) :=
  (δ.app _ _).hom ≫ₐ (d.A _ _ _).hom

private def two (X Y) (Z) : Mor (F (n X (n Y Z))) (m X (m Y (F Z))) :=
  (δ.app _ _).hom ≫ₐ m.map (aid X) (δ.app _ _).hom

public lemma zero {X Y Z} (h : IsZeroA (n (m X Y) Z)) (k : IsZeroA (n X (n Y Z))) :
    DisplayLift d δ X Y Z :=
  ⟨h.iso k, ((F.map_isZero h).eq_from _).trans ((F.map_isZero h).eq_from _).symm⟩

public lemma tile {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    Tiles (F.map (n.map f g)) (m.map f (F.map g))
      (δ.app X Y).hom (δ.app X' Y').hom :=
  δ.natural f g

private lemma both {X X' Y Y' Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    ∃ k, Tiles (F.map (n.map (m.map f g) h)) k (one d δ X Y Z) (one d δ X' Y' Z') ∧
      Tiles (F.map (n.map f (n.map g h))) k (two δ X Y Z) (two δ X' Y' Z') :=
  ⟨_, (tile δ _ h).seq (d.an f g (F.map h)),
    (tile δ f _).seq (Tiles.mul m (.id f) (tile δ g h))⟩

private lemma x (Y Z) : AddClosed (fun X => DisplayLift d δ X Y Z) := by
  refine Raises.addClosed F ((m.right Y).seq (n.right Z)) (n.right (n Y Z))
    (one d δ · Y Z) (two δ · Y Z) ?_
  intro X X' f
  have h := both d δ f (aid Y) (aid Z)
  rw [n.map_aid] at h
  exact h

private lemma y (X Z) : AddClosed (fun Y => DisplayLift d δ X Y Z) :=
  Raises.addClosed F ((m.left X).seq (n.right Z)) ((n.right Z).seq (n.left X))
    (one d δ X · Z) (two δ X · Z) (fun g => both d δ (aid X) g (aid Z))

private lemma z (X Y) : AddClosed (DisplayLift d δ X Y) := by
  refine Raises.addClosed F (n.left (m X Y)) ((n.left Y).seq (n.left X))
    (one d δ X Y) (two δ X Y) ?_
  intro Z Z' h
  have q := both d δ (aid X) (aid Y) h
  rw [m.map_aid] at q
  exact q

private lemma via {X Y Z} {W : C} {V : D}
    (i : IsoA (m X (m Y (F Z))) W)
    (j : Mor (F V) W)
    (l : IsoA (n (m X Y) Z) V) (r : IsoA (n X (n Y Z)) V)
    (hl : F.map l.hom ≫ₐ j = one d δ X Y Z ≫ₐ i.hom)
    (hr : F.map r.hom ≫ₐ j = two δ X Y Z ≫ₐ i.hom) :
    DisplayLift d δ X Y Z := by
  refine ⟨l.trans r.symm, ?_⟩
  change F.map (l.hom ≫ₐ r.inv) ≫ₐ two δ X Y Z = one d δ X Y Z
  apply i.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, ← hr, ← hl, ← Mor.seq_assoc, ← F.map_seq, Mor.seq_assoc, r.inv_hom,
    Mor.seq_aid]

variable (unit : ∀ Z, ∃ e : IsoA (n o Z) Z, F.map e.hom = (δ.app o Z).hom ≫ₐ (d.L _).hom)
include unit

private lemma left (Y Z) : DisplayLift d δ o Y Z := by
  obtain ⟨e,he⟩ := unit (n Y Z)
  refine via d δ (d.L _) (δ.app Y Z).hom (n.iso (d.L Y) (.refl Z)) e ?_ ?_
  · have q := tile δ (d.L Y).hom (aid Z)
    unfold Tiles at q
    rw [F.map_aid] at q
    rw [one, Mor.seq_assoc, d.a1]
    exact q
  · rw [he, two, Mor.seq_assoc, Mor.seq_assoc, d.Lnat]

private lemma mid (X Z) : DisplayLift d δ X o Z := by
  obtain ⟨e,he⟩ := unit Z
  let u := IsoA.refl X
  refine via d δ (m.iso u (d.L _)) (δ.app X Z).hom (n.iso (d.R X) (.refl Z))
    (n.iso u e) ?_ ?_
  · have q := tile δ (d.R X).hom (aid Z)
    unfold Tiles at q
    rw [F.map_aid] at q
    change _ = one d δ _ _ _ ≫ₐ m.map (aid X) (d.L _).hom
    rw [one, Mor.seq_assoc, d.a2]
    exact q
  · have q := tile δ (aid X) e.hom
    unfold Tiles at q
    rw [he] at q
    change _ = two δ _ _ _ ≫ₐ m.map (aid X) (d.L _).hom
    erw [two, Mor.seq_assoc, ← m.map_seq, Mor.aid_seq]
    exact q

public lemma extend {S T : Type} {g : S → C} {k : T → D}
    (p : Generates (extra o g)) (q : Generates k)
    (l : ∀ i j r, DisplayLift d δ (g i) (g j) (k r)) (X Y Z) :
    DisplayLift d δ X Y Z := by
  revert X
  refine p _ (x ..) ?_
  rintro (_|i)
  · exact left d δ unit Y Z
  revert Y
  refine p _ (y ..) ?_
  rintro (_|j)
  · exact mid d δ unit _ Z
  exact q _ (z ..) (l i j) Z

end DisplayLift

end OAI.NumberTheory.Langlands.Fock
