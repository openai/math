module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutPi

/-!
# Equivariant maps on cuts

We often have maps from a product PP to a MobilePP. Instead of putting
a nominal action on product cuts (possible diamond), state the action
pointwise on evaluations: `∀ i, Y.ev i = g • X.ev i`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
variable {A B : Type} [CommRing A] [LinearOrder A] [CommRing B] [LinearOrder B]

section
variable {S : MobilePP A} {T : MobilePP B} {F : S.Hom T} {g : Sym}

theorem Cut.map_smul_of
    (h : ∀ {a} (p : S.pred a), F (g • p) = g • F p)
    (X : Cut S) : (g • X).map F = g • X.map F := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  simp [h]

theorem Ivl.map_smul_of
    (h : ∀ {a} (p : S.pred a), F (g • p) = g • F p)
    (I : Ivl S) : (g • I).map F = g • I.map F :=
  Ivl.ext (Cut.map_smul_of h _) (Cut.map_smul_of h _)

end

variable {ι : Type} {S : ι → MobilePP A} {T : MobilePP B}
variable {g : Sym} {F : ((PP.pi (fun i => (S i).toPP))).Hom T}
    {X Y : Cut (PP.pi (fun i => (S i).toPP))} {I J : Ivl (PP.pi (fun i => (S i).toPP))}
local notation "P" => PP.pi (fun i => (S i : PP Mat))

theorem Cut.exists_smul_ev (X : Cut P) (g : Sym) :
    ∃ Y : Cut P, ∀ i, Y.ev i = g • X.ev i := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  exact ⟨Cut.place (g • e) (fun i => g • p i), by simp⟩

theorem Ivl.exists_smul_ev (I : Ivl P) (g : Sym) :
    ∃ J : Ivl P, ∀ i, J.ev i = g • I.ev i := by
  obtain ⟨X, hX⟩ := Cut.exists_smul_ev I.lo g
  obtain ⟨Y, hY⟩ := Cut.exists_smul_ev I.hi g
  have h : X ≤ Y := Cut.le_of_ev fun i => by
    rw [hX, hY]
    exact Cut.smul_mono g (I.ev i).le
  exact ⟨⟨X, Y, h⟩, fun i => Ivl.ext (hX i) (hY i)⟩

theorem Cut.map_smul_ev
    (h : ∀ {a} (p : (P).pred a), F (fun i => g • p i) = g • F p)
    (he : ∀ i, Y.ev i = g • X.ev i) :
    Y.map F = g • X.map F := by
  obtain ⟨a, e, p, rfl⟩ := X.exists_place
  have : Y = Cut.place (g • e) (fun i => g • p i) := Cut.ev_ext fun i => by rw [he]; simp
  rw [this, Cut.map_place, Cut.map_place, Cut.smul_place, h p]

theorem Ivl.map_smul_ev
    (h : ∀ {a} (p : (P).pred a), F (fun i => g • p i) = g • F p)
    (he : ∀ i, J.ev i = g • I.ev i) :
    J.map F = g • I.map F :=
  Ivl.ext (Cut.map_smul_ev h fun i => congrArg Ivl.lo (he i))
    (Cut.map_smul_ev h fun i => congrArg Ivl.hi (he i))

theorem Cut.supports_map_ev {s : Set Wire}
    (h : ∀ g : Sym, ∀ {a} (p : (P).pred a), F (fun i => g • p i) = g • F p)
    (hs : ∀ i, Supports s (X.ev i)) :
    Supports s (X.map F) :=
  fun g hg => (Cut.map_smul_ev (h g) fun i => (hs i g hg).symm).symm

theorem Ivl.supports_map_ev {s : Set Wire}
    (h : ∀ g : Sym, ∀ {a} (p : (P).pred a), F (fun i => g • p i) = g • F p)
    (hs : ∀ i, Supports s (I.ev i)) :
    Supports s (I.map F) :=
  fun g hg => (Ivl.map_smul_ev (h g) fun i => (hs i g hg).symm).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
