module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Sky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Center

/-!
# Support by commutation

Endomorphisms of the reference wire have support on S when commuting
with everything extending to the measured sheaves on blocks within S.
We justify disjoint commutation via the palette. Since such extensions
give sky comparisons, this will be convenient for checking support.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama

open _root_.CategoryTheory CategoryTheory P2 SharedCat Refinement

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
variable {I : Type} [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

def beam (η : End (A.X B)) : End (A.film B) where
  app s := ⟨s.folio.map η⟩
  naturality _ _ f :=
    let h := Folio.sends (A.X B) (State.folio_mono f.le)
    ObjectProperty.hom_ext _ (h.res_nat h η)

theorem drop_beam (η : End (A.X B)) (s) :
    A.drop B s ≫ ((A.beam B η).app s).hom =
      (Γmap η).app s.tw ≫ A.drop B s :=
  ((sections ..).map_comp ..).symm.trans
    ((congrArg _ (QSlot.π_map_app ..)).trans ((sections ..).map_comp ..))

def Shows (θ : End (W R c n)) : Prop :=
  ∃ η : End (A.X B), θ.hom ≫ (A.ticket B).hom =
    (A.ticket B).hom ≫ (Γmap η).app _

variable {A B} {θ : End (W R c n)}

theorem Shows.exists (h : A.Shows B θ) :
    ∃ η : End (A.X B), θ ≫ (A.pass B).hom =
      (A.pass B).hom ≫ (A.beam B η).app _ := by
  obtain ⟨η, e⟩ := h
  refine ⟨η, ObjectProperty.hom_ext _ ?_⟩
  change θ.hom ≫ (A.ticket B).hom ≫ A.drop B (.base ..) =
    ((A.ticket B).hom ≫ A.drop B (.base ..)) ≫ _
  rw [← Category.assoc, e, Category.assoc, Category.assoc]
  exact congrArg _ (A.drop_beam B η (.base ..)).symm

theorem Shows.sky (h : A.Shows B θ) (u) :
    Nonempty (Sky u (fun _ => A) (fun _ => A) B 0
      ((reel R u).rawArrow (uW ..) (uW ..) (fun _ => θ))) := by
  obtain ⟨_, e⟩ := h.exists
  exact ⟨Sky.still u _ e⟩

variable (A)

abbrev filters (S : Set (Axis z)) : Set (End (W R c n)) :=
  {θ | ∀ {I : Type} [Fintype I] [LinearOrder I] (B : Block z I), B.s ⊆ S → A.Shows B θ}

local notation "palette'" => Refinement.palettePlus (Realization.refining R z c p) n

theorem filters_of_centralizes {S : Set (Axis z)}
    (h : θ.hom ∈ Subring.centralizer (palette' S : Set (End _))) :
    θ ∈ A.filters S := by
  intro I _ _ B hB
  have k : θ.hom ∈ Subring.centralizer (palette' B.s : Set (End _)) :=
    fun x hx => h x ((palette').mono hB hx)
  exact ⟨lamp _ k _, lamp_meter _ k _⟩

def support : Log.Support (Axis z) (End (W R c n)) where
  atSet S := Subring.centralizer (A.filters S)
  mono _ _ h := Subring.centralizer_le _ _ (fun _ hf _ _ _ B hB => hf B (hB.trans h))
  commute {S T} e x hx y hy := by
    apply hy x
    apply A.filters_of_centralizes
    intro u hu
    let v : End (W R c n) := ⟨u⟩
    have hm : v ∈ A.filters S :=
      A.filters_of_centralizes (fun t ht => (palette').commute e t ht u hu)
    exact congrArg (fun t : End (W R c n) => t.hom) (hx v hm)

theorem support_eq (S : Set (Axis z)) :
    A.support S = Subring.centralizer (A.filters S) := rfl

theorem mem_support (S : Set (Axis z)) (x : End (W R c n)) :
    x ∈ A.support S ↔ ∀ θ ∈ A.filters S, Commute θ x := Iff.rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama
