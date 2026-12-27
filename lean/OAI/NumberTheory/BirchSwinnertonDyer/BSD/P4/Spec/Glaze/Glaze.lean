module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Slate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Isobar.Steam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Geography
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Corridor.Corridor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Calibration

/-!
# Heating the grains

Take a split family filling the inserted arch band via steam.
Produce columns via interval coordinates and slate. This file is
just the lemmas without Reels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Spec.Glaze
open BSDSpec Laurent Ports Thermo P3 P3.Raw Pin Wide Corridor

variable {C : Context} (D : Sheet C)

section Slate

variable {X Y : Log.Raw C.R.A}

lemma roundtrip (f : X ⟶ D.lamp) (g : D.lamp ⟶ Y) :
    (back D f).disc ≫ (stroke D g).disc =
      (C.R.eval.obj EW.Z).map (f ≫ g) := by
  rw [← (slateIso D).inv_hom_id_assoc (stroke D g).disc,
    back_disc_assoc, stroke_disc]
  erw [Iso.inv_hom_id_assoc, Functor.map_comp]

lemma chill (f : D.lamp ⟶ X) (p n) :
    (slateIso D).hom ≫ (stroke D f).disc ≫ (sand C X).reduce p n =
    D.W.map (sprinkle p n) ≫ (D.litAt (salt p n).obj).hom ≫ (Pin.eval C p n).map f := by
  rw [stroke_disc_assoc]
  have e : (sand C X).reduce p n = (C.R.eval.map (sprinkle p n)).app X := rfl
  rw [e]
  erw [NatTrans.naturality]
  exact (D.lit.hom.naturality_assoc _ _).symm

end Slate

variable [∀ A B : Log.Raw C.R.A, TopologicalSpace (A ⟶ B)]
    [BSD.IsTopCat (Log.Raw C.R.A)]
variable {X : Band (Log.Raw C.R.A)} (c : X.Coords) (k l : ℤ)
    {ι : Type} [Fintype ι] (f : ι → (D.lamp ⟶ X.B k l))

open scoped SharedCat.ERankMetric

def column (i : ι) (j : ℤ) :=
  stroke D (f i ≫ take c k l j)

def row (g : ι → (X.B k l ⟶ D.lamp)) (i : ι) (j : ℤ) :=
  back D (put c k l j ≫ g i)

open Classical in
lemma split (g : ι → (X.B k l ⟶ D.lamp))
    (hg : ∑ i, g i ≫ f i = 𝟙 _) :
    ∀ j, j ∈ Set.Ico k l → ∀ t, t ∈ Set.Ico k l →
      (∑ i, (row D c k l g i j).disc ≫ (column D c k l f i t).disc) =
        @dite _ (j = t) (Classical.propDecidable _)
          (fun e => eqToHom (congrArg (fun u => (sand C (X.LA.obj u)).disc) e))
          (fun _ => 0) := by
  intro j hj t _
  refine (Finset.sum_congr rfl (fun i _ => roundtrip D _ _)).trans ?_
  erw [← Functor.map_sum,Corridor.split _ _ _ _ _ hg hj]
  split
  · next e => subst t; simp
  · next ne =>
    erw [Depth.Mat.id_ne (X := X.LA) (Ne.symm ne),Functor.map_zero]

open Sound

variable (p : Nat.Primes) (n : ℕ) (h : X.CanPush (Pin.eval C p n))

abbrev gust := (la (c.push _ h)).inv

local notation "S₁" => FiniteAb.obj (salt p n)
local notation "Y" => X.push _ h

omit [Fintype ι] in
lemma read (i) (w : D.W.obj S₁ ⟶ (Y).L) (z : D.W.obj S₁ ⟶ (Y).J k)
    (hz : w = z ≫ (Y).jetι k)
    (hf : (D.litAt S₁).hom ≫ (Pin.eval C p n).map (f i) = z ≫ (Y).jetπ k l) :
    let u := D.W.map (sprinkle p n) ≫ w ≫ gust c p n h
    (∀ t, t < k → u ≫ outPin (Y).LA t = 0) ∧
    ∀ t, t ∈ Set.Ico k l →
      u ≫ outPin (Y).LA t =
      (slateIso D).hom ≫ (column D c k l f i t).disc ≫ (sand C (X.LA.obj t)).reduce p n := by
  subst w
  dsimp only
  constructor
  · intro t ht
    simp only [gust,Category.assoc]
    rw [before _ _ _ ht, Limits.comp_zero]
  intro t ht
  simp only [gust,Category.assoc]
  rw [prefixSlot _ _ _ _ ht,← Category.assoc z,← hf,column,chill]
  rw [Category.assoc (D.litAt _).hom,Functor.map_comp]
  rfl

end BSD.P4.Spec.Glaze

namespace BSD.P4.Spec.Glaze
open BSDSpec Laurent Ports Thermo P3 P3.Raw Pin Isobar

variable {C : Context} {I : Finset ℝ} (S : Finset Nat.Primes)

lemma heat_color (live : (I : Set ℝ) ⊆ C.model.axes)
    (a : Laurent.Shape I) (X : Primary) (p n i) :
    Rosy (scene S) a (profile X.obj) p n i (rosy a X p n i) := by
  refine ⟨rosy_label (S := S) a live X p n i, fun x => ?_⟩
  let g : P2.GQ := x a.root
  change entry (unit₀ p n) (Blush.pink X p n i (g • P2.PlaceOver.origin arch)) = _
  rw [Blush.pink,entry_comp,Frost.column_one,sector_origin,ArchSector.gal_ofRep,mul_inv_rev,
    inv_inv,ArchSector.inv_reflect]
  rfl

lemma turn_color {a b : Laurent.Shape I} (l : a ≤ b)
    (X : Primary) (v : (scene S).W.V) (p n) :
    (Mode.laur v).Label b.face (turn a b (profile X.obj) p n) := by
  refine ⟨?_, ?_⟩
  · have h : Continuous (fun x : P3.Raw.Paint => x b.root * (x a.root)⁻¹) :=
      by fun_prop
    exact ((X.obj.ice p n).lc_spin.comp_continuous h).comp (·.hom)
  · rintro x y ⟨d,-,h⟩
    change ∀ i ∈ _, x i * d = y i at h
    rw [turn,turn, ← h _ b.root_mem, ← h _ (l.1 a.root_mem)]
    simp

end BSD.P4.Spec.Glaze

end OAI.NumberTheory.BirchSwinnertonDyer
