module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canister.Coffee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Braced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Quenched
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Radial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso

/-!
# Rational comparison and probe recovery in shifted grading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Canister.Coffee
open Probe P3 Paired Vol Local Parity Filling Preadditive _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {P : Probe.{0}}
  {p : Nat.Primes} {r : Radius p} {j : ℕ}
  {H : Pair P.RAb ℤ} {A : PairedSlot p H}
  {R : CochainComplex P.RAb ℤ} {s : Well r j A R} {L : ∀ i, Subobject (R.X i)}
  (c : Coffee s L)
  {W : P.RAb}

local notation "Q" => Frac.functor (some (p : ℕ)) (C := P.RAb)
local notation "♭" => CategoryTheory.Functor.map Q

abbrev puncture (s : Well r j A R) : flask s.cross ⟶ down.obj H.complex :=
  mappingFiber.π _ ≫ down.map s.net_sub.ι

def join : c.S ⟶ c.G :=
  inv (down.cancel _) ≫ mappingFiber.ι _

lemma join_one : c.join.f 1 = (flask.split c.rho 1).inr := by
  rw [join, comp_f, down.cancel_inv_f _ 1 0 rfl, assoc, mappingFiber.inr_ι_f]
  have h : inv (down.coeff c.S 1 0 rfl) = 𝟙 (c.S.X 1) := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [down.coeff_one]; exact id_comp _
  rw [h]; rfl

lemma ses : IsSES c.join (mappingFiber.π _) :=
  (mappingFiber.ses _).of_iso (asIso (down.cancel _)) (.refl _) (.refl _)
    (by simp [join]) (by simp)

/-- Rational comparison on cohomology, induced by the natural comparison.
We record its commutation with enlargement (to keep track of basis). -/
lemma along (i : ℤ) :
    ∃ e : (Q).obj ((flask s.cross).homology i) ≅ (Q).obj (c.G.homology i),
    ♭ (homologyMap c.anchor i) ≫ e.hom =
      ♭ (homologyMap (c.grow ≫ c.burst) i) := by
  obtain ⟨f, he, hf⟩ := c.comparison
  rw [← Functor.map_comp] at he
  let X := flask s.cross
  refine ⟨(X.mapHomologyIso Q i).symm ≪≫ asIso (homologyMap f i) ≪≫
    c.G.mapHomologyIso Q i, ?_⟩
  erw [Iso.trans_hom, Iso.symm_hom, mapHomologyIso_inv_naturality_assoc, Iso.trans_hom,
    asIso_hom, ← assoc (homologyMap ..), ← homologyMap_comp, he,
    mapHomologyIso_hom_naturality, Iso.inv_hom_id_assoc]

def beam (i : ℤ) := (c.along i).choose

lemma anchor_beam (i : ℤ) :
    ♭ (homologyMap c.anchor i) ≫ (c.beam i).hom =
      ♭ (homologyMap (c.grow ≫ c.burst) i) :=
  (c.along i).choose_spec

/-- Integral cycle coordinates, transported to the filling. -/
def aim (u : W ⟶ c.S.cycles 1) :
    (Q).obj W ⟶ (Q).obj ((flask s.cross).homology 1) :=
  ♭ (u ≫ c.S.homologyπ 1) ≫ ♭ (homologyMap c.join 1) ≫ (c.beam 1).inv

lemma target {T : P.RAb}
    (u : W ⟶ c.S.cycles 1) (col : T ⟶ W)
    (n : ℕ) (δ : T ⟶ (down.obj H.complex).homology 1)
    (g : Glance s δ
      (p.val ^ n • (col ≫ u ≫ c.S.iCycles 1 ≫ (c.bark 1).arrow))) :
    (∃ m : ℕ, ∃ x, ♭ x = p.val ^ m • (♭ col ≫ c.aim u)) ∧
    p.val ^ n • (♭ col ≫ c.aim u ≫ ♭ (homologyMap (puncture s) 1)) = ♭ δ := by
  obtain ⟨b, y, w, t, hy, hδ, hw, ht⟩ := c.recover g
  let a := p.val ^ (b+n) • col
  have ew : w = a ≫ u ≫ c.S.iCycles 1 := by
    rw [← cancel_mono (c.bark 1).arrow, hw, assoc, assoc,
      ← mul_smul, ← pow_add, ← nsmul_comp]
  let z := clsHom c.EU 1 y hy
  let x := z ≫ homologyMap c.anchor 1
  have r : c.EU.IsRep (𝟭 _) 1 y z := c.EU.isRep_clsHom _ _ _ hy
  have ex : x ≫ homologyMap (puncture s) 1 = p.val ^ b • δ := by
    apply ((r.map c.anchor).map (puncture s)).unique
    erw [puncture, comp_f, assoc]
    rw [flask.fst_split] at hδ
    exact hδ
  have ez : z ≫ homologyMap (c.grow ≫ c.burst) 1 =
      a ≫ (u ≫ c.S.homologyπ 1) ≫ homologyMap c.join 1 := by
    have r' : IsRep c.S (𝟭 _) 1 w (a ≫ u ≫ c.S.homologyπ 1) :=
      ew.symm ▸ (((isRep_cycles c.S (𝟭 _) 1).comp u).comp a)
    rw [← assoc a]
    apply (r.map _).unique
    erw [ht, add_comm, ← c.join_one]
    exact (r'.map c.join).add_boundary 0 t
  have qx : ♭ x = p.val ^ (b+n) • (♭ col ≫ c.aim u) := by
    erw [aim, ← nsmul_comp, ← Functor.map_nsmul, ← cancel_mono (c.beam 1).hom,
      assoc, assoc, assoc, Iso.inv_hom_id, comp_id, Functor.map_comp, assoc, c.anchor_beam,
      ← Functor.map_comp, ez, Functor.map_comp, Functor.map_comp]
  refine ⟨⟨_, _, qx⟩, ?_⟩
  have := invert_scale p T b
  rw [← cancel_epi (♭ (p.val ^ b • 𝟙 T)), Functor.map_nsmul, (Q).map_id,
    nsmul_comp, id_comp, ← mul_smul, ← pow_add, ← assoc, ← nsmul_comp, ← qx,
    ← Functor.map_comp, ex, Functor.map_nsmul, nsmul_comp, id_comp]

/-! ## Admissibility from reduction and bounded legs -/

open Strict

private lemma power_les {X Y Z : CochainComplex P.RAb ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsSES f g) (q : ∀ i, Quenched p (Z.homology i)) (i) :
    PowerIso p (homologyMap f i) := by
  obtain ⟨i, rfl⟩ : ∃ j, j+1=i := ⟨i-1, sub_add_cancel ..⟩
  exact .exact (h.exact₁ i) (h.exact₂ _) (q _) (q _)

private lemma power_rat {X Y : P.RAb} {f : X ⟶ Y}
    (h : PowerIso p f) : IsIso (♭ f) := by
  obtain ⟨n, g, x, y⟩ := h
  have l : IsIso (♭ f ≫ ♭ g) := by rw [← Functor.map_comp, x]; exact invert_scale ..
  have r : IsIso (♭ g ≫ ♭ f) := by rw [← Functor.map_comp, y]; exact invert_scale ..
  have := mono_of_mono (♭ f) (♭ g)
  have := epi_of_epi (♭ g) (♭ f)
  exact isIso_of_mono_of_epi _

variable (disk : ∀ i, Quenched p ((down.obj c.YD).homology i))
include disk

lemma solo (u : W ⟶ c.S.cycles 1)
    (h : Solo p c.S (♭ (u ≫ c.S.homologyπ 1))) :
    Solo p (flask s.cross) (c.aim u) := by
  have jiso (i) := power_rat (power_les c.ses disk i)
  refine ⟨?_, fun i hi => ?_⟩
  · have := h.1
    unfold aim
    infer_instance
  · exact ((h.2 i hi).of_epi (♭ (homologyMap c.join i))).of_epi (c.beam i).inv

lemma braced [P.Saturated]
    (quot : ∀ i, Quenched p ((cokernel c.burst).homology i))
    (hs : ∀ i, Moored p (c.S.homology i)) (i) :
    Braced p ((flask s.cross).homology i) := by
  have m (j) : Moored p (c.EU.homology j) := by
    obtain ⟨_, _, -, x⟩ := power_les c.ses disk j
    obtain ⟨_, _, y, -⟩ := power_les (.cokernel c.burst) quot j
    exact (((hs j).retract _ _ x).retract _ _ y).iso (asIso (homologyMap c.grow j)).symm
  have b := Admit.braced c.tf c.complete
    (fun j n => c.reduction_small n (Admit.ses c.tf n) j) m i
  exact b.iso (asIso (homologyMap c.anchor i))

end BSD.P4.Canister.Coffee

end OAI.NumberTheory.BirchSwinnertonDyer
