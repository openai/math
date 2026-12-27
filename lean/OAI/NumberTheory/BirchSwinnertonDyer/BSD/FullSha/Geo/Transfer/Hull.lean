module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks.Rat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Act
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleTensor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
open P2

open P2.H _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory BSD.SharedCat
open scoped SimpleScore

variable {A : Arith} [Shifts A] {V N : A.C} {k : Knob} {s : Stage k} {K : Level}
    {Y α : Type} [AddCommGroup Y] {b : BinGame s K Y}

set_option maxHeartbeats 50000
namespace Transfer
attribute [-simp] End.one_def End.mul_def

open SimpleScore
open scoped RHom

variable {X M : A.C} {m : Mask V N α b} {ι : Type} [Fintype ι]

/-!
# Controlled transfers

Formal algebra for rational transfers assembled from gates and blocks. We
work economically with `X` already incorporating marker and dial. It comes
with an integral action and a rational score, identified with the obvious
tensor setup via a rational change of coordinates. This simultaneously
supports calculations on the original marker and after changing the marker
lattice.

`Hull.ship` conjugates a spectator motion into the enlarged space, using
a console of gates.
-/

structure Hull (m : Mask V N α b) (X : A.C) where
  chart : RIso X (V ⊗ N)
  gate : (α → Y) → (X ≅ X)
  send (f) : chart.conjIso (RIso.map (gate f)) = RIso.map (m.gate f)

/-- Unchanged marker. -/
def plain (m : Mask V N α b) : Hull m (V ⊗ N) where
  chart := .refl _
  gate := m.gate
  send f := by ext1; rw [RIso.conjIso_hom, RIso.refl_conj]

namespace Hull

variable (r : Hull m X)

include r in
lemma mass_eq (h : mass (V ⊗ N) = 1) : mass X = 1 :=
  r.chart.mass_eq.trans h

/-- Read dial score in changed coordinates. -/
def signal := r.chart.symm ▶ᵣ m.W.cylR V

lemma rational : r.signal.Rational := (m.rational.cylR _).act _

@[simp] lemma signal_plain (m : Mask V N α b) :
    (plain m).signal = m.W.cylR V :=
  RIso.act_refl _

lemma base : 0 ≤ r.signal := by
  rw [signal, RIso.zero_le_act, ← cylR_zero V]
  exact cylR_mono m.base

lemma cap : r.signal ≤ SimpleScore.const (3 * s.L) := by
  rw [signal, RIso.act_le_const, ← cylR_const V]
  exact cylR_mono m.cap

variable (M) in
def radio (f) := (RIso.map (r.gate f)).right M

lemma map_gate_add (f g) :
    RIso.map (r.gate (f+g)) = RIso.map (r.gate f) * RIso.map (r.gate g) := by
  apply r.chart.conjIso.injective
  rw [map_mul, r.send, r.send, r.send, add_comm, m.gate_add, RIso.map_trans, RIso.mul_def]

lemma radio_add (M : A.C) (f g) :
    r.radio M (f+g) = r.radio M f * r.radio M g := by
  unfold radio
  rw [r.map_gate_add, RIso.right_mul]

@[simp] lemma radio_zero (M : A.C) : r.radio M 0 = 1 := by
  apply mul_left_cancel (a := r.radio M 0)
  rw [← radio_add, zero_add, mul_one]

lemma radio_neg (M : A.C) (f) : r.radio M (-f) = (r.radio M f)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← radio_add, neg_add_cancel, radio_zero])

lemma commute_gate (f g) :
    Commute (RHom.map (r.gate f).hom) (RHom.map (r.gate g).hom) := by
  apply (RIso.commute_iff (.map (r.gate f)) (.map (r.gate g))).mp
  rw [Commute, SemiconjBy, ← r.map_gate_add, ← r.map_gate_add, add_comm]

lemma send_radio (M : A.C) (f) :
    (r.chart.right M).conjIso (r.radio M f) = (plain m).radio M f := by
  ext1
  rw [radio, radio, RIso.conjIso_hom, RIso.right_hom, RIso.right_hom,
    RIso.right, RIso.tensor_conj_right, ← RIso.conjIso_hom, r.send]
  rfl

variable (B : Blocks ι (End M)) (a : ι → α → Y)

def helm : RIso (X ⊗ M) (X ⊗ M) :=
  RIso.map (B.console fun i => r.gate (a i))

/-- Controlled image of spectator motions. -/
def ship : RIso M M →* RIso (X ⊗ M) (X ⊗ M) where
  toFun U := (r.helm B a).symm.conjIso (U.left X)
  map_one' := by rw [RIso.one_def, RIso.left_refl, ← RIso.one_def, map_one]
  map_mul' := by intros; rw [RIso.left_mul, map_mul]

lemma ship_apply (U) :
    r.ship B a U = (r.helm B a)⁻¹ * U.left X * r.helm B a := rfl

lemma send_helm :
    (r.chart.right M).conjIso (r.helm B a) = (plain m).helm B a := by
  ext1
  rw [RIso.conjIso_hom]
  exact B.conj_map_console (fun _ => RIso.refl_conj _)
    (fun i => congrArg RIso.hom (r.send (a i)))

lemma send_ship (U) :
    (r.chart.right M).conjIso (r.ship B a U) = (plain m).ship B a U := by
  have h : (r.chart.right M).conjIso (U.left X) = U.left (V ⊗ N) := by
    ext1
    rw [RIso.conjIso_hom, RIso.left_hom, RIso.right,
      RIso.tensor_conj_left, RIso.refl_conj, RIso.left_hom]
  rw [ship_apply, ship_apply, map_mul, map_mul, map_inv, r.send_helm, h]

/-- Commutation with an independent operation. -/
lemma ship_commute {U} {D : RHom (X ⊗ M) (X ⊗ M)}
    (hS : Commute D (r.helm B a).hom)
    (hU : Commute D (U.hom.left X)) :
    Commute D (r.ship B a U).hom :=
  ((RIso.commute_inv_of_commute_hom hS).mul_right hU).mul_right hS

lemma ship_commute_left {U : RIso M M} {D : RHom M M}
    (hS : ∀ i, Commute D (B.rat.p i)) (hU : Commute D U.hom) :
    Commute (D.left X) (r.ship B a U).hom :=
  r.ship_commute B a
    (B.commute_left_map_console _ hS)
    (hU.map (RHom.leftEnd X M))

lemma ship_commute_radio (f) (U) : Commute (r.radio M f) (r.ship B a U) :=
  (RIso.commute_iff _ _).mpr (r.ship_commute B a
    (B.commute_right_map_console (fun _ => r.commute_gate _ _))
    (RHom.commute_right_left ..))

lemma ship_commute_ship {κ : Type} [Fintype κ] (B' : Blocks κ (End M))
    (a' : κ → α → Y) {U U' : RIso M M}
    (h : ∀ i j, Commute (B.rat.p i) (B'.rat.p j))
    (hL : ∀ i, Commute (B.rat.p i) U'.hom)
    (hR : ∀ j, Commute U.hom (B'.rat.p j))
    (hM : Commute U.hom U'.hom) :
    Commute (r.ship B a U) (r.ship B' a' U') :=
  (RIso.commute_iff _ _).mpr (r.ship_commute B' a'
    (B'.commute_map_console
      (fun j => (r.ship_commute_left B a (fun i => (h i j).symm) (hR j).symm).symm)
      (fun j => (RIso.commute_iff _ _).mp (r.ship_commute_radio B a (a' j) U).symm))
    (r.ship_commute_left B a (fun i => (hL i).symm) hM.symm).symm)

lemma valid_helm (z : Meter A) : (r.helm B a).Valid z := .map ..

section
variable [Bundle X] [Bundle M]

lemma valid_ship {z : Meter A} {U : RIso M M} (h : U.Valid z) :
    (r.ship B a U).Valid z :=
  (r.valid_helm B a z).symm.conjIso (h.left X)


lemma pole_ship (z : Meter A) (U) :
    (r.ship B a U).hom.pole z = mass X * U.hom.pole z :=
  ((r.valid_helm B a z).symm.pole_conj (U.hom.left X)).trans (RHom.pole_left ..)

end

end Hull

variable {D : A.C} (c : Cut (D ⊗ X))

/-- Cylinder with reassociation. -/
def plume (M : A.C) : Cut (D ⊗ X ⊗ M) :=
  pushCut (α_ D X M).hom (c ⊗ₖ ⊤)

/-- Stability of a cut with arbitrary memory. -/
def Safe (T : RIso (X ⊗ M) (X ⊗ M)) : Prop :=
  (T.left D).push (plume c M) = plume c M

section
omit [Shifts A]
private lemma safe_tensor (f : RHom X X) (g : RHom M M)
    (h : (f.left D).push c = c) :
    ((f.tensor g).left D).push (plume c M) ≤ plume c M := by
  let i := RHom.map (α_ D X M).hom
  have e : (f.left D).tensor g ≫ᵣ i = i ≫ᵣ (f.tensor g).left D := RHom.associator 1 f g
  change RHom.push _ (i.push (c ⊗ₖ ⊤)) ≤ i.push (c ⊗ₖ ⊤)
  rw [← RHom.push_comp, ← e, RHom.push_comp, RHom.push_tensor, h]
  exact Subobject.push_mono _ (tensorCut_mono le_rfl le_top)

namespace Safe

lemma left (U : RIso M M) : Safe c (U.left X) := by
  unfold Safe
  refine eq_of_le_of_size_eq ?_ (RIso.size_push ..)
  apply safe_tensor
  rw [RIso.refl_hom, RHom.left_one, RHom.push_one]

lemma one : Safe c (1 : RIso (X ⊗ M) (X ⊗ M)) := by
  unfold Safe
  rw [RIso.one_def, RIso.left_refl, RIso.push_refl]

variable {c} {T U : RIso (X ⊗ M) (X ⊗ M)}

lemma mul (hT : Safe c T) (hU : Safe c U) : Safe c (T*U) := by
  unfold Safe at *
  rw [RIso.left_mul, RIso.push_mul, hU, hT]

lemma inv (hT : Safe c T) : Safe c T⁻¹ := by
  unfold Safe at *
  apply (T.left D).push_injective
  rw [hT, ← RIso.push_mul, ← RIso.left_mul, mul_inv_cancel, one]

end Safe
end

namespace Hull

variable (r : Hull m X) (B : Blocks ι (End M)) (a : ι → α → Y)

lemma safe_ship (stable : ∀ f, (RHom.left D (RHom.map (r.gate f).hom)).push c = c) (U) :
    Safe c (r.ship B a U) := by
  have h : Safe c (r.helm B a) := by
    refine eq_of_le_of_size_eq ?_ (RIso.size_push ..)
    rw [RIso.push, RIso.left_hom, helm, Blocks.map_console, RHom.left_sum, RHom.push, RHom.gen_sum]
    exact Blocks.mapsTo_sum (fun i _ => safe_tensor c _ _ (stable (a i)))
  rw [ship_apply]
  exact (h.inv.mul (.left ..)).mul h

end Hull

section
omit [Shifts A]

lemma plume_gate (c : Cut (D ⊗ V)) (g : Gate V N) (h : (g.before D).Preserves c) :
    (RHom.left D (RHom.map g.hom)).push (plume c N) = plume c N := by
  rw [← RHom.map_whiskerLeft]
  change H.pushCut (D ◁ g.hom) _ = _
  rw [plume, ← H.pushCut_comp,
    show (α_ D V N).hom ≫ D ◁ g.hom = (g.before D).hom ≫ (α_ D V N).hom by simp [Gate.before],
    H.pushCut_comp, h.eq]

lemma plume_assoc (c : Cut (D ⊗ V)) (N M : A.C) :
    ((RIso.map (α_ V N M)).left D).push (plume (plume c N) M) = plume c (N ⊗ M) := by
  rw [RIso.push, RIso.left_hom, RIso.map_hom, ← RHom.map_whiskerLeft]
  change H.pushCut (D ◁ (α_ V N M).hom) _ = _
  rw [plume, plume, ← pushCut_whiskerRight, ← H.pushCut_comp, ← H.pushCut_comp]
  rw [show (α_ D V N).hom ▷ M ≫ (α_ D (V ⊗ N) M).hom ≫ D ◁ (α_ V N M).hom =
    (α_ (D ⊗ V) N M).hom ≫ (α_ D V (N ⊗ M)).hom by monoidal]
  rw [H.pushCut_comp, pushCut_associator, tensorCut_top_top, plume]

abbrev assoc := (RIso.map (α_ V N M)).conjIso

lemma Safe.pass_assoc {c : Cut (D ⊗ V)}
    {T : RIso ((V ⊗ N) ⊗ M) ((V ⊗ N) ⊗ M)}
    (h : Safe (plume c N) T) : Safe c (assoc T) := by
  unfold Safe at *
  rw [assoc, RIso.conjIso_apply, RIso.left_trans, RIso.left_trans,
    ← plume_assoc, RIso.push_trans, RIso.push_trans,
    ← RIso.push_trans ((RIso.map (α_ V N M)).left D)
      ((RIso.map (α_ V N M)).symm.left D),
    ← RIso.left_trans, RIso.trans_symm, RIso.left_refl, RIso.push_refl, h]

lemma assoc_cyl (V M : A.C) (F : SimpleScore (Cut N)) :
    α_ V N M ▶ₐ (F.cylR V).cylL M = (F.cylL M).cylR V := by
  simpa using tensor_assoc (0 : SimpleScore (Cut V)) F (0 : SimpleScore (Cut M))

lemma assoc_gate (g : Gate V N) :
    assoc ((RIso.map g).right M) = RIso.map (g.after M) := by
  unfold assoc Gate.after
  rw [RIso.map_trans, RIso.map_trans, RIso.map_symm, RIso.conjIso_apply]
  rw [RIso.map_whiskerRightIso]

end

section

variable (S : Subobject V) (hS : liftCut S = ⊤)
    (g : (α → Y) → Gate (S : A.C) N)
    (hg : ∀ f, Gate.Hom S.arrow (g f) (m.gate f))

include hS hg in
def refit : Hull m ((S : A.C) ⊗ N) where
  chart := (RIso.lattice S hS).right N
  gate := g
  send f := by
    ext1
    rw [RIso.conjIso_hom, RIso.conj_eq_iff, RIso.map_hom, RIso.map_hom, RIso.right_hom,
        RIso.lattice_hom, ← RHom.map_whiskerRight, ← RHom.map_comp, ← RHom.map_comp]
    exact congrArg RHom.map (hg f)

@[simp] lemma signal_refit :
    (refit S hS g hg).signal = m.W.cylR (S : A.C) := by
  change ((RIso.lattice S hS).right N).symm ▶ᵣ _ = _
  rw [← RIso.act_inj ((RIso.lattice S hS).right N),
    RIso.act_act_symm, RIso.right, RIso.act_tensor_cylR, RIso.act_refl]

end

omit [Shifts A] in
lemma assoc_out (e : RIso V X)
    (T : RIso ((V ⊗ N) ⊗ M) ((V ⊗ N) ⊗ M))
    (T' : RIso ((X ⊗ N) ⊗ M) ((X ⊗ N) ⊗ M))
    (h : ((e.right N).right M).conjIso T = T') :
    (e.symm.right (N ⊗ M)).conjIso (assoc T') = assoc T := by
  have hr : e.symm.right (N ⊗ M) = (e.right (N ⊗ M)).symm := rfl
  rw [hr, ← RIso.conjIso_symm, MulEquiv.symm_apply_eq, ← h]
  have square : ((e.right N).right M).trans (RIso.map (α_ X N M)) =
      (RIso.map (α_ V N M)).trans (e.right (N ⊗ M)) := by
    ext1
    simpa only [RHom.tensor_one_one] using! RHom.associator e.hom
      (1 : RHom N N) (1 : RHom M M)
  ext1
  simp only [assoc, RIso.conjIso_hom, ← RIso.trans_conj, square]

end Transfer
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
