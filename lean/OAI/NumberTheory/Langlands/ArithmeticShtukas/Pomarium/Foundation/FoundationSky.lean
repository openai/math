module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyCalmAPI
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Boxes
import OAI.NumberTheory.Langlands.Cuts.IntegralEuler
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation.FoundationGrid

/-!
# Polar property and boxes from probe displays

Here we do not mention the station construction: we work with an
abstract tree node. We base sky coordinates at L, so a test at
nonnegative x is the node's test at L+x.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation

open ArithmeticGeometry.Langlands

open LatticeModifications Tree Flight _root_.CategoryTheory

variable {V : Ac.{0}}

section

variable (L : ℚ) (N : Node ((↑) : ℚ → ℝ) V)
  (e : ∀ r, TriCat.Exact (N.Γ r))

def sky : Sky Unit N.Act V :=
  ⟨fun x => (e (L + x ())).af.seq N.H⟩

variable {L N} [Abel V] [Measured V]
  (z : N.Q.Zeroth N.H)
include z

private theorem lit {b : Unit → ℚ} (le : -1 ≤ b ())
    {A} (h : Bright L N A) : (sky L N e).Lit b A := by
  intro x hx j hj
  have a := h (L + x ()) (by linarith only [le.trans (hx ())])
  let Y := (N.Γ (L + x ())).obj (N.Act.shift A j)
  let i : Y ≅ _ := ((e _).shift A j).some
  apply len_faithful
  change len V (N.H (N.Coef.pack Y)) = 0
  rw [z.length]
  apply N.Q.mass_of_isZero
  rcases lt_or_gt_of_ne hj with jneg | jpos
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    exact N.Q.piece_zero_low _ (N.Q.low_iso
      (N.Q.low_mono ((N.Q.low_shift_int j).mpr a.2) (by simpa)) i.symm)
  · have : 0 < (j : ℝ) := by exact_mod_cast jpos
    exact N.Q.piece_zero_high _ (N.Q.high_iso
      (N.Q.high_mono ((N.Q.high_shift_int j).mpr (a.1 (neg_neg_of_pos this)))
        (by simp)) i.symm)

theorem polar_of_sky [LengthComplete V]
    (path : (sky L N e).Path (𝟭 _))
    (calm : ∀ {X Y}, (sky L N e).Lit 0 X → (sky L N e).Lit 0 Y →
      ∀ k : ℤ, k < 0 → ∀ f : X ⟶ N.Act.shift Y k, f = 0) :
    Polar L N := by
  have a {X} : Bright L N X → (sky L N e).Lit 0 X := lit e z (by norm_num)
  have b {X} (h : Bright L N X) : (sky L N e).Bright X :=
    ⟨fun _ => -1, fun _ => by norm_num, lit e z le_rfl h⟩
  have le (x : Unit → ℚ) (hx : 0 ≤ x) : L ≤ L + x () := le_add_of_nonneg_right (hx ())
  exact
    { calm := fun h k => calm (a h) (a k)
      faithful := fun h k f g eq => path.faithfulTop (b h) (a k) f g (eq _ (le 0 le_rfl))
      grid := fun h k l _ f g good fact => row_grid path (b h) (a k) (a l) f g
        (fun x hx => (good _ (le x hx)).generates)
        (fun x hx => fact _ (le x hx)) }

end

open DG Probe UpperHalfPlane

/-- Probe display witnesses. We use L=0 for the estimates
and general L for row factorization. Thus we pin down
the precise active prices only at L=0. -/
def Optics [PricingAPI] {D A : DGCat.{0}} [Stable D] [Stable A]
    (P : ℍ → Price D.triCat) (Q : Price A.triCat) (c : Q.Complete)
    (Γ : ℚ → D.triCat ⥤ A.triCat) : Prop :=
  ∀ L : ℚ, ∃ d : Unit → ℕ, ∃ j : D.triCat ⥤ (cat ℚ d A).triCat,
    (∀ x, Nonempty (Γ (L + x ()) ≅ j ⋙ tests ℚ d A x)) ∧
    ∀ z : ℍ, ∃ R : Price D.triCat,
      R.DirectComplete ∧ (L = 0 → R = P z) ∧
      R.Display (price d ⟨Q, c⟩ (fun _ => z)) j

variable [PricingAPI] {D A : DGCat.{0}} [Stable D] [Stable A]
    {P : ℍ → Price D.triCat} {Q : Price A.triCat} {c : Q.Complete}
    {Γ : ℚ → D.triCat ⥤ A.triCat}
    (h : Optics P Q c Γ) (e : ∀ r, TriCat.Exact (Γ r))

include h e

theorem Optics.polar [Abel V] [Measured V] [LengthComplete V] [SkyAPI] [SkyCalmAPI]
    {H : AF A.triCat.ac V} (z : Q.Zeroth H) (L : ℚ) :
    Polar L (V := V) ⟨⟨_, P, _, Q, Γ⟩, H⟩ := by
  let N : Node ((↑) : ℚ → ℝ) V := ⟨⟨_, P, _, Q, Γ⟩, H⟩
  obtain ⟨d, j, iso, disp⟩ := h L
  have hj : TriCat.Exact j := (disp UpperHalfPlane.I).choose_spec.2.2.exact
  have samples x : Nonempty (AI ((sky L N e).test x) ((Sky.ofProbe hj H).test x)) := by
    obtain ⟨n⟩ := iso x
    refine ⟨⟨(fun X =>
      let i := n.app (D.triCat.unpack X)
      H.iso ⟨A.triCat.packMor i.hom, A.triCat.packMor i.inv, i.hom_inv_id, i.inv_hom_id⟩),
      fun f => ?_⟩⟩
    exact ((H.onTri_comp ..).symm.trans
      (congrArg H.onTri (n.hom.naturality f.untri))).trans (H.onTri_comp ..)
  have price (τ : ℚ) (t : 0 < τ) :
      ∃ R S : Price D.triCat, R.DirectComplete ∧ S.DirectComplete ∧
      R.Display S (𝟭 _) ∧ S.Display (price d ⟨Q, c⟩ (fun _ => -1 + τ * Complex.I)) j := by
    obtain ⟨R, rc, -, rd⟩ := disp ⟨-1 + τ * Complex.I, by simpa⟩
    exact ⟨R, R, rc, rc, .refl R, rd⟩
  exact polar_of_sky (N := N) e z
    (SkyAPI.path c z hj samples price)
    (SkyCalmAPI.calm c z hj samples price)

theorem Optics.boxes [FundingAPI] :
    ∃ g b, (show Slot.RatSlot from ⟨_, P, _, Q, Γ⟩).Boxes g b := by
  obtain ⟨d, j, iso, disp⟩ := h 0
  simp only [zero_add] at iso
  refine ⟨_, Background.boxes_of_probe _ e () (model d ⟨Q, c⟩).toView
    (fun _ => funded d ⟨Q, c⟩) (F := j) ?_ ?_ ?_⟩
  · intro z
    obtain ⟨_, _, eq, rd⟩ := disp z
    rw [eq rfl] at rd
    exact rd
  · exact fun x => ⟨x (), rfl, fun X => ⟨(iso x).some.symm.app X⟩⟩
  · intro r
    refine ⟨fun _ => r, 1, rfl, one_pos, fun X => ?_⟩
    let i := (iso (fun _ => r)).some.app X
    exact ⟨fun ge _ lt => Q.high_iso (ge lt) i.symm, fun low => Q.low_iso low i.symm,
      (Q.mass_iso i).trans_le (one_mul _).ge⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
