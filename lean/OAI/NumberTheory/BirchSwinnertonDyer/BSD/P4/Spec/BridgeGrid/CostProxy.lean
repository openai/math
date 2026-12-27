module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.CostProxy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid.Support

/-!
# The cost proxy
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

open P3 Vol Paired
open BSDSpec.Ports Appendix
open P3.Volumes

variable {P : Probe.{0}} [P.Saturated] {B : P.Stone}
variable (q : B.Privacy) {𝕜 : Type} [RCLike 𝕜]

variable (𝕜) in
abbrev layout : Layout (gBoard q 𝕜) where
  sum := Ban.prod
  legs X Y := { Ban.bin X Y with }
  ball _ _ _ := rfl

section

variable (X : Pair (Ban 𝕜 P) (ZMod 2))

lemma d0_eq : (layout q 𝕜).d0 (gGrid q X) = Dyad.differential X 0 := by
  change (Ban.sums X.R 0).mat (Ban.sums X.R 1) _ _ _ _ = X.blocks.d _ _
  exact (X.blocks.block'_rfl ..).symm

lemma d1_eq : (layout q 𝕜).d1 (gGrid q X) = Dyad.differential X 1 := by
  change (Ban.sums X.R 1).mat (Ban.sums X.R 0) _ _ _ _ = X.blocks.d _ _
  exact (X.blocks.block'_rfl ..).symm

end

section
variable {M N X Y : Ban 𝕜 P}

lemma diag_eq (f : M ⟶ X) (g : N ⟶ Y) :
    (layout q 𝕜).diag f g = Ban.prodMap f g :=
  Ban.bin_lift ..

lemma thick_eq (f : M ⟶ X) (T a : ℝ) :
    thick (B := gBoard q 𝕜) f T a =
      readPart (S := B) (Dyad.WBox.thick f (a*T) (-4*T)) := by
  unfold thick
  rw [balls_eq, balls_eq]
  erw [push_eq (S := B), plus_eq]; rfl

lemma box_eq (f : M ⟶ X) (g : N ⟶ Y) (d : X ⟶ Y) (T a b : ℝ) :
    box (B := gBoard q 𝕜) f g d T a b =
      readPart (S := B) (Dyad.WBox.box f g d (a*T) (b*T) (24*T) (-4*T)) := by
  unfold box
  rw [thick_eq, thick_eq]
  erw [push_eq (S := B), plus_eq]
  rfl

lemma price_eq (f : M ⟶ X) (g : N ⟶ Y) (d : X ⟶ Y) (T a b : ℝ) :
    price (B := gBoard q 𝕜) f g d T a b = Dyad.WBox.price f g d T a b := by
  unfold price
  rw [box_eq]
  rfl

end

variable {W : Type} (X : W → Pair (Ban 𝕜 P) (ZMod 2))
variable (A : Net (B := gBoard q 𝕜) (fun i => (X i).R))

abbrev netOf : Dyad.Net X :=
  fun j => fromFence (A j)

lemma inc_eq (i n j) :
    A.inc (layout q 𝕜) i n j = (netOf q X A).arrow i n j :=
  diag_eq ..

lemma alt_eq (i : W) (n : ℕ) (F : Grid (gBoard q 𝕜) (X i).R) (a b : ℝ) :
    A.alt (layout q 𝕜) i n F a b = (netOf q X A).alt i n (back q F).blocks a b := by
  have h0 : (layout q 𝕜).d0 F = Dyad.differential (back q F) 0 := d0_eq q (back q F)
  have h1 : (layout q 𝕜).d1 F = Dyad.differential (back q F) 1 := d1_eq q (back q F)
  rw [Net.alt, h0, h1, inc_eq, inc_eq, price_eq, price_eq]; rfl

lemma score_eq (i : W) (n : ℕ) (F : Grid (gBoard q 𝕜) (X i).R) :
    A.score (layout q 𝕜) i n F = (netOf q X A).score i n (back q F).blocks := by
  rw [Net.score, alt_eq, alt_eq, alt_eq]; rfl

lemma proxy_eq :
    A.proxy (layout q 𝕜) (fun i => gGrid q (X i)) = (netOf q X A).proxy := by
  funext n i
  rw [Net.proxy, score_eq, score_eq]; rfl

lemma supports_iff :
    A.Supports (fun i => gGrid q (X i)) ↔ Dyad.Net.Good (netOf q X A) := by
  simp only [Net.Supports, catches_iff]
  have z {M : W → Ban 𝕜 P} (j) (f : ∀ i, M i ⟶ (X i).R j) :
      (fromFence (A j)).Holds (fun i => f i - 0) ↔ (fromFence (A j)).Holds f := by simp
  constructor
  · intro h
    refine ⟨fun j => fromFence_isometric (A j), fun t j => ?_⟩
    obtain ⟨a,b,c,p⟩ := h j
    cases t
    · exact (z ..).mpr a
    · exact (z ..).mpr b
    · exact (z ..).mpr c
    · exact p
  · intro h j
    exact ⟨(z ..).mp (h.holds .a j), (z ..).mp (h.holds .b j),
      (z ..).mp (h.holds .c j), h.holds .p j⟩

lemma net_exists (h : Dyad.TamedPair X) :
    ∃ A : Net (B := gBoard q 𝕜) (fun i => (X i).R), A.Supports (fun i => gGrid q (X i)) := by
  obtain ⟨A', hA⟩ := h.net
  exact ⟨fun j => asFence q (A' j) (hA.isometric j), (supports_iff ..).mpr hA⟩

lemma uniform_proxy (h : Dyad.TamedPair X) (f : Dyad.TightFill X)
    (a : A.Supports (fun i => gGrid q (X i))) :
    TendstoUniformly (A.proxy (layout q 𝕜) (fun i => gGrid q (X i))) (fun i => Dyad.τ (X i)) atTop := by
  rw [proxy_eq]
  exact ((supports_iff ..).mp a).tendstoUniformly h f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.BridgeGrid
