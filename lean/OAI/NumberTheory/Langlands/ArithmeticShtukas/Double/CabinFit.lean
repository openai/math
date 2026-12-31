module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Cabin
import OAI.NumberTheory.Langlands.Reservoir.Helm

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
open Reservoir Depths
open scoped Ac
open LatticeModifications PIT Bench Thread Filter DG _root_.CategoryTheory

variable {I D : Type} [AddCommGroup D] (A : Cloud) [QLinear A.C]
  {b : (A.river I).Boat} {H : Hedge b.M} {eff : D → Prop}
  {v : Skiff I D} (x : v.Trim H) (k : H.Oar)
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff
local notation "[" X "]ₘ" => A.moored H.st.U X

variable {C : TriCat.{0}} (y : (H.grove.seeds eff).Rep C)

variable {A x k y}
variable {t K : ℝ} {Q : Price C} {T : H.thread → C ⥤ C}
  (c : Cutter A x k y t Q K)
  (g : x.Gimbal k.clear y T)

private def crane (X V) :
    x.beam y [X ⊗ₒ V]ₘ ≅ (T [V]ₘ).obj (x.beam y [X]ₘ) :=
  g.lift [X]ₘ [V]ₘ

private def frame : Frame A t C where
  L := c.L
  T V := T [V]ₘ
  iso X V := c.seat _ ≪≫ crane (k := k) g X V ≪≫ (T [V]ₘ).mapIso (c.seat X).symm

private def berth (X) : (frame c g).obj X ≅ x.beam y [X]ₘ := c.seat X

local notation "F" => frame c g
local notation "B" => berth c g

private def rigging (X V) : (F).obj (X ⊗ₒ V) ≅ ((F).T V).obj ((F).obj X) := (F).iso X V

private def Lift (X V) : x.beam y [X ⊗ₒ V]ₘ ≅ ((F).T V).obj (x.beam y [X]ₘ) :=
  crane (k := k) g X V

@[reassoc]
private lemma rig (X V) :
    (rigging c g X V).hom ≫ ((frame c g).T V).map (berth c g X).hom =
      (berth c g (X ⊗ₒ V)).hom ≫ (Lift c g X V).hom := by
  change ((B _).hom ≫ (Lift c g X V).hom ≫ ((F).T V).map (B X).inv) ≫ _ = _
  simp

@[reassoc]
private lemma line (X Y) (f : A.W.Mat X Y) :
    (F).act f ≫ (B Y).hom = (B X).hom ≫ floodLine A x k y X Y f :=
  c.line X Y f

private def cabin : Cabin A x k y t where
  toFrame := F
  seat := B
  mirror := line c g
  fresh X V _ u := by
    unfold Frame.boost
    change Squall _ _ _ _ _ _ _ ((B (X ⊗ₒ V)).inv ≫ (rigging c g X V).hom ≫ ((F).T V).map ((B X).hom ≫ u))
    rw [Functor.map_comp, rig_assoc, Iso.inv_hom_id_assoc]
    exact helm_squall A x k y g X V u

private lemma port (X Y) (f : A.W.Mat X Y) (V) :
    (F).act (A.R.active.wr f V) ≫ (rigging c g Y V).hom =
      (rigging c g X V).hom ≫ ((F).T V).map ((F).act f) := by
  rw [← cancel_mono (((F).T V).map (B Y).hom), Category.assoc, rig, line_assoc,
    Category.assoc, ← Functor.map_comp, line, Functor.map_comp, rig_assoc]
  exact congrArg ((B (X ⊗ₒ V)).hom ≫ ·) (helm_port A x k y g X Y V f)

private lemma starboard (V W) (f : A.W.Mat V W) (hf : A.R.stored.Supports ⊥ f) :
    ∃ τ : (F).T V ⟶ (F).T W, ∀ X,
      (F).act (A.R.active.wl X f) ≫ (rigging c g X W).hom =
        (rigging c g X V).hom ≫ τ.app _ := by
  have h : ∃ τ : (F).T V ⟶ (F).T W, ∀ X,
      floodLine A x k y _ _ (A.R.active.wl X f) ≫ (Lift c g X W).hom =
        (Lift c g X V).hom ≫ τ.app _ :=
    helm_starboard A x k y g V W f hf
  obtain ⟨τ, ht⟩ := h
  refine ⟨τ, fun X => ?_⟩
  rw [← cancel_mono (((F).T W).map (B X).hom), Category.assoc, rig, line_assoc,
    Category.assoc, ← τ.naturality, rig_assoc, ht]

include c g in
lemma cabin_exists {w : C → ℝ} (h : ∀ X, Q.JPActs w (T [X]ₘ) (A.W.rank X)) :
    ∃ b : Cabin A x k y t, b.toFrame.Sound Q w K := by
  refine ⟨cabin c g, ?_⟩
  change (F).Sound Q w K
  exact ⟨fun {_ _ _ _ _} => c.short, c.narrow, c.mass, h, fun {_ _} => port c g _ _,
    fun {_ _} => starboard c g _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double

end
end
