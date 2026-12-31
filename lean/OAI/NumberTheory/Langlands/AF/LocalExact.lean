module

public import OAI.CategoryTheory.Langlands.FBWin
public import OAI.NumberTheory.Langlands.FB.FBIso
public import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Exact passage between local categories

Require an exact additive functor preserving central parameters, but
allow change by units (natural automorphisms). The latter freedom
accommodates different choices of central trivialization. No
multiplicative compatibility of these units is assumed.

`h : F.LocalExact`; `h.fb` on formal bundles, windowwise application.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AF
open scoped Ac

variable {C D : Ac} [Abel C] [Tau C] [Abel D] [Tau D] {F : AF C D}

/-- Local exact functor. -/
structure LocalExact (F : AF C D) : Prop where
  exact : F.Exact
  assoc (t : ℝ) : ∃ u : AI F F, ∀ X, F.map (tau t X) = (u.app X).hom ≫ₐ tau t (F X)

namespace LocalExact

open CategoryTheory.Langlands

variable (h : F.LocalExact)

theorem of_map_tau (ex : F.Exact) (k : ∀ t X, F.map (tau t X) = tau t (F X)) : F.LocalExact :=
  ⟨ex, fun t ↦ ⟨AI.refl F, fun X ↦ (k t X).trans (Mor.aid_seq _).symm⟩⟩

def unit (t : ℝ) : AI F F := (h.assoc t).choose

theorem map_tau (t : ℝ) (X : C) :
    F.map (tau t X) = ((h.unit t).app X).hom ≫ₐ tau t (F X) :=
  (h.assoc t).choose_spec _

theorem tau_eq (t : ℝ) (X : C) :
    tau t (F X) = F.map (tau t X) ≫ₐ ((h.unit t).app X).inv := by
  rw [map_tau h,Mor.seq_assoc,tau_nat]
  simp

include h

theorem sub_tau_range (t : ℝ) (X : C) :
    F.sub (tau t X).range = (tau t (F X)).range := by
  rw [h.exact.sub_range,h.map_tau]
  exact (IsoA.hom_isIso _).epic.range_seq _

theorem sub_tau_ker (t : ℝ) (X : C) :
    F.sub (tau t X).ker = (tau t (F X)).ker := by
  rw [h.exact.sub_ker,h.map_tau,← tau_nat]
  exact (IsoA.hom_isIso _).monic.ker_seq _

theorem tau_eq_zero {t : ℝ} {X : C} (k : tau t X = 0) :
    tau t (F X) = 0 := by
  rw [h.tau_eq,k]
  simp

theorem seq {E : Ac} [Abel E] [Tau E] {G : AF D E} (k : G.LocalExact) :
    (F.seq G).LocalExact := by
  refine ⟨h.exact.seq k.exact,fun t ↦ ⟨((h.unit t).post G).trans ((k.unit t).pre F), ?_⟩⟩
  intro X
  change G.map (F.map _) = (G.map _ ≫ₐ _) ≫ₐ _
  rw [h.map_tau, map_seq,k.map_tau,Mor.seq_assoc]
  rfl

@[instance_reducible] def obj (A : FB C) : FB D := FB.Tower.toFB {
  obj d := F (win d A)
  down k := F.map (down A k)
  trans _ _ := by rw [← map_seq, down_trans]
  epic k := h.exact.map_epic (epic_down A k)
  exact k := by
    rw [ExactA.iff_range, ← h.sub_tau_range, ← h.exact.sub_ker,
      (exact_tau_down A k).range]
  prefix_exists {d e} k := by
    refine ⟨F.map (up A k) ≫ₐ ((h.unit (e-d)).app (win e A)).inv, ?_,?_⟩
    · rw [← Mor.seq_assoc, ← map_seq, down_up, ← h.tau_eq]
    · exact (h.exact.map_monic (monic_up A k)).seq (IsoA.inv_isIso _).monic
}

variable {A B : FB C}

/-- Windowwise extension to formal bundles. -/
@[instance_reducible] def fb : AF (FB C) (FB D) where
  obj := h.obj
  map f := FB.mkMor (fun d ↦ F.map ((win d).map f)) (by
    intro d e k
    change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ F.map _
    rw [← map_seq,← map_seq,down_nat])
  map_aid _ := FB.ext fun _ ↦ F.map_aid _
  map_seq _ _ := FB.ext fun _ ↦ F.map_seq _ _
  map_add _ _ := FB.ext fun _ ↦ F.map_add _ _

theorem win_fb (d : ℝ) (A : FB C) : win d (h.fb A) = F (win d A) := rfl

theorem win_fb_map (d : ℝ) (f : Mor A B) :
    (win d).map (h.fb.map f) = F.map ((win d).map f) := rfl

theorem down_fb (A : FB C) {d e : ℝ} (k : d ≤ e) :
    down (h.fb A) k = F.map (down A k) := rfl

theorem up_fb (A : FB C) {d e : ℝ} (k : d ≤ e) :
    up (h.fb A) k =
      F.map (up A k) ≫ₐ ((h.unit (e-d)).app (win e A)).inv := by
  apply (epic_down _ k).cancel.mp
  rw [down_up,down_fb]
  erw [← Mor.seq_assoc, ← map_seq,down_up, ← h.tau_eq]
  rfl

def fbAI {G : AF C D} (k : G.LocalExact) (u : AI F G) : AI h.fb k.fb where
  app A := FB.mkIso (fun d ↦ u.app (win d A)) (fun t ↦ u.natural (down A t))
  natural f := FB.ext fun d ↦ u.natural ((win d).map f)

def fbUnit (t : ℝ) : AI h.fb h.fb := h.fbAI h (h.unit t)

theorem fb_tau (t : ℝ) (A : FB C) :
    h.fb.map (tau t A) = ((h.fbUnit t).app A).hom ≫ₐ tau t (h.fb A) :=
  FB.ext fun d ↦ h.map_tau t (win d A)

theorem strictMono {f : Mor A B} (hf : f.StrictMono) :
    (h.fb.map f).StrictMono :=
  fun d ↦ h.exact.map_monic (hf d)

theorem strictEpi {f : Mor A B} (hf : f.StrictEpi) :
    (h.fb.map f).StrictEpi :=
  fun d ↦ h.exact.map_epic (hf d)

theorem strictShort {Z : FB C} {f : Mor A B} {g : Mor B Z} (s : StrictShort f g) :
    StrictShort (h.fb.map f) (h.fb.map g) :=
  fun d ↦ h.exact (s d)

theorem fb_seq {E : Ac} [Abel E] [Tau E] {G : AF D E} (k : G.LocalExact) :
    (h.seq k).fb = h.fb.seq k.fb := rfl

end LocalExact
end OAI.NumberTheory.Langlands.AF
