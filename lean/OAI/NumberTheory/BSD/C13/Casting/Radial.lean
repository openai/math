module

public import OAI.NumberTheory.BSD.C13.Casting.Base
import OAI.NumberTheory.BSD.C14.Dual.Cylinder
import OAI.NumberTheory.BSD.C04.Slot.Point

/-!
# Paired patterns, tensors and projections

Dual cut calculations. Also radix compatibility of arena cones.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C13.Casting

/-! ## Pairing -/

variable {d : ℕ} {C : Stage}

namespace Pattern

theorem Carries.dmap_cone [C.Full] {X Y : C.Obj}
    {P : Pattern d X.DCut} {Q : Pattern d Y.DCut} {B : Box} {e : Y ≅ₒ X}
    (h : P.Carries Q B e.hom.dmap) (l cap : ℝ) (σ : Label d) :
    e.hom.dmap (P.cone B l cap σ) = Q.cone B l cap σ :=
  Carries.cone (f := e.dmapIso) h l cap σ

variable [C.Tensor] {X X' Y Y' : C.Obj}

/-- The paired pattern from ingredients in the two factors. -/
def pair (slot : Box → X.DCut) (v : Fin d → Dyad → ℝ → X.DCut)
    (h : Fin d → Dyad → ℝ → Y.DCut) :
    Pattern d (X ⊗ₒ Y).DCut where
  slot b := slot b ⊗ᵈ ⊤
  v i g r := v i g r ⊗ᵈ ⊤
  h i g r := ⊤ ⊗ᵈ h i g r

theorem carries_pair {slot : Box → X.DCut} {v : Fin d → Dyad → ℝ → X.DCut}
    {h : Fin d → Dyad → ℝ → Y.DCut}
    {slot' : Box → X'.DCut} {v' : Fin d → Dyad → ℝ → X'.DCut}
    {h' : Fin d → Dyad → ℝ → Y'.DCut}
    {B : Box} (e : X' ≅ₒ X) (f : Y' ≅ₒ Y)
    (hs : ∀ b ≤ B, e.hom.dmap (slot b) = slot' b)
    (hv : ∀ i g r, e.hom.dmap (v i g r) = v' i g r)
    (hh : ∀ i g r, f.hom.dmap (h i g r) = h' i g r) :
    (pair slot v h).Carries (pair slot' v' h') B (e.tens f).hom.dmap := by
  have ht : e.hom.dmap ⊤ = ⊤ := e.dmapIso.map_top
  have ht' : f.hom.dmap ⊤ = ⊤ := f.dmapIso.map_top
  change Carries _ _ _ (e.hom ⊗ₕ f.hom).dmap
  constructor
  · intro b hb
    exact (e.dmap_tens f _ _).trans (congrArg₂ _ (hs b hb) ht')
  · intro i g r
    exact (e.dmap_tens f _ _).trans (congrArg₂ _ (hv i g r) ht')
  · intro i g r
    exact (e.dmap_tens f _ _).trans (congrArg₂ _ ht (hh i g r))

end Pattern

/-! ## Projection -/

variable [C.Tensor] {F X Y K : C.Obj}

/-- Cylinder and transport. -/
def project (e : F ≅ₒ X ⊗ₒ K) (U : X.DCut) : F.DCut :=
  e.hom.dmap (U ⊗ᵈ ⊤)

theorem project_trans (e : F ≅ₒ Y) (f : Y ≅ₒ X ⊗ₒ K) (U : X.DCut) :
    project (e.trans f) U = e.hom.dmap (project f U) := rfl

theorem len_project [C.TensorVol] (e : F ≅ₒ X ⊗ₒ K) (U : X.DCut) :
    len (project e U) = len U * K.vol := by
  rw [project, Iso.len_dmap, DCut.len_tens, DCut.len_top]

theorem len_ann_project [C.TensorVol] (e : F ≅ₒ X ⊗ₒ K) (U : X.DCut) :
    len (OrderDual.ofDual (project e U)) = len (OrderDual.ofDual U) * K.vol := by
  have h := len_project e U
  rw [DCut.len_def, DCut.len_def U, sub_mul, e.vol_eq, TensorVol.vol_tens] at h
  exact sub_right_inj.mp h

namespace Pattern

theorem carries_project_assoc (slot : Box → X.DCut) (v : Fin d → Dyad → ℝ → X.DCut)
    (h : Fin d → Dyad → ℝ → Y.DCut) (B : Box) (K : C.Obj) :
    (pair slot v h).Carries (pair slot v (fun i g r => h i g r ⊗ᵈ ⊤)) B
      (project (X.assoc Y K).symm) := by
  constructor
  · intro b hb
    simp only [pair, project, dmap_assoc_symm_tens, DCut.top_tens_top]
  · intro i g r
    simp only [pair, project, dmap_assoc_symm_tens, DCut.top_tens_top]
  · intro i g r
    exact dmap_assoc_symm_tens ..

theorem carries_project_pair {X' Y' : C.Obj}
    {slot : Box → X.DCut} {v : Fin d → Dyad → ℝ → X.DCut}
    {h : Fin d → Dyad → ℝ → Y.DCut}
    {slot' : Box → X'.DCut} {v' : Fin d → Dyad → ℝ → X'.DCut}
    {h' : Fin d → Dyad → ℝ → Y'.DCut}
    {B : Box} (e : X' ≅ₒ X) (f : Y' ≅ₒ Y ⊗ₒ K)
    (hs : ∀ b ≤ B, e.hom.dmap (slot b) = slot' b)
    (hv : ∀ i g r, e.hom.dmap (v i g r) = v' i g r)
    (hh : ∀ i g r, project f (h i g r) = h' i g r) :
    (pair slot v h).Carries (pair slot' v' h') B
      (project ((e.tens f).trans (X.assoc Y K).symm)) :=
  (carries_project_assoc slot v h B K).trans (carries_pair e f hs hv hh)

namespace Carries
open CompleteLatticeHom

variable [C.Full] [C.TensorVol]
  {P : Pattern d X.DCut} {Q : Pattern d F.DCut} {B : Box} {e : F ≅ₒ X ⊗ₒ K}

theorem corner_project (h : P.Carries Q B (project e)) (σ : Label d)
    {l cap : ℝ} (j : Corner d B l cap) :
    project e (P.corner σ j) = Q.corner σ j :=
  Carries.corner (f := (OrderIso.toCompleteLatticeHom e.dmapIso).comp (X.dcylL K)) h σ j

theorem cone_project (h : P.Carries Q B (project e)) (l cap : ℝ) (σ : Label d) :
    project e (P.cone B l cap σ) = Q.cone B l cap σ :=
  Carries.cone (f := (OrderIso.toCompleteLatticeHom e.dmapIso).comp (X.dcylL K)) h l cap σ

end Carries

end Pattern
end OAI.NumberTheory.BSD.C13.Casting

namespace OAI.NumberTheory.BSD.C13.Arena
open Casting

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {d : ℕ}
  (G : Arena A pr d) {V : PlaceEnv A pr} {rel : Relabel V}
  {a : ℚ} {C : ℝ}

/-- Arena cones are compatible with radix. -/
theorem rad_cone (hp : G.P.Valid V rel a C)
    (B : Box) (p : pr) {u w : ℝ} (h : u ≤ w) (σ : Label d) (l e : ℝ) :
    ((G.P.R.srad B p h).fiber ⊗ₕ G.H.fiber.id).dmap (G.cone B w σ l e) =
      G.cone B u σ l e := by
  let f : (G.P.R.slot B u).fiber ≅ₒ (G.P.R.slot B w).fiber :=
    ⟨_, (hp.full.sharp B p h).bijective⟩
  change (f.tens (.refl G.H.fiber)).hom.dmap ((G.pattern B w).cone B l e σ) =
    (G.pattern B u).cone B l e σ
  apply Pattern.Carries.dmap_cone
  change (Pattern.pair (G.P.R.slotCut B w) (G.P.pkt B w) G.tab).Carries
    (Pattern.pair (G.P.R.slotCut B u) (G.P.pkt B u) G.tab) B _
  apply Pattern.carries_pair
  · exact fun b hb => hp.full.srad_slotCut hb p h
  · intro i g r
    refine HeckeWeil.AR.eq_of_len_eq ?_ ?_
    · exact Hom.dmap_le_iff_le_dcomap.mpr ((hp.packet.one i).rad B p h g r)
    · rw [Iso.len_dmap, hp.packet.len_pkt, hp.packet.len_pkt,
        hp.full.slot_rank, hp.full.slot_rank]
  · exact fun _ _ _ => rfl

end OAI.NumberTheory.BSD.C13.Arena
