module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OrdTw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rename
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Window

/-!
Two common restrictions of scalar systems: along axis embeddings,
and to ordinary twists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open Log

variable {A B S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [Controls S] {ι : Type} {u : ι → ℝ}

section
variable {P : Type*} [AddCommGroup P] [PartialOrder P] [Controls P] [Mass P ℝ] {r : P}
  [Mass S ℝ] [Apart S] [Nulls S] [IsOrderedAddMonoid S]
variable (e : A ↪ B) (hr : 0 ≤ mass r)

/-- Restrict to axes in a subset, inflating with the passive reference. -/
def renameAxes : Layout.Rename (WideLayout A S hr) (WideLayout B S hr) where
  axes := e
  twistMap := Twist.inflate r e
  live_image_sub D := (Twist.live_inflate r e D).le
  good h := ⟨by rw [Twist.live_inflate]; exact h.1.image _, h.2.inflate _ hr⟩
  fam h := wide_fam_inflate _ h
  mono _ _ h := Twist.inflate_mono _ _ h
  base := Twist.inflate_base ..
  boxplus _ _ _ := Twist.inflate_boxplus ..

@[simp] theorem renameAxes_axes : (renameAxes (S := S) e hr).axes = e := rfl

@[simp] theorem renameAxes_apply (D : Twist A P S) :
    renameAxes e hr D = D.inflate r e := rfl

end

variable (P : Type*) [AddCommGroup P] [Lattice P] [Controls P] [Mass P ℝ]
  [Apart P] [HasOrdinary P] [RefinesPole P] {r : Pole}

lemma LocalFam.ordTw {D : ι → Twist A Pole S} (h : LocalFam r u D) :
    LocalFam (ordinary P r) u (fun i => ordTw P (D i)) where
  bound := by simpa only [live_ordTw] using h.bound
  seam := h.seam
  pole := by
    obtain ⟨s, hs, hcov⟩ := h.pole
    refine ⟨_, hs.image (ordinaryCtrl P), ?_⟩
    rintro i _ ⟨x,rfl⟩
    obtain ⟨a,ha,e⟩ := hcov i (Set.mem_range_self x)
    exact ⟨_, ⟨a,ha,rfl⟩, congrArg (ordinary P) e⟩

lemma mass_ord_nonneg (hr : 0 ≤ mass r) : 0 ≤ mass (ordinary P r) := by
  rw [RefinesPole.mass_ordinary]
  exact hr

variable [Mass S ℝ] [Apart S] [Nulls S]

lemma WideFam.ordTw {D : ι → Twist A Pole S} (h : WideFam r u D) :
    WideFam (ordinary P r) u (fun i => ordTw P (D i)) where
  toLocalFam := h.toLocalFam.ordTw P
  paid := by
    obtain ⟨p,hp,hD⟩ := h.paid
    refine ⟨p,hp,fun i => ?_⟩
    obtain ⟨c,hc⟩ := hD i
    exact ⟨c,hc.applies,hc.nonneg,hc.finite,by simpa only [width_ordTw] using hc.fits⟩

variable [IsOrderedAddMonoid S] (hr : 0 ≤ mass r)

/-- Restrict to ordinary twists. -/
def renameOrd :
    Layout.Rename (WideLayout A S hr) (WideLayout A S (mass_ord_nonneg P hr)) where
  axes := .refl A
  twistMap := ordTw P
  live_image_sub D := by simp
  good h := ⟨by simpa only [live_ordTw] using h.1, (wide_ordTw ..).mpr h.2⟩
  fam h := Filter.Eventually.mono h (fun _ h => WideFam.ordTw P h)
  mono _ _ h := (ordTw P).monotone' h
  base := ordTw_base ..
  boxplus _ _ _ := ordTw_boxplus ..

@[simp] theorem renameOrd_axes :
    (renameOrd (A := A) (S := S) P hr).axes = .refl A := rfl

@[simp] theorem renameOrd_apply (D : Twist A Pole S) :
    renameOrd P hr D = ordTw P D := rfl

theorem renameOrd_admits {R : Type*} [Ring R] (M : Support A R) :
    (renameOrd (S := S) P hr).Admits M M := by
  intro s; simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
