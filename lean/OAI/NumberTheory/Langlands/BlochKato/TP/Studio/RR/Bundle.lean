module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Mirror
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Price.Bath
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Reprint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Tracepen

/-!
# Wrapping rectangles with varying ambients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
structure Bundle (E : Point) extends Chest E where
  W : Box (Pole K) → Pebble E A

open Pebble
variable {E : Point} {A F : Type} [AddCommGroup A] [Module E.R A]
  [AddCommGroup F] [Module E.R F]
  [Clear E A] [Clear E F]
variable {W : Box (Pole K) → Pebble E A} {t : Weight}
  {R : Rates K} {j : A →ₗ[E.R] F}

theorem price_send_iff (inj : Function.Injective j) :
    Price (coin R) t (fun B => Pebble.send j (W B)) ↔ Price (coin R) t W := by
  have q : Twin (fun B => send j (W B)) W := by
    intro q
    obtain ⟨x,le⟩ := (q.finite.image W).bddAbove
    exact q.send_rk j W (fun _ m => le (Set.mem_image_of_mem _ m)) inj.injOn
  exact ⟨fun h => h.twin q, fun h => h.twin (fun p => (q p).symm)⟩

theorem soak_send (h : Price (coin R) t W) (inj : Function.Injective j) (i k p B) :
    soak (fun x => send j (W x)) i k p B = send j (soak W i k p B) := by
  unfold soak sieve
  rw [send_meet_inj (x := W B) j _ _ inj.injOn]
  · refine iInf_congr ?_
    rintro (_|⟨⟨x,y⟩,g⟩)
    · rfl
    · exact (send_sup ..).symm
  rintro (_|⟨⟨x,y⟩,g⟩)
  · exact le_rfl
  · exact h.toRect.pane_le g.left g.right

theorem send_injective (inj : Function.Injective j) : Function.Injective (send j) :=
  fun _ _ e => le_antisymm (send_le_inj j inj.injOn e.le) (send_le_inj j inj.injOn e.ge)

/-- Trim to generated ambient. -/
theorem crop (h : Price (coin R) t W) :
    ∃ (X : Bundle K E) (j : X.A →ₗ[E.R] A),
      Price (coin R) t X.W ∧ Fills (inks X.W) ∧
      Function.Injective j ∧ ∀ B, send j (X.W B) = W B := by
  let U := ⨆ B, (W B).sub
  let : Clear E U := clear_sub U
  have get (B) : ∃ x : Pebble E U, send U.subtype x = W B := by
    let f : (W B).sub →ₗ[E.R] U := Submodule.inclusion (le_iSup (inks W) B)
    refine ⟨of_range (W B).stone (W B).finite _ f rfl,ext_sub ?_⟩
    change f.range.map U.subtype = _
    rw [← LinearMap.range_comp]
    exact Submodule.range_subtype _
  choose V eq using get
  refine ⟨⟨⟨U⟩, V⟩, U.subtype, (price_send_iff U.subtype_injective).mp ?_,
    ?_, U.subtype_injective, eq⟩
  · change Price (coin R) t (fun B => send U.subtype (V B))
    simpa only [eq]
  · have mo : Monotone (inks W) := h.toRect.mono
    intro (x : U)
    obtain ⟨B,p⟩ := (Submodule.mem_iSup_of_directed (inks W) mo.directed_le).mp x.property
    change x.val ∈ (W B).sub at p
    rw [← eq,sub_send] at p
    obtain ⟨y,m,e⟩ := p
    have : y = x := Subtype.ext e
    exact ⟨B,this ▸ m⟩
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
