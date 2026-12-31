module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Families
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscCol
import OAI.Analysis.AsymptoticField.Glue

/-!
# Bills on jet-only boxes

For `Box.jet`: no thick directions, all points tested, one set of charges along
the thin directions. Conversion to/from disc bounds, including for families.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Set
open scoped FastCol
open Topology

variable [Scale]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable {ι : Type} [Index ι]
variable {U V P Q : Set X} {A B : ℝ}

open Box (jet)

omit [Scale] [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] in
theorem Box.Gives.jet (hV : V ⊆ U) (hQ : Q ⊆ P) : (jet U P).Gives (jet V Q) :=
  ⟨hV, Subset.rfl, fun _ => hQ, .inr (.inl rfl)⟩

namespace Tab

variable {f : X → Y}

theorem of_jet (hf : RegularOn f U) (hA : 0 ≤ A) (hj : ∀ x ∈ U, JetBound P f x A) :
    Tab (jet U P) f A :=
  of_cjet rfl hf hA (fun x hx _ => hj x hx)

theorem jet_cjet (h : Tab (jet U P) f A) {x} (hx : x ∈ U) : JetBound P f x A :=
  h.cjet hx trivial

theorem jet_norm (h : Tab (jet U P) f A) {x} (hx : x ∈ U) : ‖f x‖ ≤ A :=
  h.norm hx trivial

variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]

theorem jet_discMap (h : Tab (jet U P) f A) (hu : DiscRegion 𝓡 U P) :
    DiscMap 𝓡 U P f A :=
  DiscMap.of_cjet hu h.reg fun _ => h.jet_cjet

/-- Charge for a difference along a shorter line. -/
theorem jet_diff [IsUltrametricDist Y] [CompleteSpace Y]
    (h : Tab (jet U P) f A) (hu : DiscRegion 𝓡 U P)
    {x} (hx : x ∈ U) (y) (s : 𝓡) (hs : s ≠ 0) (lt : ‖s‖ < 1)
    (hv : s⁻¹ • (y - x) ∈ P) :
    ‖f y - f x‖ ≤ ‖s‖ * A := by
  simpa [smul_inv_smul₀ hs] using (h.jet_discMap hu hx hv).norm_sub_le lt (y := 0) (by simp)

theorem jet_disc (h : Tab (jet U P) f A) (hu : DiscRegion 𝓡 U P)
    {x v} (hx : x ∈ U) (hv : v ∈ P) :
    Disc fun z => f (x + z • v) :=
  fun _ hr => (h.jet_discMap hu hx hv).tate hr

variable [FiniteDimensional 𝓡 X]

theorem jet_of_discMap (hu : DiscRegion 𝓡 U P) (hni : NearlyInternalOn f U) (hA : 0 ≤ A)
    (hd : DiscMap 𝓡 U P f A) : Tab (jet U P) f A :=
  of_jet (hd.regOn hu hni) hA fun _ => hd.cjet hu hni

theorem jet_of_disc (hu : DiscRegion 𝓡 U P) (hni : NearlyInternalOn f U) (hA : 0 ≤ A)
    (hd : ∀ x ∈ U, ∀ v ∈ P, Disc fun z => f (x + z • v)) (ha : ∀ x ∈ U, ‖f x‖ ≤ A) :
    Tab (jet U P) f A :=
  jet_of_discMap hu hni hA fun _ hx _ hv =>
    ⟨hd _ hx _ hv _, fun ht => ha _ (hu.add_smul hx hv ht)⟩

theorem jet_reprice (h : Tab (jet U P) f A) (hu : DiscRegion 𝓡 U P) (hB : 0 ≤ B)
    (hb : ∀ x ∈ U, ‖f x‖ ≤ B) :
    Tab (jet U P) f B :=
  jet_of_disc hu h.reg.ni hB (fun _ hx _ => h.jet_disc hu hx) hb

end Tab

/-! ## Upgrading to stores -/

namespace Index

/-- Slightly smaller index tube, stable to small translations. -/
private def narrow (ι : Type) [Index ι] : Set 𝓡 :=
  {x | ∃ y ∈ (count ι).idx, ‖x - y‖ < 1}

private theorem quarter {x : 𝓡} (hx : ‖x‖ < 1) : |x| < 1 / 4 :=
  col_abs_lt (by positivity) (hx.trans_le (by simp))

private theorem narrow_tube : narrow ι ⊆ tube ι := by
  rintro x ⟨y, hy, h⟩
  exact ⟨y, hy, quarter h⟩

private theorem narrow_move {x v z : 𝓡} (hx : x ∈ narrow ι)
    (hv : v ∈ Metric.ball (0 : 𝓡) 1) (hz : ‖z‖ < 1) :
    x + z • v ∈ narrow ι ∧ tick (x + z • v) = (tick x : ι) := by
  rw [Metric.mem_ball, dist_zero_right] at hv
  obtain ⟨y, hy, h⟩ := hx
  have m : ‖x + z • v - y‖ < 1 := by
    rw [add_sub_right_comm]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [max_lt_iff, norm_smul]
    exact ⟨h, (mul_le_of_le_one_right (norm_nonneg _) hv.le).trans_lt hz⟩
  exact ⟨⟨y, hy, m⟩, by rw [tick, tick, floor_near hy.1 (quarter m), floor_near hy.1 (quarter h)]⟩

end Index

open Index

section
variable {f : ι → X → Y} [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]

/-- Enforce joint regularity through a hyperfinite index using NI
and line analyticity with uniform bounds in just the other variables.

Local-constant extension near the index points. On the narrow tube
we can charge discs allowing small variations in the index too.
Thus use the ordinary disc-map criterion there. -/
theorem Store.of_discMap (hu : DiscRegion 𝓡 U P)
    (hni : NearlyInternalOn (fun p => f (decode p.1) p.2) ((count ι).idx ×ˢ U))
    (hd : ∀ i, DiscMap 𝓡 U P (f i) A) :
    Store U f := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  let N := narrow ι ×ˢ U
  let D := Metric.ball (0 : 𝓡) 1 ×ˢ P
  have hr : DiscRegion 𝓡 N D :=
    ⟨prod_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one) hu.nhds,
     fun _ _ hx hv _ hz => ⟨(narrow_move hx.1 hv.1 hz).1, hu.add_smul hx.2 hv.2 hz⟩⟩
  let F : 𝓡 × X → Y := fun p => f (tick p.1) p.2
  have hN : NearlyInternalOn F N := hni.comp
    ((floor_ni.comp (NearlyInternalOn.id (S := N)).fst
      (fun _ hx => narrow_tube hx.1)).prod NearlyInternalOn.id.snd)
    (fun _ hx => ⟨floor_mem (narrow_tube hx.1), hx.2⟩)
  have hD : DiscMap 𝓡 N D F A := fun x hx _ hv =>
    (hd (tick x.1) hx.2 hv.2).congr fun _ hz =>
      congrArg (fun i => f i _) (narrow_move hx.1 hv.1 hz).2.symm
  have hs : (count ι).idx ⊆ narrow ι := fun x hx => ⟨x, hx, by simp⟩
  exact .of_idx (((hD.regOn hr hN).mono (prod_mono hs Subset.rfl)).congr fun p hp =>
    by simp [F, tick_idx hp.1])

theorem Bill.jet_of_discMap (hu : DiscRegion 𝓡 U P)
    (hni : NearlyInternalOn (fun p => f (decode p.1) p.2) ((count ι).idx ×ˢ U))
    (hA : 0 ≤ A) (hd : ∀ i, DiscMap 𝓡 U P (f i) A) :
    Bill (jet U P) f A :=
  let h := Store.of_discMap hu hni hd
  ⟨h, fun i => Tab.jet_of_discMap hu (h.slice i).ni hA (hd i)⟩

theorem Bill.jet_of_disc (hu : DiscRegion 𝓡 U P)
    (hni : NearlyInternalOn (fun p => f (decode p.1) p.2) ((count ι).idx ×ˢ U)) (hA : 0 ≤ A)
    (hd : ∀ i, ∀ x ∈ U, ∀ v ∈ P, Disc fun z => f i (x + z • v))
    (ha : ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ A) :
    Bill (jet U P) f A :=
  jet_of_discMap hu hni hA fun i _ hx _ hv =>
    ⟨hd i _ hx _ hv _, fun ht => ha i _ (hu.add_smul hx hv ht)⟩

theorem Bill.jet_reprice (h : Bill (jet U P) f A) (hu : DiscRegion 𝓡 U P) (hB : 0 ≤ B)
    (hb : ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ B) :
    Bill (jet U P) f B :=
  ⟨h.store, fun i => (h.tab i).jet_reprice hu hB (hb i)⟩

/-- If only one summand can be present at any point, charge no index count.
This follows just by tightening the zeroth-order estimate via discs. -/
theorem Bill.jet_sparse (h : Bill (jet U P) f A) (hu : DiscRegion 𝓡 U P)
    (hs : ∀ x ∈ U, ∀ i j, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    Tab (jet U P) (fun x => PressureLaw.total (fun i => f i x)) A := by
  refine (h.tab_total hu.isOpen).jet_reprice hu h.nonneg fun x hx => ?_
  by_cases g : ∃ i, f i x ≠ 0
  · obtain ⟨i, hi⟩ := g
    rw [total_single i (fun j hj => by_contra fun hn => hj (hs x hx _ _ hn hi))]
    exact (h.tab i).jet_norm hx
  · push Not at g
    simp_rw [g, total_zero, norm_zero]
    exact h.nonneg

end

/-! ## Composing on jet boxes -/

theorem Tab.jet_comp_ball [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀] {f : X → Y} {g : Y → Z}
    (hg : Tab (jet univ {v | ‖v‖ ≤ A}) g B) (hf : Tab (jet U P) f A) :
    Tab (jet U P) (fun x => g (f x)) B :=
  .of_jet (hg.reg.comp hf.reg (mapsTo_univ ..)) hg.nonneg
    (fun _ hx => (hg.jet_cjet trivial).comp_ball (hf.jet_cjet hx))

theorem Bill.jet_comp_ball [ModelVectorSpace Y Y₀]
    [ModelVectorSpace Z Z₀] {f : ι → X → Y} {g : ι → Y → Z}
    (hg : Bill (jet univ {v | ‖v‖ ≤ A}) g B) (hf : Bill (jet U P) f A) :
    Bill (jet U P) (fun i x => g i (f i x)) B :=
  ⟨hg.store.comp hf.store (fun _ => mapsTo_univ ..),
    fun i => (hg.tab i).jet_comp_ball (hf.tab i)⟩

section
variable {V' R : Set Y} [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 X]

theorem Tab.jet_comp_linear {g : Y → Z} (hg : Tab (jet V' R) g A)
    (L : X →L[𝓡] Y) (hV : MapsTo L U V') (hR : MapsTo L P R) :
    Tab (jet U P) (fun x => g (L x)) A :=
  .of_jet (hg.reg.comp (RegularOn.id.clm L) hV) hg.nonneg
    (fun _ hx => (hg.jet_cjet (hV hx)).comp_linear L hR)

theorem Bill.jet_comp_linear {g : ι → Y → Z} (hg : Bill (jet V' R) g A)
    (L : X →L[𝓡] Y) (hV : MapsTo L U V') (hR : MapsTo L P R) :
    Bill (jet U P) (fun i x => g i (L x)) A :=
  ⟨hg.store.comp (.const (RegularOn.id.clm L)) (fun _ => hV),
    fun i => (hg.tab i).jet_comp_linear L hV hR⟩
end

/-! ## Glueing boxes -/

section
variable [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀]
variable {b : Box X}

theorem Tab.union {f : X → Y} (hU : Tab b f A) (hV : Tab { b with U := V } f A)
    (hu : OpenRep b.U) (hv : OpenRep V) :
    Tab { b with U := b.U ∪ V } f A :=
  ⟨hU.reg.union hV.reg hu hv, hU.nonneg, fun _ hx => hx.elim (hU.pass _) (hV.pass _)⟩

variable {f : ι → X → Y}

theorem Store.glue (hU : Store U f) (hV : Store V f) (hu : OpenRep U) (hv : OpenRep V) :
    Store (U ∪ V) f := by
  rw [Store, prod_union]
  exact hU.joint.union hV.joint (openRep_tube.prod hu) (openRep_tube.prod hv)

theorem Bill.union (hU : Bill b f A) (hV : Bill { b with U := V } f A)
    (hu : OpenRep b.U) (hv : OpenRep V) :
    Bill { b with U := b.U ∪ V } f A :=
  ⟨hU.store.glue hV.store hu hv, fun i => (hU.tab i).union (hV.tab i) hu hv⟩

end

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
