module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.DocketAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Kit
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fees
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Consignment
import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.LegCore
import OAI.NumberTheory.Langlands.BlochKato.TP.Launch

/-!
# Horizontal docket proof
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal

open Studio Scale Aura Pixel MUL ED CX CX.Stream

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private theorem edgeGood {T V : Type} [Ring V] [AddCommGroup T] [PartialOrder T]
    [IsOrderedAddMonoid T] {F : Fabric V T}
    {a : Dust F} (ok : a.OK) {c : T} (hc : 0 ≤ c) :
    a.Good {c} := by
  refine ⟨ok, fun _ _ _ => ?_⟩
  intro x hx L sub miss
  obtain rfl := Set.mem_singleton_iff.mp hx
  have hL : L = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨y,hy⟩ =>
    miss (Set.mem_singleton_iff.mp (sub hy) ▸ hy)
  subst L
  exact Fabric.monic_empty _ hc

variable {R : Rates K}

section

variable {d : Type} [Fintype d]
    {A : Aura K} {χ : Chime K d} (r : A.Rink R χ)
    {I : Batch}
    {x : ℕ} {p : d → GaussRat} {t : A.T.Obj (A.volley I)}

private abbrev stadium : Stadium A R d :=
  ⟨r.lamp,χ,r.z⟩

private theorem points_of_read
    (h : A.Shines R) {q : QBatch I} {S} {pin : Pins r I S}
    (read : CriticalRead h q r pin)
    (hx : r.active x) (hp : OnPitch χ p)
    {k L} (ht : (r.lamp.drum I).Rep (Tariff.lift k) t L)
    {E} (ok : (A.dust I).Good E) :
    Points (s := stadium r) h.toStageLights q ok r.play t k p (pin x p L) := by
  intro v a ha
  exact Floorplan.present _ _ _ (Tariff.den_in k) _ _
    (read hx hp (Tariff.den_lift k) ht ha (draw a) (A.perch_table ha (draw a)))

end

public theorem docketProof (kit : Kit R) [PaletteAPI K]
    (east : ∀ (I : Batch) {e} {l : LieQuotient K} {S}, Postcard e → Taxed l S →
      Budget l (HS.const I e) false (HP.stamp S (HB.natScale ^ 4))) :
    DocketAPI R where
  leg := by
    intro A h I q l S ne tax M lease one d _ χ r pin fits read p _ J _ _ T
      sound lesser pm pass L x y hx hy xy e post i j s hi hj hs u a f rel paid
    have b := h.boarded q
    have ticket : Envoy S x y (HS.const I e) (stickerFee S x) :=
      (post.trial I A.P).familiar.envoy xy
        (pow_le_pow_right₀ HB.natScale_ge_one (by decide))
    have ok : (A.dust I).Good (edge x y e) :=
      edgeGood b.toOK (seam_nonneg ticket.nonneg)
    have backs : Backs A.panel (A.dust I) :=
      ⟨b.X_use,fun _ => b.fog_use _,fun _ => b.fog_use _⟩
    let := h.rig.forest
    refine backs.to_leg xy hx.2 hy.2 post ne (fun v _ => Y.berth_ne v) (ok := ok)
      (fun k => fits hx (pass.wt k) L) (fun k => fits hy (pass.wt k) L)
      ?_ hi hj hs rel paid
    intro row
    obtain ⟨k,t,ht,small⟩ := (r.lamp.shoot L).exists
    exact consign (s := stadium r) kit ne hx hy r.laws pass row ticket
      (east I post tax) (kit.glyph.letter sound lesser row) (one ticket) lease small
      (points_of_read r h read hx (pass.wt row) ht ok)
      (fun k => points_of_read r h read hy (pass.wt k) ht ok)

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal
