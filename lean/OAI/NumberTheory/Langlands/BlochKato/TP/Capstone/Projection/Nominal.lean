module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Fretwork
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Crew
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceOps

/-!
# Length of the nominal vertical slot

At the nominal (0,0)-patch we have the true scalar tuple.
Compute empty-cut H¹ by the slot Euler invoice in cold prices.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped Topology ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP
open Studio Scale FIN CMP Twist
open scoped DC

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {A : Stage K}

private lemma coldLength (h : A.Primed) (L : Coef)
    {x : ℕ} (white : A.b x = 1) {r : Pin} (co : Pin.width r ≤ -1) :
    A.E.length (((A.F L).slot ∅ (tack K x r)).H 1) =
      ENNReal.ofReal (Real.log (Nat.card L) * -(1 + Pin.width r)) := by
  let d := tack K x r
  have hd : d.axes ⊆ {x} :=
    axes_subset.mpr
      ⟨fun i hi => Finsupp.single_eq_of_ne (by rintro rfl; simp at hi), fun _ _ => rfl⟩
  have cost : A.bed.w d x = 1 + Pin.width r := by
    simp [d,tack_eq,Bed.w,Stage.bed,white]
  let tr : Studio.Route (Pole K) (Seam K) := .nil
  have legal : tr.Legal (shortRoad K) := by simp [tr]
  have free : A.bed.Pays (tr.pay : Set ℕ)ᶜ d.2 0 :=
    (h.loom L).ok.pays_one_off (i := x) (d := d) (by simpa [tr] using hd)
  have inv := h.invoice L legal rfl (by simp [tr]) hd free
  have only : ((A.F L).slot tr.cuts d).Pure 1 := by
    simpa using (h.boost L).pure_spectators rfl legal rfl (d := d) free {x}
      (by simp [tr]) (by simp [cost]; linarith)
      (fun i hi _ => by rw [A.bed.w_of_outside_axes (mt (@hd i) hi)]; exact (h.pos i).le)
  rw [DC.euler_of_single 1 only] at inv
  have hf := legal.forest
  have fin := h.perfect L hf.finite ((h.loom L).reg hf) d
  change ((A.F L).slot tr.cuts d).betti 1 = _
  rw [← ENNReal.ofReal_toReal (fin.finite 1)]
  congr 1
  rw [mul_neg]
  apply neg_injective
  rw [neg_neg]
  simpa [tr,Stage.k,white,cost,DC.alt] using inv

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {X Y : Warp R D} {k : Set D}

private lemma coLaw (f : X.CoOp Y k 0) (g : Y.CoOp X k 0)
    (h : g.putR f = Warp.CoOp.id X k) (n d) :
    (((g.op n).diag d).H 1).comp (((f.op n).diag d).H 1) = LinearMap.id := by
  rw [← DC.Hom.comp_H, ← Fabric.Op.putL_diag]
  change (((g.op n).putR (f.op n)).diag d).H 1 = _
  simp [← Warp.CoOp.putR_op,h]

private def coIso (f : X.CoOp Y k 0) (g : Y.CoOp X k 0)
    (h : g.putR f = Warp.CoOp.id X k) (h' : f.putR g = Warp.CoOp.id Y k) (n d) :
    ((X.F n).slot k d).H 1 ≃ₗ[R] ((Y.F n).slot k d).H 1 :=
  .ofLinearMap _ _ (coLaw _ _ h' n d) (coLaw _ _ h n d)

end

open CX.Arc

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  (T : Zoom A.E) (Q : Bench A p I)

/-- Nominal vertical patch after transfer (at one vertex). -/
abbrev glass (x : ↥Q.J) :=
  T.Obj (fun n => (((nom Q x).slot Q.cold).X (height p n)).H 1)

variable {Q} {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
    {s : ENV.Shader p I} {O : ENV.Coat s Q.tier}
    (c : O.Crew ρ Q.S) (h : A.Primed)
    {x : ↥Q.J} (white : A.b x = 1) (span : 1 ≤ (Q.S.card:ℝ) * Q.D)

include c h white span

private lemma glassStage (n : ℕ) :
    A.E.length ((((nom Q x).slot Q.cold).X n).H 1) =
      Fintype.card I * ENNReal.ofReal (n * Real.log p * ((Q.S.card:ℝ) * Q.D - 1)) := by
  let r := -jet Q.cold
  have width : Pin.width r = -((Q.S.card:ℝ) * Q.D) := by
    simp [r, FIN.Route.cold, charge_blanket]
  have scalar :
      A.E.length (((A.F (digit p n)).slot ∅ (-drip K x Q.cold)).H 1) =
        ENNReal.ofReal (n * Real.log p * ((Q.S.card:ℝ) * Q.D - 1)) := by
    have move : -drip K x Q.cold = tack K x r := (map_neg (tack K x) (jet Q.cold)).symm
    rw [move, coldLength h _ white (width.le.trans (neg_le_neg span)), width]
    have card : Nat.card (digit p n) = p ^ n := by
      change Nat.card (ZMod (p^n)) = _
      simp
    rw [card, Nat.cast_pow, Real.log_pow]
    congr 1
    ring
  let e : ((((nom Q x).slot Q.cold).X n).H 1) ≃ₗ[A.E.R]
      (I → (((A.F (digit p n)).slot ∅ (-drip K x Q.cold)).H 1)) :=
    (coIso (Q.tier.bare x) (Q.tier.light x) (c.light_bare x) (c.bare_light x)
      n (-drip K x Q.cold)).trans (((A.F (digit p n)).powSpokes I).slotH ..)
  rw [A.E.length_equiv e, A.E.length_pi]
  simp [scalar]

theorem glass_rank :
    T.target.Stone (glass T Q x) ∧
    T.target.length (glass T Q x) =
      Fintype.card I * ENNReal.ofReal ((Q.S.card:ℝ) * Q.D - 1) := by
  constructor
  · unfold glass
    apply (T.thick ?_).stone
    refine Eventually.of_forall fun _ => ?_
    rw [glassStage c h white span]
    exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  · let a := (Q.S.card:ℝ) * Q.D - 1
    let b := (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal a
    have t : Tendsto (fun i => weight i * ENNReal.ofReal (height p i * Real.log p)) uf.f (𝓝 1) := by
      simpa [level] using weight_tendsto_of_approx (a := 1)
        (approx_log_level (Fact.out : p.Prime).one_lt)
    change _ = b
    unfold glass
    apply tendsto_nhds_unique (T.tendsto_length _)
    rw [← one_mul b]
    apply (ENNReal.Tendsto.mul_const t (Or.inl one_ne_zero)).congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [glassStage c h white span, ENNReal.ofReal_mul' (sub_nonneg.mpr span)]
    dsimp [b,a]
    ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
