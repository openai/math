module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lift
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.FluxVolterraEquation
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Compose
import OAI.Analysis.Calculus.JetBounds.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set

namespace VorticityPreparation.LocalizedVorticity
open scoped FastVector FastNormed StrokePay PocketPay CutPay
open Chamber (ViscousTheory)

namespace CutPay

variable {p : Cell} [PocketCash p]

theorem tail_le :
    p.tailFee ≤ p.expTail 0.0091 := by
  rw [Cell.tailFee, Cell.expTail, Real.exp_le_exp, neg_le_neg_iff]
  pay

theorem error_pad :
    p.V ^ 100 * p.expTail 0.0091 ≤ p.expTail 0.009 := by
  have h : 100 * Real.log p.V + p.N ^ (0.009 : ℝ) ≤ p.N ^ (0.0091 : ℝ) := by pay
  pay [lin% h, Real.exp_log (by pay : 0 < p.V)]

end CutPay

/-! ## Estimates on discarded fields at a packet cut

At a fan-out a single packet's field is split between several separated
locations. Separation is required only among siblings. The discarded
field is bounded using the individual tails away from all the sibling
cores. This is done separately in each ink; passive tests can thus
verify a signal even when it is invisible in the chamber equation.
-/

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Superpose fields with given strengths. -/
def stain (a : ι → ℂ) (f : ι → VF) : VF := ∑ i, a i • f i

namespace stain

variable {a : ι → ℂ} {f g : ι → VF} {x : R3} {M : ℝ}

theorem well {L} (hf : ∀ i, WellField L (f i)) : WellField L (stain a f) :=
  .sum fun i _ => (hf i).smul (a i)

theorem sub (a : ι → ℂ) (f g : ι → VF) :
    stain a f - stain a g = stain a (f - g) := by
  simp only [stain, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem fibers (a : ι → ℂ) (parent : κ → ι) (v : κ → VF) [DecidableEq ι] :
    stain (a ∘ parent) v = stain a (fun i => ∑ j with parent j = i, v j) := by
  unfold stain
  simp only [Function.comp_apply, Finset.smul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem point (ha : ∀ i, ‖a i‖ ≤ 1) (hf : ∀ i, ‖f i x‖ ≤ M) :
    ‖stain a f x‖ ≤ Fintype.card ι * M := by
  rw [stain, Finset.sum_apply]
  suffices ∀ i, ‖(a i • f i) x‖ ≤ M by
    simpa using norm_sum_le_of_le Finset.univ (fun i _ => this i)
  intro i
  rw [Pi.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hf i)

theorem sup (ha : ∀ i, ‖a i‖ ≤ 1) (hf : ∀ i, SupLe (f i) M) :
    SupLe (stain a f) (Fintype.card ι * M) :=
  fun _ => point ha fun i => hf i _

theorem jet (ha : ∀ i, ‖a i‖ ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ i, JetBoundOn 1 1 1 (f i) univ M) :
    JetBoundOn 1 1 1 (stain a f) univ (Fintype.card ι * M) := by
  have eq : stain a f = fun x => ∑ i, a i • f i x := by funext; simp [stain]
  rw [eq]
  simpa using JetBoundOn.sum (f := fun i x => a i • f i x) (s := Finset.univ) fun i _ =>
    ((hf i).const_smul (a i)).weaken (mul_le_of_le_one_left hM (ha i))

end stain

structure Receipt (p : Cell) (f g : VF) : Prop where
  post : WellField p.L g
  rough : bcNorm 1 (g - f) ≤ p.V ^ (100000 : ℝ)
  err : SupLe (g - f) (p.expTail 0.009)

namespace Destination

variable {p : Cell} [cash : PocketCash p]
  {R ρ : ℝ} {c : κ → R3} {parent : κ → ι}
  (h : Destination p R c parent ρ) (hr : CutSpace p R)
  {f : ι → VF} {g : κ → VF}
  (hf : ∀ i, WellField p.L (f i))
  (hg : ∀ j, g j = (p.port (c j)).extract ρ (f (parent j)))
include h hr hf hg

omit [Fintype ι] in
theorem piece [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε)
    (ht : GoesTo p.toRoom f parent (p.port ∘ c) ρ ε) (i : ι) :
    SupLe (f i - ∑ j with parent j = i, p.pack (c j) (g j)) (extractCost * ε) := by
  have patch : Patches p ρ c (Finset.univ.filter fun j => parent j = i) := {
    pos := h.pos
    period := by pay
    length := by pay
    fits j _ := h.fits_cut hr j
    sep j hj k hk ne := by
      have hs := h.sep j k ne ((Finset.mem_filter.mp hj).2.trans
        (Finset.mem_filter.mp hk).2.symm)
      pay [hs, h.pos]
  }
  have eq : (∑ j with parent j = i, p.pack (c j) (g j)) =
      Patches.stack p c (Finset.univ.filter fun j => parent j = i)
        (Patches.extract p ρ c (f i)) := by
    unfold Patches.stack
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hg j, (Finset.mem_filter.mp hj).2]
    rfl
  rw [eq]
  apply patch.discard (hf i).toSol.cont (hf i).per hε
  exact fun x hx hfar =>
    ht i x hx fun j hj => hfar j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

theorem receipt
    (hj : ∀ i, JetBoundOn 1 1 1 (f i) univ (p.V ^ (1000 : ℝ)))
    (ht : GoesTo p.toRoom f parent (p.port ∘ c) ρ (p.expTail 0.0091))
    (hi : (Fintype.card ι : ℝ) ≤ p.V ^ 4)
    {a : ι → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) :
    Receipt p (stain a f) (stain (a ∘ parent) (fun j => p.pack (c j) (g j))) := by
  have well (j) : WellField p.L (p.pack (c j) (g j)) :=
    have pkt : IsPacket ρ (g j) :=
      (hg j).symm ▸ Port.extract_isPacket _ h.pos (hf (parent j)).toSol
    (h.fits_cut hr j).pack_field pkt
  have jet (j) : JetBoundOn 1 1 1 (p.pack (c j) (g j)) univ (p.V ^ (1100 : ℝ)) := by
    rw [hg j]
    exact ((h.fits_cut hr j).repack_jet_one h.radius.1 (by pay) (by pay [cash.bog])
      (hj (parent j))).weaken (by pay [cash.bog])
  have before := stain.jet ha (by pay) hj
  have light (j) : ‖(a ∘ parent) j‖ ≤ 1 := ha _
  have after := stain.jet light (by pay) jet
  refine ⟨stain.well well, ?_, ?_⟩
  · exact ((after.sub before).sup_le univ_nonempty).trans (by pay [hi, h.card])
  · classical
    rw [stain.fibers]
    apply SupLe.symm
    rw [stain.sub]
    exact (stain.sup ha (h.piece hr hf hg (by pay) ht)).mono
      (by pay [hi, cash.bog, CutPay.error_pad (p := p)])

end Destination

end

/-! ## Finishing a block

The realized track is the active session followed by the instantaneous
cut. The session also acts linearly on passive fields. Thus the stain
in the second ink transports just like the active one, even though it
has no influence on the velocity. A test passenger starting nearby
deviates by at most the block gain times its starting error; at the
end, charge also the cost of discarding passive tails.
-/

namespace Block.Success

theorem realizes [KernelTheory] [Chamber.ViscousTheory]
    {p : Cell} [PocketCash p] {ι : Type} [Fintype ι] {w : Wire ι}
    {B : Block} {e : Env} {R : ℝ} {y : Bool → VF} (h : B.Success p R e w)
    (hw : ∀ i, WellField p.L (w.f i)) (hw' : ∀ i, ‖w.ink true i‖ ≤ 1)
    (hi : (Fintype.card ι : ℝ) ≤ p.V ^ 4)
    (hm : p.lean = true → p.SmallVolume ι)
    (hc : ∀ b, Receipt p
      (stain (w.ink b) (fun i => tested p.toRoom B.score e w i B.score.b)) (y b)) :
    Track.Realizes p B.score e R p.groupBudget (fun b => stain (w.ink b) w.f) y
      (run p.toRoom B.score e w.total) where
  toGood :=
    have gain : p.V ^ (1000 : ℝ) ≤ p.V ^ (100000 : ℝ) := by pay
    have cut : Receipt p (run p.toRoom B.score e w.total B.score.b) (y false) := by
      rw [h.session.total hw h.session.time]
      exact hc false
    .segment h.session.time.1 h.session.toAdvects (run_start ..)
      (fun _ ht => (h.session.bound _ ht).mono gain)
      (h.gain.mono gain) cut.post cut.rough cut.err
  thru hl t ht := h.thru (hm hl) t ⟨ht.1, ht.2.le⟩
  rides {z A} hz ha := by
    let g := stain (w.ink true) w.f
    let passenger t := stain (w.ink true) (fun i => tested p.toRoom B.score e w i t)
    have hg : WellField p.L g := stain.well hw
    have diff (t) (ht : t ∈ B.score.I) :
        SupLe (z t - passenger t) (p.V ^ (1000 : ℝ) * A) := by
      have eq : probe p.toRoom B.score e w.total g t = passenger t :=
        h.session.probe_weighted _ (fun i _ => hw i) ht
      rw [← eq]
      exact h.gain.bound_at (hz.sub (h.session.test hg).toAdvects)
        (by rw [Pi.sub_apply, probe_start]; exact ha) ht
    have bd : p.V ^ (1000 : ℝ) * A + p.expTail 0.009 ≤
        p.V ^ (100000 : ℝ) * (p.expTail 0.009 + A) := by pay [ha.nonneg]
    refine ⟨((diff _ h.session.time).trans (hc true).err.symm).mono bd,
      fun t ht x hx he => ?_⟩
    have dim : ‖passenger t x‖ ≤ p.expTail 0.009 := by
      have far : R < perDist p.L 0 x := (perDist_zero_of_mem_perBox hx).symm ▸ he
      exact (stain.point hw' (fun i => h.guard i t ht x far)).trans
        ((by pay [hi, CutPay.tail_le (p := p)] :
          _ ≤ p.V ^ 100 * p.expTail 0.0091).trans CutPay.error_pad)
    exact (norm_le_norm_sub_add _ (passenger t x)).trans
      ((add_le_add (diff t ht x) dim).trans bd)

end Block.Success

/-! ## Main result -/

variable {p : Cell} {ι : Type} {U : Set ℂ} {c : ι → R3}

theorem Wire.Hol.packWire {x : ℂ → Wire ι} {ρ}
    (h : Wire.Hol x U)
    (hf : ∀ i, p.Fits (c i) ρ) (hc : ∀ z ∈ U, ∀ i, Confined ρ ((x z).f i)) :
    Wire.Hol (fun z => p.packWire c (x z)) U := by
  refine ⟨fun i w => ?_, h.2⟩
  simp only [Cell.packWire_f]
  exact (hf i).hol_pack (fun z hz => hc z hz i) (h.1 i) w

theorem pocketCut_of_space [Chamber.ViscousTheory] [KernelTheory]
    {R} (hr : CutSpace p R) : PocketCut p R where
  toCutSpace := hr
  works {ι κ _ _ D c c' parent ρ ρ' M P W} B hs hd hp hρ hM hv h := by
    have := hr.cash
    have ready x (hx : D x) := hr.ready hs (hv x hx) hρ hM (subset_univ _)
    refine ⟨hp, ?_, ?_⟩
    · intro e x he hx
      obtain ⟨ok, tail⟩ := h e x he hx
      have hw := ready x hx
      have hi b i : ‖x.ink b i‖ ≤ 1 := by pay [(hv x hx).coeff b i, hM]
      exact ok.realizes hw.well (hi true) hw.card
        (fun hl => (hs.mass hl).trans (by pay))
        (fun b => hd.receipt hr ok.session.exit_well (p.cut_f B.score c c' parent ρ' e x)
          ok.session.exit_jet tail hw.card (hi b))
    · intro e x U hU he hx heh hxh
      have hs' z hz := (h _ _ (he z hz) (hx z hz)).1.session
      have hr' z hz := ready _ (hx z hz)
      obtain ⟨hf, ht⟩ := ArrayRun.disk hs' hU
        (fun z hz => near_of_ζ (he z hz).ν (he z hz).viscosity (by pay) (by pay))
        (fun z hz => (he z hz).speed)
        (fun z hz => (hr' z hz).well) (fun z hz => (hr' z hz).bound) heh
        (hxh.packWire (hs.fits_cut hr hρ) (fun z hz i => ((hv _ (hx z hz)).packet i).supp))
      refine ⟨hf, fun j w => ?_, fun j => hxh.2 (parent j)⟩
      simp only [Cell.cut_f]
      exact Port.hol_extract _ hd.pos hU
        (fun z hz => ((hs' z hz).exit_well _).toSol.cont)
        (fun z hz t => (((hs' z hz).exit_jet _).everywhere t).norm_le)
        (ht _ _ ⟨hp.1, le_rfl⟩) w

public theorem pocketCutAPI [Chamber.ViscousTheory] [KernelTheory] :
    PocketCutAPI where
  pocketCut h := h.cash_cut.mono fun _ => pocketCut_of_space

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
