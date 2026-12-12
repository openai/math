module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.FixedMesh
import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.PacketBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Arc
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RatesProofs

/-!
Striking a gate, at replica and cloud lab. Adapts Tail.PolarizationLaws, Pitch, etc.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights Jet VolumeComparison Puiseux Grid
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open Filter Real
open scoped Matrix.Norms.L2Operator _root_.Topology Alphabet
open DiagramBounds FourierGates Circuit

namespace Pool

/-- Sampling pose, common to any lyre on this pool. -/
structure TestedData (p : Pool) (o : Extras) (l : ℕ) (k η : ℝ) {K : Type} [Field K]
    (σ : qbar →+* ℂ) (φ : K →+* qbar) (ℓ : PrescribedBranch K) (N : ℕ) : Prop where
  fit : ModeEstimates.Fit k η ℓ.S N
  rate : p.cutback l ≤ N
  degree : ℓ.d = p.e
  cover : ↑o.2.1 ⊆ Set.range φ
  air : p.Aired σ ℓ.S
end Pool

namespace MeshData

variable {p : Pool} {o : Extras} {l : ℕ} {L : TensorBand}
    (g : MeshData p o l L)
    {k : ℝ} (a : ThermalData k)
    {K : Type} [Field K] {σ : qbar →+* ℂ} {φ : K →+* qbar}
    {η : ℝ} {ℓ : PrescribedBranch K} {N : ℕ}

section
variable [NumberField K]
  (h : p.TestedData o l k η σ φ ℓ N)

local notation "g0" => g.roll σ φ η a ℓ

include h

theorem hammer (n : ℕ) (θ : ℕ → Spin) :
    ∃ G : L.axis a.c η n ⇝ L.axis a.c η n,
      (∀ i, G.mat i = g.signalAt σ ℓ.S (θ i) (TensorBand.span n) i (TensorBand.tone k η n i)) ∧
      (∀ x : Hall a.c.fuel.C _, run G x = (g0 n θ).act a.c.fuel.C x) ∧
      dist (hallO a.c.fuel.C _) (run G (hallO a.c.fuel.C _)) ≤ Pool.fee N * η * signal k n := by
  let M := Pool.fee N * η * signal k n
  let P i := ℓ.port (σ.comp φ) (θ i)
  let B := g.fleet φ k η n
  have stout : ∀ᶠ i in a.c.pod.b.U,
      ℓ.Sturdy (σ.comp φ) (a.c.pod.b.t i) M (B i) := by
    filter_upwards [a.c.free (Pool.sturdy o h.rate φ h.degree h.air h.fit n)]
      with i hi
    rw [a.c.tick]
    exact hi ((g.strike _ h.cover _ _ _) i)
  have rates : ∀ᶠ i in a.c.pod.C.U, (P i).Rated (a.c.pod.C.t i) M (B i) :=
    stout.mono fun i hi => (hi _).1
  have earn := earnings_pilot a.c.pod.C P rates
  have mat {i} (q : (P i).Qualified (B i)) :
      (g0 n θ).mat i = (P i).evalM (B i).val :=
    (pilot_spec (m := a.c.pod.C.mood) rates q).2.1
  have flat : (g0 n θ).Flat := by
    apply Mov.flat_of_det
    filter_upwards [stout] with i hi
    rw [mat (hi _).1.qualified]
    exact (hi _).2
  refine ⟨(g0 n θ).toAdmissibleGate flat, ?_, Mov.run_toHatch _ flat, ?_⟩
  · intro i
    have wire := g.strike _ h.cover k η n i
    have f := (Pool.MeshSubfield.read wire.splice.1 (h.air.lake (θ i)) le_rfl).1
    have b := (Pool.MeshSubfield.read wire.splice.2 (h.air.lake (θ i)) le_rfl).1
    rw [← map_inv] at b
    rw [Pool.tint, ← h.degree, ← ℓ.e_eq_mesh, upU_val,absoluteM_up] at f b
    refine (mat ⟨⟨f,.top⟩,⟨b,.top⟩⟩).trans ?_
    rw [signalAt,← Pool.rise (g.chord ..) h.cover,
      Pool.tint, ← h.degree, ← ℓ.e_eq_mesh, upU_val,evalM_up]
    rfl
  · rw [Mov.run_toHatch]
    exact ShiftedLattice.Strip.dist_le earn

end

variable (σ φ η ℓ)

abbrev act (u v : ℝ) (n : ℕ) (θ : ℕ → Spin) :=
  (g.roll σ φ η a ℓ n θ).act a.c.fuel.C (L.lampAt a.c η n u v)

abbrev vertex (u v : ℝ) (n : ℕ) (θ : Spin) :=
  g.act a σ φ η ℓ u v n (fun _ => θ)

abbrev diag (u v : ℝ) (n : ℕ) (θ : Spin) :=
  dist (L.lampAt a.c η n u v) (g.vertex a σ φ η ℓ u v n θ) / uMac k n

-- Adapted PolarizationLaws, Pitch
private def token (k : ℝ) (u v : ℝ) (n : ℕ) :
    Seed (Fleet Bool K) (L.tab k η n) :=
  let s := counter k (melodies k η) n
  .gate (.leaf (g.fleet φ k η n))
    (.tensor (.tensor (.O _)
      (.perm (rowMap s.l L.cut.symm)
        (.perm (rowZip s.l _ _)
          (.tensor
            (.ghz (s.row _) (fun _ => 0) (fun _ => k * u))
            (.ghz (s.row _) (fun _ => 0) (fun _ => k * v))))))
      (.O _))

variable {σ φ η ℓ} [NumberField K]
    (h : p.TestedData o l k η σ φ ℓ N)
    (u v : ℝ)

include h

theorem pitch :
    (∀ n, TensorBand.Track (g.signalAt σ ℓ.S) a.c η n u v (g.vertex a σ φ η ℓ u v n)) ∧
    ∀ ε > 0, ∃ d > 0, ∀ n θ θ', dist θ θ' ≤ d →
      |g.diag a σ φ η ℓ u v n θ - g.diag a σ φ η ℓ u v n θ'| ≤ ε := by
  let tok := g.token φ η k u v
  have id n : g.act a σ φ η ℓ u v n =
      fun θ => (tok n).eval a.c.pod.C (ℓ.play a.c.pod.b (σ.comp φ) θ) := by
    funext θ
    simp only [tok,token,Seed.eval,Script.eval,tendsto_const_nhds.limUnder_eq]
    rfl
  have all n : (tok n).All (p.Strike o l φ k η n) :=
    ⟨g.strike _ h.cover _ _ _, by simp⟩
  have get (M : ℕ) (ε : ℝ) (e : 0 < ε) := Pool.chime o l φ h.degree h.air h.fit
    a.c.tick a.c.free M e
  constructor
  · intro n
    obtain ⟨_, -, w⟩ := get 0 _ one_pos
    have st : Fluid a.c.pod.b.U (g.act a σ φ η ℓ u v n) :=
      id n ▸ (w n).fluid _ (all n)
    refine ⟨st.continuous, fun θ θ' ht => ?_⟩
    obtain ⟨G,mat,run,-⟩ := g.hammer a h n θ
    exact ⟨G,mat,(run _).trans (st.agrees ht)⟩
  intro ε pos
  let A := width L.X / log k
  have hw : width L.X ≤ A * log k :=
    (div_mul_cancel₀ _ (log_pos h.fit.k_gt).ne').ge
  obtain ⟨M,big⟩ := exists_nat_gt (max (A+A+1) (max (max |u| |v|) 8))
  have gap := big.le
  simp only [max_le_iff] at gap
  obtain ⟨w,⟨hu,hv⟩,eight⟩ := gap
  obtain ⟨d,dp,q⟩ := get M (ε/√2) (by positivity)
  refine ⟨d,dp,?_⟩
  intro n θ θ' near
  have form : (tok n).Format Digit.val (M*k) := by
    have hk := h.fit.k_pos.le
    have hb : 0 ≤ M*k := by positivity
    simp [tok,token,Seed.Format,powered_row,hb,abs_mul,abs_of_nonneg hk]
    rw [mul_comm (M:ℝ)]
    exact ⟨mul_le_mul_of_nonneg_left hu hk, powered_row (counter k (melodies k η) n) _,
      mul_le_mul_of_nonneg_left hv hk⟩
  have mac := uMac_pos h.fit.k_gt n
  rw [diag,diag,← sub_div, abs_div, abs_of_pos mac, div_le_iff₀ mac,
    uMac, ← mul_div_assoc, mul_div_right_comm, dist_comm, dist_comm (L.lampAt ..)]
  apply (abs_dist_sub_le ..).trans
  unfold vertex
  rw [id]
  refine (q n).bound _ (all n) h.fit.k_pos ?_ ?_ form.tepid
    Digit.prime.one_lt a.flagTemplateLaws.out _ _ (.of_forall fun _ => near)
  · rw [a.c.step]
    have choir := OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Stave.holds.choir
    have side := choir.crew_page h.fit.k_gt.le n hw
    exact (((side.prod side).prod (choir.crew_modes h.fit.two η n)).mono w).narrow a.c.free
  · have eight' : 8 ≤ M := by exact_mod_cast eight
    exact le_trans (by simp [tok,token]) eight'

end MeshData
end OAI.AlgebraicGeometry.ZilberPink.Transport.Adapter
