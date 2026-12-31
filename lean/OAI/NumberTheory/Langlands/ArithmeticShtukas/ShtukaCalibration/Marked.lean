module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shtuka
public import OAI.NumberTheory.Langlands.LatticeModifications.Translate
import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Marked-chain calibration (arithmetic shtukas)

Over a perfect field, chains satisfying literal return correspond
to points of the marked space (over a finite factor set). Two give the same shtuka iff these
points are rational translates.

This is for statement calibration of `def:shtuka`; it only concerns
field points.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.ShtukaCalibration
open AG LatticeModifications _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {θ : Equiv.Perm E}
    {w : List (Step n E)}

local notation "k₀" => unitAlg k
local notation "G" => Ghost p k
local notation "i" => algebraMap (Laurent p k) (Ghost p k)

omit [CharP k p] [PerfectRing k p] in
private lemma gauges : Function.Bijective (Gauge.map (n := n) (E := E) i) := by
  refine ⟨Gauge.map_injective (Ghost.field_bijective k).injective, ?_⟩
  let e := RingEquiv.ofBijective i (Ghost.field_bijective k)
  intro g
  exact ⟨Gauge.map e.symm.toRingHom g,
    funext fun _ => Units.ext (Matrix.ext fun _ _ => e.apply_symm_apply _)⟩

public theorem gauges_fixed (g : Gauge n E G) :
    Shtuka.Fg p k θ g = g ↔ ∃ j : J p k n θ, j.ghost = g := by
  unfold Shtuka.Fg
  rw [pfrobPow_one]
  refine ⟨fun h => ?_, by rintro ⟨j,rfl⟩; exact j.ghost_fixed⟩
  obtain ⟨g', rfl⟩ := gauges.surjective g
  refine ⟨J.mk g' ?_,rfl⟩
  apply gauges.injective
  exact Eq.trans (funext fun _ => Units.ext (Matrix.ext fun _ _ =>
    (Ghost.map_laurent (pfrob k p) _).symm)) h

public theorem translate (c : Chain p w k₀) (j : J p k n θ) :
    (chain.translate j w).app c.pt = (Chain.gauge j.ghost c).pt := by
  change (chain.ghostAc p k w).act (J.point k₀ j) _ = _
  rw [J.point_eq]
  change (chain.ghostAc p k w).act (ghostGauge.pt (A := k₀) (j.map (RingHom.id k)).ghost) _ = _
  rw [J.map_id]
  exact chain.ghost_pt _ _

variable [Finite E]

private lemma commens (L : Lats p n E k) : Commens L (Lats.std p n E k) := by
  obtain ⟨g,rfl⟩ := Lats.ofFrame_surjective L
  obtain ⟨g',rfl⟩ := gauges.surjective g
  rw [Lats.ofFrame_eq]
  exact Commens.pi fun s => Lat.laurent_gauge_commens (g' s)

private lemma returns_iff (c : Chain p w k₀) :
    c.src = Shtuka.F p k θ c.tgt ↔ IsMarked θ c.pt := by
  have h : c.src = Shtuka.F p k θ c.tgt ↔
      c.pt.src = (latSpace.F p k n 1 θ).app c.pt.tgt := by
    have e : (latSpace.F p k n 1 θ).app c.tgt.pt =
        Lats.pt (Shtuka.F p k θ c.tgt) :=
      funext fun _ => lat.frob_pt _ _
    rw [Chain.pt_src, Chain.pt_tgt, e]
    exact Lats.pt_bijective.injective.eq_iff.symm
  rw [h]
  refine ⟨fun hx => ⟨hx,?_⟩, IsMarked.equation⟩
  rw [Chain.pt_tgt, ← Lats.pt_std]
  exact (commens _).map Lats.shrinkHom_pt

variable (p k θ w)

/-- Field-level comparison. -/
public theorem points :
    ∃ e : {c : Chain p w k // c.src = Shtuka.F p k θ c.tgt} ≃ marked p k θ w k₀,
      (∀ c, (e c).val = Chain.pt c.val) ∧
      (∀ c d : {c : Chain p w k // c.src = Shtuka.F p k θ c.tgt},
        Shtuka.forget (Shtuka.identityReturn c.val c.property) =
          Shtuka.forget (Shtuka.identityReturn d.val d.property) ↔
        ∃ j : J p k n θ, (marked.translate j w).app (e d) = e c) := by
  refine ⟨(Equiv.ofBijective _ Chain.pt_bijective).subtypeEquiv (returns_iff ·),
    fun _ => rfl, fun c d => ?_⟩
  rw [Shtuka.forget_identityReturn_eq]
  simp only [gauges_fixed, ← exists_and_right, ← exists_comm (α := J p k n θ)]
  refine exists_congr fun j => ?_
  rw [exists_eq_left']
  refine Iff.trans ?_ Subtype.val_inj
  change _ ↔ (chain.translate j w).app (Chain.pt (A := k₀) d.val) = Chain.pt c.val
  rw [translate]
  exact (Chain.pt_bijective (A := k₀) (p := p) (w := w)).injective.eq_iff.symm

section

omit [Finite E]

private lemma chains_exist (L : Lats p n E k) :
    ∃ c : Chain p w k, c.src = L := by
  induction w generalizing L with
  | nil => exact ⟨Path.nil _ L, rfl⟩
  | cons s w ih =>
    obtain ⟨g, rfl⟩ := Lats.ofFrame_surjective L
    obtain ⟨c,hc⟩ := ih (Lats.ofFrame (g * s.diag (Lat.power p k 1)))
    exact ⟨(Path.single s _ _ (Lats.edge_ofFrame s g)).append c hc.symm,rfl⟩

/-- Auxiliary nonvacuity check on the broader (non-marked)
arithmetic shtukas. -/
public theorem cases_exist : Nonempty (Shtuka p k θ w) := by
  obtain ⟨c,hc⟩ := chains_exist p k w (Lats.std p n E k)
  obtain ⟨g,hg⟩ := Lats.ofFrame_surjective (Shtuka.F p k θ c.tgt)
  exact ⟨Shtuka.forget ⟨c,g⁻¹,by rw [← hg, hc, Lats.ofFrame_eq, ← Lats.gauge_mul,
    inv_mul_cancel, Lats.gauge_one]⟩⟩

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.ShtukaCalibration
