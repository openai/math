module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum.Algebra
public import OAI.NumberTheory.Langlands.BlochKato.TP.Measured
public import OAI.NumberTheory.Langlands.BlochKato.TP.Act
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Radii and substitutions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {M : ℕ}

variable (E : Point) [Module E.R R] [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {a : U} {r : ℝ}

lemma stable_ear (hc : B.Closed) (a : U) : E.Stable (B.ear a : Set B.Trunc) := by
  intro m x hx
  change m • x ∈ B.ear a
  rw [mem_ear hc, B.val_smul]
  have hw := (mem_ear hc).mp hx
  refine ⟨(m • x).val_mem, ?_⟩
  intro I hi d hd
  rw [B.equiv_slice E]
  exact (B.wire_compact E _ _).stable m (hw.2 I hi d hd)

variable [Label.Stage E B.Trunc] [Color.Safe E B.quiet]

lemma Bounded.act {x : Pulse B (ZMod M)} (h : B.Bounded a r x)
    (hc : B.Closed) (m : E.M) : B.Bounded a r (m • x) := by
  obtain ⟨t, ht, hr, rfl⟩ := h
  refine ⟨_, ht.act E (stable_ear E hc a) m, fun _ => hr _, ?_⟩
  rw [Color.intOf_apply, Color.intOf_apply, ← Label.act_map, Color.of_act]

private lemma stable_gaugePulse (hc : B.Closed) (G : Type) [AddCommGroup G] (a : U) :
    E.Stable (B.pulse G a : Set (Pulse B G)) :=
  Color.part_stable E (stable_ear E hc _)

variable [Algebra K0 R] [SMulCommClass K0 E.R R]

omit [Label.Stage E B.Trunc] [Color.Safe E B.quiet] in
lemma stable_low (hc : B.Closed) (a : U) (b : ℝ) :
    E.Stable (B.low a b : Set B.Trunc) :=
  fun m _ hx => ⟨stable_ear E hc a m hx.1,
    B.onTrunc.map_short (B.onTrunc.actAlg E m)
      (fun d x => B.onTrunc.equiv_cut E d m x) hx.2⟩

variable [Quartic] [Package]

lemma gauge_act_of_caps (hc : B.Closed) (m : E.M) (hr : 0 ≤ r)
    {ℓ : Label B.Trunc (J M)} (hℓ : Color.of B.quiet ℓ ∈ B.pulse (J M) a)
    {p : Mat B.Trunc} (hp : Caps p (J.tor M _ ℓ))
    (hlow : ∀ i j, m • p i j ∈ B.low a ((r / M) ^ 2)) :
    B.Gauge a r (m • Color.of B.quiet ℓ) := by
  refine ⟨hr, stable_gaugePulse E hc _ _ m hℓ, _, Color.of_act E m ℓ, ?_⟩
  change Under _ (J.tor M _ (Label.push (B.onTrunc.actAlg E m).toRingHom ℓ))
  rw [← J.map_tor]
  exact ⟨_, hp.map _, hlow⟩

lemma Gauge.act {x : Pulse B (J M)} (h : B.Gauge a r x)
    (hc : B.Closed) (m : E.M) : B.Gauge a r (m • x) := by
  obtain ⟨hr, hx, ℓ, rfl, p, hp, hl⟩ := h
  exact gauge_act_of_caps E hc m hr hx hp (fun i j => stable_low E hc _ _ m (hl i j))

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
