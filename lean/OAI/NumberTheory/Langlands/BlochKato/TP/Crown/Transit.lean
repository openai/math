module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Deliver
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Crystal
import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Auth

/-!
# Transiting the comparison

A source observed faithfully in the solution ports gets
an actual monomorphism to the peeled finite test (after
amplification). Even **before** saturation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Function _root_.Filter FIN
open scoped ENNReal

section

variable {E : Point} {Z X : Type}
  [AddCommGroup Z] [Module E.R Z] [AddCommGroup X] [Module E.R X]
  {v : Vial E} {Δ : Type}

/-- Bounds on the full test and split piece. Moreover,
actual mono to the full test, realizing projection and
injective even after peeling (on amplifiers).
-/
structure Transit (f : Z →ₗ[E.R] X) (p : v.Parcel X Δ)
    (F : Submodule E.R v.full) (r : ℕ) (z : ℝ) : Prop where
  nonneg : 0 ≤ z
  upper : E.length (v.fill F).H ≤ ENNReal.ofReal z
  floor : r ≤ E.length (v.fill F).hem
  mono : ∃ i : (Δ → Z) →ₗ[E.R] ((v.fill F).bill Δ).H,
    (∀ w u t, (i w u t).val = p (fun j ↦ f (w j)) u t) ∧
    Injective (((v.fill F).bill Δ).peel ∘ₗ i)

variable {f : Z →ₗ[E.R] X} {p : v.Parcel X Δ} {F : Submodule E.R v.full}
  {r : ℕ} {z : ℝ}

lemma Secure.transit {exam : Ob E.R} {g : Gaze E X} (s : Secure g v p)
    (gc : g.Clear) (faith : Injective (g.showing ∘ₗ f))
    (hz : 0 ≤ z) (lit : v.Lit F exam r z) :
    Transit f p F r z := by
  obtain ⟨b, aims, eq⟩ := s.aimedAt gc lit.1
  refine ⟨hz, lit.2.1.1, lit.2.1.2, b ∘ₗ LinearMap.piMap fun _ ↦ f, fun _ ↦ eq _,
    (injective_iff_map_eq_zero _).mpr ?_⟩
  intro w h
  have null : (fun j ↦ f (w j)) ∈ (g.screen Δ).ker := aims h
  exact funext fun j ↦ faith ((congrFun (LinearMap.mem_ker.mp null) j).trans
    (map_zero _).symm)

lemma Transit.earns [Fintype Δ] [Nonempty Δ] (t : Transit f p F r z)
    {w : ℕ} (h : w ≤ E.length Z) : (w : ℝ) ≤ 2 * (z - r) := by
  obtain ⟨_, _, inj⟩ := t.mono
  have mono := E.length_le_of_injective _ inj
  rw [Scroll.bill_Y, E.length_pi, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ,
    ENNReal.mul_le_mul_iff_right (by positivity) (by simp)] at mono
  have peel := (add_le_add le_rfl t.floor).trans ((v.fill F).width.le.trans t.upper)
  have rz : (r : ℝ) ≤ z := by
    rw [← ENNReal.ofReal_le_ofReal_iff t.nonneg, ENNReal.ofReal_natCast]
    exact le_add_self.trans peel
  rw [← ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by norm_num) (sub_nonneg.mpr rz)), ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_natCast]
  exact (h.trans mono).trans (mul_le_mul' le_rfl
    (ENNReal.le_sub_of_add_le_right (by simp) peel))

end

open Studio CMP

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  [DecidableEq d] [Nonempty Δ] [Nonempty ι] {c : Cargo K p Δ ι d}
  {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {Z : Type} [AddCommGroup Z] [Module A.Z.R Z]

theorem Certified.transit (cert : Certified R) (tag : Tag R)
    (header : Header R c)
    (z : Zenith R c.χ A e) (tr : Routes c S) (a : Axes A.b)
    (f : Orb z.sound c.q S) (d₀ : Dress e tr)
    {r : ℕ} (seed : c.ink.Seed archSpot r)
    (read : Z →ₗ[A.Z.R] f.Folio a c.R)
    (faith : Injective ((f.gaze a c.R).showing ∘ₗ read)) :
    ∀ᶠ b in boards, Presents z tr a f d₀ b ∧
      ∀ α, Gift a f d₀ b α → ∀ pin, ∀ᶠ i in depths,
        Transit read (α.output i.1) ((d₀.main.gallery A.T a).test b pin i)
          r (score a e.B tr.safe c.ink) := by
  have value := tag z tr a d₀ seed
  filter_upwards [cert.certify z tr a f d₀ header, value.good] with b both lit
  refine ⟨both.1, fun α g pin ↦ ?_⟩
  filter_upwards [deeper.eventually (both.2 α g), lit pin] with i sec test
  exact sec.transit (f.clear a _) faith value.nonneg test

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
