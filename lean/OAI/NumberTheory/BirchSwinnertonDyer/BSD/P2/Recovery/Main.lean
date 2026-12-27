module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery.Kernel.Decode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Stats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Main
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Cardinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Nil


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery

open P1 Common Synthetic Filter _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {L : LocalLen C} {R : ChDiagram (Divisor Bool) C} {c : ℝ}

/-- A rectangle minus seam, with one adjusted width zero. -/
def Uses (D : Divisor Bool) (p : Seam) : Prop :=
  D.seam false true = -p ∧ (D.width false = 0 ∨ D.width true = 0)

private theorem at_uses (h : (L.slotStat R).Agrees Finset.univ [] c) {D p} (hu : Uses D p) :
    (L.slotStat R).At [] D 1 (c * p.energy) := by
  rw [show Finset.univ = ({false,true} : Finset Bool) by decide] at h
  have hz := h.at_pair_zero (by decide) hu.2
  rwa [hu.1, Seam.rrEnergy_eq, Seam.toProfile_neg, Profile.energy_neg] at hz

theorem Uses.length {D p} (hu : Uses D p)
    (h : (L.slotStat R).Agrees Finset.univ [] c) :
    L.len ((R.obj D).homology 1) = c * p.energy :=
  (L.betti_nil ..).symm.trans (at_uses h hu).betti

/-- Length sequence. Normalization by the rectangle normalization c. -/
def lengths (L : LocalLen C) (R : ChDiagram (Divisor Bool) C) (c : ℝ)
    (D : ℕ → Divisor Bool) (n : ℕ) : ℝ :=
  L.len ((R.obj (D n)).homology 1) / c

section

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  (j : F →ₐ[ℚ] Qbar)

/-- Decodes all zeros with their multiplicities. -/
def Reads (k : Kernel) (e : Cycle Gal(F/ℚ)) (l : ℕ → ℝ) : Prop :=
  ∀ (r : Irr Gal(F/ℚ)) (s : ℂ) (m : ℕ), 0 < m →
    ((Lambda r.artin).ord s = m ↔ ∃ y : ℝ, s = center y ∧ k.decode e l r y = m)

theorem reads_of_observes {k : Kernel} {e : Cycle Gal(F/ℚ)} {l : ℕ → ℝ}
    (h : k.Observes j e l) : Reads k e l := by
  intro r s m hm
  simp [zeros_irr r s m hm, h.decode_eq]

/-- **Recovery from translates of a single seam**, any such kernel.

See `Kernel.exists_radius` for kernels of arbitrarily small radius;
for explicit probe/test properties see [Decode](Kernel/Decode.lean). The numerical
RR conclusions are used exactly for length in degree one.
-/
theorem length_recovery (h : (L.slotStat R).Agrees Finset.univ [] c) (hc : 0 < c)
    (k : Kernel) (e : Cycle Gal(F/ℚ)) {D : ℕ → Divisor Bool}
    (hu : ∀ᶠ n in atTop, Uses (D n) (k.test j e n)) :
    Reads k e (lengths L R c D) := by
  apply reads_of_observes j
  apply Kernel.observes_of_eventually
  filter_upwards [hu] with n hn
  rw [lengths, hn.length h, mul_div_cancel_left₀ _ hc.ne']

/-- One explicit width-zero choice. -/
def experiment (k : Kernel) (e : Cycle Gal(F/ℚ)) (n : ℕ) : Divisor Bool :=
  critical (-k.test j e n)

theorem uses_experiment (k : Kernel) (e : Cycle Gal(F/ℚ)) (n) :
    Uses (experiment j k e n) (k.test j e n) :=
  ⟨critical_seam _, Or.inl (critical_width _)⟩

section

variable [Length C] [MonoidalCategory C] [TensorExact C] {W : Wire C}

/-- Unit-normalization version for the synthetic divisor complexes. -/
theorem reads_experiment (S : System W 1 Bool) (k : Kernel) (e : Cycle Gal(F/ℚ)) :
    Reads k e (fun n ↦ S.length (experiment j k e n) 1) := by
  have h := length_recovery j S.stat_one.agrees zero_lt_one k e
    (Eventually.of_forall (uses_experiment j k e))
  unfold lengths at h
  simp only [div_one] at h
  exact h

end
end

variable {F : Level}

/-! ## Isolating an Artin multiplicity -/

theorem critical_uses (p : Seam) : Uses (critical (-p)) p :=
  ⟨critical_seam _, Or.inl (critical_width _)⟩

/-- The isolating profile, with arbitrary prescribed left/right support constraint. -/
structure Isolates (p : Seam) (r : Irr F.G) (s : ℂ) (m : ℕ) (T : ℝ) (left : Bool) : Prop where
  nonneg : 0 ≤ p
  atLevel : p.AtLevel F
  support : ∀ z, p z ≠ 0 → if left then z.t < T else T < z.t
  cardinal : ∃ y, s = center y ∧ p.IsCardinalNormalized F r y
  energy : p.energy = m

theorem exists_isolates (r : Irr F.G) {s : ℂ} {m : ℕ} (hm : 0 < m)
    (hzero : (Lambda r.artin).ord s = m) (T : ℝ) (left : Bool) :
    ∃ p, Isolates p r s m T left := by
  obtain ⟨y, rfl, rfl⟩ := (zeros_irr r s m hm).mp hzero
  obtain ⟨p, h₁, h₂, h₃, h₄, h₅⟩ := Seam.exists_cardinal_normalized F r y T left
  exact ⟨p, h₁, h₂, h₃, ⟨y, rfl, h₄⟩, h₅⟩

namespace Isolates

variable {p : Seam} {r : Irr F.G} {s : ℂ} {m : ℕ} {T : ℝ} {left : Bool}
  {D : Divisor Bool}

theorem concentration (hp : Isolates p r s m T left)
    (hf : L.Faithful) (hw : L.WorksOn R)
    (h : (L.slotStat R).Agrees Finset.univ [] c) (hu : Uses D p) :
    L.len ((R.obj D).homology 1) = c * m ∧
      ∀ i : ℤ, i ≠ 1 → IsZero ((R.obj D).homology i) := by
  refine ⟨by rw [hu.length h, hp.energy], fun i hi ↦ ?_⟩
  apply hf (hw.nil D i)
  rw [← LocalLen.betti_nil, at_uses h hu, _root_.ite_eq_right hi]

variable [Length C] [MonoidalCategory C] [TensorExact C] {W : Wire C}

/-- Unit-normalization version for synthetic divisor complexes. -/
theorem inDegree (hp : Isolates p r s m T left)
    (S : System W 1 Bool) (hu : Uses D p) :
    InDegree S.R D 1 m := by
  apply S.stat_one.inDegree_of_at
  simpa only [hp.energy, one_mul] using at_uses S.stat_one.agrees hu

end Isolates

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Recovery
