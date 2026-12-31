module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Split
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Crystal
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact

/-!
# Native upgrade

Observation, marker and split comparison at the native point, if
readings and finite tests are sufficiently stony there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

open Filter Function
open scoped NNReal ENNReal Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
  {L Z : Type} [AddCommGroup L] [Module E.R L] [AddCommGroup Z] [Module E.R Z]
  {g : Gaze E X} {w r : ℕ} {I Δ : Type}

namespace Gaze

/-- Native marker achievement. -/
structure Crystal (g : Gaze E X) (L : Type) [AddCommGroup L] [Module E.R L] (w : ℕ) : Prop
    extends g.Seal L w where
  clear : g.Clear
  lamp : E.Stone L
  crystal : E.Stone g.Seen
  length : E.length g.Seen = w
  marker : ∀ j : L →ₗ[E.R] X, g.Wire j → Bijective (g.showing ∘ₗ j)

theorem Seal.crystal (h : g.Seal L w) (gc : g.Clear) (st : E.Stone L) :
    g.Crystal L w := by
  have mark (j : L →ₗ[E.R] X) (hj : g.Wire j) :=
    gc.wire st hj (h.exact_mass.le.trans h.weighs) (by rw [h.exact_mass]; simp)
  obtain ⟨j, hj⟩ := h.connects
  let e := LinearEquiv.ofBijective _ (mark j hj)
  exact ⟨h, gc, st, st.of_bijective (E.equivar_linearMap e.symm.toLinearMap) e.symm.bijective,
    gc.length.trans h.exact_mass, mark⟩

/-- Observation on amplifier-many solution modules, simply
amplifier-many copies of native observation. -/
abbrev screen (g : Gaze E X) (Δ : Type) : (Δ → X) →ₗ[E.R] (Δ → g.Seen) :=
  LinearMap.piMap fun _ ↦ g.showing

end Gaze

abbrev RayAt (X : Type) [AddCommGroup X] [Module E.R X] (Δ : Type) (s : Scroll E) :=
  (Δ → X) →ₗ[E.R] (s.bill Δ).H

/-- Projection that sees through the peel. -/
def Aimed (g : Gaze E X) {s : Scroll E} (f : RayAt X Δ s) : Prop :=
  ((s.bill Δ).peel ∘ₗ f).ker ≤ (g.screen Δ).ker

/-- Tracking at pure index suffices if readings are Stone. -/
theorem Leads.aimed {s : I → Scroll E} {i : I} {f : Ray X Δ s}
    (hf : Leads g (pure i) s f) (gc : g.Clear) :
    Aimed g (f i) := by
  let P := (((s i).bill Δ).peel ∘ₗ f i).ker
  intro x hx
  refine funext fun j ↦ (Submodule.Quotient.mk_eq_zero _).mpr (g.mem_dark.mpr fun d ↦ ?_)
  obtain ⟨Y, p, st, ker⟩ := gc d
  let q := p.comp (LinearMap.proj (R := E.R) (φ := fun _ : Δ ↦ X) j)
  have a : q '' (P : Set (Δ → X)) ⊆ ({0} : Set Y) := by
    refine st.reflect E.compact_zero ?_
    rw [← (E.equivar_linearMap q).h_preimage]
    by_contra e
    obtain ⟨ε, hp, lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (pos_iff_ne_zero.mpr e)
    refine lt.not_ge ((E.h_mono Set.Subset.rfl ?_).trans
      (eventually_pure.mp (hf d ε (by simpa using hp))))
    exact fun _ ht ↦ ker.ge ((g.batch_mem Δ).mp ht j)
  exact ker.le (a ⟨x, hx, rfl⟩)

/-- Stone if finite length. -/
def Stony (E : Point) (Z : Type) [AddCommGroup Z] [Module E.R Z] : Prop :=
  E.length Z ≠ ⊤ → E.Stone Z

/-- Native agreement.

* Full test, peeled test, hem and exam: Stone, exact lengths.
  Exam and full test actually isomorphic. Indeed any span from a
  submodule onto full test as in Honor is actually an isomorphism.
* Have an aimed projection, amplified solutions (raw) to doubled and
  amplified full test.
* For **any** crystal marker achievement of that weight, we have the
  literal splitting: on observations, split comparison to doubled
  and amplified full test, realizing projection modulo the hem, and
  realized by projection using marker representatives. Any aimed
  projection, any such marker wire.
-/
structure Accord (g : Gaze E X) (Δ : Type) (s : Scroll E)
    (Z : Type) [AddCommGroup Z] [Module E.R Z] (w r : ℕ) : Prop where
  fullStone : E.Stone s.H
  shavedStone : E.Stone s.Y
  hemStone : E.Stone s.hem
  examStone : E.Stone Z
  full : E.length s.H = w / 2 + r
  shaved : E.length s.Y = w / 2
  hem : E.length s.hem = r
  exam : E.length Z = w / 2 + r
  spans : ∀ (P : Submodule E.R Z) (f : P →ₗ[E.R] s.H),
    Surjective f → P = ⊤ ∧ Bijective f
  honors : Nonempty (Z ≃ₗ[E.R] s.H)
  aims : ∃ f : RayAt X Δ s, Aimed g f
  compares {L : Type} [AddCommGroup L] [Module E.R L] : g.Crystal L w →
    ∀ (f : RayAt X Δ s) (j : L →ₗ[E.R] X), Aimed g f → g.Wire j →
      (s.bill Δ).Compared (g.screen Δ) f (LinearMap.piMap fun _ ↦ j)

/-- A span between same-size Stones, onto target, is total and is an iso. -/
theorem span_iso (x : E.Stone X) (z : E.Stone Z)
    (e : E.length Z = E.length X) (fin : E.length X ≠ ⊤)
    (P : Submodule E.R Z) (f : P →ₗ[E.R] X) (hf : Surjective f) :
    P = ⊤ ∧ Bijective f := by
  have p : Glass E P := ⟨Ob.of _ Z, P.subtype, z, Subtype.val_injective⟩
  have n : E.length P = E.length X :=
    ((E.length_submodule_le P).trans e.le).antisymm
      (le_self_add.trans (E.length_surjective f hf).le)
  have b : Bijective f :=
    ⟨p.injective f (by rw [LinearMap.range_eq_top.mpr hf, E.length_top, n]) (n.trans_ne fin), hf⟩
  have k := (x.of_bijective (E.equivar_linearMap f) b).linear_range P.subtype
  rw [Submodule.range_subtype] at k
  exact ⟨z.eq_of_length_le k (n.trans_ne fin) le_top (by rw [E.length_top, n, e]), b⟩

private theorem exact_of_tendsto {f : I → ℝ≥0∞} {a i} (h : Tendsto f (pure i) (𝓝 a)) :
    f i = a := by
  refine tendsto_nhds_unique ?_ h
  intro v hv
  change f i ∈ v
  exact mem_of_mem_nhds hv

/-- Native accord at a fixed depth (pure index). -/
theorem Treaty.accord [Fintype Δ] {s : I → Scroll E} {i : I}
    (h : Treaty g Δ (pure i) s w r) (hon : Honor Z (pure i) s w r)
    (gc : g.Clear) (z : Stony E Z) (full : Stony E (s i).H) (shaved : Stony E (s i).Y) :
    Accord g Δ (s i) Z w r := by
  have nh := exact_of_tendsto h.full
  have ny := exact_of_tendsto h.shaved
  have fy : (w / 2 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have fh : (w / 2 + r : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨fy, by simp⟩
  have y := shaved (ny.trans_ne fy)
  have x := full (nh.trans_ne fh)
  have st := z (hon.worth.trans_ne fh)
  have span := span_iso x st (hon.worth.trans nh.symm) (nh.trans_ne fh)
  refine ⟨x, y, x.submodule (x.ker y _), st, nh, ny, exact_of_tendsto h.split, hon.worth,
    span, ?_, ?_, ?_⟩
  · obtain ⟨P, u, hu⟩ := eventually_pure.mp hon.diplomatic
    obtain ⟨rfl, b⟩ := span P u hu
    exact ⟨(Submodule.topEquiv).symm.trans (LinearEquiv.ofBijective u b)⟩
  · obtain ⟨f, hf⟩ := h.sends
    exact ⟨f i, hf.aimed gc⟩
  · intro L _ _ crystal f j ker wire
    have m := crystal.marker j wire
    have v : E.Stone (Δ → g.Seen) := Point.Stone.pi fun _ ↦ crystal.crystal
    have y' : E.Stone (Δ → Bool → (s i).Y) :=
      Point.Stone.pi fun _ ↦ Point.Stone.pi fun _ ↦ y
    have n : E.length (Δ → g.Seen) = Fintype.card Δ * w := by
      rw [E.length_pi]
      simp [crystal.length]
    have fin := n.trans_ne (ENNReal.mul_ne_top (by simp) (by simp))
    refine Scroll.compare ?_ ker v y' fin ?_
    · constructor
      · exact fun _ _ e ↦ funext fun t ↦ m.1 (congrFun e t)
      · intro z
        choose a ha using fun t ↦ m.2 (z t)
        exact ⟨a, funext ha⟩
    · rw [n, Scroll.bill_Y, ny, ENNReal.mul_div_cancel (by simp) (by simp)]

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
