module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Stem
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Overtone

/-!
# Compatibility at a blank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths} {W : World (Chart.little K) w h}
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

open Cap hiding Cost

variable (W)
variable {m n r M : ℕ}

def floe (D : Costs K) : Trestle W := ⟨ice W, D, 0, D, fun _ => ⊥⟩

variable [RadAPI] (D : Costs K)

omit [Code.Phases] [RadAPI] in
theorem floe_wide (t) : (floe W D).wide t = D := by
  simp [floe, Trestle.wide]

omit [Code.Phases] in
theorem floe_core (m D') : (floe W D).core m D' = ⊥ := by
  change (Shape.sharp W.B).slot .. ⊔ (Shape.sharp W.B).slot .. = _
  rw [sup_idem, frozen_slot W _ _ zero_lt_one]

omit [Code.Phases] in
theorem floe_firm : (floe W D).Firm where
  halves := ice_halves _
  nn := le_rfl
  split m _ := Eventually.of_forall fun t => by
    rw [floe_core, floe_wide, inf_bot_eq, sup_bot_eq]
    exact ⟨le_rfl,rfl⟩

variable {W D}

theorem Yard.floe_primed [NeZero r] [NeZero M] (yard : Yard W c μ) {C : Cue V r M}
    (unlit : Unlit C.g w D) (hit : Paint h r C.g.w) :
    (floe W D).Primed C :=
  ⟨hit, _, _, yard.blank_hoist unlit hit _ (dock true)⟩

theorem floe_responds {C : Cue V r M} {d : m ∣ M} {x y} :
    (floe W D).Responds C d x y ↔ y ∈ W.B.slot W.E _ D ∧
      ∀ i, y - offer W.B W.E (C.tip d i) x ∈ (flute W C.g C.f i).slot W.E _ D 1 := by
  simp only [Trestle.Responds, Answers, Trestle.row_k, floe_core, floe_wide, bot_sup_eq,
    eventually_const]
  rfl

abbrev dripDial (W : World (Chart.little K) w h) (d : m ∣ n) :
    dial W n →ₗ[W.E.R] dial W m :=
  (drip W d).restrict (fun _ => Shape.map_mem_slot _)

variable [Quartic] [Package] [ActorLaws]

theorem Stem.full {g : Turn V} (u : g.u = 0) (v : g.v = 0)
    {F : stage W m} (st : Stem W g.z g.w F) (x : dial W m) :
    (floe W 0).Full g x.val (F x) := by
  refine floe_responds.mpr ⟨st.mem x, fun i => ?_⟩
  rw [Cue.tip_self]
  change _ ∈ (ch2 W g.z g.w m g.x g.y g.u g.v i).slot ..
  rw [u,v,ch2_root,ch1_zero]
  exact st.sector x i

theorem Yard.red_stem [NeZero m] [NeZero n] (yard : Yard W c μ) (over : Overtone W)
    (d : m ∣ n) {z : ℕ} (hz : w.b z = 1)
    {p : V} (hit : Paint h n p)
    {F : stage W m} (hc : Stem W z ((n/m) • p) F)
    {G : stage W n} (hf : Stem W z p G) (x : dial W n) :
    spill W d (G x) = F (dripDial W d x) := by
  obtain ⟨g,rfl,rfl,unlit⟩ :=
    exists_unlit (((Chart.little K).wide_zero w (.inl z)).trans hz) p
  apply sub_eq_zero.mp
  exact (floe_firm W 0).louder yard over d (g := g) rfl
    (yard.floe_primed unlit hit)
    (Stem.full (g := louder g (n/m))
      (by simp [louder, unlit.u]) (by simp [louder, unlit.v]) hc (dripDial W d x))
    (hf.full unlit.u unlit.v x)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
