module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.RedStem

/-!
# Responses at blank-wall fibres

No unary or joint data, so have responses in box itself,
and literal uniqueness. Dummy axes do not matter.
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

abbrev Dew (w : Widths) (D : Costs K) (z : ℕ) :=
  (Chart.little K).wide w (.inl z) D = 1

variable (W)

abbrev twig (D : Costs K) (m : ℕ) := W.B.slot W.E (ZMod m) D
abbrev leaf (D : Costs K) (m : ℕ) := W.B.slot W.E (J m) D

variable {r M m s N n : ℕ}

def Sap (D : Costs K) (z : ℕ) (q : V) (f : Fiber r M) (d : m ∣ M)
    (x : Pulse W.B (ZMod m)) (y : Pulse W.B (J m)) :=
  y ∈ leaf W D m ∧ ∀ i,
    y - offer W.B W.E (bellPair d (f.point i)) x ∈
      (ch0 W z q M (f.point i)).slot W.E _ D 1

abbrev sapling (D : Costs K) (m : ℕ) :=
  twig W D m →ₗ[W.E.R] leaf W D m

open Classical in
def shoot (D : Costs K) (z : ℕ) (q : V) (f : Fiber r M) (d : m ∣ M) :
    sapling W D m :=
  if h : ∃ F : sapling W D m, ∀ x, Sap W D z q f d x.val (F x).val then h.choose else 0

variable {W} {D D' : Costs K} {z : ℕ} {q : V} {f : Fiber r M} {d : m ∣ M}

theorem still_flute {g : Turn V} (u : g.u = 0) (v : g.v = 0) (i) :
    flute W g f i = ch0 W g.z g.w M (f.point i) := by
  change ch2 W _ _ _ g.x g.y g.u g.v _ = _
  rw [u,v,ch2_root,ch1_zero]

variable [RadAPI]

theorem still_iff {g : Turn V} (u : g.u = 0) (v : g.v = 0) {x y} :
    Sap W D g.z g.w f d x y ↔ (floe W D).Responds ⟨g,f⟩ d x y := by
  simp only [floe_responds, still_flute u v]
  rfl

namespace Yard

variable [NeZero r] [NeZero M] [NeZero m]
variable (yard : Yard W c μ) (fresh : Dew w D z) (hit : Paint h r q)
include yard fresh hit

theorem sap_unique {x y y'} (a : Sap W D z q f d x y) (b : Sap W D z q f d x y') :
    y = y' := by
  obtain ⟨g,rfl,rfl,U⟩ := exists_unlit fresh q
  rw [still_iff U.u U.v] at a b
  exact sub_eq_zero.mp ((floe_firm W D).unique yard
    (yard.floe_primed U hit) a.1 a.2 b.1 b.2)

theorem shoot_ok (f : Fiber r M) (d : m ∣ M) :
    ∀ x, Sap W D z q f d x.val (shoot W D z q f d x).val := by
  have ex (x : twig W D m) : ∃ y : leaf W D m, Sap W D z q f d x.val y.val := by
    obtain ⟨g,rfl,rfl,U⟩ := exists_unlit fresh q
    obtain ⟨y,a⟩ := (floe_firm W D).responds yard
      (yard.floe_primed (C := ⟨g,f⟩) U hit) d x.property
    exact ⟨⟨y,a.1⟩, (still_iff U.u U.v).mpr a⟩
  choose F ok using ex
  have add (x x') : F (x+x') = F x + F x' := by
    refine Subtype.ext (yard.sap_unique fresh hit (ok _) ⟨Subtype.property _, fun i => ?_⟩)
    rw [Submodule.coe_add, Submodule.coe_add, map_add, add_sub_add_comm]
    exact add_mem ((ok x).2 i) ((ok x').2 i)
  have smul (a : W.E.R) (x) : F (a • x) = a • F x := by
    refine Subtype.ext (yard.sap_unique fresh hit (ok _) ⟨Subtype.property _, fun i => ?_⟩)
    rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ ((ok x).2 i)
  have valid : ∃ G : sapling W D m, ∀ x, Sap W D z q f d x.val (G x).val :=
    ⟨{ toFun := F, map_add' := add, map_smul' := smul }, ok⟩
  rw [shoot,dite_eq_left valid]
  exact valid.choose_spec

theorem shoot_widen (fresh' : Dew w D' z) (le : D ≤ D') (f : Fiber r M) (d : m ∣ M)
    {x x'} (same : x.val = x'.val) :
    (shoot W D z q f d x).val = (shoot W D' z q f d x').val := by
  have a := yard.shoot_ok fresh hit f d x
  have b := yard.shoot_ok fresh' hit f d x'
  refine yard.sap_unique fresh' hit ⟨Budget.slot_mono W.excellent.radial.closed le a.1,
    fun i => ?_⟩ b
  obtain ⟨g,rfl,rfl,U⟩ := exists_unlit fresh q
  have rg : (ch0 W g.z g.w M (f.point i)).Regular := by
    rw [← still_flute U.u U.v]
    exact ((yard.stall_sound (f := f) (ice_halves W) hit).wall i).toRegular
  rw [← same]
  exact rg.slot_mono le le_rfl (a.2 i)

theorem shoot_flat (f : Fiber r M) (d : m ∣ M) {η}
    (flat : ∀ i, bellPair d (f.point i) = η) (x) :
    (shoot W D z q f d x).val = offer W.B W.E η x.val := by
  refine yard.sap_unique fresh hit (yard.shoot_ok fresh hit f d x)
    ⟨offer_mem W.E W.excellent.radial.closed η x.property, fun i => ?_⟩
  rw [flat, sub_self]
  exact zero_mem _

theorem shoot_red [NeZero s] [NeZero N] [NeZero n]
    (over : Overtone W) {q'} (hit' : Paint h s q')
    (eq : q = (N/M) • q')
    (f : Fiber r M) (d : m ∣ M) (f' : Fiber s N) (d' : n ∣ N) (k : M ∣ N)
    (refs : ∀ i, ∃ j, f.point j = bellPair k (f'.point i))
    (e : m ∣ n) {x x'} (same : drip W e x'.val = x.val) :
    spill W e (shoot W D z q' f' d' x').val = (shoot W D z q f d x).val := by
  obtain ⟨g,rfl,rfl,U⟩ := exists_unlit fresh q'
  subst q
  have a := yard.shoot_ok fresh hit f d x
  have b := yard.shoot_ok fresh hit' f' d' x'
  rw [← same] at a
  apply sub_eq_zero.mp
  refine (floe_firm W D).compare yard
    (yard.floe_primed U hit') (F := ⟨g,f'⟩) (C := ⟨louder g (N/M),f⟩)
    (d := d) (d' := d') e (over k _ _ rfl hit' refs) ?_ ((still_iff U.u U.v).mp b)
  rw [← still_iff (by simp [louder,U.u]) (by simp [louder,U.v])]
  exact a

end Yard

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
