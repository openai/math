module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Oars
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Near
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.TautCap
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay

/-!
# Injectivity of inflation on a uniaxial cap

Nonnegative pins can be paid on a completion without losing
information, provided pin intervals on the axis are regular on the
given slot. More generally than strictly pin-local inflation: pins
at *other* places are harmless because they are waived at each stage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Local Function

namespace Studio.Fabric

section

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {e f : ℝ →+o D} {K : Set D} {S : List (ℝ →+o D)}
  {a : ℝ} {c v u d : D}

/-- Inflation by this amount is injective on caps. -/
structure CapInfl (F : Fabric R D) (S : List (ℝ →+o D)) (K : Set D) (c : D) : Prop where
  nonneg : 0 ≤ c
  inj_add (d : D) : Injective (F.capUp S K (le_add_of_nonneg_right nonneg : d ≤ d + c)).f

theorem CapInfl.inj_of (h : F.CapInfl S K c) (i : d ≤ v) (j : v ≤ d + c) :
    Injective (F.capUp S K i).f :=
  fun _ _ hx => h.inj_add d (by rw [← capUp_up _ _ _ i j, ← capUp_up _ _ _ i j,hx])

theorem CapInfl.inj (h : F.CapInfl S K (v - d)) (i : d ≤ v) :
    Injective (F.capUp S K i).f :=
  h.inj_of i (by simp)

theorem CapInfl.add (h : F.CapInfl S K c) (k : F.CapInfl S K u) :
    F.CapInfl S K (c + u) := by
  refine ⟨add_nonneg h.nonneg k.nonneg,fun d x y hx => ?_⟩
  have i : d+c ≤ d+(c+u) := by rw [← add_assoc]; exact le_add_of_nonneg_right k.nonneg
  apply h.inj_add d
  apply k.inj_of i (add_assoc ..).symm.le
  rw [capUp_up,capUp_up]
  exact hx

theorem CapInfl.of_le (h : F.CapInfl S K c) (n : 0 ≤ u) (j : u ≤ c) :
    F.CapInfl S K u :=
  ⟨n,fun _ => h.inj_of _ (add_le_add le_rfl j)⟩

theorem NearPin.infl (h : F.NearPin e K c) : F.CapInfl [e] K c :=
  ⟨h.monic.nonneg,fun d =>
    (NearPin.lace (d := d) (t := d+c) _ (by simpa)).bot⟩

theorem capInfl_of_panes (h : ∀ t, 0 ≤ t → F.Monic (panes S K t) c) :
    F.CapInfl S K c := by
  refine ⟨(h _ le_rfl).nonneg,fun d x y hx => ?_⟩
  ext t ht
  have n := (h t ht).nonneg
  apply (h t ht).inj_of (le_add_of_nonneg_right n : d ≤ d+c) le_rfl
  rw [← capEval_up,← capEval_up,hx]

theorem CapGuard.near (h : F.CapGuard e [f] K) (reg : F.RadReg f K) (n : 0 ≤ a) :
    F.NearPin e K (f a) := by
  obtain ⟨b,hb,k⟩ := h a n
  exact ⟨reg.monic n, b,hb,k.guard (F.guard_mem (Set.mem_singleton _) (map_nonneg e hb))⟩

end

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime] {x y : ℕ} {R : Type} [Ring R] {F : Fabric R (Paint K)}
  {L : Set (Paint K)} {e : ℝ →+o Paint K} {v : Paint K}

local notation "δ" => Spot.tick (⊤ : Spot p)

private theorem buffer (p : ℕ) [Fact p.Prime] (r : Pin) :
    let tick := Spot.tick (⊤ : Spot p)
    ∃ (a : ℝ) (h : Pin), 0 ≤ a ∧ r ≤ tick a + h ∧ ∀ t, 0 ≤ t → h ⊓ tick t = 0 := by
  obtain ⟨C,hC⟩ := r.bdd
  let a := max (C / Real.log p) 0
  let u : Spot p := ⊤
  refine ⟨a,(r - u.tick a) ⊔ 0,le_max_right ..,sub_le_iff_le_add'.mp le_sup_left, fun t ht => ?_⟩
  refine le_antisymm ?_ (le_inf le_sup_right (map_nonneg _ ht))
  intro z
  change min (max (r z - u.tick a z) 0) (u.tick t z) ≤ 0
  by_cases hz : z ∈ u.zone
  · apply inf_le_of_left_le
    rw [Spot.tick_on hz]
    refine sup_le (sub_nonpos.mpr ?_) le_rfl
    apply ((le_abs_self _).trans (hC z)).trans
    exact (div_le_iff₀ Ray.logFact.out).mp (le_max_left ..)
  · exact inf_le_of_right_le (Spot.tick_off hz _).le

theorem Covered.waive_covered (c : F.Covered) {t : ℝ} {r : Pin}
    (h : r ⊓ δ t = 0)
    (k : F.Covers {timer p (tack K x) t} L) :
    F.Waive L (tack K x r) :=
  ((c x (p := Pole.pin K r) (q := Pole.pin K (δ t))
    (by rw [← Pole.pin_inf,h,map_zero])).waive.restrict k)

local notation "tx" => timer p (tack K x)
local notation "ty" => timer p (tack K y)

theorem Covered.infl_turn (c : F.Covered) (reg : F.RadReg tx L)
    (g : F.CapGuard tx [e] L) (k : F.CapGuard e [tx] L)
    {r : Pin} (n : 0 ≤ r) : F.CapInfl [e] L (tack K x r) := by
  obtain ⟨a,h,ha,k',sep⟩ := buffer p r
  have away : F.CapInfl [e] L (tack K x h) := by
    apply capInfl_of_panes
    intro t ht
    obtain ⟨b,hb,gg⟩ := g t ht
    exact (c.waive_covered (sep b hb) gg).monic
  apply ((k.near reg ha).infl.add away).of_le (map_nonneg _ n)
  rw [timer_apply,← map_add]
  exact tack_mono _ _ k'

theorem Covered.infl (c : F.Covered) (reg : F.RadReg tx L)
    {r : Pin} (n : 0 ≤ r) : F.CapInfl [tx] L (tack K x r) :=
  c.infl_turn reg (F.capGuard_one _ _) (F.capGuard_one _ _) n

theorem Covered.infl_oars (c : F.Covered) (rx : F.RadReg tx L) (ry : F.RadReg ty L)
    (g : F.CapGuard ty [tx] L) (k : F.CapGuard tx [ty] L)
    (r : ENV.Oars x y v) (n : 0 ≤ v) :
    F.CapInfl [tx] L v := by
  obtain ⟨a,b,ha,hb,i⟩ := r.bound
  exact ((c.infl rx ha).add (c.infl_turn ry g k hb)).of_le n i

end Studio.Fabric
end OAI.NumberTheory.Langlands.BlochKato.TP
