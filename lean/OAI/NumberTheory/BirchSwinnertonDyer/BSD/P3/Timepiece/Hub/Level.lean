module

import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Enamel
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# The inertia tower: index, conjugation and normal steps

`Level p` means open subgroup of `J p`, the inertia subgroup of
the cyclotomic kernel.

* `idx H`: index; `rel H K`: relative index of K in H, for K ≤ H
* `adj g`, `turn g`: Weil conjugation, on J and levels respectively
* `Stable H g`: g normalizes H
* `Under H K`: K is a normal subgroup of H
* `Round H`: H is Weil-stable
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub

open Filter Topology
open WeilGroup Cyc

variable {p : Nat.Primes}
variable {H K U : Level p} {g : WeilGroup p} {σ : J p}

abbrev idx (H : Level p) := H.toSubgroup.index
abbrev rel (H K : Level p) := K.toSubgroup.relIndex H.toSubgroup

instance instFiniteIndex (H : Level p) : H.toSubgroup.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

lemma idx_pos (H : Level p) : 0 < idx H :=
  Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite

lemma rel_pos (H K : Level p) : 0 < rel H K :=
  Nat.pos_of_ne_zero (show (K.toSubgroup.subgroupOf H.toSubgroup).index ≠ 0
    from Subgroup.index_ne_zero_of_finite)

lemma rel_mul_idx (h : K ≤ H) : rel H K * idx H = idx K :=
  Subgroup.relIndex_mul_index h

lemma rel_mul_rel (h : U ≤ K) (h' : K ≤ H) : rel K U * rel H K = rel H U :=
  Subgroup.relIndex_mul_relIndex _ _ _ h h'

lemma rel_eq (h : K ≤ H) : rel H K = idx K / idx H :=
  (rel_mul_idx h) ▸ (Nat.mul_div_cancel _ (idx_pos H)).symm

lemma level_eq (h : K ≤ H) (e : idx K = idx H) : K = H :=
  le_antisymm h <| (Subgroup.relIndex_eq_one (H := K.toSubgroup) (K := H.toSubgroup)).mp <| by
    change rel _ _ = _
    rw [rel_eq h, e, Nat.div_self (idx_pos _)]

lemma pitch_eq (H : Level p) : pitch H = depth p / idx H := rfl

lemma pitch_pos (H : Level p) : 0 < pitch H :=
  div_pos (depth_pos _) (by exact_mod_cast idx_pos H)

lemma pitch_mul_rel (h : K ≤ H) : pitch K * rel H K = pitch H := by
  have hr : (rel H K : ℝ) ≠ 0 := by exact_mod_cast (rel_pos _ _).ne'
  rw [pitch_eq, pitch_eq, ← rel_mul_idx h, Nat.cast_mul, mul_comm (rel H K : ℝ),
    ← div_div, div_mul_cancel₀ _ hr]

/-- Conjugation by a Weil element on J. -/
def adj (g : WeilGroup p) : MulAut (J p) := MulAut.conjNormal g

lemma adj_val (g : WeilGroup p) (σ : J p) :
    (adj g σ).val = g * σ.val * g⁻¹ := rfl

private lemma continuous_conjNormal {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (g : G) : Continuous (MulAut.conjNormal (H := N) g) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

lemma continuous_adj (g : WeilGroup p) : Continuous (adj g) := continuous_conjNormal _ _

lemma adj_mul (g f : WeilGroup p) (σ : J p) :
    adj (g * f) σ = adj g (adj f σ) := by rw [adj, map_mul]; rfl

@[simp] lemma adj_one (σ : J p) : adj (1 : WeilGroup p) σ = σ := by
  rw [adj, map_one]; rfl

@[simp] lemma adj_inv_adj (g : WeilGroup p) (σ : J p) :
    adj g⁻¹ (adj g σ) = σ := by rw [← adj_mul, inv_mul_cancel, adj_one]

@[simp] lemma adj_adj_inv (g : WeilGroup p) (σ : J p) :
    adj g (adj g⁻¹ σ) = σ := by rw [← adj_mul, mul_inv_cancel, adj_one]

/-- g H g⁻¹ -/
def turn (g : WeilGroup p) (H : Level p) : Level p :=
  H.comap (adj g⁻¹) (continuous_adj _)

lemma mem_turn : σ ∈ turn g H ↔ adj g⁻¹ σ ∈ H := Iff.rfl

@[simp] lemma adj_mem_turn : adj g σ ∈ turn g H ↔ σ ∈ H := by rw [mem_turn, adj_inv_adj]

lemma turn_mul (g f : WeilGroup p) (H : Level p) :
    turn (g * f) H = turn g (turn f H) := by
  ext; rw [mem_turn, mem_turn, mem_turn, mul_inv_rev, adj_mul]

@[simp] lemma turn_one (H : Level p) : turn (1 : WeilGroup p) H = H := by
  ext; rw [mem_turn, inv_one, adj_one]

@[simp] lemma turn_inv_turn (g : WeilGroup p) (H : Level p) :
    turn g⁻¹ (turn g H) = H := by rw [← turn_mul, inv_mul_cancel, turn_one]

@[simp] lemma turn_turn_inv (g : WeilGroup p) (H : Level p) :
    turn g (turn g⁻¹ H) = H := by rw [← turn_mul, mul_inv_cancel, turn_one]

lemma turn_mono (g : WeilGroup p) : Monotone (turn g) := fun _ _ h _ hx => h hx

lemma turn_map (g : WeilGroup p) (H : Level p) :
    (turn g H).toSubgroup = Subgroup.map (adj g) H.toSubgroup := by
  ext σ
  change σ ∈ turn g H ↔ ∃ τ ∈ H, adj g τ = σ
  constructor
  · exact fun h => ⟨_, mem_turn.mp h, adj_adj_inv ..⟩
  · rintro ⟨τ,hτ,rfl⟩; rwa [adj_mem_turn]

@[simp] lemma idx_turn (g : WeilGroup p) (H : Level p) :
    idx (turn g H) = idx H := by
  rw [idx, turn_map]; exact Subgroup.index_map_equiv _ _

@[simp] lemma rel_turn (g : WeilGroup p) (H K : Level p) :
    rel (turn g H) (turn g K) = rel H K := by
  rw [rel, turn_map, turn_map]
  exact Subgroup.relIndex_map_map_of_injective _ _ (adj g).injective

@[simp] lemma pitch_turn (g : WeilGroup p) (H : Level p) :
    pitch (turn g H) = pitch H := by rw [pitch_eq, idx_turn, ← pitch_eq]

lemma turn_eq_of_le (h : turn g H ≤ H) : turn g H = H :=
  level_eq h (idx_turn ..)

/-- g normalizes H. -/
def Stable (H : Level p) (g : WeilGroup p) := turn g H = H

lemma Stable.turn (h : Stable H g) : turn g H = H := h

lemma Stable.inv (h : Stable H g) : Stable H g⁻¹ := by
  have := turn_inv_turn g H; rwa [h.turn] at this

lemma stable_of_closed (h : ∀ σ ∈ H, adj g σ ∈ H) : Stable H g :=
  turn_eq_of_le fun σ hσ => adj_adj_inv g σ ▸ h _ (mem_turn.mp hσ)

lemma Stable.mem (h : Stable H g) : adj g σ ∈ H ↔ σ ∈ H := by
  rw [← h.turn, adj_mem_turn, h.turn]

lemma Stable.mul {f : WeilGroup p} (hg : Stable H g) (hf : Stable H f) :
    Stable H (g * f) := by rw [Stable, turn_mul, hf.turn, hg.turn]

lemma Stable.pow (hg : Stable H g) (n : ℕ) : Stable H (g^n) := by
  induction n with
  | zero => rw [Stable, pow_zero, turn_one]
  | succ n ih => rw [pow_succ]; exact ih.mul hg

lemma adj_J (σ τ : J p) : adj σ.val τ = σ * τ * σ⁻¹ := rfl

lemma stable_mem (h : σ ∈ H) : Stable H σ.val :=
  stable_of_closed fun _ ht => by
    rw [adj_J]; exact mul_mem (mul_mem h ht) (inv_mem h)

/-- Normal step, not necessarily prime (always finite index). K ≤ H. -/
structure Under (H K : Level p) : Prop where
  le : K ≤ H
  normal : (K.toSubgroup.subgroupOf H.toSubgroup).Normal

lemma under_step (h : Step H K) : Under H K := ⟨h.le, h.normal⟩

lemma Under.stable (h : Under H K) (hσ : σ ∈ H) : Stable K σ.val :=
  stable_of_closed fun _ ht =>
    (Subgroup.normal_subgroupOf_iff h.le).mp h.normal _ _ ht hσ

lemma under_of_stable (le : K ≤ H) (h : ∀ σ ∈ H, Stable K σ.val) : Under H K :=
  ⟨le, (Subgroup.normal_subgroupOf_iff le).mpr
    fun _ _ hx hy => (h _ hy).mem.mpr hx⟩

lemma Under.of_le (h : Under H K) (h₁ : K ≤ U) (h₂ : U ≤ H) : Under U K :=
  under_of_stable h₁ fun _ hσ => h.stable (h₂ hσ)

/-- Weil-stable level. -/
def Round (H : Level p) := ∀ g, Stable H g

lemma Round.under (h : Round K) (hle : K ≤ H) : Under H K :=
  under_of_stable hle fun _ _ => h _

lemma Under.map (h : Under H K) (g : WeilGroup p) : Under (turn g H) (turn g K) where
  le := turn_mono g h.le
  normal := by
    rw [Subgroup.normal_subgroupOf_iff (turn_mono g h.le)]
    intro σ τ hσ hτ
    apply mem_turn.mpr
    rw [map_mul, map_mul, map_inv]
    exact (h.stable (mem_turn.mp hτ)).mem.mpr (mem_turn.mp hσ)

lemma step_map (h : Step H K) (g : WeilGroup p) : Step (turn g H) (turn g K) where
  le := turn_mono g h.le
  normal := ((under_step h).map g).normal
  prime := show Nat.Prime (rel (turn g H) (turn g K)) from (rel_turn g H K) ▸ h.prime

/-! ## Centrality to a given precision -/

/-- g commutes past every f, up to right multiplication by H. -/
def Central (H : Level p) (g : WeilGroup p) : Prop :=
  ∀ f, ∃ σ : J p, σ ∈ H ∧ g * f = f * g * σ.val

lemma Central.mono (h : Central H g) (le : H ≤ K) : Central K g := fun f =>
  (h f).imp fun _ ⟨hs, e⟩ => ⟨le hs, e⟩

lemma Central.adj_inv (h : Central H g) (σ : J p) :
    (adj g⁻¹ σ)⁻¹ * σ ∈ H := by
  obtain ⟨τ, hτ, e⟩ := h σ.val
  have e' : σ = adj g⁻¹ σ * τ := by
    apply Subtype.ext
    apply mul_left_cancel (a := g)
    rw [Subgroup.coe_mul, adj_val, inv_inv]
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using e
  rw [← inv_mul_eq_iff_eq_mul] at e'; exact e' ▸ hτ

lemma Central.stable (h : Central H g) : Stable H g := by
  suffices Stable H g⁻¹ from inv_inv g ▸ this.inv
  exact stable_of_closed fun σ hσ => by simpa using mul_mem hσ (inv_mem (h.adj_inv σ))

lemma Central.adj_diff (h : Central H g) (σ : J p) :
    σ⁻¹ * adj g σ ∈ H := by
  simpa using h.adj_inv (adj g σ)

open Common.Hodge

def galJ : J p →ₜ* Gp p :=
  gal.comp ⟨(J p).subtype, continuous_subtype_val⟩

def below (N : OpenNormalSubgroup (Gp p)) : Level p :=
  N.toOpenSubgroup.comap (galJ (p := p)).toMonoidHom galJ.continuous

lemma round_below (N : OpenNormalSubgroup (Gp p)) : Round (below N) := by
  intro g
  apply stable_of_closed
  intro σ hσ
  change gal (adj g σ).val ∈ N
  rw [adj_val, map_mul, map_mul, map_inv]
  exact N.isNormal'.conj_mem _ hσ _

lemma exists_below {S : Set (J p)} (h : S ∈ 𝓝 1) :
    ∃ N : OpenNormalSubgroup (Gp p), (below N : Set (J p)) ⊆ S := by
  obtain ⟨U, hU, hop, h1⟩ := mem_nhds_iff.mp h
  have o := (galJ.continuous.isClosedMap _ hop.isClosed_compl).isOpen_compl
  have t : 1 ∈ (galJ '' Uᶜ)ᶜ := by
    rintro ⟨σ, hσ, e⟩
    have : σ = 1 := Subtype.ext (WeilGroup.ext (e.trans (map_one gal).symm) σ.2.1)
    exact hσ (this.symm ▸ h1)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o t
  exact ⟨N, fun σ hσ => hU (by_contra fun hn => hN hσ ⟨σ, hn, rfl⟩)⟩

lemma exists_round (H : Level p) : ∃ K ≤ H, Round K := by
  obtain ⟨N, h⟩ := exists_below (H.isOpen.mem_nhds (one_mem H))
  exact ⟨_, h, round_below _⟩

lemma central_below {N : OpenNormalSubgroup (Gp p)} (h : gal g ∈ N) :
    Central (below N) g := by
  intro f
  let σ := g⁻¹ * (f⁻¹ * g * f)
  have hs : σ ∈ Cyc.J p := by
    rw [mem_J]
    constructor
    · simp only [σ, deg_mul, deg_inv]; abel
    · dsimp only [σ]
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (χ f)⁻¹,
        mul_assoc (χ g), inv_mul_cancel, mul_one, inv_mul_cancel]
  refine ⟨⟨σ, hs⟩, ?_, show g*f = f*g*σ by simp [σ, ← mul_assoc]⟩
  change gal σ ∈ N
  simp only [σ, map_mul, map_inv]
  refine mul_mem (inv_mem h) ?_
  simpa only [inv_inv] using! N.isNormal'.conj_mem _ h (gal f)⁻¹

/-- Sufficiently divisible *positive* natural numbers. -/
def periods : Filter ℕ where
  sets := {S | ∃ m, 0 < m ∧ ∀ n, 0 < n → m ∣ n → n ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨m, hm, h⟩ le
    exact ⟨m, hm, fun n a b => le (h n a b)⟩
  inter_sets := by
    rintro _ _ ⟨m, hm, h⟩ ⟨k, hk, g⟩
    exact ⟨m*k, mul_pos hm hk, fun n a b =>
      ⟨h n a ((dvd_mul_right ..).trans b), g n a ((dvd_mul_left ..).trans b)⟩⟩

lemma eventually_periods {P : ℕ → Prop} :
    (∀ᶠ n in periods, P n) ↔ ∃ m, 0 < m ∧ ∀ n, 0 < n → m ∣ n → P n := Iff.rfl

lemma eventually_pos : ∀ᶠ n in periods, 0 < n :=
  ⟨1, by decide, fun _ h _ => h⟩

lemma eventually_dvd {m : ℕ} (h : 0 < m) : ∀ᶠ n in periods, m ∣ n :=
  ⟨m, h, fun _ _ h => h⟩

instance : NeBot periods := by
  constructor
  intro h
  obtain ⟨m, hm, e⟩ := eventually_periods (P := fun _ => False) |>.mp (by simp [h])
  exact e m hm dvd_rfl

lemma tendsto_periods (σ : Gp p) :
    Tendsto (fun n => σ^n) periods (𝓝 1) := by
  intro S hS
  obtain ⟨U, hU, ho, h⟩ := mem_nhds_iff.mp hS
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h
  obtain ⟨m, hm, -, e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := N.toOpenSubgroup.toSubgroup) Subgroup.index_ne_zero_of_finite σ
  refine ⟨m, hm, ?_⟩
  rintro _ _ ⟨k,rfl⟩
  change σ^(m*k) ∈ S
  rw [pow_mul]
  exact hU (hN (pow_mem e _))

lemma eventually_central (H : Level p) (g : WeilGroup p) :
    ∀ᶠ m in periods, Central H (g^m) := by
  obtain ⟨N, h⟩ := exists_below (H.isOpen.mem_nhds (one_mem H))
  have ev : ∀ᶠ m in periods, gal g ^ m ∈ N :=
    tendsto_periods _ (N.isOpen.mem_nhds (one_mem N))
  filter_upwards [ev] with m hm
  rw [← map_pow] at hm
  exact (central_below hm).mono h

/-! ## A distinguished lift for the cyclotomic route -/

lemma exists_anchor (p : Nat.Primes) :
    ∃ g : WeilGroup p, g.deg = -1 ∧ χ g = 1 := by
  obtain ⟨g,hg⟩ := deg_surjective (p := p) (-1)
  obtain ⟨σ,hσ,e⟩ := Common.cyc_surjective_localInertia p (χ g)⁻¹
  change χ (ofInertia ⟨σ,hσ⟩) = _ at e
  refine ⟨g * ofInertia ⟨σ,hσ⟩, ?_, ?_⟩
  · rw [deg_mul, hg]; exact add_zero _
  · rw [map_mul, e, mul_inv_cancel]

/-- Any geometric Frobenius in the cyclotomic kernel. -/
def anchor (p : Nat.Primes) : WeilGroup p := (exists_anchor p).choose

lemma deg_anchor (p : Nat.Primes) : (anchor p).deg = -1 :=
  (exists_anchor p).choose_spec.1

lemma χ_anchor (p : Nat.Primes) : χ (anchor p) = 1 :=
  (exists_anchor p).choose_spec.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
