module
public import OAI.NumberTheory.HeckeWeil.EN.Registers
public import OAI.NumberTheory.HeckeWeil.Tile.Box

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Tape

open Filter Topology OAI.NumberTheory.HeckeWeil NumberField OAI.NumberTheory.HeckeWeil.Ent

/-- Fixed free ultrafilter. -/
def U : Ultrafilter ℕ := Filter.hyperfilter ℕ

/-- U as filter. -/
abbrev limFilter : Filter ℕ := U

lemma limFilter_le : limFilter ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact hyperfilter_le_cofinite

/-- Factorial level. -/
def n (i : ℕ) : ℕ := (i + 1).factorial

lemma n_pos (i) : 0 < n i := Nat.factorial_pos _

lemma n_pos_real (i) : 0 < (n i : ℝ) := Nat.cast_pos.mpr (n_pos i)

lemma tendsto_n : Tendsto n limFilter atTop :=
  tendsto_atTop_mono (f := id)
    (fun i => (Nat.le_succ i).trans (Nat.self_le_factorial _))
    (tendsto_id'.mpr limFilter_le)

lemma tendsto_n_real : Tendsto (fun i => (n i : ℝ)) limFilter atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_n

lemma tendsto_const_div_n (c : ℝ) :
    Tendsto (fun i => c / (n i : ℝ)) limFilter (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_n_real

lemma eventually_dvd_n (k : ℕ) (hk : 0 < k) : ∀ᶠ i in limFilter, k ∣ n i :=
  ((eventually_ge_atTop k).filter_mono limFilter_le).mono fun _ h =>
    Nat.dvd_factorial hk (h.trans (Nat.le_succ _))

def lg (p : Nat.Primes) : ℝ := Real.log p

lemma lg_pos (p : Nat.Primes) : 0 < lg p :=
  Real.log_pos (by exact_mod_cast p.prop.one_lt)

/-- Bounded positive data admit a limit. -/
lemma tendsto_lim {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hb : ∃ C, ∀ᶠ i in limFilter, f i ≤ C) :
    Tendsto f limFilter (𝓝 (limFilter.limUnder f)) := by
  obtain ⟨C, h⟩ := hb
  apply tendsto_nhds_limUnder
  have h' : Set.Icc 0 C ∈ (U.map f : Filter ℝ) :=
    show ∀ᶠ i in limFilter, f i ∈ Set.Icc 0 C from
    h.mono (fun i hi => ⟨hf i, hi⟩)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr h')
  exact ⟨x, hx⟩

/-- Scale parameter: positive multiplicities, subexponential. -/
structure WeightPlan where
  val : ℕ → ℕ
  pos : ∀ i, 0 < val i
  subexp : Tendsto (fun i => Real.log (val i) / n i) limFilter (𝓝 0)

lemma WeightPlan.pos_real (M : WeightPlan) (i) : 0 < (M.val i : ℝ) :=
  Nat.cast_pos.mpr (M.pos i)

/-- Scale with fixed U, weight `1/(n M)`. -/
abbrev WeightPlan.scale (M : WeightPlan) : Scale where
  idx := ℕ
  ul := U
  weight i := ((n i : ℝ) * M.val i)⁻¹
  nonneg _ := by positivity

/-- I-th tape has this modulus. -/
@[ext] structure Modulus where
  val : ℕ → ℕ
  pos : ∀ i, 0 < val i
  bd : ∃ C, ∀ᶠ i in limFilter, Real.log (val i) / n i ≤ C

namespace Modulus

variable (N : Modulus)

instance (i : ℕ) : NeZero (N.val i) := ⟨(N.pos i).ne'⟩

def width : ℝ := limFilter.limUnder fun i => Real.log (N.val i) / n i

lemma pos_real (i) : 0 < (N.val i : ℝ) := Nat.cast_pos.mpr (N.pos i)

lemma one_le_real (i) : 1 ≤ (N.val i : ℝ) := by exact_mod_cast N.pos i

lemma tendsto_width : Tendsto (fun i => Real.log (N.val i) / n i) limFilter (𝓝 N.width) :=
  tendsto_lim (fun i => div_nonneg (Real.log_nonneg (N.one_le_real i)) (by positivity)) N.bd

lemma width_nonneg : 0 ≤ N.width :=
  ge_of_tendsto' N.tendsto_width fun i =>
    div_nonneg (Real.log_nonneg (N.one_le_real i)) (by positivity)

end Modulus

/-- Index sets of size `O(M)`, possibly empty. -/
structure Dim (M : WeightPlan) where
  idx : ℕ → Type
  [fintype : ∀ i, Fintype (idx i)]
  bd : ∃ C : ℝ, ∀ᶠ i in limFilter, (Fintype.card (idx i) : ℝ) / M.val i ≤ C

attribute [instance] Dim.fintype

variable {M : WeightPlan}

namespace Dim

variable (d : Dim M)

def ratio : ℝ := limFilter.limUnder fun i => (Fintype.card (d.idx i) : ℝ) / M.val i

lemma tendsto_ratio :
    Tendsto (fun i => (Fintype.card (d.idx i) : ℝ) / M.val i) limFilter (𝓝 d.ratio) :=
  tendsto_lim (fun _ => by positivity) d.bd

lemma ratio_nonneg : 0 ≤ d.ratio :=
  ge_of_tendsto' d.tendsto_ratio fun _ => by positivity

end Dim

section

variable (F : Type) [Field F] [NumberField F] (d : Dim M) (N : Modulus)

/-- Tape label at index `i`. -/
abbrev Cell (i : ℕ) := d.idx i → Tile.Box F (N.val i)

lemma card_cell (i) :
    Nat.card (Cell F d N i) = (N.val i ^ Module.finrank ℚ F) ^ Fintype.card (d.idx i) := by
  unfold Cell Tile.Box
  rw [Nat.card_fun, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Tile.card_I]

lemma tendsto_cost :
    Tendsto (M.scale.cost (Cell F d N)) limFilter (𝓝 (d.ratio * absDeg F * N.width)) := by
  refine ((d.tendsto_ratio.mul_const _).mul N.tendsto_width).congr (fun i => ?_)
  unfold Scale.cost
  rw [card_cell, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  dsimp only [WeightPlan.scale, absDeg]
  rw [mul_inv_rev]
  ring

/-- Register for the tapes. -/
abbrev label : Reg M.scale where
  carrier := Cell F d N
  bd := ⟨_, (tendsto_cost F d N).eventually (ge_mem_nhds (lt_add_one _))⟩

lemma rate_label :
    (label F d N).rate = d.ratio * absDeg F * N.width :=
  tendsto_nhds_unique (label F d N).tendsto_rate (tendsto_cost F d N)

/-- Integer lattice vectors. -/
abbrev Vec (i : ℕ) := d.idx i → 𝓞 F

/-- Reduce to tape. -/
def encode (i : ℕ) : Vec F d i →+ Cell F d N i where
  toFun x j := Tile.code F (N.val i) (x j)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

variable {F d N} {i : ℕ}

/-- Literal representative. -/
def read (x : Cell F d N i) : Vec F d i := fun j => Tile.read (x j)

lemma encode_read (x : Cell F d N i) : encode F d N i (read x) = x :=
  funext fun _ => Tile.code_read _

end

end OAI.NumberTheory.BSD.RADCOM.Tape
