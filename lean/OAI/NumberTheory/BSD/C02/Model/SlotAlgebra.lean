module
public import OAI.NumberTheory.BSD.C02.Model.SumLim
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Box
public import OAI.NumberTheory.BSD.C02.Model.Active
public import OAI.NumberTheory.BSD.C02.Tape.Tint
import OAI.NumberTheory.BSD.C02.Model.DLen
import OAI.NumberTheory.BSD.C02.Model.BoxProof
import OAI.NumberTheory.RankCircuits.Rectangle.Local.Axes
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Shared implementation lemmas: slots and coefficients
-/

public section
noncomputable section
set_option autoImplicit false

/-!
## Ideal presentations of slot lattices

A slot lattice (as well as meets, joins and shifts of such lattices)
can be calculated with ideals in the coefficient ring, one for each
cell of each level. `Staged` records such a calculation. Comparisons
can be done directly on the ideals.
-/

namespace OAI.NumberTheory.BSD.C02

open Filter RankCircuits RankCircuits.WPrism
open scoped Pointwise

variable {F : NF}

namespace RingPrism

variable {p : Nat.Primes} (P : RingPrism p) (ι : Type)

/-- The coefficient ring `P.T F`, wrapped to keep typeclass inference
light during the slot lattice proofs. -/
@[expose] def C (F : NF) := P.T F

instance : CommRing (P.C F) := by unfold C; infer_instance

instance : Algebra P.R (P.C F) := (inferInstance : Algebra P.R (P.T F))

@[expose] def uC (F : NF) : P.C F := algebraMap P.R (P.C F) P.u

@[expose] def packC (F : NF) (ι : Type) :
    (ι × F.Ix → P.R) ≃ₗ[P.R] (ι → P.C F) :=
  P.pack F ι

set_option backward.isDefEq.respectTransparency false in
/-- Pack the coordinates into lanes of the coefficient ring, and test an ideal. -/
@[expose] def byIdeal (I : Ideal (P.C F)) : Submodule P.R (ι × F.Ix → P.R) :=
  (lanes ι (I.restrictScalars P.R)).comap (P.packC F ι).toLinearMap

set_option backward.isDefEq.respectTransparency false in
lemma mem_byIdeal {I : Ideal (P.C F)} {x : ι × F.Ix → P.R} :
    x ∈ P.byIdeal ι I ↔ ∀ i, (P.packC F ι x) i ∈ I :=
  mem_lanes

set_option backward.isDefEq.respectTransparency false in
lemma byIdeal_mono : Monotone (P.byIdeal (F := F) ι) :=
  fun _ _ h => Submodule.comap_mono <| lanes_mono ι (Submodule.restrictScalars_mono _ h)

variable (I J : Ideal (P.C F))

lemma byIdeal_top : P.byIdeal (F := F) ι ⊤ = ⊤ :=
  top_unique fun _ _ => (P.mem_byIdeal ι).mpr fun _ => trivial

lemma byIdeal_inf : P.byIdeal ι (I ⊓ J) = P.byIdeal ι I ⊓ P.byIdeal ι J := by
  ext x
  rw [Submodule.mem_inf, mem_byIdeal, mem_byIdeal, mem_byIdeal]
  exact forall_and

lemma byIdeal_sup : P.byIdeal ι (I ⊔ J) = P.byIdeal ι I ⊔ P.byIdeal ι J := by
  refine le_antisymm ?_ (sup_le (P.byIdeal_mono ι le_sup_left) (P.byIdeal_mono ι le_sup_right))
  intro x hx
  rw [mem_byIdeal] at hx
  choose y hy z hz e using fun i => Submodule.mem_sup.mp (hx i)
  obtain ⟨y, rfl⟩ := (P.packC F ι).surjective y
  obtain ⟨z, rfl⟩ := (P.packC F ι).surjective z
  exact Submodule.mem_sup.mpr ⟨y, (P.mem_byIdeal ι).mpr hy, z, (P.mem_byIdeal ι).mpr hz,
    (P.packC F ι).injective ((map_add ..).trans (funext e))⟩

lemma pack_smul (r : P.R) (x : ι × F.Ix → P.R) (i : ι) :
    P.packC F ι (r • x) i = algebraMap P.R (P.C F) r * P.packC F ι x i := by
  rw [map_smul, Pi.smul_apply]
  exact Algebra.smul_def r (P.packC F ι x i)

lemma smul_byIdeal (r : P.R) :
    r • P.byIdeal ι I = P.byIdeal ι (Ideal.span {algebraMap P.R (P.C F) r} * I) := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists, mem_byIdeal]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [pack_smul]
    exact Ideal.mem_span_singleton_mul.mpr ⟨_, (P.mem_byIdeal ι).mp hy i, rfl⟩
  · intro h
    choose y hy e using fun i => Ideal.mem_span_singleton_mul.mp (h i)
    obtain ⟨y, rfl⟩ := (P.packC F ι).surjective y
    exact ⟨y, (P.mem_byIdeal ι).mpr hy, (P.packC F ι).injective
      (funext fun i => (P.pack_smul ι r y i).trans (e i))⟩

lemma pSub_byIdeal (k : ℕ) :
    P.pSub k = P.byIdeal (F := F) ι (Ideal.span {(p.val : P.C F)^k}) := by
  rw [pSub, ← P.byIdeal_top, smul_byIdeal, Ideal.mul_top, map_pow, map_natCast]

lemma liftSub_byIdeal (k d : ℕ) :
    P.liftSub k d (P.byIdeal ι I) =
      P.byIdeal ι (Ideal.span {P.uC F ^ d} * I ⊔ Ideal.span {(p.val : P.C F)^k}) := by
  rw [liftSub, smul_byIdeal, pSub_byIdeal, byIdeal_sup, map_pow, uC]

set_option backward.isDefEq.respectTransparency false in
lemma dlen_byIdeal [Finite ι] :
    P.dlen ⊤ (P.byIdeal ι I) = Nat.card ι * P.dlen ⊤ I := by
  rw [byIdeal, dlen_comap, Submodule.map_top, LinearEquiv.range]
  have e : lanes ι (⊤ : Submodule P.R (P.C F)) = ⊤ :=
    top_unique fun _ _ _ _ => trivial
  rw [dlen_eq, ← e, rix_lanes, Nat.cast_pow, Real.log_pow, mul_assoc, mul_div_assoc]
  rfl

end RingPrism

/-! ### Lattice presentation -/

variable {s : Scale} {K : NF} {v : K.Pl}

namespace Tower

variable (T : Tower v) {X : Coord s} {k : ℕ}

/-- Sequences of ideals presenting a lattice. -/
abbrev IdealSeq (F : NF) := (n : ℕ+) → Cell n → Ideal ((T.P n).C F)

@[expose] def Staged (L : T.Lat (X.base F) k) (a : T.IdealSeq F) : Prop :=
  ∀ᶠ n in divF, ∀ c, L.app n c = (T.P n).byIdeal (X n) (a n c)

namespace Staged

variable {T} {L M : T.Lat (X.base F) k} {a b : T.IdealSeq F}

lemma congr (l : T.Staged L a) (h : ∀ᶠ n in divF, ∀ c, a n c = b n c) : T.Staged L b := by
  filter_upwards [l, h] with n e h c
  rw [e c, h c]

lemma le (l : T.Staged L a) (m : T.Staged M b)
    (h : ∀ᶠ n in divF, ∀ c, a n c ≤ b n c) : L ≤ M := by
  rw [Lat.le_def]
  filter_upwards [l, m, h] with n e f h c
  rw [e c, f c]
  exact (T.P n).byIdeal_mono _ (h c)

lemma eq (l : T.Staged L a) (m : T.Staged M b)
    (h : ∀ᶠ n in divF, ∀ c, a n c = b n c) : L = M := by
  apply Lat.ext
  filter_upwards [l, m, h] with n e f h c
  rw [e c, f c, h c]

lemma top : T.Staged (⊤ : T.Lat (X.base F) k) (fun _ _ => ⊤) := by
  filter_upwards [Lat.eventually_top T (X.base F) k] with n e c
  rw [e c, RingPrism.byIdeal_top]

lemma inf (l : T.Staged L a) (m : T.Staged M b) :
    T.Staged (L ⊓ M) (fun n c => a n c ⊓ b n c) := by
  filter_upwards [l, m, L.eventually_inf M] with n e f h c
  rw [h c, e c, f c, RingPrism.byIdeal_inf]

lemma sup (l : T.Staged L a) (m : T.Staged M b) :
    T.Staged (L ⊔ M) (fun n c => a n c ⊔ b n c) := by
  filter_upwards [l, m, L.eventually_sup M] with n e f h c
  rw [h c, e c, f c, RingPrism.byIdeal_sup]

lemma finset_inf {ι : Type} {f : ι → T.Lat (X.base F) k} {g : ι → T.IdealSeq F}
    (l : ∀ i, T.Staged (f i) (g i)) (s₀ : Finset ι) :
    T.Staged (s₀.inf f) (fun n c => s₀.inf (fun i => g i n c)) := by
  classical
  induction s₀ using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using top
  | insert i _ _ ih => simpa only [Finset.inf_insert] using (l i).inf ih

set_option backward.isDefEq.respectTransparency false in
lemma sumLim_col [LatFacts] (l : T.Staged L a) :
    SumLim s v.1 (fun n c => (Fintype.card (X n) : ℝ) * (T.P n).dlen ⊤ (a n c)) L.col := by
  refine L.sumLim_col.congr ?_
  filter_upwards [l] with n e c
  rw [e c, RingPrism.dlen_byIdeal, Nat.card_eq_fintype_card]

set_option backward.isDefEq.respectTransparency false in
lemma comap_scalar (l : T.Staged L a) (z : ℕ+ → ℤ) :
    T.Staged (L.comap (Tbl.scalar _ z))
      (fun n c => Submodule.comap (LinearMap.mulLeft _ (z n : (T.P n).C F)) (a n c)) := by
  filter_upwards [l, L.eventually_comap (Tbl.scalar _ z)] with n e f c
  ext x
  rw [f c, e c, Submodule.mem_comap, act_scalar, RingPrism.mem_byIdeal, RingPrism.mem_byIdeal]
  refine forall_congr' fun i => ?_
  rw [RingPrism.pack_smul, map_intCast]
  rfl

end Staged

variable (F)

@[expose] def pIdeal (k : ℕ) (n : ℕ+) : Ideal ((T.P n).C F) :=
  Ideal.span {(v.1.val : (T.P n).C F)^(n.val * k)}

@[expose] def dIdeal (D : ℝ) : T.IdealSeq F :=
  fun n c => Ideal.span {(T.P n).uC F ^ T.d D n c}

lemma Staged.shift {T : Tower v} {F : NF} {L : T.Lat (X.base F) k} {a : T.IdealSeq F}
    (l : T.Staged L a) (D : ℝ) :
    T.Staged (L.shift D) (fun n c => T.dIdeal F D n c * a n c ⊔ T.pIdeal F k n) := by
  filter_upwards [l, L.eventually_shift D] with n e f c
  rw [f c, e c, RingPrism.liftSub_byIdeal]
  rfl

variable (X k)

lemma rect_byIdeal (D : ℝ) (n : ℕ+) (c : Cell n) :
    T.rect (X.base F) k D n c =
      (T.P n).byIdeal (X n) (T.dIdeal F D n c ⊔ T.pIdeal F k n) := by
  rw [rect, ← (T.P n).byIdeal_top (F := F) (X n), RingPrism.liftSub_byIdeal, Ideal.mul_top]
  rfl

lemma staged_anchor (D : ℝ) :
    T.Staged (T.anchor (X.base F) k D) (fun n c => T.dIdeal F D n c ⊔ T.pIdeal F k n) := by
  filter_upwards [T.eventually_anchor (X.base F) k D] with n e c
  rw [e c, rect_byIdeal]

variable {F}

@[expose] def thick (h : ℝ) (n : ℕ+) : ℕ := ⌈(n : ℝ) * h⌉₊

@[expose] def slotFactor (leF : F ≤ K) (B : Box) (A : Finset F.Gal)
    (n : ℕ+) (c : Cell n) : (T.P n).C F :=
  T.slotβ leF B A n c

@[expose] def slotBox (leF : F ≤ K) (B : Box) (A : Finset F.Gal) (D : ℝ) : T.IdealSeq F :=
  fun n c => box (T.slotFactor leF B A n c ^ thick B.h n)
    ((T.P n).uC F ^ T.d D n c)

lemma dIdeal_le (leF : F ≤ K) (B : Box) (A : Finset F.Gal) (D : ℝ) (n : ℕ+) (c : Cell n) :
    T.dIdeal F D n c ≤ T.slotBox leF B A D n c :=
  (Ideal.span_singleton_le_iff_mem _).mpr (box_right _ _)

set_option backward.isDefEq.respectTransparency false in
lemma staged_slot (leF : F ≤ K) (X : Coord s) (k : ℕ) (B : Box) (A : Finset F.Gal) (D : ℝ) :
    T.Staged (T.slot leF X k B A D)
      (fun n c => T.slotBox leF B A D n c ⊔ T.pIdeal F k n) := by
  filter_upwards [T.eventually_slot leF X k B A D] with n h c
  have e : T.slotKer leF X B A D n c =
      (T.P n).byIdeal (X n) (T.slotBox leF B A D n c) := rfl
  rw [h c, e, rect_byIdeal, ← RingPrism.byIdeal_sup, ← sup_assoc,
    sup_eq_left.mpr (T.dIdeal_le ..)]

end Tower
end OAI.NumberTheory.BSD.C02

/-!
## Slot algebra and timing

A slot on an active frequency cell uses a block factor, the product
of the branch factors in the chosen colors. We calculate rectangle
lengths for the block factor, using prism theory.

The first part is mostly algebra at one level; estimates relating exponents
across levels come at the end.
-/

namespace OAI.NumberTheory.BSD.C02

open RankCircuits RankCircuits.WPrism

variable {p : Nat.Primes} {F : NF} {w : FinEmb F p}
  {P : RingPrism p}

namespace BranchPacket

variable (B : BranchPacket P w) (j : Shift P.J) (A : Finset F.Gal)

@[expose] def factor (σ : F.Gal) : P.C F :=
  B.β (j,σ)

/-- The product for a block of colors. -/
@[expose] def block : P.C F :=
  ∏ σ ∈ A, B.factor j σ

lemma block_univ :
    B.block j Finset.univ = algebraMap P.R (P.C F) (P.Xi j) :=
  B.prod_beta j

lemma block_dvd {A A' : Finset F.Gal} (h : A ⊆ A') :
    B.block j A ∣ B.block j A' :=
  Finset.prod_dvd_prod_of_subset A A' (B.factor j) h

lemma block_switch :
    box (B.block j A) (p.val : P.C F) = box (B.block j A) (P.uC F ^ P.e j) := by
  have d := B.block_dvd j (Finset.subset_univ A)
  rw [block_univ] at d
  exact B.bp.box_switch d

include B in
lemma bi_p_u : Bi (p.val : P.C F) (P.uC F) :=
  B.bp.axes

private lemma bi_factor_u (σ : F.Gal) : Bi (B.factor j σ) (P.uC F) :=
  B.bp.beta_U _

private lemma bi_factor_p (σ : F.Gal) : Bi (B.factor j σ) (p.val : P.C F) :=
  B.bp.beta_pi _

lemma bi_block_u : Bi (B.block j A) (P.uC F) :=
  (bi_prod B.bi_p_u.right (fun σ _ => (B.bi_factor_u j σ).symm)).symm

lemma bi_block_p : Bi (B.block j A) (p.val : P.C F) :=
  (bi_prod B.bi_p_u.left (fun σ _ => (B.bi_factor_p j σ).symm)).symm

private lemma mult_block_u : mult (B.block j A) (P.uC F) = P.q ^ A.card := by
  have h (σ) : mult (P.uC F) (B.factor j σ) = P.q :=
    (mult_comm ..).trans (B.bp.mult_beta_U _)
  rw [mult_comm, block, mult_prod (fun σ _ => (B.bi_factor_u j σ).symm)]
  simp only [h, Finset.prod_const]

private lemma mult_block_p :
    mult (B.block j A) (p.val : P.C F) = P.q ^ (A.card * P.e j) := by
  rw [mult, block_switch, ← mult, (B.bi_block_u j A).mult_pow, mult_block_u, pow_mul]

set_option backward.isDefEq.respectTransparency false in
lemma dLen_block_u (m d : ℕ) :
    P.DLen ⊤ (box (B.block j A ^ m) (P.uC F ^ d)) (A.card * m * d * P.μ) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  apply P.dLen_of_q_pow
  rw [← mult, (B.bi_block_u j A).mult_powers, mult_block_u,
      mul_assoc, pow_mul _ A.card]

set_option backward.isDefEq.respectTransparency false in
lemma dLen_block_p (m k : ℕ) :
    P.DLen ⊤ (box (B.block j A ^ m) ((p.val : P.C F)^k))
      (A.card * P.e j * m * k * P.μ) := by
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  apply P.dLen_of_q_pow
  rw [← mult, (B.bi_block_p j A).mult_powers, mult_block_p,
      mul_assoc _ m k, pow_mul _ (A.card * P.e j)]

lemma p_mem {m k d : ℕ} (hm : m ≤ k) (hd : d ≤ (k - m + 1) * P.e j) :
    (p.val : P.C F)^k ∈ box (B.block j A ^ m) (P.uC F ^ d) := by
  refine power_box ?_ hm hd
  rw [← block_switch]
  exact box_right _ _

lemma u_mem {m k d : ℕ} (hd : (k + m) * P.e j ≤ d) :
    P.uC F ^ d ∈ box (B.block j A ^ m) ((p.val : P.C F)^k) := by
  refine Ideal.mem_of_dvd _ (pow_dvd_pow _ hd) ?_
  rw [mul_comm (k + m), pow_mul]
  refine box_pow ?_ (by omega)
  rw [block_switch]
  exact box_right _ _

end BranchPacket

/-! ### Active and inactive formulas -/

namespace Tower

variable {K : NF} {v : K.Pl}
  (T : Tower v) (leF : F ≤ K)
  (B : Box) (A : Finset F.Gal) (D : ℝ)
  {n : ℕ+} {c : Cell n}

/-- Shifts supported at level n. -/
abbrev Idx (n : ℕ+) := Shift (T.P n).J

/-- A band is lit in a cell when it has an active supported shift there. -/
@[expose] def Lit (I : Band) (c : Cell n) : Prop :=
  ∃ j : T.Idx n, Active v.1 I j.val (c.left v.1)

lemma Lit.mono {T : Tower v} {I I' : Band} (h : T.Lit I c) (e : I ≤ I') :
    T.Lit I' c := by
  obtain ⟨j, hj⟩ := h
  exact ⟨j, hj.mono e⟩

open Filter in
lemma eventually_lit (I : Band) :
    ∀ᶠ n in divF, ∀ c : Cell n,
      T.Lit I c ↔ ∃ j, Active v.1 I j (c.left v.1) := by
  filter_upwards [T.eventually_active_le I] with n h c
  exact ⟨fun ⟨_, e⟩ => ⟨_, e⟩, fun ⟨j, e⟩ => ⟨⟨j, h c j e⟩, e⟩⟩

lemma slotFactor_eq {j : T.Idx n}
    (h : Active v.1 B.band j.val (c.left v.1)) :
    T.slotFactor leF B A n c = (T.packet n leF).block j A :=
  T.slotβ_of_active leF B A c h

lemma slotBox_eq {j : T.Idx n}
    (h : Active v.1 B.band j.val (c.left v.1)) :
    T.slotBox leF B A D n c =
      box ((T.packet n leF).block j A ^ thick B.h n) ((T.P n).uC F ^ T.d D n c) := by
  rw [slotBox, T.slotFactor_eq leF B A h]

lemma slotFactor_one (h : ¬ T.Lit B.band c) :
    T.slotFactor leF B A n c = 1 :=
  T.slotβ_of_inactive leF B A c h

lemma slotBox_top (h : ¬ T.Lit B.band c) :
    T.slotBox leF B A D n c = ⊤ := by
  rw [slotBox, T.slotFactor_one leF B A h, one_pow, Ideal.eq_top_iff_one]
  exact box_left _ _

lemma bi_slotFactor (c : Cell n) :
    Bi (T.slotFactor leF B A n c) ((T.P n).uC F) := by
  by_cases h : T.Lit B.band c
  · obtain ⟨j, hj⟩ := h
    rw [T.slotFactor_eq leF B A hj]
    exact (T.packet n leF).bi_block_u j A
  · rw [T.slotFactor_one leF B A h]
    exact (bi_one (T.packet n leF).bi_p_u.right).symm

variable {s : Scale}

lemma slot_top_of_nonpos (X : Coord s) (k : ℕ) (hd : D ≤ 0) :
    T.slot leF X k B A D = ⊤ := by
  apply top_unique
  exact le_trans (by simpa only [anchor_zero] using T.anchor_anti (X.base F) k hd)
    (T.anchor_le_slot leF X k B A D)

open Filter in
lemma slot_le_of_box (X : Coord s) (k : ℕ)
    {B B' : Box} {A A' : Finset F.Gal} {D D' : ℝ}
    (h : ∀ᶠ n in divF, ∀ c, T.slotBox leF B A D n c ≤ T.slotBox leF B' A' D' n c) :
    T.slot leF X k B A D ≤ T.slot leF X k B' A' D' :=
  (T.staged_slot leF X k B A D).le (T.staged_slot ..) <|
    h.mono fun _ hn c => sup_le_sup (hn c) le_rfl

end Tower

/-! ### Timing estimates -/

namespace Tower

open Real Filter Topology

lemma thick_mono {a b : ℝ} (h : a ≤ b) (n : ℕ+) :
    thick a n ≤ thick b n :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_left h (by positivity))

lemma tendsto_thick {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n => (thick a n : ℝ) / n) divF (𝓝 a) := by
  have hi : Tendsto (fun n : ℕ+ => a + 1 / (n : ℝ)) divF (𝓝 a) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_real)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi ?_ ?_ <;>
    intro n <;> dsimp only [thick] <;> cash [show 0 < (n : ℝ) by positivity]

private lemma log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

variable {K : NF} {v : K.Pl} (T : Tower v) (I : Band)

private lemma active_steps {n : ℕ+} {c : Cell n} {j : T.Idx n}
    (h : Active v.1 I j.val (c.left v.1)) :
    let z := (T.P n).e j * (T.P n).μ
    Real.log v.1.val * I.lower * c.left v.1 ≤ z ∧
      z ≤ Real.log v.1.val * I.upper * c.left v.1 := by
  dsimp only
  rw [(T.P n).e_mul, zpow_neg]
  have hp : 0 < (v.1.val : ℝ) := by exact_mod_cast v.1.property.pos
  constructor
  · cash only [zpow_pos hp j.val, log_pos v.1, h.2, I.lower_pos]
  · cash only [zpow_pos hp j.val, log_pos v.1, h.1, I.upper_pos]

variable {D : ℝ}

/-- Translate a lower bound on the number of spare layers into
a comparison between steps and duration on all active cells. -/
private lemma short_layers (f : ℕ+ → ℕ)
    (h : ∀ᶠ n in divF, n * D ≤ f n * Real.log v.1.val * I.lower) :
    ∀ᶠ n in divF, ∀ (c : Cell n) (j : T.Idx n), Active v.1 I j.val (c.left v.1) →
      T.d D n c ≤ f n * (T.P n).e j := by
  rcases le_or_gt D 0 with hD|hD
  · exact .of_forall fun _ _ _ _ => by rw [T.d_nonpos _ hD]; exact Nat.zero_le _
  filter_upwards [h, T.d_short D hD 0] with n h d c j hj
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul,
      ← mul_le_mul_iff_left₀ (T.P n).μ_pos, mul_assoc (f n : ℝ)]
  calc
    _ ≤ (n : ℝ) * D * c.left v.1 := by cash only [d c]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right h (c.left_pos v.1).le).trans ?_
      rw [mul_assoc (f n : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.active_steps I hj).1 (by positivity)

/-- Closed duration bound for crossings. Here the integer power
expansion saves a layer, compensating for endpoint rounding. -/
lemma cross_layers {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (h : D ≤ (b-a) * Real.log v.1.val * I.lower) :
    ∀ᶠ n in divF, ∀ (c : Cell n) (j : T.Idx n), Active v.1 I j.val (c.left v.1) →
      T.d D n c ≤ (thick b n - thick a n + 1) * (T.P n).e j := by
  refine T.short_layers I (fun n => thick b n - thick a n + 1) (.of_forall fun n => ?_)
  rw [Nat.cast_add, Nat.cast_sub (thick_mono hb n), Nat.cast_one]
  have hn : 0 < (n : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left h hn.le).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ I.lower_pos.le
  refine mul_le_mul_of_nonneg_right ?_ (log_pos v.1).le
  cash only [ha, hn] unfold [thick]

/-- Short duration bound for radix action. -/
lemma radix_layers (hD : 0 ≤ D) {m k : ℕ+ → ℕ} {a t : ℝ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) divF (𝓝 a))
    (hk : Tendsto (fun n => k n * Real.log v.1.val / n) divF (𝓝 t))
    (h : D < (t - a * Real.log v.1.val) * I.lower) :
    ∀ᶠ n in divF, ∀ (c : Cell n) (j : T.Idx n), Active v.1 I j.val (c.left v.1) →
      m n ≤ k n ∧ T.d D n c ≤ (k n - m n + 1) * (T.P n).e j := by
  have e : ∀ᶠ n in divF, m n ≤ k n ∧
      n * D ≤ (↑(k n - m n + 1 : ℕ) : ℝ) * Real.log v.1.val * I.lower := by
    filter_upwards [((hk.sub (hm.mul_const _)).mul_const _).eventually (lt_mem_nhds h)]
      with n hn
    rw [div_mul_eq_mul_div, ← sub_div, ← sub_mul, div_mul_eq_mul_div,
      lt_div_iff₀ (by positivity)] at hn
    have l : m n ≤ k n := by
      cash only [hn, hD, log_pos v.1, I.lower_pos]
    refine ⟨l, ?_⟩
    rw [Nat.cast_add, Nat.cast_sub l, Nat.cast_one]
    cash only [hn, log_pos v.1, I.lower_pos]
  filter_upwards [e, T.short_layers I (fun n => k n - m n + 1) (e.mono fun _ hn => hn.2)]
    with n e g c j hj using ⟨e.1, g c j hj⟩

/-- Long duration bound for radix action. -/
lemma long_layers (hD : 0 ≤ D) {m k : ℕ+ → ℕ} {a t : ℝ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) divF (𝓝 a))
    (hk : Tendsto (fun n => k n * Real.log v.1.val / n) divF (𝓝 t))
    (h : (t + a * Real.log v.1.val) * I.upper < D) :
    ∀ᶠ n in divF, ∀ (c : Cell n) (j : T.Idx n), Active v.1 I j.val (c.left v.1) →
      (k n + m n) * (T.P n).e j ≤ T.d D n c := by
  obtain ⟨b, h, hb⟩ := exists_between h
  filter_upwards [((hk.add (hm.mul_const _)).mul_const _).eventually (gt_mem_nhds h),
    T.d_approx D hD _ (sub_pos.mpr hb)] with n hn d c j hj
  rw [div_mul_eq_mul_div, ← add_div, ← add_mul, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)] at hn
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_add,
      ← mul_le_mul_iff_left₀ (T.P n).μ_pos, mul_assoc]
  calc
    _ ≤ ((k n : ℝ) + m n) * (Real.log v.1.val * I.upper * c.left v.1) :=
      mul_le_mul_of_nonneg_left (T.active_steps I hj).2 (by positivity)
    _ ≤ b * n * c.left v.1 := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn.le (c.left_pos v.1).le
    _ ≤ _ := by cash only [(abs_le.mp (d c)).1, hb, c.one_le_left v.1]

end Tower
end OAI.NumberTheory.BSD.C02

/-!
## Coefficient and cluster formulas
-/

namespace OAI.NumberTheory.BSD.C02

open RankCircuits RankCircuits.WPrism

variable {p : Nat.Primes} {F K : NF} {v : K.Pl}

/-- The cluster of colors above a color of the subfield. -/
@[expose] def clusterColors (leF : F ≤ K) (σ : F.Gal) : Finset K.Gal :=
  (Tint.mk F σ).colors leF

lemma mem_cluster (leF : F ≤ K) (σ : F.Gal) (τ : K.Gal) :
    τ ∈ clusterColors leF σ ↔ NF.res leF τ = σ :=
  Tint.mem_colors _ _ _

lemma mem_cluster_iff (leF : F ≤ K) (σ : F.Gal) (τ : K.Gal) :
    τ ∈ clusterColors leF σ ↔
    ∀ x, τ (NF.inclusion leF x) = NF.inclusion leF (σ x) := by
  rw [mem_cluster]
  constructor
  · rintro rfl x
    exact (NF.res_inclusion leF τ x).symm
  · exact fun h => AlgEquiv.ext fun x => (NF.inclusion leF).injective
      ((NF.res_inclusion leF τ x).trans (h x))

namespace RingPrism

variable (P : RingPrism p)

@[expose] def mapC (f : F →ₐ[ℚ] K) : P.C F →+* P.C K :=
  P.coeffMap f

@[expose] def inclC (leF : F ≤ K) : P.C F →+* P.C K :=
  P.mapC (NF.inclusion leF)

lemma mapC_algebraMap (f : F →ₐ[ℚ] K) (x : P.R) :
    P.mapC f (algebraMap P.R (P.C F) x) = algebraMap P.R (P.C K) x :=
  Over.lift_ofL ..

lemma inclC_u (leF : F ≤ K) : P.inclC leF (P.uC F) = P.uC K :=
  P.mapC_algebraMap ..

open NumberField

/-- Inclusion of integer coefficients. -/
@[expose] def ofO (F : NF) : 𝓞 F →+* P.C F :=
  Over.ofR P.R

lemma mapC_ofO (f : F →ₐ[ℚ] K) (x : 𝓞 F) :
    P.mapC f (P.ofO F x) = P.ofO K (RingOfIntegers.mapRingHom f.toRingHom x) :=
  Over.lift_ofR ..

end RingPrism

lemma SimPrism.inclC_factor (S : SimPrism v) (leF : F ≤ K)
    (j : Shift S.J) (σ : F.Gal) :
    S.inclC leF ((S.packet leF).factor j σ) =
      (S.packet le_rfl).block j (clusterColors leF σ) :=
  S.cluster leF le_rfl j σ _ (mem_cluster_iff leF σ)

lemma BranchPacket.factor_dvd {w : FinEmb F p} {P : RingPrism p}
    (B : BranchPacket P w) (j : Shift P.J)
    {σ : F.Gal} {A : Finset F.Gal} (h : σ ∈ A) :
    B.factor j σ ∣ B.block j A :=
  Finset.dvd_prod_of_mem _ h

end OAI.NumberTheory.BSD.C02
