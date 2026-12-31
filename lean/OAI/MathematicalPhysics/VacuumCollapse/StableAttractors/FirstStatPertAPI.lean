module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.Pert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatVertAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Base
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Mass.CohBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRaySolve
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ClosePass -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfUnary -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstHalfPacketAPI -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Estimates for the perturbative iteration and metric inputs

Work on the real multilinear extensions; no dependence on packets for
polynomiality. On packets:
* `Boost.baseAt`: partial sum of metric inputs acts as a multiplier, at
  budget price. Each piece has a slice-price estimate paying for Bernstein.
* `Light`: operator K small after a right solution, at a frequency where
  the unperturbed equation errors are very small. Applied to quadratic
  vertices with separated lower input (also with cubic and mass terms on hard
  frequencies).
* `Price.pert_of_ray`: Picard iteration preserves any gain after the
  right solution. `Price.pert_error`: solves up to a very small error.
* `Solid`, `SolidFam`: separate, softer estimates for continuity and
  symmetry.
* `Pass.of_ray`: if both a source and its unperturbed solution are small,
  we can absorb the source. Used for example after bilinear gains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive
attribute [local instance] StableAttractors.First.finite_mat4

public section
noncomputable section
set_option autoImplicit false

namespace First
open scoped StableAttractors.Price

open Stat

namespace Stat

section Polynomial

open Poly renaming Map → Deg

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem deg_baseAt [Trial] (b : ℝ) : Deg 1 (baseAt b) := /-impl-/
  .sum (f := fun j (p : Inlet) => p.piece j) _ fun j _ => (.eval (Deg.id (E := Inlet)).fst j)

theorem deg_base [Trial] : Deg 1 base := /-impl-/
  deg_baseAt _

theorem continuous_baseAt [Trial] (b : ℝ) : Continuous (baseAt b) := /-impl-/
  continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst

theorem continuous_base [Trial] : Continuous base := /-impl-/
  continuous_baseAt Iexp

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Map.KOp {n : ℕ} {w : E → Met} (hw : Deg n w) (g : Met) (M : MOp) :
    Deg (n+n) (fun p => Stat.KOp g M (w p)) := /-impl-/ by
  unfold Stat.KOp
  exact ((((hw.linear (Tay.Qop g)).const_smul 2).mono (show n ≤ n+n by omega)).add
    ((hw.bilinear hw (Tay.Top g)).const_smul 3)).add (.const M)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Map.pert {n : ℕ} {K : E → MOp} (h : Deg n K) (k : ℕ) (R : MOp) :
    Deg (k*n) (fun p => Stat.pert k R (K p)) := /-impl-/ by
  induction k with
  | zero => simp only [pert_zero]; exact .const _
  | succ k ih =>
    rw [Nat.succ_mul, add_comm (k*n)]
    let C : MOp →ₗ[ℝ] MOp →ₗ[ℝ] MOp := LinearMap.llcomp ℝ Met Met Met
    refine (((Deg.const LinearMap.id).sub (h.bilinear ih C)).linear (C R)).congr fun p => ?_
    apply LinearMap.ext
    intro f
    rw [pert_succ_apply]
    rfl

end Polynomial

theorem KOp_apply (g : Met) (M : MOp) (w v : Met) :
    KOp g M w v = (2:ℝ) • Tay.Qop g w v + (3:ℝ) • Tay.Top g w w v + M v := rfl

theorem Qw_apply (g w u v : Met) :
    Qw g w u v = Tay.Qop g u v + (3:ℝ) • Tay.Top g w u v := rfl

end Stat

variable [Run]
attribute [local instance] Run.curr

section Base
namespace Stat

-- begin internal

omit [Run] in
private theorem cut_ord [Trial] : Monotone cut := by
  intro a b h
  have g := Real.rpow_le_rpow_of_exponent_le one_lt_freq.le h
  exact Nat.findGreatest_mono (fun _ h => le_trans h g) (Nat.floor_mono g)

-- end internal

theorem cut_small (e : ℝ) : N.Bd 0 (Nat.cast (R := ℝ) (cut e)) := /-impl-/ by
  refine (N.dyadic_index (le_max_left 0 e)).2.mono_left (Ev.all ?_)
  intro
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (cut_ord (le_max_right _ _))

theorem cut_range (e : ℝ) : N.Bd 0 (Nat.cast (R := ℝ) (Finset.range (cut e+1)).card) := /-impl-/ by
  simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact (cut_small e).add (N.const_bd (1:ℝ))

theorem cut_mag {b : ℝ} (hb : 0 ≤ b) : N.Mag b (DSS.level (cut b)) := /-impl-/
  (N.dyadic_index hb).1

theorem cut_mono {a b : ℝ} (h : a ≤ b) : Ev (cut a ≤ cut b) := /-impl-/
  Ev.all (cut_ord h)

theorem cut_dy {b : ℝ} (hb : 0 ≤ b) {j : ℋ ℕ} (hj : Ev (j ≤ cut b)) :
    ∃ i : ℝ, 0 ≤ i ∧ i ≤ b ∧ N.Mag i (DSS.level j) := /-impl-/
  Scale.dyadic_le (cut_mag hb) hj

theorem cut_interval {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {j : ℋ ℕ} (hj : Ev (cut a ≤ j ∧ j ≤ cut b)) :
    ∃ i : ℝ, a ≤ i ∧ i ≤ b ∧ N.Mag i (DSS.level j) := /-impl-/ by
  obtain ⟨i, _, u, hi⟩ := cut_dy hb (hj.mono fun h => h.2)
  refine ⟨i, (cut_mag ha).lo.le (hi.bd.mono_left ?_), u, hi⟩
  evt [hj]
  price only [DSS.level_one (cut a), DSS.level_mono.monotone hj.1]

theorem cut_top [Cut] {b : ℝ} (hb : b ≤ Uexp) : Ev (cut b ≤ Ktop) := /-impl-/
  cut_mono hb

end Stat

variable [Cut] {g : ℋ Met}

namespace Stat.Boost

variable {P : ℋ Type} [∀ [Cur], Nonempty P] {p : ℋ (P → Inlet)}

theorem baseAt (hp : ∀ s : ℋ P, Feeds g (p s)) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ Uexp) :
    Boost b radExp (fun s => Stat.baseAt b (p s)) := /-impl-/ by
  refine Boost.sum (u := fun j s => (p s).piece j) hb (cut_range b) ?_
  intro j hj
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
  obtain ⟨i, hi, hib, hj'⟩ := cut_dy hb hj
  have htop : Ev (j ≤ Ktop) := by evt [hj, cut_top hb'] with hj h; exact hj.trans h
  exact (Boost.of_slice hi (fun s =>
    ((hp s).size htop hj').band_mono hi le_rfl)).mono hib (by price)

theorem base (hp : ∀ s : ℋ P, Feeds g (p s)) :
    Boost Iexp radExp (fun s => Stat.base (p s)) := /-impl-/
  Boost.baseAt hp (by unfold Iexp; price) (by unfold Iexp Uexp; price)

end Stat.Boost

namespace Feeds
variable {p : ℋ Inlet}

theorem baseAt (hp : Feeds g p) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ Uexp) :
    Cost 0 b .sup radExp (Stat.baseAt b p) := /-impl-/
  (Boost.baseAt (p := fun _ : Unit => p) (fun _ : ℋ Unit => hp) hb hb').cost ()

theorem base (hp : Feeds g p) : Cost 0 Iexp .sup radExp (Stat.base p) := /-impl-/
  (Boost.base (p := fun _ : Unit => p) (fun _ : ℋ Unit => hp)).cost ()

end Feeds

end Base

variable {P : ℋ Type} [∀ [Cur], Nonempty P]
variable {i a b a' b' lo e e' : ℝ} {m : Mode}
variable {c : ℋ Cell}

/-! ## Perturbative inverse -/

namespace Stat

/-- Operator gains δ after composition with the right solution. -/
structure Light (i : ℝ) (K : ℋ (P → MOp)) : Prop where
  lo : 0.46 ≤ i
  hi : i ≤ 1
  price {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
    {m : Mode} {e : ℝ} {f : ℋ (P → A → B → Met)} :
    Few N A → Few N B →
    Price i i m e f → Price i i m (e+i-1e-12) (fun p j k => K p (f p j k))

-- begin internal

omit [∀ [Cur], Nonempty P] in
private lemma Light.pos {K : ℋ (P → MOp)} (h : Light i K) : 0 < i := by price only [h.lo]
omit [∀ [Cur], Nonempty P] in
private lemma Light.le_two {K : ℋ (P → MOp)} (h : Light i K) : i ≤ 2 := by price only [h.hi]

-- end internal

theorem Light.Q (hc : Roll.Background c) {w : ℋ (P → Met)}
    (hw : Boost b radExp w) (h : b < i) (hi : 0.46 ≤ i) (hi' : i ≤ 1) :
    Light i (fun p => (2:ℝ) • Tay.Qop c.g (w p)) := /-impl-/ by
  refine ⟨hi, hi', ?_⟩
  intro A B _ _ _ _ m e f hA hB hf
  have hl : Lower i 0 b i i := by unfold Lower; price
  exact ((hf.Qop_boost hc hA hB (by price) hl hw).mul_real 2).mono
    le_rfl (by price) (by unfold radExp; price)

theorem Light.KOp (hc : Roll.Background c)
    {box : ℋ Mass.Box} {M : ℋ MOp}
    (hb : Mass.Good box) (hm : Mass.Represents box M)
    {w : ℋ (P → Met)} (hw : Boost Iexp radExp w) :
    Light 1 (fun p => Stat.KOp c.g M (w p)) := /-impl-/ by
  refine ⟨by norm_num, le_rfl, ?_⟩
  intro A B _ _ _ _ m e f hA hB hf
  have hi : Iexp < 1 := by unfold Iexp; price
  have hl : TriLower 1 0 Iexp 0 Iexp 1 1 := by unfold TriLower; price
  exact (((Light.Q hc hw hi (by price) le_rfl).price hA hB hf).add
    (((hf.Top_boost₂ hc hA hB (by price) hl hw hw).mul_real 3).mono
      le_rfl (by price) (by unfold radExp; price))).add
      ((hm.price hb hf hA hB).up (by price))

end Stat

namespace Price

variable {A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
    [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]

/-- Q with lower metric insertion included. -/
theorem Qw {I : ℋ Type} [∀ [Cur], Fintype I] [∀ [Cur], Nonempty I]
    {b0 l : ℝ} {n o : Mode} (hc : Roll.Background c)
    {w : ℋ (P → Met)} (hw : Boost b0 radExp w)
    (hvx : RawV b b' m n o l)
    (hA : Few N A) (hB : Few N B) (hI : Few N I)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hw' : b0 ≤ max b b') (hl : TriLower lo 0 b0 a b a' b')
    {u : ℋ (P → I → B → Met)} {v : ℋ (P → A → I → Met)}
    (hu : Price a b m e u) (hv : Price a' b' n e' v) :
    Price lo (max b b') o (e + e' + l + 2 * max b b') (fun p i j =>
      ∑ k, Stat.Qw c.g (w p) (u p k j) (v p i k)) := /-impl-/ by
  simp only [Qw_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hl' : Lower lo a b a' b' := by unfold Lower; unfold TriLower at hl; price
  exact (Price.Qop hc hvx hA hB hI hb hb' hl' hu hv).add
    (((Price.Top_boost hc hvx hA hB hI hb hb' hl hw hu hv).mul_real 3).mono
      le_rfl (by price) (by unfold radExp; price))

variable {f : ℋ (P → A → B → Met)} {K : ℋ (P → MOp)}

/-- Any estimate on the ray-solved source persists under Picard iteration
with light perturbation. -/
theorem pert_of_ray (hf : Price i i m e (fun p j l => First.raySolve c.g (f p j l)))
    (hc : Roll.Background c) (hK : Light i K)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup) (k : ℕ) :
    Price i i m e (fun p j l => Stat.pert k (First.raySolve c.g) (K p) (f p j l)) := /-impl-/ by
  induction k with
  | zero =>
    simp only [pert_zero, LinearMap.zero_apply]
    exact Price.zero
  | succ k ih =>
    simp only [pert_succ_apply, map_sub]
    exact hf.sub (((hK.price hA hB ih).raySolve hc hA hB hm hK.pos hK.le_two).up (by price))

/-- One derivative gain. -/
theorem pert (hf : Price i i m e f) (hc : Roll.Background c) (hK : Light i K)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup) (k : ℕ) :
    Price i i m (e-i) (fun p j l => Stat.pert k (First.raySolve c.g) (K p) (f p j l)) := /-impl-/ by
  apply Price.pert_of_ray _ hc hK hA hB hm k
  exact hf.raySolve hc hA hB hm hK.pos hK.le_two

/-- Perturbed solver applied to L. -/
theorem pert_L (hf : Price i i m e f) (hc : Roll.Background c) (hK : Light i K)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup) (k : ℕ) :
    Price i i m e (fun p j l => Stat.pert k (First.raySolve c.g) (K p)
      (Tay.Lop c.g c.g (f p j l))) := /-impl-/ by
  apply Price.pert_of_ray _ hc hK hA hB hm k
  exact hf.raySolve_L hc hA hB hm hK.pos hK.le_two

/-- Perturbed solver applied to L+K. -/
theorem pert_D (hf : Price i i m e f) (hc : Roll.Background c) (hK : Light i K)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup) (k : ℕ) :
    Price i i m e (fun p j l => Stat.pert k (First.raySolve c.g) (K p)
      ((Tay.Lop c.g c.g + K p) (f p j l))) := /-impl-/ by
  simp only [LinearMap.add_apply, map_add]
  exact (hf.pert_L hc hK hA hB hm k).add
    (((hK.price hA hB hf).pert hc hK hA hB hm k).up (by price))

-- begin internal

omit [Run] in
private theorem pert_right (R K : MOp) (k : ℕ) (f : Met) :
    Stat.pert (k+1) R K f = R f - Stat.pert k R K (K (R f)) := by
  induction k with
  | zero => simp [pert_succ_apply, pert_zero]
  | succ k ih =>
    rw [pert_succ_apply, ih, map_sub, pert_succ_apply, map_sub]

omit [Run] in
private theorem err_next (R K L : MOp) (k : ℕ) (f : Met) :
    (L+K) (Stat.pert (k+1) R K f) - f =
      (L (R f) - f) - ((L+K) (Stat.pert k R K (K (R f))) - K (R f)) := by
  rw [pert_right, map_sub, LinearMap.add_apply]
  abel

-- Use err_next to strip one step on the input side. Each step
-- saves δ, up to an unperturbed solve error.

private theorem err (hf : Price i i m e f) (hc : Roll.Background c) (hK : Light i K)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup) (k : ℕ) :
    Price i i m (e - min (1e-12 * (k : ℝ)) 1000) (fun p j l =>
      (Tay.Lop c.g c.g + K p) (Stat.pert k (First.raySolve c.g) (K p) (f p j l)) -
        f p j l) := by
  induction k generalizing e f with
  | zero =>
    simp only [pert_zero, LinearMap.zero_apply, map_zero, zero_sub]
    exact hf.neg.up (by price)
  | succ k ih =>
    simp only [err_next]
    have h := (hf.raySolve hc hA hB hm hK.pos hK.le_two)
    exact ((hf.raySolve_error hc hA hB hm hK.pos hK.le_two).up (by price only [hK.lo])).sub
      ((ih (hK.price hA hB h)).up (by price only))

-- end internal

/-- High accuracy right solution by Picard iteration. -/
theorem pert_error (hf : Price i i m e f) (hc : Roll.Background c) (hK : Light i K)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup) :
    Price i i m (e-1000) (fun p j l =>
      (Tay.Lop c.g c.g + K p) (Stat.pert steps (First.raySolve c.g) (K p) (f p j l)) -
        f p j l) := /-impl-/
  (err hf hc hK hA hB hm steps).up (by rw [steps_eq]; price)

/-- L applied to perturbed solver. -/
theorem L_pert (hf : Price i i m e f) (hc : Roll.Background c) (hK : Light i K)
    (hA : Few N A) (hB : Few N B) (hm : m ≠ .sup) (k : ℕ) :
    Price i i m e (fun p j l => Tay.Lop c.g c.g
      (Stat.pert k (First.raySolve c.g) (K p) (f p j l))) := /-impl-/ by
  have he := (err hf hc hK hA hB hm k).up (e' := e) (by price)
  have hk := (hK.price hA hB (hf.pert hc hK hA hB hm k)).up (e' := e) (by price)
  apply ((he.add hf).sub hk).congr
  simp only [LinearMap.add_apply, Pi.add_apply, Pi.sub_apply, sub_add_cancel, add_sub_cancel_right]
  exact Ev.all trivial

end Price

namespace Cost

variable {K : ℋ MOp} {f : ℋ Met}

theorem pert (hf : Cost i i m e f) (hc : Roll.Background c)
    (hK : Light i (fun (_ : Unit) => K)) (hm : m ≠ .sup) (k : ℕ) :
    Cost i i m (e-i) (Stat.pert k (First.raySolve c.g) K f) := /-impl-/
  Price.pert hf hc hK (.const _) (.const _) hm k

theorem pert_error (hf : Cost i i m e f) (hc : Roll.Background c)
    (hK : Light i (fun (_ : Unit) => K)) (hm : m ≠ .sup) :
    Cost i i m (e-1000) ((Tay.Lop c.g c.g + K) (Stat.pert steps (First.raySolve c.g) K f) - f) := /-impl-/
  Price.pert_error hf hc hK (.const _) (.const _) hm

end Cost

/-! ## Stability estimates -/

namespace Stat

/-- Keeps coarse packets and symmetry. -/
structure Solid (K : ℋ MOp) : Prop where
  packet {f : ℋ Met} : Packet 0 2 f → Packet 0 2 (K f)
  symm {f : ℋ Met} : Packet 0 2 f → Ev (f.Symm) → Ev ((K f).Symm)

theorem Solid.Q (hc : Roll.Background c) {w : ℋ Met}
    (hw : Packet 0 2 w) : Solid ((2:ℝ) • Tay.Qop c.g w) := /-impl-/ by
  constructor
  · intro f hf
    have h := hw.Qop hf hc (by price) (by price) (.inl (le_refl 0))
    rw [max_self] at h
    exact h.smul (N.const_bd (2:ℝ)).modt
  · intro f _ _
    evt [hc.sym_verts] with h
    intro x i j
    simp only [LinearMap.smul_apply, Pi.smul_apply]
    rw [h.Q_symm _ _ x i j]

theorem Solid.KOp (hc : Roll.Background c)
    {box : ℋ Mass.Box} {M : ℋ MOp}
    (hb : Mass.Good box) (hm : Mass.Represents box M)
    {w : ℋ Met} (hw : Packet 0 2 w) :
    Solid (Stat.KOp c.g M w) := /-impl-/ by
  constructor
  · intro f hf
    have h := hw.Top hw hf hc (by price) (by price) (by price) (.inl (le_refl 0))
    rw [max_self, max_self] at h
    exact (((Solid.Q hc hw).packet hf).add (h.smul (N.const_bd (3:ℝ)).modt)).add (hm.packet hb hf)
  · intro f hf _
    evt [hc.sym_verts, hm.symm hb hf] with h h'
    intro x i j
    simp only [KOp_apply, Pi.smul_apply, Pi.add_apply]
    rw [h.Q_symm _ _ x i j, h.T_symm _ _ _ x i j, h' x i j]

theorem Solid.pert {K : ℋ MOp} (h : Solid K) (hc : Roll.Background c) (k : ℕ) :
    Solid (Stat.pert k (raySolve c.g) K) := /-impl-/ by
  induction k with
  | zero =>
    simp only [pert_zero]
    exact ⟨fun _ => Packet.zero_packet, fun _ _ => Ev.all (fun _ _ _ => rfl)⟩
  | succ k ih =>
    constructor
    · intro f hf
      simp only [pert_succ_apply]
      exact (hf.sub (h.packet (ih.packet hf))).raySolve hc
    · intro f hf hs
      simp only [pert_succ_apply]
      evt [hs, h.symm (ih.packet hf) (ih.symm hf hs)] with hs h'
      apply raySolve_symm
      intro x i j
      simp only [Pi.sub_apply]
      rw [hs x i j, h' x i j]

section

open TopologicalSpace

variable [∀ [Cur], TopologicalSpace P]

/-- Also continuous on families of packets. -/
structure SolidFam (K : ℋ (P → MOp)) : Prop where
  solid (p : ℋ P) : Solid (K p)
  cont {f : ℋ (P → Met)} : (∀ p : ℋ P, Packet 0 2 (f p)) → Ev (Continuous f) →
    Ev (Continuous fun p => K p (f p))

variable {c : ℋ (P → Cell)}

theorem SolidFam.Q (hc : ∀ p : ℋ P, Roll.Background (c p))
    (hc' : Ev (Continuous fun p => (c p).g))
    {w : ℋ (P → Met)} (hw : ∀ p : ℋ P, Packet 0 2 (w p)) (hw' : Ev (Continuous w)) :
    SolidFam (fun p => (2:ℝ) • Tay.Qop (c p).g (w p)) := /-impl-/ by
  refine ⟨fun p => Solid.Q (hc p) (hw p), ?_⟩
  intro f hf hf'
  exact (continuous_Qop hc hc' hw hw' hf hf').mono fun h => h.const_smul (2:ℝ)

theorem SolidFam.KOp (hc : ∀ p : ℋ P, Roll.Background (c p))
    (hc' : Ev (Continuous fun p => (c p).g))
    {box : ℋ (X 4 → Mass.Box)} {M : ℋ (X 4 → MOp)} (hm : Mass.Family box M)
    (hp : Ev (FirstCountableTopology P))
    {v : ℋ (P → X 4)} (hv : Ev (∀ p, v p ∈ cube)) (hv' : Ev (Continuous v))
    {w : ℋ (P → Met)} (hw : ∀ p : ℋ P, Packet 0 2 (w p)) (hw' : Ev (Continuous w)) :
    SolidFam (fun p => Stat.KOp (c p).g (M (v p)) (w p)) := /-impl-/ by
  constructor
  · intro p
    have h := hv.mono (fun h => h p)
    exact Solid.KOp (hc p) (hm.good h) (hm.rep h) (hw p)
  · intro f hf hf'
    have hq := continuous_Qop hc hc' hw hw' hf hf'
    have ht := continuous_Top hc hc' hw hw' hw hw' hf hf'
    have hm' := hm.continuous hp (hv'.and hf') hv hf
    evt [hq, ht, hm']
    exact ((hq.const_smul (2:ℝ)).add (ht.const_smul (3:ℝ))).add hm'

theorem SolidFam.pert {K : ℋ (P → MOp)} (h : SolidFam K)
    (hc : ∀ p : ℋ P, Roll.Background (c p))
    (hc' : Ev (Continuous fun p => (c p).g))
    (hp : Ev (FirstCountableTopology P)) (k : ℕ) :
    SolidFam (fun p => Stat.pert k (raySolve (c p).g) (K p)) := /-impl-/ by
  refine ⟨fun p => (h.solid p).pert (hc p) k, ?_⟩
  intro f hf hf'
  induction k with
  | zero =>
    simp only [pert_zero, LinearMap.zero_apply]
    exact Ev.all continuous_const
  | succ k ih =>
    have hg (p : ℋ P) := ((h.solid p).pert (hc p) k).packet (hf p)
    simp only [pert_succ_apply]
    apply continuous_raySolve hp hc hc'
    · exact fun p => (hf p).sub ((h.solid p).packet (hg p))
    · evt [hf', h.cont hg ih] with hf' hc
      exact hf'.sub hc

end
end Stat

/-! ## Absorption -/

variable [Cut]

theorem Pass.of_ray (hc : Roll.Background c) {f : ℋ Met}
    (hi : 0 < i) (hi' : i ≤ Uexp)
    (hf : Cost i i .slab e f)
    (hr : Cost i i .slice e' (raySolve c.g f))
    (he : e - 0.465*i < radExp)
    (he' : e' + 1.505*i + (baseReg + 1 : ℝ) * max (i-1) 0 < radExp) :
    Pass c.g f := /-impl-/ by
  unfold Uexp at hi'
  let v : ℋ Met := raySolve c.g f
  let y : ℋ Met := Tay.L c.g c.g v
  have hr' : Cost i i .slab (e - 10000*i) (Tay.Lop c.g c.g v - f) :=
    Price.raySolve_error hf hc (.const _) (.const _) (by decide) hi (by price only [hi'])
  have err : Cost i i .slab (e - 10000*i) (y - f) :=
    hr'.congr ((hr.packet.Lop_eq c.g c.g).mono fun h => congrArg (· - f) h)
  have hy : Cost i i .slab e y :=
    ((err.up (by price)).add hf).congr (Ev.all (sub_add_cancel ..))
  have p : Pass c.g y := Pass.lift hi.le hr hy he' he
  have q : Pass c.g (y - f) := Pass.direct _ hi.le err (by price only [hi, hi', he])
  exact (p.sub q).congr (Ev.all (sub_sub_cancel ..))

end First

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
