module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat.FieldsData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CohBoxAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatPertAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfBilinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfFilter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfRight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPSymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Boost from coherent cancellation ([V] D6)

With actual A in the source, we apply the plane estimates up to a
better slice error. Thus the first chaos source is small, **except**
for a term Q(A, error response). For this last term we boost its
solution by a second application of the normal form gain.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped StableAttractors.Price

open Stat
attribute [local instance] Run.curr
attribute [local instance] finite_mat4 -- performance

variable [Run] {J : ℋ Type} [∀ [Cur], Fintype J]

/-- The boost needed on hard V first chaos. We don't need to boost its
equation bound as well; see usage in D7 (`outer_V` in Residual). -/
@[expose] public def Perk (s : ℋ (Scene J)) (p : ℋ Inlet) : Prop :=
  ∀ k : ℋ ℕ, Scene.Level k 1 →
    One 1 1 .slice (-2 - 1e-9) (s.vk1 p k)

variable [∀ [Cur], Nonempty J]
variable {c : ℋ Cell}
variable {a b err : ℋ (J → Met)}
variable {z : ℋ (J → J → Met)}

local notation "Q" => (Tay.Qop c.g)
local notation "T" => (Tay.Top c.g)
local notation "L" => (Tay.Lop c.g c.g)

/-! ## Transferring from the plane model

We give the `transfer` argument with `a` the model input, `b` the actual
one and `z` the off-shell response from `a`. Telescoping in factors,
always charge the difference `err` of the inputs in slice.
-/

section
variable (hc : Roll.Background c) (hJ : Few N J)
include hc hJ

lemma two_Q (ha : One 1 1 .sup (-1) a) (he : One 1 1 .slice (-2) err) :
    Two 0 1 .slice (-1) (fun i j => Q (a i) (err j)) := by
  have h := Price.Qop hc .slice hJ hJ (.const Unit) zero_le_one zero_le_one (.inl le_rfl)
    (ha.swap trivial) he
  replace h := h.swap trivial
  simp only [max_self, Fintype.sum_unique] at h
  exact h.up (by price)

lemma two_diff (ha : One 1 1 .sup (-1) a) (hb : One 1 1 .sup (-1) b)
    (hd : One 1 1 .slice (-2) (fun i => b i - a i)) :
    Two Iexp 1 .slice (-1)
      (fun i j => hiI (Q (b i) (b j)) - hiI (Q (a i) (a j))) := by
  have h := (two_Q hc hJ hb hd).add ((two_Q hc hJ ha hd).swap trivial)
  have ht : Ev (1 ≤ freq ^ Iexp) := by
    evt []; exact Real.one_le_rpow one_lt_freq.le (by unfold Iexp; price)
  refine ((h.hiPass hJ hJ ht (N.pow_mag Iexp)).band_mono (le_max_right ..) le_rfl).congr ?_
  evt [hc.sym_verts] with s
  funext _ i j
  change hiI (_ + _) = _
  rw [← map_sub]
  congr 1
  rw [s.Q_comm (a j)]
  simp only [map_sub, LinearMap.sub_apply]
  abel

lemma one_T (ha : One 1 1 .sup (-1) a) (hb : One 1 1 .sup (-1) b)
    (he : One 1 1 .slice (-2) err) :
    One 0 1 .slice (-2) (fun j => ∑ i, T (a i) (b i) (err j)) := by
  have h := Price.Top hc .slice .slice hJ (.const Unit) hJ (.const Unit)
    zero_le_one zero_le_one zero_le_one (.inl le_rfl) ha (hb.swap trivial) he
  simp only [max_self, Fintype.sum_unique] at h
  exact h.up (by price)

lemma one_T' (ha : One 1 1 .sup (-1) a) (hb : One 1 1 .sup (-1) b)
    (he : One 1 1 .slice (-2) err) :
    One 0 1 .slice (-2) (fun j => ∑ i, T (a j) (b i) (err i)) := by
  have h := Price.Top hc .slice .slice (.const Unit) hJ (.const Unit) hJ
    zero_le_one zero_le_one zero_le_one (.inl le_rfl)
    (ha.swap trivial) hb (he.swap trivial)
  replace h := h.swap trivial
  simp only [max_self, Fintype.sum_unique] at h
  exact h.up (by price)

lemma one_T_diff (ha : One 1 1 .sup (-1) a) (hb : One 1 1 .sup (-1) b)
    (hd : One 1 1 .slice (-2) (fun i => b i - a i)) :
    One 0 1 .slice (-2)
      (fun j => ∑ i, (T (b i) (b i) (b j) - T (a i) (a i) (a j))) := by
  refine ((one_T hc hJ hb hb hd).add
    ((one_T' hc hJ ha hb hd).add (one_T' hc hJ ha ha hd))).congr ?_
  evt [hc.sym_verts] with s
  funext _ j _
  simp only [← Pi.add_def (ι := X 4), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sub, LinearMap.sub_apply, s.T_left (a j), s.T_right _ (a j), s.T_left (a i) (b i)]
  abel

lemma one_Q (hz : Two Iexp 1 .sup (-1.99) z) (he : One 1 1 .slice (-2) err) :
    One 0 1 .slice (-1.99) (fun j => ∑ i, Q (z i j) (err i)) := by
  have h := Price.Qop hc .slice (.const Unit) hJ hJ
    zero_le_one zero_le_one (.inl le_rfl) hz (he.swap trivial)
  replace h := h.swap trivial
  simp only [max_self] at h
  exact h.up (by price)

lemma transfer {M : ℋ MOp} {m : ℋ Mass.Box} (hm : Mass.Good m) (hr : Mass.Represents m M)
    (ha : One 1 1 .sup (-1) a) (hb : One 1 1 .sup (-1) b)
    (hd : One 1 1 .slice (-2) (fun i => b i - a i))
    (hz : Coherent c M a .sup z) :
    Coherent c M b .slice z where
  size := hz.size.toSlice
  eqn := by
    refine (hz.eqn.toSlice.add ((two_diff hc hJ ha hb hd).up (by price))).congr ?_
    evt []
    funext _ i j
    simp only [← Pi.add_def (ι := X 4)]
    abel
  contract := by
    have ht := (one_T_diff hc hJ ha hb hd).mul_real 3
    have hq := (one_Q hc hJ hz.size hd).mul_real 4
    have hp := hr.price hm hd hJ (.const Unit)
    refine (hz.contract.toSlice.add (((ht.up (by price)).add
      (hq.up (by price))).sub (hp.mono zero_le_one le_rfl (by price)))).congr ?_
    evt [hc.sym_verts] with s
    funext _ j _
    unfold cubicSource
    simp only [← Pi.add_def (ι := X 4), ← Pi.sub_def (ι := X 4), map_sub, LinearMap.sub_apply,
      s.Q_comm (z _ _), smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.smul_sum]
    abel

end

/-! ## The second normal form -/

section

/-- Estimates for the error response; both field size and equation
size are important. -/
structure ErrorWave (c : ℋ Cell) (z : ℋ (J → J → Met)) (p q : ℝ) : Prop where
  size : Two p q .slice (-1.99) z
  eqn : Two p q .slice (-2e-9) (fun i j => Tay.Lop c.g c.g (z i j))

/-- Outer Q contracted against a wave, passed into the dyadic inverse. -/
def outerQ {I : Type} [Fintype I] [Trial] (c : Cell) (a : I → Met)
    (k : ℕ) (z : I → I → Met) (j : I) : Met :=
  raySolve c.g (DSS.dyPass k (∑ i, Tay.Qop c.g (a i) (z i j)))

variable (hc : Roll.Background c) (hJ : Few N J)
variable (ha : One 1 1 .sup (-1) a) (haL : One 1 1 .sup 0 (fun i => Tay.Lop c.g c.g (a i)))
variable {k : ℋ ℕ} (hk : N.Mag 1 (DSS.level k))

include hc hJ

lemma ErrorWave.piece (hz : ErrorWave c z Iexp 1)
    {r p : ℝ} (hp : p = min 1 (max Iexp r))
    {l : ℋ ℕ} (hl : N.Mag r (DSS.level l)) :
    ErrorWave c (fun i j => DSS.dyPass l (z i j)) p p := by
  have hd : Two p p .slice (-1.99) (fun i j => DSS.dyPass l (z i j)) :=
    (hz.size.dyPass hJ hJ hl).band_mono (by price) (by price)
  refine ⟨hd, ?_⟩
  have f₁ := (hz.eqn.dyPass hJ hJ hl).band_mono (le_max_left ..) (min_le_left ..)
  have f₂ := hz.size.comm_dyPass hc hJ hJ l
  have hf : Two Iexp 1 .slice (-2e-9) (fun i j => L (DSS.dyPass l (z i j))) :=
    ((f₂.up (by price)).add f₁).congr (by
      evt []
      funext _ i j
      exact sub_add_cancel ..)
  exact (hf.inter (hd.Lop hc hJ hJ)).band_mono (le_max_right ..) (min_le_right ..)

lemma ErrorWave.tail (hz : ErrorWave c z Iexp 1) :
    ErrorWave c (fun i j => z i j - DSS.loPass (DSS.level (cut 2)) (z i j)) 1 1 := by
  have hf := hz.size.hiPass hJ hJ (by evt []; exact DSS.level_one _)
    (cut_mag (by price : (0 : ℝ) ≤ 2))
  exact ⟨hf.void hJ hJ (by price), (hf.Lop hc hJ hJ).void hJ hJ (by price)⟩

include ha haL hk

lemma normal_piece {p : ℝ} (hp : Iexp ≤ p ∧ p ≤ 1) (hz : ErrorWave c z p p) :
    One 1 1 .slice (-2 - 1e-9) (outerQ c a k z) := by
  unfold Iexp at hp
  have h := bilinear_gain (e := 0) (e' := -2e-9) hc .slice hJ (.const _) hJ
    zero_lt_one (by price) zero_lt_one (by price) hk
    (ha.up (by price)) haL ((hz.size.swap trivial).up (by price)) (hz.eqn.swap trivial)
  exact h.up (by price)

/-- Applying the second bilinear gain to each dyadic piece of the
error. This avoids needing to compute `z` using fine angular cutoffs. -/
lemma normal_form (hz : ErrorWave c z Iexp 1) :
    One 1 1 .slice (-2 - 1e-9) (outerQ c a k z) := by
  have d (l : ℋ ℕ) (hl : Ev (l ∈ Finset.range (cut 2 + 1))) :
      One 1 1 .slice (-2 - 1e-9) (outerQ c a k (fun i j => DSS.dyPass l (z i j))) := by
    obtain ⟨p, -, -, hp⟩ := cut_dy (j := l) (b := 2) (by price)
      (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hl)
    exact normal_piece hc hJ ha haL hk (by unfold Iexp; price)
      (hz.piece hc hJ rfl hp)
  have g := Price.sum (u := fun l (_ : Unit) j (_ : Unit) =>
    outerQ c a k (fun i j => DSS.dyPass l (z i j)) j) (cut_range 2) d
  have f := normal_piece hc hJ ha haL hk (by unfold Iexp; price) (hz.tail hc hJ)
  refine (f.add g).congr ?_
  have he : Ev (∀ i j, ∑ l ∈ Finset.range (cut 2 + 1), DSS.dyPass l (z i j) =
      DSS.loPass (DSS.level (cut 2)) (z i j)) :=
    Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr fun j =>
      (hz.size.packet () i j).sum_dyPass _
  evt [he]
  funext _ j _
  simp only [outerQ, ← Pi.add_def (ι := X 4), ← map_sum, ← map_add]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  simp only [← map_sum, ← map_add, he, sub_add_cancel]

end

/-! ## Boosted first chaos -/

variable [Cut] {s : ℋ (Scene J)} {p : ℋ Inlet}
local notation "A" => (s.F.A p)

omit [∀ [Cur], Nonempty J] [Cut] in
lemma error (hs : Scene.HS s p)
    (hz : Coherent s.c s.M A .slice z) :
    ErrorWave s.c (fun i j => s.zplus p i j - z i j) Iexp 1 where
  size := hs.zplus.sub hz.size
  eqn := by
    refine ((hs.Lzplus.up (by price)).sub hz.eqn).congr ?_
    evt []
    funext _ i j
    rw [map_sub]
    exact add_sub_add_right_eq_sub ..

lemma perk_from_coherence (hc : Roll.Background s.c) (hJ : Few N J)
    (hs : Scene.HS s p) (hp : Feeds s.g p)
    (hz : Coherent s.c s.M A .slice z) :
    Perk s p := by
  intro k l
  rcases l.cases' with hk | ⟨_, hi, hm⟩
  swap; · exact hs.vk1_void hm hi _
  have h₁ := (normal_form hc hJ hs.A hs.LA hk (error hs hz)).mul_real 4
  have h₂ := hz.contract.dyPass hJ (.const _) hk
  replace h₂ := (h₂.band_mono (le_max_right ..) (min_le_right ..)).raySolve
    hc hJ (.const _) (by decide) zero_lt_one (by price)
  have h : One 1 1 .slice (-2 - 1e-9) (fun j => raySolve s.g (DSS.dyPass k (s.src1 p j))) := by
    refine (h₁.add (h₂.up (by price))).congr ?_
    evt []
    funext _ j _
    simp only [outerQ, Scene.src1, Scene.g, Scene.Q, Scene.T, cubicSource]
    rw [← map_smul, ← map_smul, ← Pi.add_def, ← map_add, ← map_add]
    apply congrArg
    apply congrArg
    simp only [map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.smul_sum, smul_sub]
    abel
  have bo : Stat.Boost 0.39 radExp (fun (_ : Unit) => outer p) :=
    Stat.Boost.baseAt (fun _ => hp) (by price) (by unfold Uexp; price)
  have light := Light.Q hc bo (by price) (by price) le_rfl
  exact (Price.pert_of_ray
    (f := fun _ j _ => DSS.dyPass k (s.src1 p j))
    h hc light hJ (.const _) (by decide) steps).neg

public lemma perk (hc : Roll.Background s.c) (hJ : Few N J)
    (hs : Scene.HS s p) (hp : Feeds s.g p)
    {m : ℋ Mass.Box} (hm : Mass.Good m) (hr : Mass.Represents m s.M)
    (ha : One 1 1 .sup (-1) a)
    (hd : One 1 1 .slice (-2) (fun j => s.F.A p j - a j))
    (hz : Coherent s.c s.M a .sup z) : Perk s p :=
  perk_from_coherence hc hJ hs hp (transfer hc hJ hm hr ha hs.A hd hz)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Coh
