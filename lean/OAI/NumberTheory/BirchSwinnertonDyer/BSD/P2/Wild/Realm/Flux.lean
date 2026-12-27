module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Realm.Stride
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Space
public import Mathlib.GroupTheory.MonoidLocalization.Order
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

public import Mathlib.Topology.Instances.RealVectorSpace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory H BSD.SharedCat
open Filter Topology

universe u

namespace Realm

variable {A : Arith.{u}} {X Y : A.C}

local infixr:70 " ⊗ₛ " => Subobject.tensor

open Algebra

/-- Signed scalar depth. -/
def Flux (A : Arith.{u}) := GrothendieckAddGroup (Stride A)

namespace Flux

instance : AddCommGroup (Flux A) := inferInstanceAs (AddCommGroup (GrothendieckAddGroup _))
instance : PartialOrder (Flux A) := inferInstanceAs (PartialOrder (GrothendieckAddGroup _))
instance : IsOrderedAddMonoid (Flux A) := inferInstanceAs (IsOrderedAddMonoid (GrothendieckAddGroup _))

def embed : Stride A →+ Flux A := GrothendieckAddGroup.of

variable {s t : Stride A} {x y : Flux A}

@[simp] lemma embed_le : embed s ≤ embed t ↔ s ≤ t :=
  (AddLocalization.mkOrderEmbedding (s := (⊤ : AddSubmonoid (Stride A))) 0).le_iff_le (a := s) (b := t)

lemma embed_inj : Function.Injective (embed (A := A)) := GrothendieckAddGroup.of_injective

lemma embed_nonneg (s : Stride A) : 0 ≤ embed s :=
  map_zero embed ▸ embed_le.mpr s.nonneg

lemma present (x : Flux A) : ∃ s t, x + embed t = embed s := by
  obtain ⟨⟨s,t⟩,e⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (Stride A))).surj x
  exact ⟨s,t,e⟩

lemma nonneg_present (h : 0 ≤ x) : ∃ s, x = embed s := by
  obtain ⟨s,t,e⟩ := present x
  have le : t ≤ s := by
    rw [← embed_le, ← e]
    exact le_add_of_nonneg_left h
  obtain ⟨r,rfl⟩ := exists_add_of_le le
  rw [map_add, add_comm] at e
  exact ⟨_, add_left_cancel e⟩

lemma embed_sup_le : embed (s ⊔ t) ≤ x ↔ embed s ≤ x ∧ embed t ≤ x := by
  constructor
  · exact fun h => ⟨(embed_le.mpr le_sup_left).trans h, (embed_le.mpr le_sup_right).trans h⟩
  · rintro ⟨hs,ht⟩
    obtain ⟨_,rfl⟩ := nonneg_present ((embed_nonneg s).trans hs)
    simp [embed_le.mp hs, embed_le.mp ht]

lemma hasJoin (x y : Flux A) : ∃ z, ∀ w, z ≤ w ↔ x ≤ w ∧ y ≤ w := by
  obtain ⟨s,t,e⟩ := present (x-y)
  have e' : x = embed s + (y - embed t) := by rw [← e]; abel
  refine ⟨embed (s ⊔ t) + (y - embed t), fun w => ?_⟩
  rw [← le_sub_iff_add_le, embed_sup_le, le_sub_iff_add_le, le_sub_iff_add_le, ← e',
    add_sub_cancel]

instance : SemilatticeSup (Flux A) where
  sup x y := (hasJoin x y).choose
  le_sup_left x y := (((hasJoin x y).choose_spec _).mp le_rfl).1
  le_sup_right x y := (((hasJoin x y).choose_spec _).mp le_rfl).2
  sup_le x y z hx hy := ((hasJoin x y).choose_spec z).mpr ⟨hx, hy⟩

instance : Lattice (Flux A) where
  inf x y := -(-x ⊔ -y)
  inf_le_left _ _ := neg_le.mp le_sup_left
  inf_le_right _ _ := neg_le.mp le_sup_right
  le_inf _ _ _ h k := le_neg.mpr (sup_le (neg_le_neg h) (neg_le_neg k))

instance : DistribLattice (Flux A) := AddCommGroup.toDistribLattice _

lemma embed_sup (s t : Stride A) : embed (s ⊔ t) = embed s ⊔ embed t :=
  eq_of_forall_ge_iff fun _ => embed_sup_le.trans sup_le_iff.symm

lemma embed_inf (s t : Stride A) : embed (s ⊓ t) = embed s ⊓ embed t := by
  obtain ⟨z,e⟩ := nonneg_present (le_inf (embed_nonneg s) (embed_nonneg t))
  refine le_antisymm (le_inf (embed_le.mpr inf_le_left) (embed_le.mpr inf_le_right)) ?_
  rw [e, embed_le, le_inf_iff, ← embed_le, ← embed_le (s := z) (t := t), ← e]
  exact ⟨inf_le_left, inf_le_right⟩

def charge : Flux A →+ ℝ :=
  GrothendieckAddGroup.lift ⟨⟨Stride.charge, Stride.charge_zero⟩, Stride.charge_add⟩

@[simp] lemma charge_embed (s : Stride A) : charge (embed s) = s.charge :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.left_inv _) s

lemma charge_nonneg (h : 0 ≤ x) : 0 ≤ charge x := by
  obtain ⟨s,rfl⟩ := nonneg_present h
  rw [charge_embed]
  exact s.charge_nonneg

lemma charge_eq_zero (h : 0 ≤ x) (k : charge x = 0) : x = 0 := by
  obtain ⟨s,rfl⟩ := nonneg_present h
  rw [charge_embed] at k
  have e := Stride.eq_of_charge s.nonneg (by rw [k, Stride.charge_zero])
  rw [← e, map_zero]

lemma charge_mono : Monotone (charge (A := A)) := by
  intro x y h
  rw [← sub_nonneg, ← map_sub]
  exact charge_nonneg (sub_nonneg.mpr h)

def groupNorm : AddGroupNorm (Flux A) where
  toFun x := charge |x|
  map_zero' := by simp
  add_le' _ _ := (charge_mono (abs_add_le ..)).trans_eq (map_add ..)
  neg' _ := by rw [abs_neg]
  eq_zero_of_map_eq_zero' x h := by
    have e := charge_eq_zero (abs_nonneg x) h
    exact le_antisymm ((le_abs_self x).trans_eq e)
      (neg_nonpos.mp ((neg_le_abs x).trans_eq e))

instance : NormedAddCommGroup (Flux A) := groupNorm.toNormedAddCommGroup

instance : HasSolidNorm (Flux A) where
  solid _ _ h := charge_mono h

lemma norm_eq (x : Flux A) : ‖x‖ = charge |x| := rfl

lemma norm_nonneg_eq (h : 0 ≤ x) : ‖x‖ = charge x := by rw [norm_eq, abs_of_nonneg h]

lemma abs_charge_le (x : Flux A) : |charge x| ≤ ‖x‖ := by
  rw [norm_eq, abs_le']
  exact ⟨charge_mono (le_abs_self _), (map_neg ..).symm.le.trans (charge_mono (neg_le_abs _))⟩

lemma pos_gap (s t : Stride A) :
    charge (embed t - embed s)⁺ = gap s.sub t.sub := by
  have e : (embed t - embed s)⁺ = embed t - embed (s ⊓ t) := by
    rw [embed_inf, sub_inf, sub_self]; rfl
  rw [e, map_sub, charge_embed, charge_embed, gap, ← Stride.sub_inf,
    Stride.charge, Stride.charge, neg_sub_neg]

lemma dist_embed (s t : Stride A) :
    dist (embed s) (embed t) = gap s.sub t.sub + gap t.sub s.sub := by
  rw [dist_comm, dist_eq_norm, norm_eq, ← posPart_add_negPart, map_add,
    pos_gap, ← posPart_neg, neg_sub, pos_gap]

lemma gle_embed (s t : Stride A) : GLE s.sub t.sub (dist (embed s) (embed t)) := by
  constructor
  · rw [Stride.full_sup, t.full]
  · rw [dist_embed]
    exact le_add_of_nonneg_right (pos_gap t s ▸ charge_nonneg (posPart_nonneg _))

lemma converges_of_nonneg {f : ℕ → Flux A} (h : CauchySeq f) (p : ∀ i, 0 ≤ f i) :
    ∃ x, Tendsto f atTop (𝓝 x) := by
  choose g hg using (fun i => nonneg_present (p i))
  obtain ⟨a,ha⟩ := complete (fun i => (g i).sub) <| by
    intro ε he
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp h ε he
    exact ⟨n, fun i hi j hj => (gle_embed _ _).weaken (by
      rw [← hg, ← hg]; exact (hn i hi j hj).le)⟩
  have wa : wt a = 1 := by
    obtain ⟨i,h₁,h₂⟩ := (ha _ one_pos).exists
    rw [← h₁.fin, sup_comm, h₂.fin, (g i).full]
  refine ⟨embed ⟨a,wa⟩, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [ha (ε/3) (by positivity)] with i hi
  rw [hg, dist_embed]
  exact (add_le_add hi.1.le hi.2.le).trans_lt (by linarith)

instance : CompleteSpace (Flux A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f h
  obtain ⟨a,ha⟩ := converges_of_nonneg
    (lipschitzWith_posPart.uniformContinuous.comp_cauchySeq h) fun _ => posPart_nonneg _
  obtain ⟨b,hb⟩ := converges_of_nonneg
    (lipschitzWith_negPart.uniformContinuous.comp_cauchySeq h) fun _ => negPart_nonneg _
  exact ⟨a - b, (ha.sub hb).congr fun _ => posPart_sub_negPart _⟩

section General

variable {G : Type*} [Lattice G] [AddCommGroup G] [IsOrderedAddMonoid G]
variable {a b c : G}

omit [IsOrderedAddMonoid G] in
lemma apart_symm (h : a ⊓ b = 0) : b ⊓ a = 0 := (inf_comm ..).trans h

lemma apart_add (h : a ⊓ c = 0) (k : b ⊓ c = 0) : (a+b) ⊓ c = 0 := by
  have ha : 0 ≤ a := h ▸ inf_le_left
  have hb : 0 ≤ b := k ▸ inf_le_left
  have hc : 0 ≤ c := h ▸ inf_le_right
  apply le_antisymm _ (le_inf (add_nonneg ha hb) hc)
  have u : (a+b) ⊓ c ≤ a := by
    calc
      _ ≤ (a+b) ⊓ (a+c) := inf_le_inf_left _ (le_add_of_nonneg_left ha)
      _ = a := by rw [← add_inf, k, add_zero]
  exact (le_inf u inf_le_right).trans_eq h

lemma apart_nsmul (h : a ⊓ b = 0) (n : ℕ) : n • a ⊓ b = 0 := by
  induction n with
  | zero => rw [zero_smul, inf_eq_left.mpr (h ▸ inf_le_right)]
  | succ n ih => rw [succ_nsmul]; exact apart_add ih h

lemma pos_nsmul (a : G) (n : ℕ) : (n • a)⁺ = n • a⁺ := by
  have h : n • a⁺ ⊓ n • a⁻ = 0 :=
    apart_nsmul (apart_symm (apart_nsmul (apart_symm (posPart_inf_negPart_eq_zero _)) n)) n
  rw [posPart_def (n • a), sup_comm]
  simpa only [sub_inf, sub_self, ← smul_sub, posPart_sub_negPart, sub_zero] using
    congrArg (fun t => n • a⁺ - t) h

lemma abs_nsmul (a : G) (n : ℕ) : |n • a| = n • |a| := by
  rw [← posPart_add_negPart, ← posPart_neg, ← smul_neg, pos_nsmul,
    pos_nsmul, posPart_neg, ← smul_add, posPart_add_negPart]

lemma sup_nsmul (a b : G) (n : ℕ) : (n • a ⊔ n • b) = n • (a ⊔ b) := by
  rw [← sub_left_inj (a := n • b)]
  rw [sup_sub, sub_self, ← smul_sub, ← smul_sub, sup_sub, sub_self]
  exact pos_nsmul _ n

end General

lemma norm_nat (x : Flux A) (n : ℕ) : ‖n • x‖ = (n : ℝ) * ‖x‖ := by
  rw [norm_eq, abs_nsmul, map_nsmul, norm_eq, nsmul_eq_mul]

lemma n_cancel {n : ℕ} (hn : 0 < n) (h : n • x = n • y) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  apply (mul_eq_zero.mp ?_).resolve_left (Nat.cast_pos.mpr hn).ne'
  rw [← norm_nat, smul_sub, h, sub_self, norm_zero]

end Flux

/-- Continuously scalable fluxes, modeled as additive rays.
They form a real Banach lattice. -/
def Ray (A : Arith.{u}) := {f : ℝ →+ Flux A // Continuous f}

namespace Ray

def fn (x : Ray A) : ℝ →+ Flux A := x.1

@[fun_prop] lemma continuous (x : Ray A) : Continuous (fn x) := x.2

def focus (x : Ray A) : Flux A := fn x 1

variable {x y : Ray A}

private lemma rat_rel (q : ℚ) : (q.den : ℝ) * (q : ℝ) = q.num := by
  exact_mod_cast q.den_mul_eq_num

lemma of_homogeneous (f : ℝ → Flux A) (hc : Continuous f)
    (hn : ∀ (n : ℕ) t, f (n • t) = n • f t)
    (ho : ∀ t, f (-t) = -f t) :
    ∃ x : Ray A, ∀ t, fn x t = f t := by
  have hz : f 0 = 0 := by simpa using hn 0 0
  refine ⟨⟨⟨⟨f,hz⟩,?_⟩,hc⟩, fun _ => rfl⟩
  change ∀ a b, f (a+b) = f a + f b
  intro a b
  rcases eq_or_ne a 0 with rfl|ha
  · rw [zero_add, hz, zero_add]
  rw [show b = b/a * a from (div_mul_cancel₀ b ha).symm]
  generalize b/a = q
  induction q using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    have hi (z : ℤ) : f (z • a) = z • f a := by
      cases z with
      | ofNat n => exact hn n a
      | negSucc n => rw [negSucc_zsmul, negSucc_zsmul, ho, hn]
    apply Flux.n_cancel q.den_pos
    rw [smul_add, ← hn, ← hn q.den ((q:ℝ)*a), smul_add,
      show q.den • ((q:ℝ)*a) = q.num • a by
        rw [nsmul_eq_mul, ← mul_assoc, rat_rel, zsmul_eq_mul]]
    rw [← natCast_zsmul a, ← add_smul, hi, hi, add_smul, natCast_zsmul]

lemma of_half (f : ℝ → Flux A)
    (hc : Continuous (fun t => f t⁺))
    (hn : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t → f (n • t) = n • f t) :
    ∃ x : Ray A, ∀ t, 0 ≤ t → fn x t = f t := by
  have hz : f 0 = 0 := by simpa using hn 0 (le_refl 0)
  obtain ⟨x,hx⟩ := of_homogeneous (fun t => f t⁺ - f (-t)⁺)
    (hc.sub (hc.comp continuous_neg))
    (fun n t => by rw [Flux.pos_nsmul, ← smul_neg, Flux.pos_nsmul, hn n (posPart_nonneg _),
      hn n (posPart_nonneg _), smul_sub])
    (fun _ => by rw [neg_sub, neg_neg])
  exact ⟨x, fun t ht => by rw [hx, posPart_eq_self.mpr ht, posPart_eq_zero.mpr (neg_nonpos.mpr ht),
    hz, sub_zero]⟩

def continuousSubgroup (A : Arith.{u}) : AddSubgroup (ℝ →+ Flux A) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := fun h k => Continuous.add h k
  neg_mem' := fun h => Continuous.neg h

instance : AddCommGroup (Ray A) := inferInstanceAs (AddCommGroup (continuousSubgroup A))

def observe (t : ℝ) : Ray A →+ Flux A where
  toFun x := fn x t
  map_zero' := rfl
  map_add' _ _ := rfl

lemma norm_int (z : ℤ) (x : Flux A) : ‖z • x‖ = |(z : ℝ)| * ‖x‖ := by
  rcases z with n | n
  · simpa using Flux.norm_nat x n
  · rw [negSucc_zsmul, norm_neg, Flux.norm_nat, Int.cast_negSucc, abs_neg]
    push_cast
    rw [abs_of_pos (by positivity)]

lemma norm_observe (t : ℝ) (x : Ray A) : ‖observe t x‖ = |t| * ‖observe 1 x‖ := by
  change ‖fn x t‖ = |t| * ‖fn x 1‖
  induction t using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
  | hp => exact isClosed_eq (continuous x).norm (by fun_prop)
  | ih q =>
    have p : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
    apply mul_left_cancel₀ p.ne'
    rw [← Flux.norm_nat, ← map_nsmul, nsmul_eq_mul, rat_rel,
      ← mul_assoc, ← abs_of_pos p, ← abs_mul, rat_rel,
      show (q.num : ℝ) = q.num • (1 : ℝ) from (zsmul_one _).symm, map_zsmul,
      norm_int, zsmul_one]

lemma focus_inj : Function.Injective (focus (A := A)) := by
  intro x y h
  change observe 1 x = observe 1 y at h
  apply Subtype.ext
  ext t
  change observe t x = observe t y
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm_observe, map_sub, h]
  simp

instance : NormedAddCommGroup (Ray A) :=
  .induced _ _ (observe 1) focus_inj

instance : PartialOrder (Ray A) := .lift focus focus_inj

lemma le_def : x ≤ y ↔ focus x ≤ focus y := .rfl

@[simp] lemma focus_zero : focus (0 : Ray A) = 0 := rfl

@[simp] lemma focus_add (x y : Ray A) : focus (x+y) = focus x + focus y := rfl

@[simp] lemma focus_neg (x : Ray A) : focus (-x) = -focus x := rfl

lemma hasSup (x y : Ray A) :
    ∃ z : Ray A, ∀ t : ℝ, 0 ≤ t → fn z t = fn x t ⊔ fn y t :=
  of_half _ (by fun_prop) fun _ _ _ => by rw [map_nsmul, map_nsmul, Flux.sup_nsmul]

instance : Max (Ray A) := ⟨fun x y => (hasSup x y).choose⟩
instance : Min (Ray A) := ⟨fun x y => -(-x ⊔ -y)⟩

lemma fn_sup (x y : Ray A) {t : ℝ} (ht : 0 ≤ t) :
    fn (x ⊔ y) t = fn x t ⊔ fn y t := (hasSup x y).choose_spec t ht

@[simp] lemma focus_sup (x y : Ray A) : focus (x ⊔ y) = focus x ⊔ focus y :=
  fn_sup _ _ zero_le_one

@[simp] lemma focus_inf (x y : Ray A) : focus (x ⊓ y) = focus x ⊓ focus y := by
  change focus (-(-x ⊔ -y)) = _
  rw [focus_neg, focus_sup, focus_neg, focus_neg, neg_sup, neg_neg, neg_neg]

instance : DistribLattice (Ray A) :=
  focus_inj.distribLattice _ .rfl .rfl focus_sup focus_inf

instance : IsOrderedAddMonoid (Ray A) where
  add_le_add_left _ _ h _ := le_def.mpr (add_le_add (le_def.mp h) le_rfl)

lemma norm_eq (x : Ray A) : ‖x‖ = ‖focus x‖ := rfl

@[simp] lemma focus_abs (x : Ray A) : focus |x| = |focus x| := by
  rw [abs, focus_sup, focus_neg]; rfl

instance : HasSolidNorm (Ray A) where
  solid _ _ h := by
    rw [le_def, focus_abs, focus_abs] at h
    rw [norm_eq, norm_eq]
    exact HasSolidNorm.solid h

instance : SMul ℝ (Ray A) where
  smul a x :=
    ⟨(fn x).comp ⟨⟨(· * a), zero_mul _⟩, fun _ _ => add_mul ..⟩,
      (continuous x).comp (continuous_id.mul continuous_const)⟩

lemma fn_smul (a : ℝ) (x : Ray A) (t : ℝ) :
    fn (a • x) t = fn x (t * a) := rfl

lemma focus_smul (a : ℝ) (x : Ray A) : focus (a • x) = fn x a := by
  rw [focus, fn_smul, one_mul]

instance : NormedSpace ℝ (Ray A) where
  one_smul x := focus_inj (focus_smul 1 x)
  mul_smul a b x := focus_inj (by rw [focus_smul, focus_smul, fn_smul])
  smul_zero a := focus_inj (focus_smul a 0)
  smul_add _ _ _ := focus_inj (by rw [focus_smul, focus_add, focus_smul, focus_smul]; rfl)
  add_smul _ _ _ := focus_inj (by rw [focus_smul, focus_add, focus_smul, focus_smul, map_add])
  zero_smul _ := focus_inj (by rw [focus_smul, map_zero, focus_zero])
  norm_smul_le a x := by
    rw [norm_eq, focus_smul]
    exact (norm_observe a x).le

instance : PosSMulMono ℝ (Ray A) where
  smul_le_smul_of_nonneg_left a ha x y h := by
    rw [le_def, focus_smul, focus_smul, ← sup_eq_right, ← fn_sup _ _ ha,
      sup_eq_right.mpr h]

lemma isometry_focus : Isometry (focus (A := A)) := fun _ _ => rfl

instance : CompleteSpace (Ray A) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc (t : ℝ) : CauchySeq fun i => fn (u i) t := by
    have h := isometry_focus.uniformContinuous.comp_cauchySeq
      ((lipschitzWith_smul t).uniformContinuous.comp_cauchySeq hu)
    simpa only [Function.comp_def, focus_smul] using h
  choose f hf using (fun t => cauchySeq_tendsto_of_complete (hc t))
  have hz : f 0 = 0 := tendsto_nhds_unique (hf 0) (by simp)
  have ha (s t) : f (s+t) = f s + f t :=
    tendsto_nhds_unique (hf _) (((hf s).add (hf t)).congr fun _ => (map_add ..).symm)
  let g : ℝ →+ Flux A := ⟨⟨f,hz⟩,ha⟩
  have hn (t) : ‖g t‖ = |t| * ‖g 1‖ :=
    tendsto_nhds_unique (hf t).norm
      (((hf 1).norm.const_mul _).congr fun _ => (norm_observe ..).symm)
  have hl : LipschitzWith (nnnorm (g 1)) g := LipschitzWith.of_dist_le_mul fun s t => by
    rw [dist_eq_norm, ← map_sub, hn, Real.dist_eq, coe_nnnorm, mul_comm]
  exact ⟨⟨g,hl.continuous⟩, isometry_focus.tendsto_nhds_iff.mpr (hf 1)⟩

instance : CostSpace (Ray A) where
  total := (Flux.charge.comp (observe 1)).toRealLinearMap (by
    have h : LipschitzWith 1 (Flux.charge.comp (observe 1) : Ray A →+ ℝ) :=
      LipschitzWith.of_dist_le_mul fun _ _ => by
        rw [Real.dist_eq, ← map_sub, NNReal.coe_one, one_mul, dist_eq_norm, norm_eq]
        exact Flux.abs_charge_le _
    exact h.continuous)
  norm_eq h := Flux.norm_nonneg_eq (le_def.mp h)

lemma cost_def (x : Ray A) : cost x = Flux.charge (focus x) := rfl

end Ray

end Realm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
