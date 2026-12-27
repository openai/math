module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.QModZ.Fraction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Tau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.CasselsPairing

/-!
# The trace pairing and its cyclic formula
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common _root_.CategoryTheory CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

open scoped Classical
open Biext
variable (P : Biext E.toGS E.toGS)

/-- Pairing on trace fibers; by convention zero unless both are locally soluble. -/
def contact (y z : E.pts ℚ) : QModZ :=
  if h : W.absolute.IsLocal y ∧ W.absolute.IsLocal z then
    (W.absolute.PA P).ct (W.absolute.shaTau y h.1) (W.absolute.shaTau z h.2)
  else 0

variable {y y' z z' : E.pts ℚ}

lemma contact_eq (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z) :
    W.contact P y z = (W.absolute.PA P).ct (W.absolute.shaTau y hy) (W.absolute.shaTau z hz) :=
  _root_.dite_eq_left ⟨hy,hz⟩

lemma contact_add_left (hy : W.absolute.IsLocal y) (hy' : W.absolute.IsLocal y')
    (hz : W.absolute.IsLocal z) :
    W.contact P (y+y') z = W.contact P y z + W.contact P y' z := by
  rw [W.contact_eq P (hy.add hy') hz, W.contact_eq P hy hz, W.contact_eq P hy' hz,
    W.absolute.shaTau_add hy hy', map_add, AddMonoidHom.add_apply]

lemma contact_add_right (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z)
    (hz' : W.absolute.IsLocal z') :
    W.contact P y (z+z') = W.contact P y z + W.contact P y z' := by
  rw [W.contact_eq P hy (hz.add hz'), W.contact_eq P hy hz, W.contact_eq P hy hz',
    W.absolute.shaTau_add hz hz', map_add]

lemma contact_nsmul_left (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z) (k : ℕ) :
    W.contact P (k • y) z = k • W.contact P y z := by
  rw [W.contact_eq P (hy.nsmul k) hz, W.contact_eq P hy hz,
    W.absolute.shaTau_nsmul hy k, map_nsmul, AddMonoidHom.smul_apply]

lemma contact_nsmul_right (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z) (k : ℕ) :
    W.contact P y (k • z) = k • W.contact P y z := by
  rw [W.contact_eq P hy (hz.nsmul k), W.contact_eq P hy hz, W.absolute.shaTau_nsmul hz k, map_nsmul]

lemma nsmul_contact (y z : E.pts ℚ) : n • W.contact P y z = 0 := by
  unfold contact
  split
  · rename_i h
    have hz := W.absolute.nsmul_shaTau h.2
    rw [Nat.div_one] at hz
    rw [← map_nsmul, hz, map_zero]
  · exact smul_zero _

namespace Step

variable {W} {V : Wheel E m} (L : Step W V)

lemma ct_skew (h : P.flip.linear = P.linear) (x z : L.A.Sha) :
    (L.PA P).ct x ((L.sa ^ m).onSha z) = (L.PA P).ct z x := by
  have hn (u : L.A.toGS ⟶ L.A.toGS) : (-u).onSha = -u.onSha := by
    rw [eq_neg_iff_add_eq_zero, ← GS.onSha_add, neg_add_cancel, GS.onSha_zero]
  have := (L.pa_skew h).ct_eq x z
  rwa [hn, AddMonoidHom.neg_apply, map_neg, GS.onSha_id, AddMonoidHom.id_apply,
    ct_flip, neg_inj] at this

end Step

lemma contact_symm (h : P.flip.linear = P.linear) (y z : E.pts ℚ) :
    W.contact P y z = W.contact P z y := by
  unfold contact
  split
  · rename_i e
    rw [_root_.dite_eq_left e.symm, ← W.absolute.ct_skew P h (W.absolute.shaTau y e.1), W.absolute.fixed_shaTau]
  · rename_i e
    rw [_root_.dite_eq_right (fun h => e h.symm)]

/-- Slot system for evaluating the pairing on the trace kernel. -/
def slots : Slots (W.absolute.PA P) P W.χ where
  f i := W.absolute.i.baseChange Ω ≫ W.proj i
  g i := W.incl i ≫ W.absolute.d.baseChange Ω
  adj i := ((W.absolute.pa_i P).bc _).trans (W.px_proj P i)
  sum_f := by
    have h : W.absolute.i ≫ W.aug = 0 := W.absolute.i_tr
    rw [← Preadditive.comp_sum, ← W.aug_baseChange, ← comp_baseChange, h, zero_baseChange]
  sum_g := by
    have h : W.diag ≫ W.absolute.d = 0 := W.absolute.Δ_d
    rw [← Preadditive.sum_comp, ← W.diag_baseChange, ← comp_baseChange, h, zero_baseChange]
  gal_f σ i := by rw [comp_gal, proj_gal, baseChange_gal]
  gal_g σ i := by rw [comp_gal, incl_gal, baseChange_gal]

lemma slots_left (y : E.pts ℚ) : (W.slots P).Left y (W.rep0 y) := by
  intro σ i
  dsimp only
  change W.coord (.id _ _) i (W.absolute.i.onPts Ω (W.rep0 y σ)) = _
  rw [i_rep0, map_sub, coord_slot, coord_slot]
  simp only [χm, eq_comm (b := i)]

lemma slots_right (z : E.pts ℚ) : (W.slots P).Right z (W.rep0 z) := by
  intro σ
  rw [d_sum_rep0]
  refine Finset.sum_nbij' Nat.cast ZMod.val ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hil := Finset.mem_range.mp hi
    rwa [ZMod.val_natCast_of_lt (hil.trans (ZMod.val_lt _))]
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i hi
    exact ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans (ZMod.val_lt _))
  · intro i _
    exact ZMod.natCast_zmod_val i
  · intros
    rfl

/-- A bridge satisfying the cyclic formula (for a chosen rational frame `h`). -/
structure Window (y z : E.pts ℚ) (h : (P.obj (algebraMap ℚ ℚ)).E) where
  bridge : (W.absolute.PA P).Bridge (W.rep0 y) (W.rep0 z)
  formula : (W.slots P).Formula y z h bridge

lemma window_nonempty (h : (P.obj (algebraMap ℚ ℚ)).E)
    (hy : (P.obj (algebraMap ℚ ℚ)).fst h = y)
    (hz : (P.obj (algebraMap ℚ ℚ)).snd h = z) :
    Nonempty (W.Window P y z h) := by
  obtain ⟨F,hF⟩ := (W.slots P).exists_formula h hy hz (W.slots_left P y) (W.slots_right P z)
  exact ⟨⟨F,hF⟩⟩

section Field

variable {K : Type} [Field K] [Algebra ℚ K] (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)

local notation "K'" => AlgebraicClosure K

/-- Our torsor is pointed after splitting via a slot-zero lift;
a K-point in these coordinates has the form t plus the slot-zero lift,
where t satisfies `IsOrigin`. -/
def IsOrigin (y : E.pts ℚ) (t : W.absolute.A.pts K') : Prop :=
  (W.absolute.A.toGS.bc (algebraMap ℚ K)).IsOrigin (W.absolute.A.galResZ1 j (W.rep0 y)) t

/-- Image in X of a point with coordinate t. -/
def originX (y : E.pts ℚ) (t : W.absolute.A.pts K') : W.X.pts K' :=
  W.absolute.i.onPts K' t + W.slot j 0 (E.extend ℚ K' y)

lemma aug_originX (y t) : W.aug.onPts K' (W.originX j y t) = E.extend ℚ K' y := by
  have : W.aug.onPts K' (W.absolute.i.onPts K' t) = 0 := t.property
  rw [originX, map_add, this, zero_add, aug_slot]

lemma isOrigin_iff (y t) :
    W.IsOrigin j y t ↔
      ∀ σ : GalAbs K, σ.restrictScalars ℚ • W.originX j y t = W.originX j y t := by
  refine forall_congr' fun σ => ?_
  change W.absolute.A.mapPts j (W.rep0 y (GalAbs.restrict j σ)) =
    t - σ.restrictScalars ℚ • t ↔ _
  rw [← W.absolute.i_injective.eq_iff, onPts_mapPts, i_rep0, map_sub, map_sub]
  have s (a) : W.X.mapPts j (W.slot (.id _ _) a (E.extend ℚ Ω y)) =
      W.slot j a (E.extend ℚ K' y) := by
    rw [W.map_slot (.id _ _) j j 1 rfl, χm_one, add_zero, GS.mapPts_extend]
  rw [s, s, onPts_smul, originX, smul_add, ← slot_res, GS.smul_extend, zero_add,
    sub_eq_sub_iff_add_eq_add]
  constructor <;> intro h <;> rw [add_comm] <;> exact h

lemma exists_origin (x : W.X.pts K) (hx : W.aug.onPts K x = E.extend ℚ K y) :
    ∃ t, W.IsOrigin j y t ∧ W.originX j y t = W.X.extend K K' x := by
  have hz : W.aug.onPts K' (W.X.extend K K' x - W.slot j 0 (E.extend ℚ K' y)) = 0 := by
    rw [map_sub, aug_slot, GS.extend, onPts_mapPts, hx, GS.mapPts_extend, sub_self]
  let t : W.absolute.A.pts K' := ⟨_,hz⟩
  have ht : W.originX j y t = W.X.extend K K' x := sub_add_cancel _ _
  exact ⟨t, (W.isOrigin_iff ..).mpr fun σ => by rw [ht, rat_fixed], ht⟩

lemma slots_coord (i : ZMod n) (y t) :
    (((W.slots P).f i).mapOver j).onBase t +
      (if i = 0 then E.extend ℚ K' y else 0) =
        W.coord j i (W.originX j y t) := by
  rw [originX, map_add, coord_slot]
  change ((W.absolute.i.baseChange Ω ≫ W.proj i).mapOver j).onBase t + _ = _
  rw [comp_mapOver, baseChange_mapOver, comp_onBase, baseChange_onBase, coord_apply]
  simp only [eq_comm (a := (0 : ZMod n))]

end Field

/-- Q/Z-valued character. -/
def weight : Br.Char ℚ where
  hom := (QModZ.ofZMod n).toMultiplicative.comp W.χ.toMonoidHom
  open_ker := (isOpen_discrete ((QModZ.ofZMod n).toMultiplicative.ker : Set (Multiplicative (ZMod n)))).preimage W.χ.continuous

lemma weight_val (σ) : W.weight.val σ = QModZ.ofZMod n (W.χm σ) := rfl

lemma rep0_mem (hy : W.absolute.IsLocal y) :
    CRep.H1.mk (W.rep0 y) ∈ W.absolute.A.sha := by rwa [mk_rep0, W.absolute.tau_mem_sha]

namespace Window

variable {W P} {h : (P.obj (algebraMap ℚ ℚ)).E} (F : W.Window P y z h)

def cost : Place ℚ → QModZ := F.bridge.cost

lemma cost_support (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z) :
    (Function.support F.cost).Finite :=
  F.bridge.cost_support (W.rep0_mem hy) (W.rep0_mem hz)

lemma cost_sum (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z) :
    ∑ᶠ v, F.cost v = W.contact P y z := by
  have e {y} (hy : W.absolute.IsLocal y) :
      W.absolute.shaTau y hy = ⟨_, W.rep0_mem hy⟩ := Subtype.ext (W.mk_rep0 y).symm
  rw [W.contact_eq P hy hz, e hy, e hz]
  exact F.bridge.cost_sum _ _

section

variable {K : Type} [Field K] [Algebra ℚ K] (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
local notation "K'" => AlgebraicClosure K

lemma gauge (t : W.absolute.A.pts K') (ht : W.IsOrigin j y t)
    (s : ZMod n → (P.over K).geom.E)
    (hf : ∀ i, (P.over K).geom.fst (s i) = W.coord j i (W.originX j y t))
    (hs : ∀ i, (P.over K).geom.snd (s i) = E.extend ℚ K' z)
    (hg : ∀ σ i, (P.over K).act σ (s i) = s (i + W.χj j σ)) :
    ∃ a : Kˣ,
      (P.over K).geom.h.sum (E.extend ℚ K' z) s =
        Units.map (algebraMap K K').toMonoidHom a • P.map (algebraMap ℚ K') rfl h ∧
      F.bridge.Gauge j t (W.weight.restrict j).val a := by
  obtain ⟨a,h₁,h₂⟩ := F.formula j t s ht (fun i => (hf i).trans (W.slots_coord P j i y t).symm) hs hg
  refine ⟨a,h₁,?_⟩
  convert h₂ using 1
  funext σ
  exact QModZ.ofZMod_val _ _

end

section

variable (v : Place ℚ)
local notation "K" => v.Completion
local notation "K'" => AlgebraicClosure K

lemma cost_tuple (hy : W.absolute.IsLocal y) (hz : W.absolute.IsLocal z) (j : Ω →ₐ[ℚ] K')
    (x : W.X.pts K) (hx : W.aug.onPts K x = E.extend ℚ K y)
    (s : ZMod n → (P.over K).geom.E)
    (hf : ∀ i, (P.over K).geom.fst (s i) = W.tuple j i x)
    (hs : ∀ i, (P.over K).geom.snd (s i) = E.extend ℚ K' z)
    (hg : ∀ σ i, (P.over K).act σ (s i) = s (i + W.χj j σ)) :
    ∃ a : Kˣ,
      (P.over K).geom.h.sum (E.extend ℚ K' z) s =
        Units.map (algebraMap K K').toMonoidHom a • P.map (algebraMap ℚ K') rfl h ∧
      F.cost v = Br.bhn.inv K ((W.weight.restrict j).symbol a) := by
  obtain ⟨t,ht,ht'⟩ := W.exists_origin j x hx
  obtain ⟨a,h₁,h₂⟩ := F.gauge j t ht s (fun i => by rw [ht']; exact hf i) hs hg
  exact ⟨a,h₁,F.bridge.cost_eq (W.rep0_mem hy) (W.rep0_mem hz) v (W.weight.restrict j) h₂⟩

end
end Window

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
