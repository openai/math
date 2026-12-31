module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Dial
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Shards
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.CongMat
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar

/-!
# The unary dial
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF

section Glue
variable {m n : Type*} {R S I : Type*} [CommRing R] [CommRing S]
variable {x : R} {s : Finset I} {a : I → R}

/-- Fix common choice of CRT interpolant, preserving zero. -/
def glue (s : Finset I) (a g : I → R) : R := Classical.epsilon (fun z =>
  (∀ i ∈ s, a i ∣ z - g i) ∧ ((∀ i ∈ s, g i = 0) → z = 0))

lemma glue_spec (h : Shards x s a) (g : I → R) :
    (∀ i ∈ s, a i ∣ glue s a g - g i) ∧ ((∀ i ∈ s, g i = 0) → glue s a g = 0) := by
  unfold glue
  refine Classical.epsilon_spec (p := fun z =>
    (∀ i ∈ s, a i ∣ z - g i) ∧ ((∀ i ∈ s, g i = 0) → z = 0)) ?_
  by_cases e : ∀ i ∈ s, g i = 0
  · exact ⟨0, fun i hi => by rw [e i hi,sub_self]; exact dvd_zero _, fun _ => rfl⟩
  · obtain ⟨z,k⟩ := h.interpolate g
    exact ⟨z,k,fun n => (e n).elim⟩

lemma glue_congr (a : I → R) {g k : I → R} (e : ∀ i ∈ s, g i = k i) :
    glue s a g = glue s a k := by
  unfold glue
  apply congrArg Classical.epsilon
  ext
  simp +contextual only [e]

def mix (s : Finset I) (a : I → R) (g : I → Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j => glue s a fun k => g k i j

lemma mix_spec (h : Shards x s a) (g : I → Matrix m n R)
    {k} (hk : k ∈ s) (f : R →+* S) (e : f (a k) = 0) :
    (mix s a g).map f = (g k).map f :=
  Matrix.ext fun i j => test_diff f e ((glue_spec h (fun k => g k i j)).1 k hk)

lemma test_entry (f : R →+* S) {A B : Matrix m n R} (e : A.map f = B.map f) (i j) :
    f ((A-B) i j) = 0 := by
  rw [Matrix.sub_apply,map_sub]
  exact sub_eq_zero.mpr (Matrix.ext_iff.mpr e i j)

end Glue

variable (p : ℕ) [Fact p.Prime]

lemma aq_unit : IsUnit (p : AQ p) := by
  rw [← map_natCast (incQ p)]
  exact IsLocalization.Away.algebraMap_isUnit _

variable {l u i : ℤ}

abbrev Xiq (i : ℤ) := incQ p (ξ p i)
abbrev Jq (l u : ℤ) := incQ p (jump p l u)
abbrev Zq := incQ p (z p)

lemma shards (h : l ≤ u) : Shards (Jq p l u) (Finset.Ico l u) (Xiq p) :=
  ⟨map_prod (incQ p) (ξ p) (Finset.Ico l u) ▸ (jump_assoc p h).map (incQ p),
   fun _ _ _ _ n => ξ_ξ_coprime _ (aq_unit p) n⟩

lemma leg_lo (h : i ∈ Finset.Ico l u) : (↑l : Cut) ≤ ↑i :=
  WithBot.coe_le_coe.mpr (Finset.mem_Ico.mp h).1

lemma leg_hi (h : i ∈ Finset.Ico l u) : (↑i : Cut) < ↑u :=
  WithBot.coe_lt_coe.mpr (Finset.mem_Ico.mp h).2

lemma span_le (h : i ∈ Finset.Ico l u) : l ≤ u :=
  (Finset.mem_Ico.mp h).1.trans (Finset.mem_Ico.mp h).2.le

lemma Jq_comp {v : ℤ} (h : l ≤ u) (h' : u ≤ v) :
    Jq p l u * Jq p u v = Jq p l v := by
  rw [Jq,Jq,← map_mul,jump_mul_jump p (WithBot.coe_le_coe.mpr h) (WithBot.coe_le_coe.mpr h')]

lemma Jq_z (h : l ≤ u) : IsCoprime (Jq p l u) (Zq p) :=
  (shards p h).cop fun i _ => (z_ξ_coprime _ (aq_unit p) i).symm

lemma Jq_high (h : l ≤ u) (hi : i < l) : IsCoprime (Xiq p i) (Jq p l u) :=
  (jump_ξ_coprime _ (aq_unit p) (WithBot.coe_le_coe.mpr h) (.inr (WithBot.coe_lt_coe.mpr hi))).symm

lemma Jq_sep {r v : ℤ} (h : l ≤ u) (h' : u ≤ r) (h'' : r ≤ v) :
    IsCoprime (Jq p l u) (Jq p r v) :=
  (shards p h).cop fun _ hi => Jq_high p h'' ((Finset.mem_Ico.mp hi).2.trans_le h')

variable {p} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Kit p ι)

abbrev Upq (l u : ℤ) := (K.up l u).map (incQ p)
abbrev Dnq (l u : ℤ) := (K.dn l u).map (incQ p)

def InvOk (u i : ℤ) (D : Matrix ι ι (AQ p)) : Prop :=
  CongMat (K.leg i) (K.decode i u * D) 1 ∧ CongMat (K.leg i) (D * K.decode i u) 1

def LiftOk (l u i : ℤ) (D : Matrix ι ι (AQ p)) : Prop :=
  CongMat (K.leg i) (K.decode i u * Upq K l u * D)
    (Matrix.diagonal fun k => Jq p l u ^ K.wtNat k)

def invAt (u i : ℤ) := Classical.epsilon (InvOk K u i)
def liftAt (l u i : ℤ) := Classical.epsilon (LiftOk K l u i)

/-- Simultaneous dial at one phase. -/
def unary (l u : ℤ) : Dial ι (AQ p) where
  X := Jq p l u
  up := Upq K l u
  dn := Dnq K l u
  D := mix (Finset.Ico l u) K.leg (fun i => K.decode i u)
  J := mix (Finset.Ico l u) K.leg (invAt K u)
  L := mix (Finset.Ico l u) K.leg (liftAt K l u)

abbrev Dq (l u : ℤ) := (unary K l u).D

variable {S : Type*} [CommRing S]

lemma Dq_spec (hi : i ∈ Finset.Ico l u) (f : AQ p →+* S) (e : f (K.leg i) = 0) :
    (Dq K l u).map f = (K.decode i u).map f :=
  mix_spec ((shards p (span_le hi)).pow K.w) (fun i => K.decode i u) hi f e

variable {K}

lemma invAt_spec (h : K.Decodes) (hi : i ∈ Finset.Ico l u) :
    InvOk K u i (invAt K u i) :=
  Classical.epsilon_spec (p := InvOk K u i) (h.invertible (leg_hi hi))

lemma liftAt_spec (h : K.Decodes) (hi : i ∈ Finset.Ico l u) :
    LiftOk K l u i (liftAt K l u i) := by
  apply Classical.epsilon_spec (p := LiftOk K l u i)
  obtain ⟨D,hD⟩ := (h.step (leg_lo hi) (leg_hi hi)).2
  obtain ⟨c,r⟩ := (shards p (span_le hi)).single hi
  let B := Matrix.diagonal fun k => c ^ K.wtNat k
  refine ⟨D * B, ?_⟩
  rw [LiftOk,← Matrix.mul_assoc]
  have m : K.diag i * B = Matrix.diagonal fun k => Jq p l u ^ K.wtNat k := by
    rw [Kit.diag,Matrix.diagonal_mul_diagonal,r]
    simp only [mul_pow,Xiq]
  rw [← m]
  exact hD.mul CongMat.refl

lemma wtNat_le (h : K.Basic) (k) : K.wtNat k ≤ K.w :=
  Int.toNat_le.mpr (h.upper k)

abbrev short (K : Kit p ι) (k) := (K.wt k).toNat

lemma short_le (K : Kit p ι) (k) : short K k ≤ K.wtNat k := by
  unfold short Kit.wtNat
  omega

lemma short_add (K : Kit p ι) (k) : K.wtNat k ≤ K.n + short K k := by
  unfold short Kit.wtNat
  omega

lemma Dq_image (b : K.Basic) (h : K.Decodes)
    {v : ℤ} (lv : l ≤ v) (vu : v ≤ u) (k j) :
    Jq p v u ^ K.wtNat k ∣ (Dq K l u * Upq K v u) k j := by
  apply ((shards p vu).pow _).test
  intro i hi Q _ f zero
  have hi' : i ∈ Finset.Ico l u :=
    Finset.mem_Ico.mpr ⟨lv.trans (Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2⟩
  have e : f (K.leg i) = 0 := test_dvd f zero (pow_dvd_pow _ (wtNat_le b k))
  obtain ⟨D,d⟩ := (h.step (leg_lo hi) (leg_hi hi)).1
  change ((Dq K l u * Upq K v u).map f) k j = 0
  rw [Matrix.map_mul,Dq_spec K hi' f e,← Matrix.map_mul,Upq,d.spec f e,
      Matrix.map_apply,Kit.diag,Matrix.diagonal_mul,map_mul]
  exact mul_eq_zero_of_left zero _

lemma Upq_Dnq (b : K.Basic) (lu : l ≤ u) :
    Upq K l u * Dnq K l u = Jq p l u ^ K.w • 1 := by
  rw [Upq,Dnq,← Matrix.map_mul,b.up_dn (WithBot.coe_le_coe.mpr lu),mmap_smul,
      map_pow,mmap_one]

lemma Dnq_Upq (b : K.Basic) (lu : l ≤ u) :
    Dnq K l u * Upq K l u = Jq p l u ^ K.w • 1 := by
  rw [Upq,Dnq,← Matrix.map_mul,b.dn_up (WithBot.coe_le_coe.mpr lu),mmap_smul,
      map_pow,mmap_one]

lemma Upq_comp (b : K.Basic) {v : ℤ} (lu : l ≤ u) (uv : u ≤ v) :
    Upq K u v * Upq K l u = Upq K l v := by
  rw [Upq,Upq,← Matrix.map_mul,b.up_comp (WithBot.coe_le_coe.mpr lu) (WithBot.coe_le_coe.mpr uv)]

lemma unary_ok (b : K.Basic) (h : K.Decodes) (lu : l ≤ u) :
    (unary K l u).Ok K.w K.wtNat := by
  have shards := (shards p lu).pow K.w
  refine ⟨Upq_Dnq b lu,Dnq_Upq b lu,?_,?_,Dq_image b h le_rfl lu,?_⟩
  all_goals
    intro k j
    apply shards.test
    intro i hi Q _ f e
    apply test_entry
    simp only [Matrix.map_mul, show (unary K l u).D = Dq K l u from rfl,Dq_spec K hi f e]
    have J : (unary K l u).J.map f = (invAt K u i).map f :=
      mix_spec shards (invAt K u) hi f e
  · rw [J,← Matrix.map_mul]; exact (invAt_spec h hi).1.spec f e
  · rw [J,← Matrix.map_mul]; exact (invAt_spec h hi).2.spec f e
  · have L : (unary K l u).L.map f = (liftAt K l u i).map f :=
      mix_spec shards (liftAt K l u) hi f e
    rw [L,← Matrix.map_mul,← Matrix.map_mul]
    exact CongMat.spec f (liftAt_spec h hi) e

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
