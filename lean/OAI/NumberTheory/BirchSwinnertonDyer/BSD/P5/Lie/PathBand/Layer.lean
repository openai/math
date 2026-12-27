module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathBand.Coarse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Bilateral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Fixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.WeightCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal



namespace PathBand
open Ops
open Common.BoundedArray (IsBounded)

local notation "Ω" => AlgebraicClosure ℚ

variable {p : Nat.Primes} {O : Ops p} {V : Shape} {B : PathBand O V}
variable {D : Log.Shape} {d : ℕ}

/-- Separator of the square-zero action. -/
def Separates (B : PathBand O V) (e : Matrix B.s B.s O.A) : Prop :=
  ∀ z : Formal, Formal.res z = 0 →
    (1-e) * B.act.arith z = 0 ∧ B.act.arith z * e = 0

def Table.aw (a : Table B D) (x : a.idx → Formal) : Matrix B.s B.s O.A :=
  ∑ i, B.act.arith (x i) * a.M i

namespace Table

variable {a : Table B D} {e : Matrix B.s B.s O.A}

theorem Good.left (ha : a.Good d) (x : a.idx → Formal) (j) :
    a.aw x * a.M j = B.act.arith (x j) * a.M j := by
  simp only [aw, Finset.sum_mul, mul_assoc, ha.mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [h]
  · simp

theorem Good.right (ha : a.Good d) (x : a.idx → Formal) (j) :
    a.M j * a.aw x = B.act.arith (x j) * a.M j := by
  simp only [aw, Finset.mul_sum, fun z ↦ ((ha.mask j).arith z).left_comm, ha.mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Ne.symm h]
  · simp

theorem Good.arith (ha : a.Good d) (x : a.idx → Formal) (z : Formal) :
    Commute (a.aw x) (B.act.arith z) := by
  refine Commute.sum_left _ _ _ fun i _ ↦ ?_
  exact Commute.mul_left ((Commute.all ..).map _) ((ha.mask i).arith _)

theorem Good.layer (ha : a.Good d) (he : B.Separates e)
    (x : a.idx → Formal) (hx : ∀ i, Formal.res (x i) = 0) :
    a.aw x * (1-e) = a.aw x ∧ e * a.aw x = a.aw x := by
  rw [mul_sub,mul_one, sub_eq_self]
  constructor
  · rw [aw, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← ((ha.mask i).arith _).eq, mul_assoc, (he _ (hx i)).2, mul_zero]
  · symm
    rw [← sub_eq_zero, ← one_sub_mul, aw, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← mul_assoc, (he _ (hx i)).1, zero_mul]

end Table

namespace Chunk
variable (P : Chunk B)

def aa : (P.a.idx → P.b.idx → Formal) →+ Matrix B.s B.s O.A where
  toFun w := ∑ i, ∑ j, B.act.arith (w i j) * (P.a.M i * P.b.M j)
  map_zero' := by simp
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]

theorem aa_left (ha : P.a.Good d) (w) (x) :
    P.aa (fun i j ↦ w i j * x i) = P.a.aw x * P.aa w := by
  simp only [aa,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(ha.arith ..).left_comm, ← mul_assoc (P.a.aw x) (P.a.M i), ha.left]
  simp only [mul_assoc]

theorem aa_right (ha : P.a.Good d) (hb : P.b.Good d) (w) (x) :
    P.aa (fun i j ↦ w i j * x j) = P.aa w * P.b.aw x := by
  simp only [aa,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_mul, Finset.sum_mul, mul_assoc]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hb.right, ((ha.mask i).arith _).left_comm]

theorem layer {e} (ha : P.a.Good d) (hb : P.b.Good d) (he : B.Separates e)
    (w z : P.a.idx → P.b.idx → Formal) (h : ∀ i j, Formal.res (w i j) = Formal.res (z i j)) :
    (1-e) * P.aa w = (1-e) * P.aa z ∧ P.aa w * e = P.aa z * e := by
  rw [← sub_eq_zero,← mul_sub, ← sub_eq_zero (a := P.aa w * e), ← sub_mul, ← map_sub]
  have vanish i j : Formal.res ((w-z) i j) = 0 := by simp [h]
  constructor
  · simp only [aa,AddMonoidHom.coe_mk,ZeroHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← mul_assoc,(he _ (vanish i j)).1,zero_mul]
  · simp only [aa,AddMonoidHom.coe_mk,ZeroHom.coe_mk, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← (((ha.mask i).arith _).mul_left ((hb.mask j).arith _)).eq, mul_assoc,
      (he _ (vanish i j)).2,mul_zero]

theorem canon_real (hs : B.ScalarLaws) (w : P.a.idx → P.b.idx → Ω) :
    O.Rm (P.aa (fun i j ↦ Formal.canon (w i j))) =
      P.rr (fun i j ↦ ArchSector.eval (w i j)) := by
  simp only [aa,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,Rm_mul,
    rr,LinearMap.coe_mk,AddHom.coe_mk,hs.theta_eval]
  rfl

theorem aa_support (ha : P.a.Good d) (hb : P.b.Good d) (hs : B.ScalarLaws) (w) :
    Entries (B.support : Set O.A) (P.aa w) :=
  Entries.sum fun i _ ↦ Entries.sum fun j _ ↦ (hs.support _).mul
    ((ha.mask i).support.mul (hb.mask j).support)

end Chunk

variable {rules : LabelRules V} {v : V → ℤ} {k : ℕ} {I : Type}
variable {n : I → ℕ} {P : I → Chunk B} {e : Matrix B.s B.s O.A}

abbrev Pairs (P : I → Chunk B) := Σ j : (Σ i, (P i).a.idx), (P j.1).b.idx
abbrev OnPairs (P : I → Chunk B) (R : Type*) := ∀ i, (P i).a.idx → (P i).b.idx → R

def unc {P : I → Chunk B} {R : Type*} (w : OnPairs P R) (j : Pairs P) : R :=
  w j.1.1 j.1.2 j.2

theorem OnChunk.mask_clear (hp : OnChunk rules v d k n P) :
    O.AClear (fun j : Pairs P ↦ (P j.1.1).a.M j.1.2 * (P j.1.1).b.M j.2) :=
  (hp.a.clear.reindex fun j : Pairs P ↦ j.1).mul (hp.b.clear.reindex fun j : Pairs P ↦ ⟨j.1.1,j.2⟩)

theorem OnChunk.aa_clear (hp : OnChunk rules v d k n P) (w : OnPairs P Formal)
    (hw : O.AClear (fun j ↦ B.act.arith (unc w j))) :
    O.AClear (fun i ↦ (P i).aa (w i)) := by
  simp only [Chunk.aa,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  apply Clear.sum_fiber
  apply Clear.sum_fiber
  exact hw.mul hp.mask_clear

/-- Conditions on values of a polynomial vanishing on the locus of zero displacement. -/
structure ShortVanishing (n : I → ℕ) (P : I → Chunk B) (w : OnPairs P Ω) : Prop where
  bd : IsBounded (unc w)
  low : Low n P (fun i j k ↦ ArchSector.eval (w i j k))
  patch : ∃ C : ℝ, 0 < C ∧ ∀ i j k (γ : ArchSector),
    (P i).a.tag j γ = (P i).b.tag k γ →
    ‖γ.emb (w i j k)‖ ≤ C / Real.sqrt (mord p (n i))

def exactPart (w : OnPairs P Ω) (i : I) :=
  (P i).aa (fun j k ↦ Formal.canon (w i j k))

variable [Background O]

theorem OnChunk.layer_ultra (hp : OnChunk rules v d k n P)
    (hs : B.ScalarLaws) (he : B.Separates e)
    (w : OnPairs P Ω) (hw : ShortVanishing n P w) :
    O.Ultra n (fun i ↦ O.Rm ((1-e) * exactPart w i)) ∧
    O.Ultra n (fun i ↦ O.Rm (exactPart w i * e)) := by
  have tiny : O.Tiny n (fun i ↦ O.Rm (exactPart w i)) := by
    obtain ⟨C,hC,h⟩ := hw.patch
    simp only [exactPart,fun i ↦ (P i).canon_real hs (w i)]
    exact hp.bilateral _ hw.low C hC h
  let z : OnPairs P Formal := fun i j k ↦ Formal.lift (w i j k)
  have clear := hp.aa_clear z (hs.lift_clear _ hw.bd)
  have lay i := (P i).layer (hp.a.good i) (hp.b.good i) he
    (fun j k ↦ Formal.canon (w i j k)) (z i) (by simp [z])
  constructor
  · apply ultra_of_tiny
    · simp only [exactPart, fun i ↦ (lay i).1]
      exact (AClear.const _).mul clear
    · simp only [Rm_mul]
      exact (Cheap.arith ..).mul_tiny tiny
  · apply ultra_of_tiny
    · simp only [exactPart, fun i ↦ (lay i).2]
      exact clear.mul (AClear.const _)
    · simp only [Rm_mul]
      exact tiny.mul_cheap (Cheap.arith ..)

variable [Ops.Complete O]

private theorem OnTable.heavy_aw {D : I → Log.Shape} {a : ∀ i, Table B (D i)}
    (ha : OnTable d n a) (x : ∀ i, (a i).idx → Formal)
    (hx : O.Tame (fun _ ↦ 0) (fun j : Σ i, (a i).idx ↦ O.Rm (B.act.arith (x j.1 j.2)))) :
    O.Heavy n (fun i ↦ O.Rm ((a i).aw (x i))) := by
  simp only [Table.aw,map_sum,Rm_mul]
  apply Weight.heavy _ _ (.refl _)
  apply Weight.of_arrow
  simp only [map_sum]
  apply P3.Vol.ScaledWeight.sum ha.size
  exact ((hx.tmul ha.tame).mono (.const ..)).arrow

structure Delta (B : PathBand O V) {J : Type} (x : J → Formal) : Prop where
  vanish : ∀ j, Formal.res (x j) = 0
  tame : O.Tame (fun _ ↦ 0) (fun j ↦ O.Rm (B.act.arith (x j)))

omit [Background O] [Ops.Complete O] in
theorem Delta.reindex {J K : Type} {x : J → Formal} (hx : Delta B x) (f : K → J) :
    Delta B (fun k ↦ x (f k)) :=
  ⟨fun _ ↦ hx.vanish _, hx.tame.reindex f⟩

/-- Formal pair values having very small mask-weighted arithmetic sum. -/
def errors (n : I → ℕ) (P : I → Chunk B) : AddSubgroup (OnPairs P Formal) where
  carrier := {z | O.Ultra n (fun i ↦ O.Rm ((P i).aa (z i)))}
  zero_mem' := by
    simp only [_root_.Set.mem_ofPred_eq,Pi.zero_apply,map_zero]
    exact Ultra.zero
  add_mem' := by
    simp only [_root_.Set.mem_ofPred_eq,Pi.add_apply,map_add]
    exact fun h h' ↦ h.add h'
  neg_mem' := by
    simp only [_root_.Set.mem_ofPred_eq,Pi.neg_apply,map_neg]
    exact fun h ↦ h.neg

theorem OnChunk.error_left (hp : OnChunk rules v d k n P)
    (hs : B.ScalarLaws) (he : B.Separates e)
    (w : OnPairs P Ω) (hw : ShortVanishing n P w)
    (x : ∀ i, (P i).a.idx → Formal)
    (hx : Delta B (fun j : Σ i, (P i).a.idx ↦ x j.1 j.2)) :
    (fun i j k ↦ Formal.canon (w i j k) * x i j) ∈ errors n P := by
  have eq i : (P i).aa (fun j k ↦ Formal.canon (w i j k) * x i j) =
      (P i).a.aw (x i) * ((1-e) * exactPart w i) := by
    rw [←mul_assoc, ((hp.a.good i).layer he _ (fun j ↦ hx.vanish ⟨i,j⟩)).1]
    exact (P i).aa_left (hp.a.good i) _ _
  change O.Ultra _ (fun i ↦ O.Rm ((P i).aa _))
  simp only [eq]
  have h := (hp.a.heavy_aw x hx.tame).mul_ultra (hp.layer_ultra hs he w hw).1
  simpa only [Rm_mul] using h

theorem OnChunk.error_right (hp : OnChunk rules v d k n P)
    (hs : B.ScalarLaws) (he : B.Separates e)
    (w : OnPairs P Ω) (hw : ShortVanishing n P w)
    (x : ∀ i, (P i).b.idx → Formal)
    (hx : Delta B (fun j : Σ i, (P i).b.idx ↦ x j.1 j.2)) :
    (fun i j k ↦ Formal.canon (w i j k) * x i k) ∈ errors n P := by
  have eq i : (P i).aa (fun j k ↦ Formal.canon (w i j k) * x i k) =
      (exactPart w i * e) * (P i).b.aw (x i) := by
    rw [mul_assoc, ((hp.b.good i).layer he _ (fun j ↦ hx.vanish ⟨i,j⟩)).2]
    exact (P i).aa_right (hp.a.good i) (hp.b.good i) _ _
  change O.Ultra _ (fun i ↦ O.Rm ((P i).aa _))
  simp only [eq]
  have h := (hp.layer_ultra hs he w hw).2.mul_heavy (hp.b.heavy_aw x hx.tame)
  simpa only [Rm_mul] using h

omit [Ops.Complete O] in
theorem errors_mord {z : OnPairs P Formal} (hz : z ∈ errors n P) :
    (fun i ↦ mord p (n i) • z i) ∈ errors n P := by
  change O.Ultra _ (fun i ↦ O.Rm ((P i).aa _)) at hz ⊢
  simpa only [map_nsmul,Nat.cast_smul_eq_nsmul] using hz.rsmul (heavily_mord p n)

omit [Ops.Complete O]


/-- A complex coefficient (constant across sectors). -/
def solid (c : ℂ) : Sect ℂ := algebraMap ℂ (Sect ℂ) c

@[simp] theorem solid_apply (c : ℂ) (γ) : solid c γ = c := rfl

def lcoord (v : V) (u : Sect (V → ℤ)) : Sect ℂ := u.map (fun x ↦ x v)

def plin (q : V → ℂ) (u : Sect (V → ℤ)) : Sect ℂ := ∑ v, solid (q v) * lcoord v u

def row (B : PathBand O V) (q : V → ℂ) : Matrix B.s B.x O.R :=
  ∑ v, B.act.theta (solid (q v)) * B.psi v

def Trial.plabel (t : Trial B) (q : V → ℂ) :=
  ∑ σ, (t.pieces σ).rr (fun i j ↦ plin q ((t.pieces σ).u i j)) * O.Rm (t.pieces σ).c

omit [Background O] in
theorem Trial.plabel_eq (t : Trial B) (q : V → ℂ) :
    t.plabel q = ∑ v, B.act.theta (solid (q v)) * t.atInf v := by
  simp only [plabel,Chunk.rr,LinearMap.coe_mk,AddHom.coe_mk,plin,map_sum,map_mul,
    Finset.sum_mul,atInf,Chunk.term,Rm_mul,Finset.mul_sum,mul_assoc]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  rfl

theorem ScalarLaws.cheap_solid (hs : B.ScalarLaws) (n : I → ℕ) (c : ℂ) :
    O.Cheap n (fun _ ↦ B.act.theta (solid c)) :=
  (hs.theta_tame _ ‖c‖ (fun _ _ ↦ le_rfl)).cheap n (.const ..)

theorem OnTrial.near {t : I → Trial B} (ht : OnTrial rules v d k n t)
    (hs : B.ScalarLaws) (q : V → ℂ) :
    O.Tiny n (fun i ↦ B.row q * O.Rm (t i).X - (t i).plabel q) := by
  simp only [row,Matrix.sum_mul,Trial.plabel_eq, ← Finset.sum_sub_distrib,
    Matrix.mul_assoc, ← Matrix.mul_sub]
  apply Tiny.sum
  exact fun v _ ↦ (hs.cheap_solid ..).mul_tiny (ht.real_error v)

omit [Background O] in
private theorem OnTable.u_quad {D : I → Log.Shape} {a : ∀ i, Table B (D i)}
    (ha : OnTable d n a) (v : V) i j γ :
    ‖lcoord v ((a i).u j) γ‖ ≤ 1 * (mord p (n i) : ℝ)^2 := by
  change ‖(((a i).u j γ v : ℤ) : ℂ)‖ ≤ _
  rw [Complex.norm_intCast,one_mul]
  exact_mod_cast ha.u_le i j γ v

omit [Background O] in
theorem OnChunk.low (hp : OnChunk rules v d k n P) (q : V → ℂ) :
    Low n P (fun i j k ↦ plin q ((P i).u j k)) := by
  apply Low.sum Finset.univ (fun v i j k ↦ solid (q v) * lcoord v ((P i).u j k))
  intro v _
  have bd i γ : ‖solid (q v) γ‖ ≤ ‖q v‖ * (mord p (n i) : ℝ)^2 :=
    le_mul_of_one_le_right (norm_nonneg _)
      (one_le_pow₀ (by exact_mod_cast (mord_pos ..)))
  have hb := Low.product (n := n) (P := P) (fun _ _ ↦ solid (q v))
    _ _ _ (fun i _ γ ↦ bd i γ) (hp.b.u_quad v)
  have ha := Low.product (n := n) (P := P) _
    (fun _ _ ↦ solid (q v)) _ _ (hp.a.u_quad v) (fun i _ γ ↦ bd i γ)
  convert hb.sub ha using 1
  funext i j k
  rw [mul_comm _ (solid _), ← mul_sub]
  congr 1
  apply LocallyConstant.ext
  exact fun γ ↦ Int.cast_sub ..

/-- Exact coefficients fit the displacement formula. This is applied to the
values of **m times** the displacement polynomial. -/
structure Fits (n : I → ℕ) (P : I → Chunk B) (q : V → ℂ) (w : OnPairs P Ω) : Prop where
  low : Low n P (fun i j k ↦ ArchSector.eval (w i j k))
  patch : ∃ C : ℝ, 0 < C ∧ ∀ i j k (γ : ArchSector),
    (P i).a.tag j γ = (P i).b.tag k γ →
    ‖plin q ((P i).u j k) γ - γ.emb (w i j k)‖ ≤ C / Real.sqrt (mord p (n i))

/-- Archimedean comparison for corrected formal weights. -/
def Echoes (n : I → ℕ) (P : I → Chunk B) (q : V → ℂ) (z : OnPairs P Formal) :=
  O.Tiny n (fun i ↦ (P i).rr (fun j k ↦ plin q ((P i).u j k)) - O.Rm ((P i).aa (z i)))

theorem OnChunk.echoes (hp : OnChunk rules v d k n P) (hs : B.ScalarLaws)
    (q : V → ℂ) (w : OnPairs P Ω) (hw : Fits n P q w)
    (z : OnPairs P Formal)
    (hz : (fun i j k ↦ z i j k - Formal.canon (w i j k)) ∈ errors n P) :
    Echoes n P q z := by
  change O.Ultra _ (fun i ↦ O.Rm ((P i).aa (z i - (fun j k ↦ Formal.canon (w i j k))))) at hz
  simp only [map_sub, fun i ↦ (P i).canon_real hs (w i)] at hz
  obtain ⟨C,hC,h⟩ := hw.patch
  have := hp.bilateral (fun i ↦ (fun j k ↦ plin q ((P i).u j k)) -
      (fun j k ↦ ArchSector.eval (w i j k)))
    ((hp.low q).sub hw.low) C hC h
  simpa only [Echoes,map_sub,sub_sub_sub_cancel_right] using this.sub hz.tiny


/-!
## From corrected weights to the single-coordinate approximation
-/

variable {q : V → ℂ} {qf : V → Matrix B.s B.s O.F}

private theorem OnChunk.cheap_c (hp : OnChunk rules v d k n P) :
    O.Cheap n (fun i ↦ O.Rm (P i).c) :=
  hp.c_tame.cheap n (.const ..)

def label (qf : V → Matrix B.s B.s O.F) (P : Chunk B) (j : P.a.idx) (k : P.b.idx) :=
  ∑ l, P.lam j k l • qf l

structure Corrected (n : I → ℕ) (P : I → Chunk B) (q : V → ℂ) (qf : V → Matrix B.s B.s O.F)
    (z : OnPairs P Formal) : Prop where
  echoes : Echoes n P q z
  clear : O.AClear (fun r ↦ B.act.arith (unc z r))
  label : O.Cong (fun r : Pairs P ↦ n r.1.1) (fun r ↦
    label qf (P r.1.1) r.1.2 r.2 - O.Fm (B.act.arith (unc z r)))

omit [Background O] in
private theorem sum_fiber {a b : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {X : ∀ i, J i → Matrix a b O.F}
    (h : O.Cong (fun r : Sigma J ↦ n r.1) (fun r ↦ X r.1 r.2)) :
    O.Cong n (fun i ↦ ∑ j, X i j) := by
  simp only [Cong, Finset.smul_sum]
  exact Clear.sum_fiber h

private theorem OnChunk.label (hp : OnChunk rules v d k n P)
    {z : OnPairs P Formal} (hz : Corrected n P q qf z) :
    O.Cong n (fun i ↦ (∑ j, ∑ k, label qf (P i) j k * O.Fm ((P i).term j k))
      - O.Fm ((P i).aa (z i) * (P i).c)) := by
  simp only [Chunk.term, Chunk.aa, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_mul,
    map_sum,Fm_mul, ← Finset.sum_sub_distrib, ← mul_assoc, ← sub_mul]
  apply sum_fiber
  apply sum_fiber
  simpa only [Fm_mul, ← mul_assoc, unc] using (hz.label.mul hp.mask_clear.finite).mul
    (hp.c_clear.finite.reindex (fun r : Pairs P ↦ r.1.1))

def CheapPsi (B : PathBand O V) : Prop :=
  ∀ l, O.Cheap (id : ℕ → ℕ) (fun _ ↦ B.psi l)

theorem CheapPsi.row (hc : B.CheapPsi) (hs : B.ScalarLaws) (n : I → ℕ) (q : V → ℂ) :
    O.Cheap n (fun _ ↦ B.row q) := by
  unfold PathBand.row
  apply Cheap.sum (X := fun v _ ↦ _)
  exact fun v _ ↦ (hs.cheap_solid ..).mul ((hc v).reindex n)

theorem correct_thick (hs : B.ScalarLaws) (hc : B.CheapPsi)
    (corr : ∀ {I : Type} {n : I → ℕ} {P : I → Chunk B} {v d k},
      OnChunk rules v d k n P → ∃ z, Corrected n P q qf z) :
    B.Correct rules B.support qf (B.row q) := by
  intro I v d k n t ht
  choose z hz using fun σ ↦ corr (ht.chunk σ)
  let Y i := ∑ σ, ((t i).pieces σ).aa (z σ i) * ((t i).pieces σ).c
  have tiny : O.Tiny n (fun i ↦ B.row q * O.Rm (t i).X - O.Rm (Y i)) := by
    have h : O.Tiny n (fun i ↦ (t i).plabel q - O.Rm (Y i)) := by
      simp only [Y, map_sum, Rm_mul, Trial.plabel, ← Finset.sum_sub_distrib, ← sub_mul]
      refine Tiny.sum fun σ _ ↦ ?_
      exact Tiny.mul_cheap (hz σ).echoes (ht.chunk σ).cheap_c
    simpa using (ht.near hs q).add h
  refine ⟨Y,?_,?_,fun i ↦ ?_,?_,tiny⟩
  · refine Clear.sum fun σ _ ↦ ?_
    exact ((ht.chunk σ).aa_clear _ (hz σ).clear).mul (ht.chunk σ).c_clear
  · simpa using ((hc.row hs n q).mul ht.cheap).sub tiny.cheap
  · refine Entries.sum fun σ _ ↦ ?_
    exact (Chunk.aa_support _ ((ht.chunk σ).a.good i) ((ht.chunk σ).b.good i) hs _).mul
      ((ht.chunk σ).c_good i).support
  · simp only [Y, map_sum, atJet, ← Finset.sum_sub_distrib]
    refine Cong.sum fun σ _ ↦ ?_
    exact (ht.chunk σ).label (hz σ)

end PathBand
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
