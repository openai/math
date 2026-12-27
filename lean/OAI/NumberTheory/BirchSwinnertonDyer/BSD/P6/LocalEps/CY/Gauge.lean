module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Gal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Basis

/-!
# Coordinates for cyclotomic descent
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

namespace CY
open Common.Hodge

variable {p : Nat.Primes} {I J K : Band}

open Common Matrix IsUltrametricDist

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

/-- Gauge over an annulus: an invariant basis. -/
structure Gauge (J : Band) where
  M : Matrix c.ι c.ι (B p J)
  N : Matrix c.ι c.ι (B p J)
  MN : M * N = 1
  NM : N * M = 1
  inv (j) : (fun i => M i j) ∈ c.D J

namespace Gauge

variable {c} (u : Gauge c J)

def v (j : c.ι) : c.D J := ⟨_, u.inv j⟩

def res {J' : Band} (h : J' ≤ J) : Gauge c J' where
  M := u.M.map (B.res h)
  N := u.N.map (B.res h)
  MN := by rw [← Matrix.map_mul, u.MN, Matrix.map_one] <;> simp
  NM := by rw [← Matrix.map_mul, u.NM, Matrix.map_one] <;> simp
  inv j := c.res_mem h (u.v j)

lemma res_v {J' : Band} (h : J' ≤ J) (j) : c.res h (u.v j) = (u.res h).v j := rfl

lemma NMv (x) : u.N *ᵥ (u.M *ᵥ x) = x := by rw [mulVec_mulVec,u.NM,one_mulVec]

lemma MNv (x) : u.M *ᵥ (u.N *ᵥ x) = x := by rw [mulVec_mulVec,u.MN,one_mulVec]

lemma M_sum (x) : u.M *ᵥ x = ∑ j, x j • (u.v j).val := by
  ext
  simp [mulVec,dotProduct,v,Finset.sum_apply,mul_comm]

lemma invariant_iff (z) : u.M *ᵥ z ∈ c.D J ↔ ∀ j g, g ∈ H' p → g • z j = z j := by
  rw [c.mem_D]
  have e (g) (hg : g ∈ H' p) : c.diag g (u.M *ᵥ z) = u.M *ᵥ (fun j => g • z j) := by
    simp_rw [M_sum]
    rw [show c.diag g (∑ j, z j • (u.v j).val) = ∑ j, c.diag g (z j • (u.v j).val) from map_sum (AddMonoidHom.mk' _ (c.diag_add g)) ..]
    exact Finset.sum_congr rfl fun j _ => by
      rw [c.diag_smulB, (c.mem_D _).mp (u.v j).property g hg]
  constructor
  · intro h j g hg
    have := congrArg (u.N.mulVec) ((e g hg).symm.trans (h g hg))
    rw [NMv,NMv] at this
    exact congrFun this _
  · intro h g hg
    rw [e g hg]
    simp [h _ g hg]

lemma read_inv (x : c.D J) : ∀ j g, g ∈ H' p →
    g • (u.N *ᵥ x.val) j = (u.N *ᵥ x.val) j := by
  apply (u.invariant_iff _).mp
  rw [MNv]
  exact x.property

def read : c.D J →L[ℚ_[p]] (c.ι → S p J) where
  toFun x j := ⟨(u.N *ᵥ x.val) j,fun g hg => u.read_inv x j g (sub_H' p hg)⟩
  map_add' _ _ := funext fun i => Subtype.ext (congrFun (mulVec_add ..) i)
  map_smul' _ _ := funext fun i => Subtype.ext (congrFun (mulVec_smul ..) i)
  cont := continuous_pi fun _ => Continuous.subtype_mk
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)) _

lemma coe_read (x : c.D J) (i) : (u.read x i).val = (u.N *ᵥ x.val) i := rfl

lemma fixed_read (x : c.D J) (i) : S.Fixed (u.read x i) :=
  fun g h => Subtype.ext (u.read_inv x i g h)

open S

lemma mul_basis {a : S p J} (ha : Fixed a) (j : c.ι) :
    a.val • (u.v j).val ∈ c.D J := by
  intro g h
  rw [c.diag_smulB, (c.mem_D _).mp (u.v j).property g h]
  rw [show g • a.val=a.val by exact congrArg Subtype.val (ha g h)]

lemma reconstruction (x : c.D J) :
    ∑ j, (u.read x j).val • (u.v j).val = x.val :=
  (u.M_sum _).symm.trans (u.MNv _)

/-- Assemble after projection onto torsion invariants. -/
def write : (c.ι → S p J) →L[ℚ_[p]] c.D J where
  toFun z := ⟨_, (c.D J).sum_mem (t:=Finset.univ) (fun j _ => u.mul_basis (fixed_av (z j)) j)⟩
  map_add' x y := Subtype.ext (by simp [add_smul,Finset.sum_add_distrib])
  map_smul' a x := Subtype.ext (by simp [Finset.smul_sum])
  cont := Continuous.subtype_mk
    (continuous_finsetSum _ fun i _ =>
      (continuous_subtype_val.comp (av.cont.comp (continuous_apply i))).smul continuous_const) _

lemma coe_write (z : c.ι → S p J) :
    (u.write z).val = ∑ j, (av (z j)).val • (u.v j).val := rfl

lemma read_write (z : c.ι → S p J) (i) :
    u.read (u.write z) i = av (z i) := by
  apply Subtype.ext
  rw [coe_read,coe_write, ← u.M_sum (fun j => (av (z j)).val), NMv]

lemma write_read (x) : u.write (u.read x)=x := by
  apply Subtype.ext
  rw [coe_write]
  simp_rw [av_eq (u.fixed_read x _)]
  exact reconstruction ..

lemma read_injective : Function.Injective u.read :=
  Function.LeftInverse.injective u.write_read

lemma res_read {J' : Band} (h : J' ≤ J) (x) (i) :
    S.res h (u.read x i) = (u.res h).read (c.res h x) i := by
  apply Subtype.ext
  rw [coe_res, coe_read, coe_read]
  simp only [mulVec,dotProduct,map_sum,map_mul]; rfl

lemma res_write {J' : Band} (h : J' ≤ J) (z) :
    c.res h (u.write z) = (u.res h).write (fun j => S.res h (z j)) := by
  apply (u.res h).read_injective
  funext i
  rw [← res_read, read_write,res_av,read_write]

/-- Bounded gauge. -/
def Small (b : ℝ) : Prop := (∀ i j, ‖u.M i j‖ ≤ b) ∧ (∀ i j, ‖u.N i j‖ ≤ b)

lemma small_res {b} (hs : u.Small b) {J' : Band} (h : J' ≤ J) :
    (u.res h).Small b :=
  ⟨fun _ _ => (B.norm_res h _).trans (hs.1 ..),fun _ _ => (B.norm_res h _).trans (hs.2 ..)⟩

lemma small_exists [IsModuleTopology ℚ_[p] V] (hc : c.Integral)
    (b : ℝ) (hb : 1 < b) : ∃ u : Gauge c J, u.Small b := by
  obtain ⟨M,N,mn,nm,h1,h2,h⟩ := c.invariant_basis hc J b hb
  exact ⟨⟨M,N,mn,nm,h⟩, h1,h2⟩

end Gauge

lemma S.res_dense (h : J ≤ I) : DenseRange (S.res (p:=p) h) := by
  apply S.dense_test (S.res (p:=p) h).toLinearMap.range.topologicalClosure
    (Submodule.isClosed_topologicalClosure _)
  filter_upwards [Ready.eventually_ready p I] with n hn
  intro i
  exact Submodule.le_topologicalClosure _ ⟨_,S.res_mon hn h i⟩

lemma res_dense [IsModuleTopology ℚ_[p] V] (hc : c.Integral) (h : J ≤ I) :
    DenseRange (c.res h) := by
  obtain ⟨u,_⟩ := Gauge.small_exists (J:=I) hc 2 (by norm_num)
  intro y
  rw [← (u.res h).write_read y]
  have e : DenseRange (fun z : c.ι → S p I => fun j => S.res h (z j)) := by
    exact DenseRange.piMap (fun _ => S.res_dense h)
  exact e.induction_on ((u.res h).read y)
    (isClosed_closure.preimage (u.res h).write.cont)
    (fun x => subset_closure ⟨_,u.res_write h x⟩)

end CY
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
