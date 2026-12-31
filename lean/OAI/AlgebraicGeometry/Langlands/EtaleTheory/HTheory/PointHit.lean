module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.HitUnique

/-!
# Point hits do not vanish

Point hits in projective space are nonzero by calculation with a cone.
To test on general X of positive dimension d, use a test variety Y
with a suitable map to P^d as well as a map to X. We use the test
variety only via its API: generic covering and a factorization of the
pulled-back point ideal into ideals of points pulled from X.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
open CategoryTheory NumberTheory.Langlands.AG Space QIdeal

variable {K R : Type} [Field K] [Field R]
variable (T : HTheory K R) {d n : ℕ}
variable {X Y Z : Over (spec K)}

variable (G : Geometry K)

def PointHit (d : ℕ) (z : T.H X (2*d)) : Prop :=
  ∀ x : basePt K ⟶ X, T.Hit d (ptIdeal x) z

variable {T}

structure Test (d : ℕ) (X : Over (spec K)) (v : basePt K ⟶ proj K (d+1)) where
  Y : Over (spec K)
  ip : IntegralProper Y d
  p : Y ⟶ X
  f : Y ⟶ proj K (d+1)
  cover : GenericCover f.left
  ne : ((ptIdeal v).pull f.left).good.Nonempty
  n : ℕ
  x : Fin n → (basePt K ⟶ X)
  inj : Function.Injective x
  eq : (ptIdeal v).pull f.left = ∏ i, (ptIdeal (x i)).pull p.left

include G in
lemma Geometry.has_test [TestChartAPI] [IsAlgClosed K] (hx : IntegralProper X d)
    (hd : 0 < d) (v : basePt K ⟶ proj K (d+1)) : Nonempty (Test d X v) := by
  obtain ⟨c⟩ := TestChartAPI.projective hx.proper hx.reduced hx.irreducible hx.dim_eq
    (ι := Fin (d+1)) (by simp) (v := raw v) (Over.w v)
  have hv := G.point_good (G.projCSP _ (Nat.zero_lt_succ d)) hd (G.projDim d) v
  have ne : Nonempty c.W.Pt := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum K))
    let y : (spec K).Pt := (ptSpec _).symm x
    exact ⟨(c.contains ⟨y, rfl⟩).choose⟩
  refine ⟨{
    Y := Over.mk _
    ip := ⟨c.proper, c.reduced, c.irreducible, c.dim_eq.trans hx.dim_eq⟩
    p := Over.homMk c.p rfl
    f := Over.homMk c.f c.over.symm
    cover := ⟨c.U, c.W, c.i, c.a, c.j, c.open_j, ne, c.sq, c.finite, c.etale, c.surj⟩
    ne := ?_
    n := c.n
    x := fun i => Over.homMk (c.x i) (c.section_x i)
    inj := fun _ _ e => c.inj_x (congrArg (·.left) e)
    eq := c.image_ideal
  }⟩
  rw [good_pull]
  obtain ⟨a, ha⟩ := c.dominant.exists_mem_open (ptIdeal v).isOpen_good hv
  exact ⟨a, ha⟩

namespace EtaleLaws
variable (h : T.EtaleLaws)
include h G

lemma pull_zero_hit (hx : SP X) (hd : 0 < d) (hz : T.PointHit d (X := X) 0)
    {v} (c : Test d X v) :
    T.Hit d ((ptIdeal v).pull c.f.left) 0 := by
  have hh (i) : T.Hit d ((ptIdeal (c.x i)).pull c.p.left) 0 := by
    simpa using h.pull_hit hx.proper c.ip.proper c.p (hz (c.x i))
  have djt : Pairwise (fun i j => Disjoint ((ptIdeal (c.x i)).pull c.p.left).vanishing
      ((ptIdeal (c.x j)).pull c.p.left).vanishing) := by
    intro i j hne
    rw [vanishing_pull, vanishing_pull]
    exact Set.disjoint_left.mpr fun _ ha hb =>
      Set.disjoint_left.mp (G.point_disjoint hx (c.inj.ne hne)) ha hb
  rw [c.eq]
  simpa using h.sum_hit c.ip.proper hd Finset.univ hh djt

lemma vertex_hit (A : Cone K d) : ∃ x, T.Hit d (ptIdeal A.v) x ∧ x ≠ 0 := by
  rw [(G.point_defines (G.projCSP _ (Nat.zero_lt_succ d)).toSP A.v).unique A.defines_v]
  exact h.cone_hit G.toForms G.toCones A

lemma residue_point {S : Square X d} {ρ : Resolution d S.diag} (r : T.Residue ρ) :
    T.PointHit d (T.pointClass S r.z) := by
  intro x
  rw [← G.slice S ρ.I ρ.defines x]
  exact h.slice_hit r x

variable [TestChartAPI] [CartierAPI] [IsAlgClosed K]

lemma point_ne (hx : CSP X) (hxd : dim X.left = d) (hd : 0 < d)
    {z : T.H X (2*d)} (hz : T.PointHit d z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨A⟩ := G.cone d hd
  obtain ⟨x, r, hx'⟩ := h.vertex_hit G A
  obtain ⟨c⟩ := G.has_test (G.integral hx hxd) hd A.v
  have hp := G.toForms.projIntegral d
  apply hx'
  apply h.top c.ip hp (proper_map c.ip.proper hp.proper c.f) c.cover
  rw [map_zero]
  exact h.unique G c.ip c.ne (h.pull_hit hp.proper c.ip.proper c.f r)
    (h.pull_zero_hit G hx.toSP hd hz c)

lemma residue_pd {S : Square X d} {ρ : Resolution d S.diag} (r : T.Residue ρ) :
    T.PD S r.z :=
  h.basic.pd S r.central (h.point_ne G S.csp S.dim_eq r.pos (h.residue_point G r))

end EtaleLaws
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
