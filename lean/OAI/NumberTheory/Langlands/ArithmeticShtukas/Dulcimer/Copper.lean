module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Multitalented
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Bellows

/-! Invariance when archiving at a broader horizontal subtotal. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications EN Selection

variable {K : LabelKit} {B : Base} [HaveSys] [Coherent B.R] [NeutralTensor B.R]
variable {T : Tower B} [T.ProductLaws] {N : Sky K B.R} {G : GLift N}
variable {L U : T.Lock} {A : Lab K} {x : State N.gen A}

omit [T.ProductLaws] in
lemma widen (h : L.H ≤ U.H)
    (hx : G.InSub U.ambient.range A x) : G.InSub L.ambient.range A x := by
  intro t r
  obtain ⟨⟨u,hu⟩,e⟩ := hx t r
  rw [U.mem_unarySub] at hu
  exact ⟨⟨u,L.mem_unarySub.mpr (fun k hk => hu k (h hk))⟩,e⟩

lemma copper (h : L.H ≤ U.H)
    (hx : G.InSub U.ambient.range A x) (t : Time) :
    ∃ a, G.Archive L x t a ∧ Pit.fixed U.H a := by
  obtain ⟨a,ha⟩ := GLift.has_archive (widen h hx) t
  refine ⟨a,ha,fun k hk => ?_⟩
  unfold GLift.Archive at ha
  ext r
  obtain ⟨⟨u,hu⟩,e⟩ := hx t r
  rw [← ha, L.ambient.ge_flag] at e
  have : u = L.unarySub.incl (a.ge r) := T.D.sub.incl.injective e
  subst u
  rw [WireSys.Emb.ge_flag]
  exact L.unarySub.incl.injective <|
    (L.incl_shift ..).trans ((U.mem_unarySub.mp hu) k hk)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
