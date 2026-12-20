module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Grain
public import OAI.NumberTheory.EllipticRank.XTR.Current.Power

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

open scoped Classical

variable {I J : NSA.Obj.{0}}

def toss (g : I → HPerm Vertex) (h : J → HPerm Vertex)
    (z : SumSeed I J) : HPerm Vertex :=
  if ifst z = std false then g (ifst (isnd z)) else h (isnd (isnd z))

variable {X : Vertex → V.Flag} (lx : Legal X) {g : I → HPerm Vertex} {h : J → HPerm Vertex}

theorem toss_legal (lg : Legal g) (lh : Legal h) : Legal (toss g h) := by unfold toss; legal

include lx

theorem toss_cost [Nonempty I] [Nonempty J] [Testable I] [Testable J]
    (lg : Legal g) (lh : Legal h) :
    ravg (fun z => cost X (toss g h z)) =
    (ravg (fun i => cost X (g i)) + ravg (fun j => cost X (h j)))/2 := by
  unfold toss
  have a : (std true : Bit) ≠ std false := by standardize; decide
  rw [ravg_pair _, ravg_bit _]
  simp only [ifst_ipair,isnd_ipair,ite_true, ite_eq_right a]
  congr 2
  all_goals rw [ravg_pair _]; simp

/-- Roster of row gates indexed by columns (the index need not specify
any support). -/
abbrev File := Col ⟶ᵢ HPerm (Packet Col)

/-- Mix column permutations, file gates (applied in parallel on rows),
and refreshes by flipping one fixed column on one piece. -/
def gen (i : Col) (f : File) : Gen → HPerm Vertex :=
  toss ren (toss (fun c => align (f c)) (fun z => grain i (ifst z) (isnd z)))

omit lx in
theorem gen_legal (i : Col) (f : File) : Legal (gen i f) :=
  toss_legal (by legal) (toss_legal (by legal) (by legal))

theorem split [Breeze G] (i : Col) (f : File) {p : G.R}
    (m : ravg (fun z => cost X (gen i f z)) ≤ p) :
    (∀ q, cost X (ren q) ≤ 8 * p) ∧
    (∀ c, cost X (align (f c)) ≤ G.res cols * (4 * p)) ∧
    (∀ j b, cost X (single j b) ≤ G.res chunks * (200 * p)) := by
  let r q := cost X (ren q)
  let a c := cost X (align (f c))
  let k j := ravg fun q => cost X (grain i j q)
  have M : (ravg r + (ravg a + ravg k)/2)/2 ≤ p := by
    unfold gen at m
    rw [toss_cost lx (by legal) (toss_legal (by legal) (by legal)),
      toss_cost lx (by legal) (by legal), ravg_pair (fun z => cost X (grain i (ifst z) (isnd z)))] at m
    simpa using m
  have r0 : 0 ≤ ravg r := by unfold r; focus_sum; intro; exact cost_nonneg lx _
  have a0 : 0 ≤ ravg a := by unfold a; focus_sum; intro; exact cost_nonneg lx _
  have k0 : 0 ≤ ravg k := by unfold k; focus_sum; intro; focus_sum; intro; exact cost_nonneg lx _
  have p0 : 0 ≤ p := by linarith only [M,r0,a0,k0]
  have u := Breeze.le (G := G)
  have R q : cost X (ren q) ≤ 8 * p := by
    obtain ⟨l,e⟩ : ∃ l : HPerm (HPerm Col), ∀ g, l g = q * g := by
      standardize
      exact ⟨⟨fun g => g.trans q, fun g => g.trans q.symm, by intro; ext; simp,
        by intro; ext; simp⟩, fun _ => rfl⟩
    refine (cost_shift lx ren l (ren q) (by intro; rw [e,ren_mul])).trans ?_
    change 4 * ravg r ≤ _
    linarith only [M,a0,k0]
  refine ⟨R, fun c => ?_, fun j b => ?_⟩
  · have := lift_small G Col
    apply (Scale.single_le_sum (f := a) (by legal) (fun _ => cost_nonneg lx _) c).trans
    rw [← flatten _, Col_card]
    exact mul_le_mul_of_nonneg_left (by linarith only [M,r0,k0]) (by rtrop only [u])
  · have := lift_small G Piece
    have u1 : 1 ≤ G.res chunks := by rtrop only [u]
    have l := mul_le_mul_of_nonneg_left (show ravg k ≤ 4*p by linarith only [M,r0,a0])
      (zero_le_one.trans u1)
    obtain ⟨q,e⟩ : ∃ q : HPerm Col, q i = j := by
      standardize; exact ⟨Equiv.swap i j, by simp⟩
    rw [← e]
    unfold k at l
    linarith only [cost_single lx q i b,R q,grain_total lx i b,l,
      mul_le_mul_of_nonneg_right u1 p0,p0]
