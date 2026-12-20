module
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Flags.Reads
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {V : (C.views g).Obj}

-- adapted OAI.NumberTheory.RankCircuits/Flags/Loom reads_sum
theorem reads_ravg {I : NSA.Obj} [Testable I] [HFinite I] [Nonempty I]
    {f : I → G.R} {p : I → g.R} (h : ∀ i, V.Reads (f i) (p i))
    (l : Legal f := by legal) :
    V.Reads (ravg f) (ravg p) := by
  let b i := V.rel (f i)
  have lb : Legal b := by legal
  have e : V.rel (ravg f) = ravg b := by
    simp only [b,Chart.rel,div_eq_inv_mul]
    exact (ravg_mul _ l).symm
  rw [reads_iff,e]
  obtain ⟨a,k⟩ := lb.approxRes
  have j (i : I) : a i =ₐ[g.v] (p i).val := by
    have e : g.Tiny ((b i).val - (p i).val) := V.reads_iff.mp (h i)
    rtrop [k i,V.le]
  rtrop [V.le,reval_approx (HDist.measure (HDist.unif I)) (by legal) k,
    reval_approx (HDist.measure (HDist.unif I)) (by legal) j]

namespace Projects
open HX.Obj

variable {X Y : V.carrier.Flag} {p q : V.Pt}

theorem dist2 (h : V.Projects X p) (k : V.Projects Y q) :
    V.Reads (X.d Y ^ 2) (p.d q ^ 2) := by
  rw [Flag.d_sq_pair,Pt.d_sq_pair,two_mul,two_mul]
  exact ((h.pair h).add (k.pair k)).sub ((h.pair k).add (h.pair k))

theorem tail2 (h : V.Projects X p) (k : V.Projects Y q) {u : G.R} {t : g.R}
    (e : g.Tiny (u.val - t.val)) :
    V.Reads (X.tail Y u ^ 2) (p.tail q t ^ 2) := by
  rw [Flag.tail_eq_val]
  exact ((h.shift e u.mod).sup k).dist2 k
