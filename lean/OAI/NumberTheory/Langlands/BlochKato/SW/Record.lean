module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Program
public import OAI.NumberTheory.Langlands.BlochKato.Assay.Criterion
public import OAI.NumberTheory.Langlands.BlochKato.SW.Meters
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.SW.Extract

/-!
# Shadow records

Compilation of assay inputs: ordinary phase response records
from a heard shadow at a notated rig. Total velocity accounting.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

/-- Our lotteries. -/
abbrev pureOdds (_ : Bool) : Lottery := .unit

def Deck.scene (D : Deck) : Scene := ⟨-D.span,D.span,D.primes⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
  {r : Roll K} {R : Theater B.C r}
  {E : Env H W R} {y : Env.Payloads W R} {S : Shadow H W} {A : Rig W R T}

abbrev Wave.surface (W : Wave B) (r : Roll K) (i) := B.C.surface r (W.k i)
abbrev Wave.group (W : Wave B) (i) := B.C.G (W.k i)
abbrev Wave.tape (W : Wave B) (T : Type) [Fintype T] (i) := Tape B T (W.k i)

abbrev Rig.pad (A : Rig W R T) (i) :
    Pad (W.engine R i).remote (W.tape T i) pureOdds := .pure (A i)

def Shadow.log (S : Shadow H W) (i) : Logbook (W.group i) pureOdds (Return n T) where
  rel := S.R .rel i
  axis j _ p := S.R (.axis j p) i

section

omit [NeZero n]

namespace Hall.Notated
variable {i} (a : H.Notated (A i).s)
include a

private lemma pad_rel : (A.pad i).rel.rel = H.sound .rel :=
  (Script.rel_relOnly_read ..).trans a.rel

private lemma pad_axis (j k p) :
    ((A.pad i).axis j k).axis j p = H.sound (.axis j p) := by
  change ((A i).s.axisOnly j).axis j p = _
  rw [Script.axis_axisOnly_read,ite_eq_left rfl,a.axis]

private lemma fits (h : H.Sound) (s : UnitSpeed B (W.engine R i).X (W.k i))
    (v : S.Valid) :
    H.scene.Fits (H.loud * √(tapeMass n T)) (A.pad i) (S.log i) where
  rel z hz := by
    have u : z ∉ H.zone .rel := fun t => hz (abs_le.mp t.2)
    rw [a.pad_rel]
    exact ⟨h.sound_off _ _ u,v.tight.off _ _ _ u⟩
  axis j k p hp := by
    have u (z : W.X (.axis j p) i) : z ∉ H.zone (.axis j p) :=
      fun t => hp (H.axis_mem.mp t.1)
    rw [a.pad_axis]
    exact ⟨funext fun _ => h.sound_off _ _ (u _), funext fun _ => v.tight.off _ _ _ (u _)⟩
  bdd_rel _ := by rw [a.pad_rel]; exact h.dist s ..
  bdd_axis _ _ _ _ := by rw [a.pad_axis]; exact h.dist s ..

end Hall.Notated
end

lemma Heard.records (h : E.Sound) (g : Heard E y S)
    (a : ∀ᶠ i in W.U.f, H.Notated (A i).s) :
    Records W.U (W.engine R) A.pad (E.screen y) S.log H.scene where
  fits := ⟨_,(a.and h.speed).mono fun _ ⟨a,s⟩ => a.fits h.hall s g.valid⟩
  rel := rates_congr (g.all h .rel) (a.mono fun _ a _ _ => by
    rw [Engine.Jrel, Engine.Jrel, a.pad_rel]; rfl)
  axis j _ p := rates_congr (g.all h (.axis j p)) (a.mono fun _ a _ _ => by
    rw [Engine.Jaxis, Engine.Jaxis, a.pad_axis]; rfl)

section
omit [NeZero n]

lemma Shadow.Valid.ordinary (v : S.Valid) (j x i) :
    (S.log i).ordinary j x = H.due (along j (S.heat x)) i := by
  rw [Logbook.ordinary, Deck.due]
  unfold along
  rw [H.total_axis _ j]
  dsimp only [Shadow.log]
  rw [Lottery.avg_const]
  congr 1
  refine finsum_eq_sum_of_support_subset _ (fun p hp => by_contra fun e => hp ?_)
  have off (z) : S.R (.axis j p) i z = 0 :=
    v.tight.off _ _ _ fun t => e (H.axis_mem.mp t.1)
  simp [off]

lemma Shadow.Valid.pull (v : S.Valid) (r : Roll K) (i x k p q) (z : W.Ray p i) :
    (S.log i).pull (W.surface r i) x k p q z =
      ⟪W.gather S.R q i z,x⟫ :=
  (v.tight.inner_gather q i z x).symm

/-- Velocity charged to hidden heating. -/
def income (M : Bool → ℝ) (g : Bool → Return n T) (j) :=
  M j - ⟪g j,1⟫

variable {M : Bool → ℝ} {d : Drum T} {f : PulseBank B T} {g : Bool → Return n T}
  (h : H.Sound) (v : S.Valid) (fit : d.Fits H r f)
  (total : ∀ j, M j ≤ d.total H j)
  (hg : ∀ j x, Tendsto (fun i => (S.log i).ordinary j x) W.U.f (𝓝 ⟪g j,x⟫))

include v total hg

lemma income_le_total (j) : income M g j ≤ d.total H j :=
  (sub_le_self _ (ge_of_tendsto' (hg j 1) fun i =>
    (v.ordinary j 1 i).symm ▸ v.total_nonneg i j)).trans (total j)

include h fit

lemma income_le_leak (j) : income M g j ≤ S.leak.velocity j + block n * H.cap := by
  have e : ⟪g j,1⟫ + S.leak.velocity j = d.weight n j :=
    tendsto_nhds_unique ((hg j 1).add (((v.nice.tight_output h).along j).value))
      (tendsto_const_nhds.congr fun i => by rw [v.ordinary, v.total_heat h fit])
  rw [income,sub_le_iff_le_add',← add_assoc,e]
  exact total j

end

end OAI.NumberTheory.Langlands.BlochKato.SW
