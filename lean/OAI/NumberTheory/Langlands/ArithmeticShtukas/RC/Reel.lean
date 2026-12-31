module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Take.Record
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arena.ProbeLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Solver
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Spark

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open CategoryTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith Law
variable {R : Arith} [R.NeutralTensor]
  {N M I : Ac.{0}} [Tensor N] [Tensor M] [Tensor I]
  {m : TFun N M} {c : Corner R m} {i : TFun N I} {U V : N} {q : Cue c i U V}

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  [Abel M] [Measured M]
  {w : TFun N K} {a : Arm i w} {b : Arm m w}
  {k : Kit c q.g} {ψ : AF k.p.J R.N} {S : Scanner R}

@[expose] def Reels (ψ : AF k.p.J R.N) (a : Arm i w) (b : Arm m w)
    (S : Scanner R) : Prop :=
  ∀ n, ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D) (_ : TensorMeasured D)
    (j : TFun K D), j.External ∧
      Nonempty (Take ψ (a.seq (.post _ j)) (b.seq (.post _ j)) S n)

variable {ι κ : Type} {d : κ → Dial i U V ι}

omit [Abel M] [Measured M] [Abel K] [Measured K] in
private theorem post_dial {D : Ac.{0}} [Tensor D] (j : TFun K D) (d : Dial i U V ι) :
    (d.fmt (q.targets a b)).map j.toAF =
      d.fmt (q.targets (a.seq (.post _ j)) (b.seq (.post _ j))) := by
  have e {X Y : N} (p : Path i U V X Y) :
      j.map ((q.targets a b).eval p) =
        ((q.targets (a.seq (.post _ j)) (b.seq (.post _ j))).eval p) := by
    induction p with
    | act => simp [Cue.targets]
    | gate => simp [Cue.targets]
    | add _ _ h l => rw [Program.eval_add, AF.map_add, h,l,Program.eval_add]
    | seq _ _ h l => rw [Program.eval_seq, AF.map_seq, h,l,Program.eval_seq]
  exact congrArg (Fmt.mk _ _) (funext fun u => e (d.p u))

variable [Fintype ι]

@[expose] def Flame.report (f : Flame k ψ) (S : Scanner R) (n : ℕ)
    (d : κ → Dial i U V ι) (p : Fmt R.C ι) : Reply κ :=
  ⟨f.capacity S n p.src,f.capacity S n p.tgt,fun j => f.reading S n (d j) p⟩

variable [Fintype κ] {L : Ac.{0}} [Tensor L] {l : TFun N L}
    {π : κ → Probe i l ι} {A : Arena i l K}
    (matchK : ∀ t, (π t).fmt A = (d t).fmt (q.targets a b))

include matchK in
theorem Reels.feasible [ModelAPI] (h : Reels ψ a b S)
    (f : Flame k ψ) (p : Fmt R.C ι) (n : ℕ) :
    A.Feasible π (f.report S n d p) := by
  obtain ⟨D,_,_,_,_,j,ext,⟨T⟩⟩ := h n
  obtain ⟨u,src,tgt,rank⟩ := T.response f p

  let T' := (ActionA.regular D).restrict j
  have e : A.response π T'.toBiAF u = f.report S n d p := by
    refine Reply.ext src tgt (fun t => ?_)
    change (len D).rk (u.pair (tensorBi D) (((π t).fmt A).map j.toAF)) = _
    rw [matchK,post_dial,rank]; rfl
  rw [← e]
  exact A.feasible_real π T' ext u


open Filter _root_.Topology

omit [Fintype κ] in
theorem feasible_approx {v : Reply κ}
    (h : ∀ ε, 0 < ε → ∃ u, A.Feasible π u ∧ u.Close v ε) :
    A.Feasible π v := by
  intro ε he
  obtain ⟨_,f,g⟩ := h (ε/2) (half_pos he)
  obtain ⟨p,a⟩ := f (ε/2) (half_pos he)
  exact ⟨p, by simpa using a.trans g⟩

theorem feasible_tendsto {v : Reply κ} (u : ℕ → Reply κ)
    (feas : ∀ n, A.Feasible π (u n))
    (s : Tendsto (fun n => (u n).src) atTop (𝓝 v.src))
    (t : Tendsto (fun n => (u n).tgt) atTop (𝓝 v.tgt))
    (r : ∀ i, Tendsto (fun n => (u n).rank i) atTop (𝓝 (v.rank i))) :
    A.Feasible π v := by
  apply feasible_approx
  intro ε he
  have near {f : ℕ → ℝ} {x} (h : Tendsto f atTop (𝓝 x)) :
      ∀ᶠ n in atTop, |f n - x| < ε := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp h ε he
  have rn : ∀ᶠ n in atTop, ∀ i, |(u n).rank i - v.rank i| < ε :=
    eventually_all.mpr fun i => near (r i)
  obtain ⟨n,h⟩ := ((near s).and ((near t).and rn)).exists
  exact ⟨u n,feas n,h⟩


variable [Abel N] [Measured N] {δ : ℝ} {f : Flame k ψ}

namespace Flame.Fueled

def heard (h : f.Fueled δ) (d : κ → Dial i U V ι) (p : Fmt R.C ι) : Reply κ :=
  ⟨len _ (Ash.addL p.src h.ash),len _ (Ash.addL p.tgt h.ash),
    fun t => (len _).rk ((d t).play q h.gate p)⟩

include matchK in
theorem feasible [ModelAPI] (h : f.Fueled δ) (r : Reels ψ a b S)
    (p : Fmt R.C ι) : A.Feasible π (h.heard d p) :=
  feasible_tendsto _ (r.feasible matchK f p) (h.capacity_limit S _) (h.capacity_limit S _)
    (fun _ => h.reading_limit S _ _)

end Flame.Fueled

variable {B : Arena i l R.RatCat} (matchR : ∀ t, (π t).fmt B = (d t).fmt q.prog)
    (s : (Map.id R).Spec) (sc : c.wire.Scales 1)
include matchR s sc

omit [Fintype κ] in
theorem Flame.Fueled.close (h : f.Fueled δ) (p : Fmt R.C ι)
    {ε} (he : 0 < ε) (small : ∀ t, (d t).cost * R.rk p.tgt * δ < ε) :
    ((h.heard d p).scale f.d⁻¹).Close (B.response π (tensorBi _) (p.map R.toRat)) ε := by
  have mass (X : R.C) :
      f.d⁻¹ * len _ (Ash.addL X h.ash) = len _ (R.toRat X) := by
    rw [(Ash.addL_scales s X).len_mul,mul_comm (R.rk X),
      ← mul_assoc, show len _ h.ash = f.d from rfl, inv_mul_cancel₀ h.pos.ne',one_mul]; rfl

  have m (X : R.C) :
      |f.d⁻¹ * len _ (Ash.addL X h.ash) - len _ (R.toRat X)| < ε := by simpa [mass]
  refine ⟨m p.src,m p.tgt,fun t => ?_⟩
  change |f.d⁻¹ * (len _).rk ((d t).play q h.gate p) -
    (len _).rk ((p.map R.toRat).pair (tensorBi _) ((π t).fmt B))| < ε
  rw [matchR]
  apply (mul_lt_mul_iff_right₀ h.pos).mp
  rw [← abs_of_pos h.pos, ← abs_mul]
  -- avoid rw d inside
  rw [abs_of_pos h.pos,mul_sub,← mul_assoc,mul_inv_cancel₀ h.pos.ne',one_mul,mul_comm _ ε]
  exact (h.error s sc _ p).trans_lt (mul_lt_mul_of_pos_right (small t) h.pos)

include matchK

/-- Main simulation lemma. If at every tolerance one can start a
fueled flame that supports reeling through the scanner, rational
responses to this list of dials are feasible in the target category. -/
theorem Cue.simulation [TensorMeasured K] [AllLengths K] [ModelAPI]
    (run : ∀ δ : ℝ, 0 < δ →
      ∃ (k : Kit c q.g) (ψ : AF k.p.J R.N) (f : Flame k ψ), f.Fueled δ ∧ Reels ψ a b S)
    (x : Fmt R.RatCat ι) : A.Feasible π (B.response π (tensorBi _) x) := by
  obtain ⟨p,⟨e⟩⟩ := fmt_rat x
  have eq : B.response π (tensorBi _) (p.map R.toRat) = B.response π (tensorBi _) x :=
    Reply.ext ((len _).iso e.src) ((len _).iso e.tgt)
      (fun t => rank_pair (tensorBi _) e (.refl ((π t).fmt B)))
  rw [← eq]
  apply feasible_approx
  intro ε he
  obtain ⟨δ,hδ,small⟩ := small_error (fun t => (d t).cost * R.rk p.tgt) (half_pos he)
  obtain ⟨_,_,_,h,r⟩ := run δ hδ
  exact ⟨_, (h.feasible matchK r p).scale (inv_pos.mpr h.pos),
    h.close matchR s sc p he (fun t => (small t).trans_lt (half_lt_self he))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
