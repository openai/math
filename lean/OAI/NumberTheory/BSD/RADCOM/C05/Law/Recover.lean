module

public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Allocate
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Path
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Recovery
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law
open OAI.NumberTheory.HeckeWeil.AR Energy Filter Topology

variable {v : Dims kindBlocks} {O : Orchard v}

/-- One instance of the paired frame data on a limiting lattice. -/
structure Frame (S : O.Band) (n : ℕ) where
  Z : Subst v (jointDims n)
  chain : FChain S.L
  residual : Probe v → ℝ

namespace Frame
variable {S : O.Band} {n : ℕ} (F : Frame S n)

def endpoint (i : F.chain.ι) : Bool → S.L
  | false => F.chain.lo i
  | true => F.chain.hi i

def ideal : Snap v F.chain.ι :=
  fun i b => (len (F.endpoint i b), S.h.deg (F.endpoint i b))

def gram (x y : Test n) : ℝ :=
  F.ideal.cov (F.Z.probe x).sq (F.Z.probe y).sq

def rho (x : Test n) : ℝ := F.residual (F.Z.probe x)

def color (s : O.Lane) : Palette n := F.Z.pull (O.g s)

structure Good : Prop where
  pos : F.ideal.Pos
  reg (i b) : S.h.Reg (F.endpoint i b)
  continuous (k) : Continuous fun x => F.residual ⟨k,x⟩
  bound (z : Probe v) (U : F.chain.ι → S.L) :
    (∀ i, F.chain.lo i ≤ U i ∧ U i ≤ F.chain.hi i ∧ S.h.Reg (U i)) →
      ∑ i, F.ideal.pay i z.sq (len (U i)) (S.h.deg (U i)) ≤ F.residual z

/-- Comparison with actual term photos. -/
structure Approx (K : Set (Form v)) (η : ℝ) (p : Photo O n) : Prop where
  color (s) : p.color s = F.color s
  spread (x : Test n) : (F.Z.probe x).sq ∈ K →
    (∑ e, p.spread e x) ≤ F.rho x + η
  gram (x y : Test n) : (F.Z.probe x).sq ∈ K → (F.Z.probe y).sq ∈ K →
    |p.step.avg (fun e => eval (p.gray e) x * eval (p.gray e) y) - F.gram x y| ≤ η

private def ends : Set S.L := Set.range (fun p : F.chain.ι × Bool => F.endpoint p.1 p.2)

private theorem mem (i b) : F.endpoint i b ∈ F.ends := ⟨(i,b), rfl⟩

private def named (P : O.Path) (f : S.L → O.Term) : Snap v F.chain.ι :=
  fun i b => (P.r (f (F.endpoint i b)), P.d (f (F.endpoint i b)))

private theorem named_bound {P : O.Path} {ε : ℝ} {f : S.L → O.Term}
    (g : F.Good) (recov : S.Recovers P F.ends ε f)
    (z : Probe v) (U : F.chain.ι → O.Term)
    (h : ∀ i, P.Named (U i) ∧ f (F.chain.lo i) ≤ U i ∧ U i ≤ f (F.chain.hi i)) :
    ∑ i, namedPay P (f (F.chain.lo i)) (U i) z (-((F.named P f).value i z.sq)) ≤
      F.residual z + ∑ i, F.ideal.err (F.named P f) ε i z.sq := by
  choose V lo hi reg rank degree using fun i =>
    recov.intermediate (F.mem i false) (F.mem i true) (F.chain.le i)
      (h i).1 (h i).2.1 (h i).2.2
  have b := g.bound z V fun i => ⟨lo i, hi i, reg i⟩
  apply le_trans _ (add_le_add b le_rfl)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [namedPay, neg_mul, ← sub_eq_add_neg]
  change (F.named P f).pay i z.sq (P.r (U i)) (P.d (U i)) ≤ _
  exact Snap.pay_compare z.sq_nonneg (len_mono (lo i)) (len_mono (hi i))
    (rank i).le (degree i)

/-- Recover one frame using the path. This recovers a literal term
filtration with strict positive masses. -/
theorem recover {P : O.Path} (b : O.Basic) (c : O.Calls)
    (see : ∀ X ∈ tests v, P.Sees X)
    (recov : S.Recovery P)
    (g : F.Good) {K : Set (Form v)} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ p, F.Approx K η p := by
  obtain ⟨ε, he, tol⟩ := Snap.exists_tolerance g.pos hK hη
  have reg : ∀ x ∈ F.ends, S.h.Reg x := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact g.reg i j
  obtain ⟨f, h⟩ := recov F.ends (Set.finite_range _) reg ε he
  let D := F.named P f
  have near := tol D (fun i j => h.rank (F.mem i j)) (fun i j => h.degree (F.mem i j))
  let chain : FChain O.Term := {
    ι := F.chain.ι
    lo := fun i => f (F.chain.lo i)
    hi := fun i => f (F.chain.hi i)
    le := fun i => h.mono (F.chain.le i)
    disjoint := fun lt => h.mono (F.chain.disjoint lt)
    telesc := fun a => by
      simpa only [h.bot, h.top] using F.chain.telesc (fun x => a (f x)) }
  obtain ⟨k, rl, rh⟩ := ((eventually_all.mpr fun i => P.realize (h.named (F.chain.lo i))).and
    (eventually_all.mpr fun i => P.realize (h.named (F.chain.hi i)))).exists
  have mass (i : chain.ι) :
      O.r (P.stage k) (chain.hi i) - O.r (P.stage k) (chain.lo i) = D.mass i :=
    congrArg₂ _ (rh i).2.1 (rl i).2.1
  have slope (i : chain.ι) : O.slope (P.stage k) (chain.lo i) (chain.hi i) = D.slope i := by
    rw [Orchard.slope, mass, Snap.slope]
    exact congrArg (_ • ·) (congrArg₂ _ (rh i).2.2 (rl i).2.2)
  let p : Photo O n := {
    basic := b, Z := F.Z, stage := P.stage k, chain := chain
    ok := fun i => ⟨chain.le i, (rl i).1, (rh i).1⟩
    pos := fun i => (near.pos i).trans_eq (mass i).symm }
  have spread (z) :
      ∑ i : chain.ι, O.call (P.stage k) (chain.lo i) (chain.hi i) z (-D.value i z.sq) ≤
        F.residual z + ∑ i, F.ideal.err D ε i z.sq :=
    sum_call_le (A := chain.lo) (C := chain.hi)
      (t := fun i q => -D.value i q.sq)
      (r := fun q => F.residual q + ∑ i, F.ideal.err D ε i q.sq)
      b c see p.ok (fun i => h.named _) (fun i => h.named _)
      (fun i l => ((D.value_cont i).comp (Form.continuous_sq v l)).neg)
      (fun l => (g.continuous l).add (continuous_finsetSum _ fun i _ =>
        (F.ideal.err_cont D ε i).comp (Form.continuous_sq v l)))
      (F.named_bound g h) z
  refine ⟨p, fun _ => rfl, ?_, ?_⟩
  · intro x hx
    apply le_trans _ ((spread (F.Z.probe x)).trans (add_le_add le_rfl (near.err hx)))
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Snap.value, ← slope]
    rfl
  intro x y hx hy
  have gray (i) (t) : eval (p.gray i) t = D.value i (F.Z.probe t).sq := by
    rw [Photo.gray, eval_pull, Snap.value, ← slope]
  have cov : (p.step.avg fun i => eval (p.gray i) x * eval (p.gray i) y) =
      D.cov (F.Z.probe x).sq (F.Z.probe y).sq := by
    rw [Deck.avg, Snap.cov]
    exact Finset.sum_congr rfl fun i _ => congrArg₂ _ (mass i) (congrArg₂ _ (gray i x) (gray i y))
  rw [cov]
  exact near.cov hx hy

end Frame

variable {v' : ℕ → Dims kindBlocks} {O' : ∀ i, Orchard (v' i)}
  {S : ∀ i, (O' i).Band} {n : ℕ}

/-- Criterion on frames to obtain an album. -/
structure Promising (l : Filter ℕ) (β : ℝ) (M : ℕ → ℝ)
    (F : ∀ i, Frame (S i) n) : Prop where
  good (i) : (F i).Good
  moment (j : ℕ) (k : kindBlocks) (a b : Fin n) :
    ∀ᶠ i in l, ∑ s, (O' i).w s * |((F i).color s k).mat a b| ^ j ≤ M j
  residual (x : Test n) : Tendsto (fun i => (F i).rho x) l (𝓝 0)
  covariance (x y : Test n) :
    Tendsto (fun i => (F i).gram x y -
      ∑ s, (O' i).w s * (eval ((F i).color s) x * eval ((F i).color s) y)) l
      (𝓝 (β * link x y))

private def Frame.window {S : O.Band} (F : Frame S n) (R : ℝ) : Set (Form v) :=
  ⋃ k, (fun t => (F.Z.probe ⟨k,t⟩).sq) '' Metric.closedBall 0 R

private theorem Frame.compact {S : O.Band} (F : Frame S n) (R : ℝ) :
    IsCompact (F.window R) :=
  isCompact_iUnion fun k => (isCompact_closedBall ..).image
    ((Form.continuous_sq v k).comp (F.Z.vec k).continuous_of_finiteDimensional)

/-- Choose recoveries in sequence; windows exhaust frame parameters. -/
theorem Promising.recover {l : Filter ℕ} {β : ℝ} {M : ℕ → ℝ}
    {F : ∀ i, Frame (S i) n}
    {P : ∀ i, (O' i).Path}
    (h : Promising l β M F) (hl : l ≤ atTop)
    (b : ∀ i, (O' i).Basic) (c : ∀ i, (O' i).Calls)
    (see : ∀ i, ∀ X ∈ tests (v' i), (P i).Sees X)
    (recov : ∀ i, (S i).Recovery (P i)) :
    ∃ a : Album O' n, a.Ready l β M := by
  choose p approx using fun i =>
    (F i).recover (b i) (c i) (see i) (recov i) (h.good i) ((F i).compact i)
      (η := 1 / (i+1:ℝ)) (by positivity)
  have win (x : Test n) : ∀ᶠ i in l, ((F i).Z.probe x).sq ∈ (F i).window i := by
    rcases x with ⟨k,t⟩
    have : ∀ᶠ i : ℕ in l, dist t 0 ≤ (i:ℝ) :=
      (tendsto_natCast_atTop_atTop.mono_left hl).eventually (eventually_ge_atTop _)
    filter_upwards [this] with i hi
    exact Set.mem_iUnion.mpr ⟨k,t,hi,rfl⟩
  have vanish : Tendsto (fun i : ℕ => 1 / (i+1:ℝ)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  let a : Album O' n := ⟨p⟩
  have color (i s) : a.G i s = (F i).color s := (approx i).color s
  refine ⟨a, ?_, ?_, ?_⟩
  · intro j k s t
    simp only [color]
    exact h.moment j k s t
  · intro x y
    let g (i : ℕ) := (a.E i).avg fun e => eval (a.gray i e) x * eval (a.gray i e) y
    have d : Tendsto (fun i => g i - (F i).gram x y) l (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ vanish
      filter_upwards [win x, win y] with i hx hy
      exact (approx i).gram x y hx hy
    simp only [color]
    have e := d.add (h.covariance x y)
    simp only [sub_add_sub_cancel, zero_add] at e
    exact e
  intro x
  have v := (h.residual x).add vanish
  rw [add_zero] at v
  refine squeeze_zero' (.of_forall fun i => Finset.sum_nonneg fun e _ =>
    (c i).spread_nonneg ((p i).ok e)) ?_ v
  filter_upwards [win x] with i hx
  exact (approx i).spread x hx

end OAI.NumberTheory.BSD.RADCOM.C05.Law
