module
public import OAI.NumberTheory.EllipticRank.FQ.Good
public import OAI.NumberTheory.EllipticRank.Oracle.Blend

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable (z : Input) (ω : Oracle.Eye)

def score (r : Oracle.Read) : z.G.R := z.G.res (ω.eval r)

/-- Reader works: bounded, evaluates to moderate value with given residue. -/
structure Reads (r : Oracle.Read) (x : z.G.R) : Prop where
  bounded : Oracle.Bounded r
  approx : ω.eval r =ₐ[z.G.v] x.val

/-- Scenario predicate ensured by one ticket. -/
def On (p : Oracle.Worlds → Prop) := ∃ t, z.Needs t ∧ ∀ w, z.Done t w → p w

variable {z ω} {p : Oracle.Worlds → Prop} {x y : z.G.R} {r s : Oracle.Read}

theorem on_true : On z fun _ => True := ⟨_,z.needs_empty,fun _ _ => trivial⟩

theorem On.eval_ale (hp : On z p) (ω : Oracle.Eye)
    (hr : Oracle.Bounded r) (hs : Oracle.Bounded s)
    (h : ∀ w, p w → r w ≤ₐ[z.G.v] s w) :
    ω.eval r ≤ₐ[z.G.v] ω.eval s := by
  obtain ⟨t,a,b⟩ := hp
  exact z.eval_on ω a hr hs fun w hw => h w (b w hw)

/-- Inequality in residue from one-ticket comparison. -/
theorem Reads.ale (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → r w ≤ₐ[z.G.v] s w) : x ≤ y := by
  rtrop [hr.approx,hs.approx,hp.eval_ale ω hr.bounded hs.bounded h]

theorem Reads.le (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → r w ≤ s w) : x ≤ y :=
  hr.ale hs hp fun w e => by trop [h w e]

theorem Reads.aeq (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → r w =ₐ[z.G.v] s w) : x = y :=
  (hr.ale hs hp fun w e => by trop [h w e]).antisymm
    (hs.ale hr hp fun w e => by trop [h w e])

theorem Reads.eq (hr : Reads z ω r x) (hs : Reads z ω s y) (hp : On z p)
    (h : ∀ w, p w → r w = s w) : x = y :=
  hr.aeq hs hp fun w e => by trop [h w e]

theorem Reads.mod (hr : Reads z ω r x) : z.G.Mod (ω.eval r) := by rtrop [hr.approx]

theorem Reads.score_eq (hr : Reads z ω r x) : score z ω r = x := by
  unfold score; rtrop [hr.approx]

theorem Reads.add (hr : Reads z ω r x) (hs : Reads z ω s y) :
    Reads z ω (r+s) (x+y) :=
  ⟨hr.bounded.add hs.bounded,
   by rw [Oracle.Observer.eval_add]; rtrop [hr.approx,hs.approx]⟩

theorem Reads.sub (hr : Reads z ω r x) (hs : Reads z ω s y) :
    Reads z ω (r-s) (x-y) :=
  ⟨hr.bounded.sub hs.bounded,
   by rw [Oracle.Observer.eval_sub]; rtrop [hr.approx,hs.approx]⟩

theorem Reads.mul (hr : Reads z ω r x) {a} (ha : z.G.Mod a) :
    Reads z ω (a • r) (z.G.res a * x) :=
  ⟨hr.bounded.smul a, by
    rw [Oracle.Observer.eval_smul]
    have e : z.G.res (ω.eval r) = x := hr.score_eq
    rw [← e, ← Scale.res_mul ha hr.mod]
    rtrop [ha.mul hr.mod]⟩

theorem reads_const {a} (ha : z.G.Mod a) :
    Reads z ω (iconst _ a) (z.G.res a) :=
  ⟨Oracle.bounded_const _,by rw [Oracle.Observer.eval_const]; rtrop⟩

theorem reads_zero :
    Reads z ω (iconst _ 0) 0 := ⟨Oracle.bounded_const _, by simp; rtrop⟩

theorem reads_score (hr : Oracle.Bounded r) (hm : z.G.Mod (ω.eval r)) :
    Reads z ω r (score z ω r) := ⟨hr, by unfold score; rtrop⟩

theorem Reads.pull (hr : Reads z ω r x) (hs : Oracle.Bounded s) (hp : On z p)
    (h : ∀ w, p w → s w =ₐ[z.G.v] r w) : Reads z ω s x := by
  refine ⟨hs, ?_⟩
  have := hp.eval_ale ω hs hr.bounded fun w e => by trop [h w e]
  have := hp.eval_ale ω hr.bounded hs fun w e => by trop [h w e]
  trop [hr.approx]

theorem reads_between (hr : Reads z ω r x) (hs : Reads z ω s y)
    {t} (ht : Oracle.Bounded t) (hp : On z p)
    (h : ∀ w, p w → r w ≤ t w ∧ t w ≤ s w) : Reads z ω t (score z ω t) := by
  apply reads_score ht
  have := hp.eval_ale ω hr.bounded ht fun w e => by trop [h w e]
  have := hp.eval_ale ω ht hs.bounded fun w e => by trop [h w e]
  trop [hr.mod,hs.mod]

variable {I : Obj}

/-- Can take weighted sum of readers. -/
theorem reads_blend (μ : HMeasure I) [HMeasure.SlimSupport μ] [z.G.ModMass μ]
    (r : I ⟶ᵢ Oracle.Read) {f : I → z.G.R} (h : ∀ i, Reads z ω (r i) (f i)) :
    Reads z ω (Oracle.blend μ r) (reval μ f) := by
  constructor
  · have allB : ∀ i, Oracle.Bounded (r i) := fun i => (h i).bounded
    standardize with allB
    choose b hb using allB
    refine ⟨μ.eval b, fun w => abs_le.mpr ⟨?_,μ.mono fun i => (abs_le.mp (hb i w)).2⟩⟩
    rw [← μ.eval_neg]
    exact μ.mono fun i => (abs_le.mp (hb i w)).1
  · rw [Oracle.Observer.eval_blend]
    exact reval_approx μ (by legal) fun i => (h i).approx

@[internal] def sumRead [HFinite I] (r : I ⟶ᵢ Oracle.Read) :=
  Oracle.blend (HMeasure.count (HFinset.univ I)) r

theorem reads_sum [HFinite I] [z.G.Small I]
    (r : I ⟶ᵢ Oracle.Read) {f : I → z.G.R} (h : ∀ i, Reads z ω (r i) (f i)) :
    Reads z ω (sumRead r) (Scale.sum f) :=
  reads_blend _ r h

/-- Plots via plots of readers. -/
theorem plot_reads {P : Probe} {r : P → Oracle.Read} {f : P → z.G.R}
    (hr : Plot r) (h : ∀ i, Reads z ω (r i) (f i)) : Plot f := by
  have m i := (h i).mod
  have : f = fun i => z.G.res' (ω.eval (r i)) (m i) := funext fun i => (h i).score_eq.symm
  rw [this]
  legal
