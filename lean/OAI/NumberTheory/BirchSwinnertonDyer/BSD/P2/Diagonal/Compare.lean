module
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal.Excess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DiagonalPanel
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Prism.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GeoFull


namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

namespace BSD.P2.Diagonal

open Filter
open scoped Topology

/-- Parameters at tolerance η for common curve width A.
x-part of the sample has width a; y-part width b;
diagonal rank estimate uses rectangles α by b. -/
structure Window (A : ℚ) (η : ℝ) where
  a : ℚ
  b : ℚ
  δ : ℝ
  α : ℚ
  nx : ℕ
  ny : ℕ
  K : ℝ
  K_pos : 0 < K
  b_range : δ^2 < (b:ℝ) ∧ (b:ℝ) < 2*δ^2
  α_le_A : α ≤ A
  α_hi : (α:ℝ) < δ+2*b
  room : K*δ ≤ η
  a_pos : (0:ℝ) < a
  b_pos : (0:ℝ) < b
  sample_lt : (a:ℝ) + b < δ
  rect : δ + b < α
  ratio : (α:ℝ) ≤ (1 + K*δ) * a
  thin : (α:ℝ) ≤ K*δ
  α_le : (α:ℝ) ≤ 2*δ
  nx_pos : 0 < nx
  counts : nx ≤ ny
  nx_eq : (nx:ℝ) * a = A
  ny_eq : (ny:ℝ) * b = A

variable {A : ℚ} {η : ℝ}

namespace Window

variable (s : Window A η)

lemma ny_pos : 0 < s.ny := s.nx_pos.trans_le s.counts

lemma a_lt : (s.a:ℝ) < s.δ := by linarith only [s.b_pos, s.sample_lt]

lemma b_lt : (s.b:ℝ) < s.δ := by linarith only [s.a_pos, s.sample_lt]

lemma lt_α : s.δ < s.α := by linarith only [s.b_pos, s.rect]

lemma δ_pos : 0 < s.δ := s.a_pos.trans s.a_lt

lemma α_pos : (0:ℝ) < s.α := s.δ_pos.trans s.lt_α

lemma small : (s.α:ℝ) ≤ η := s.thin.trans s.room

include s in
lemma eta_pos : 0 < η := s.α_pos.trans_le s.small

/-- Largest strict submultiple below t. -/
private lemma round (hA : 0 < (A:ℝ)) {t : ℝ} (ht : 0 < t) :
    ∃ (n : ℕ) (b : ℚ), 0 < n ∧ 0 < (b:ℝ) ∧ (n:ℝ)*b = A ∧
      (b:ℝ) < t ∧ t ≤ (1+t/A)*b := by
  let n := ⌊(A:ℝ)/t⌋₊+1
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  refine ⟨n,A / n,Nat.succ_pos _,?_⟩
  push_cast
  refine ⟨by positivity,mul_div_cancel₀ _ hn.ne',?_,?_⟩
  · rw [div_lt_iff₀ hn, ← div_lt_iff₀' ht]
    push_cast [n]
    exact Nat.lt_floor_add_one _
  · rw [← mul_div_assoc, le_div_iff₀ hn,add_mul,div_mul_cancel₀ _ hA.ne']
    have le : (n:ℝ) - 1 ≤ (A:ℝ)/t := by
      simp [n]
      exact Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ ht).mp le]

/-- For any small δ (and K large depending only on A),
a window; O(δ) relative width errors, leaving η for test cost. -/
lemma make (hA : 0 < (A:ℝ)) {K : ℝ} (hk : 12 + 1/(A:ℝ) ≤ K) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ η, K*δ ≤ η →
      ∃ s : Window A η, s.δ = δ ∧ s.K = K := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity : 0<(A:ℝ)/4))]
    with δ (hd : 0 < δ) (hd' : δ < 1/8) (hd'' : δ < A/4) η hη
  have tw : 2*δ^2 < δ / 4 := by nlinarith
  obtain ⟨ny,b,-,bp,ey,bl,br⟩ := round hA (by positivity : 0 < 2*δ^2)
  have bgt : δ^2 < (b:ℝ) := by
    have : 2*δ^2 / A < 1 := by rw [div_lt_iff₀ hA]; linarith
    linarith [mul_lt_mul_of_pos_right this bp]
  obtain ⟨nx,a,xp,ap,ex,al,ar⟩ := round hA (show 0 < δ-(b:ℝ) by linarith)
  have away : δ/2 ≤ (a:ℝ) := by
    have : (δ-(b:ℝ))/A < 1/4 := by rw [div_lt_iff₀ hA]; linarith
    linarith [mul_lt_mul_of_pos_right this ap]
  obtain ⟨α,lower,upper⟩ := exists_rat_btwn (show δ+(b:ℝ) < δ+2*b by linarith)
  have klo : 2 ≤ K := by linarith [show 0 ≤ 1/(A:ℝ) by positivity]
  have αle : (α:ℝ) ≤ 2*δ := by linarith
  refine ⟨⟨a,b,δ,α,nx,ny,K,by linarith,⟨bgt,bl⟩,
    Rat.cast_le (K:=ℝ) |>.mp (by linarith),upper,hη,ap,bp,by linarith, lower,?_,
    αle.trans (mul_le_mul_of_nonneg_right klo hd.le),αle,xp,?_,ex,ey⟩,rfl,rfl⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk hd.le)) ap.le)
    have : (δ-(b:ℝ))/A ≤ 1/A*δ := by rw [div_mul_eq_mul_div]; gcongr; linarith
    linarith [mul_le_mul_of_nonneg_left away hd.le, mul_le_mul_of_nonneg_right this ap.le]
  · apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← mul_le_mul_iff_left₀ ap,ex, ← ey]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Number of rectangular tests for a given output width Z. -/
def tests (Z : ℝ) := ⌊(Z+s.a+s.K*s.δ)/(s.b:ℝ)⌋₊ + 1

lemma lt_tests (Z : ℝ) : Z + s.a+s.K*s.δ < s.tests Z * (s.b:ℝ) := by
  rw [← div_lt_iff₀ s.b_pos]
  unfold tests
  push_cast
  exact Nat.lt_floor_add_one _

lemma tests_upper {Z : ℝ} (hz : 0 ≤ Z) :
    s.tests Z * (s.b:ℝ) ≤ Z + 3*(s.K*s.δ) := by
  have h : (⌊(Z+s.a+s.K*s.δ)/(s.b:ℝ)⌋₊:ℝ) ≤ (Z+s.a+s.K*s.δ)/(s.b:ℝ) := by
    have := s.b_pos
    have := s.a_pos
    have := s.δ_pos
    have := s.K_pos
    exact Nat.floor_le (by positivity)
  rw [le_div_iff₀ s.b_pos] at h
  unfold tests
  push_cast
  linarith only [h,s.b_lt,s.lt_α,s.a_lt,s.thin]

end Window

variable {ι : Type*} [Fintype ι]

/-- Normalized rank bound (divide by the limiting sample size). -/
def rankBound (Z : ι → ℝ) (w η : ℝ) :=
  ((w + Fintype.card ι * (2*η)) * ∏ i, ((1+η) * (Z i + 3*η))) / (1-η)

lemma rankBound_tendsto (Z : ι → ℝ) (w : ℝ) :
    Tendsto (rankBound Z w) (𝓝 0) (𝓝 (w * ∏ i, Z i)) := by
  have : ContinuousAt (rankBound Z w) 0 := by
    unfold rankBound
    apply ContinuousAt.div
    · apply Continuous.continuousAt
      fun_prop
    · fun_prop
    · simp
  simpa [ContinuousAt,rankBound] using this

lemma Window.le_rankBound (s : Window A η) (hη : η < 1)
    {Z : ι → ℝ} (hz : ∀ i, 0 ≤ Z i) {w : ℝ} (hw : 0 ≤ w)
    {c : ℝ} (hc : (1-η)*(s.a:ℝ)^Fintype.card ι ≤ c) :
    (∏ i, (s.tests (Z i) : ℝ)) *
      ((w + Fintype.card ι * (2*η)) * ((s.α:ℝ) * s.b)^Fintype.card ι)
    ≤ c * rankBound Z w η := by
  have := s.eta_pos
  have := s.a_pos
  have := s.α_pos
  have := s.b_pos
  have he : 0 < 1-η := by linarith only [hη]
  set W := w + Fintype.card ι * (2*η)
  have hW : 0 ≤ W := by unfold W; positivity
  let T i := (1+η)*(Z i + 3*η)
  have hT i : 0 ≤ T i := by have := hz i; unfold T; positivity
  have h i :
      s.tests (Z i) * ((s.α:ℝ) * s.b) ≤ s.a * T i := by
    rw [mul_left_comm]
    have here : (s.α:ℝ) ≤ (1 + η)*s.a := s.ratio.trans (by gcongr; exact s.room)
    have rhs : _ ≤ Z i + 3*η := (s.tests_upper (hz i)).trans (by gcongr; exact s.room)
    exact (mul_le_mul here rhs (by positivity)
      (by positivity)).trans_eq (by unfold T; ring)
  change _ ≤ c * (W * (∏ i, T i) / (1-η))
  have hp : 0 ≤ ∏ i, T i := Finset.prod_nonneg fun i _ => hT i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ W * (∏ i, T i) / (1-η)))
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ)
    (by intros; positivity) (fun i _ => h i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hprod
  rw [mul_left_comm, mul_pow]
  refine (mul_le_mul_of_nonneg_left hprod hW).trans_eq ?_
  field_simp

end BSD.P2.Diagonal

end

end

/-!
## Depth and finite rectangle tests

The two implications used for diagonal restriction, for a single
pair of coordinates.

* `Duo.compare`: agreement on the diagonal up to given thickness,
  with first coordinate narrowed on one side of comparison,
  implies depth bound on the second coordinate.
* `Duo.ready`: using a sufficiently thin window, for any Z can set
  up the appropriate number of finite rectangular tests on sums
  of inputs of combined widths at most Z + width a (first sample
  width). Vanishing here implies vanishing on diagonal up to δ.


-/

@[expose] public noncomputable section

namespace BSD.P2.Diagonal
open _root_.CategoryTheory CategoryTheory SharedCat

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
variable {P : Pencil} {a : ℚ} {W : Wire C}
variable {f z : W.Union} {x : P.Point} {t : ℚ}

lemma infy_real (t : ℚ) (x : P.Point) :
    (infy P t x : ℝ) = P.baseline t x := by simp [infy_apply,Pencil.baseline]

namespace Ruler
variable (X : Ruler P a W)

lemma mem_thin_iff :
    f ∈ X.thin t ↔ ∀ x, f ∈ X.deep x (P.baseline (a-t) x) := by
  simp [thin,X.mem_van,Diagonal.infy_real]

/-- A jet read separates a narrowed input at the critical depth. -/
lemma critical (hf : f ∈ X.thin t)
    (hd : f ∈ X.deep x (P.baseline (a-t) x + t)) : f = 0 := by
  have hv : f ∈ X.van (infy P (a-t) + Finsupp.single x t) := by
    rw [mem_van]; intro y
    rcases eq_or_ne y x with rfl|ne
    · simpa [Diagonal.infy_real]
    · simpa [Diagonal.infy_real,ne] using X.mem_thin_iff.mp hf y
  rw [X.total (by simp)] at hv
  exact hv

end Ruler

namespace Duo

variable {D : Duo P a W} {d h h' δ : ℝ} {R : W.Operator}

lemma van_zero : D.Van 0 x d := fun _ _ _ => map_zero _

lemma Van.sub (hf : D.Van f x d) (hz : D.Van z x d) : D.Van (f-z) x d := by
  intro k he hk
  rw [map_sub,hf k he hk,hz k he hk,sub_self]

lemma Van.map (hf : D.Van f x d) (h : ∀ k, Commute (D.op k) R) :
    D.Van (R f) x d := by
  intro k he hk
  rw [← Module.End.mul_apply,(h k).eq,Module.End.mul_apply,hf k he hk,map_zero]

lemma van_deep (hf : f ∈ D.x.deep x h) (hf' : f ∈ D.y.deep x h') :
    D.Van f x (h+h') := by
  intro k he hk
  change k.fst.x = x at he
  rcases le_total (k.fst.t:ℝ) h with ht|ht
  · rw [op_apply, (D.x.probe_zero _).mpr _, map_zero]
    exact he.symm ▸ D.x.deep_anti _ ht hf
  · rw [op_swap, (D.y.probe_zero _).mpr _, map_zero]
    rw [k.eq, show k.fst.x = x from he]
    unfold Test.total at hk
    exact D.y.deep_anti _ (by linarith) hf'

/-- Tests of total depth below δ. -/
abbrev Light (P : Pencil) (a : ℚ) (δ : ℝ) := {k : Test P a // k.total < δ}

variable (D) in
include D in
lemma light_exists (hd : 0 < δ) : Nonempty (Light P a δ) := by
  obtain ⟨x,-⟩ := D.x.land.low.nonempty
  obtain ⟨k,-,e⟩ := Card.exists_at D.x.land a x 0
  exact ⟨⟨⟨k,k,e.ge,e.ge,rfl⟩,by simp [Test.total,e,hd]⟩⟩

lemma compare (ht₀ : 0 ≤ t) (hta : t ≤ a) (ht : (t:ℝ) < δ)
    (hn : f ∈ D.x.thin t)
    (hv : ∀ k : Light P a δ, D.op k (f-z) = 0)
    (hz : D.Van z x h)
    {u : ℚ} (hu : u < h-P.baseline (a-t) x-t) :
    f ∈ D.y.deep x u := by
  rcases le_total u 0 with hu'|hu'
  · rw [D.y.deep_nonpos _ (by exact_mod_cast hu')]
    trivial
  have hg := agreement ht
    hn hz (fun _ k _ hd => hv ⟨k,hd⟩)
  obtain ⟨j,rfl,rfl⟩ := Card.exists_at D.y.land a x u
  rw [← D.y.probe_zero]
  apply D.x.critical ((D.comm.preserves j).thin hn) (x:=j.x)
  obtain ⟨k,ex,et⟩ := Card.exists_at D.x.land a j.x (infy P (a-t) j.x + t)
  have hk : 0 ≤ k.t := by rw [et]; exact add_nonneg (infy_nonneg (by linarith) _) ht₀
  have ek : (k.t:ℝ) = P.baseline (a-t) j.x + t := by simp [et,infy_real]
  rw [← ek, show D.x.deep j.x = D.x.deep k.x from congrArg _ ex.symm,
    ← D.x.probe_zero, ← D.op_swap (k:=⟨k,j,hk,hu',ex.symm⟩)]
  exact hg _ ex (by simp [Test.total,ek]; linarith)

lemma inject (ht₀ : 0 ≤ t) (hta : t ≤ a) (ht : (t:ℝ) < δ)
    (hn : f ∈ D.x.thin t) (hv : ∀ k : Light P a δ, D.op k f = 0) :
    f = 0 := by
  obtain ⟨x,-⟩ := D.y.land.low.nonempty
  have : f ∈ D.y.deep x a :=
    compare ht₀ hta ht hn (fun k => by rw [sub_zero,hv k]) van_zero
      (h:=P.baseline (a-t) x+t+a+1) (by linarith)
  rw [D.y.deep_bot] at this
  exact this

/-! ## Finite rectangular tests -/

/-- Background vanishing. -/
def Past (D : Duo P a W) (S : ℚ) (f : W.Union) : Prop :=
  ∀ x, D.Van f x (P.baseline (2*a-S) x)

variable {S : ℚ}

lemma past_thin {u v : ℚ} (hf : f ∈ D.x.thin u) (hf' : f ∈ D.y.thin v) (h : u+v ≤ S) :
    D.Past S f := by
  intro x
  apply (van_deep (D.x.mem_thin_iff.mp hf x) (D.y.mem_thin_iff.mp hf' x)).mono
  rw [← P.baseline_add]
  exact P.baseline_mono x (by linarith)

lemma Past.sub (hf : D.Past S f) (hz : D.Past S z) : D.Past S (f-z) :=
  fun x => (hf x).sub (hz x)

lemma Past.map (hf : D.Past S f) (h : ∀ k, Commute (D.op k) R) : D.Past S (R f) :=
  fun x => (hf x).map h

def infinity (P : Pencil) := (infy P 1).support

lemma sum_base (P : Pencil) (u : ℚ) :
    ∑ x ∈ infinity P, P.baseline u x = u := by
  have h : ∑ x ∈ infinity P, P.baseline 1 x = 1 := by
    simpa [infinity,Pattern.mass_def,Finsupp.sum,infy_real] using
      congrArg (fun z : ℚ => (z:ℝ)) (show Pattern.mass (infy P 1) = 1 from mass_infy ..)
  have hh x : P.baseline u x = u * P.baseline 1 x := by
    simp [Pencil.baseline]; ring
  simp_rw [hh, ← Finset.mul_sum, h, mul_one]

variable {η : ℝ}

lemma tests_pos (s : Window a η) (z) : 0 < s.tests z := Nat.succ_pos _

lemma a_le (s : Window a η) : s.a ≤ a := by
  have hn : 1 ≤ (s.nx:ℝ) := by exact_mod_cast s.nx_pos
  exact Rat.cast_le.mp ((le_mul_of_one_le_left s.a_pos.le hn).trans s.nx_eq.le)

structure Deck (D : Duo P a W) (s : Window a η) (z : ℚ) where
  tests : Fin (s.tests z) → Test P a
  fst i : (tests i).fst.t = s.α
  snd i : (tests i).snd.t = s.b
  cost i : ∃ c, Sheet.Cost (D.op (tests i)) c ∧ c.width ≤ 2*η
  detects {f : W.Union} : D.Past (z+s.a) f → (∀ i, D.op (tests i) f = 0) →
    ∀ k : Light P a s.δ, D.op k f = 0

def Ready (D : Duo P a W) (s : Window a η) : Prop := ∀ z, Nonempty (Deck D s z)

open Filter Real Topology

private lemma smallWindow {B : ℝ} (hB : 0 ≤ B) {s : Window a η}
    (hk : 2*B ≤ s.K) (hδ : s.δ < 1) (h : s.K*s.δ*log (2/s.δ) ≤ η) :
    B*s.α*log (2/(s.α:ℝ)) ≤ η := by
  have := s.α_pos
  have := s.δ_pos
  have pos : 0 ≤ log (2/s.δ) :=
    log_nonneg ((one_le_div s.δ_pos).mpr (by linarith))
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) s.δ_pos s.lt_α.le)) (by positivity) |>.trans
  refine mul_le_mul_of_nonneg_right ?_ pos
  linarith [mul_le_mul_of_nonneg_right hk s.δ_pos.le,mul_le_mul_of_nonneg_left s.α_le hB]

variable (D) in
lemma ready :
    ∃ K₀ : ℝ, ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ η (s : Window a η),
      s.δ = δ → K₀ ≤ s.K → s.K*δ*log (2/δ) ≤ η → D.Ready s := by
  classical
  obtain ⟨H⟩ := harvest D.x.land D.x.pos
  obtain ⟨d,hd,B,hB,cheap⟩ := Pencil.Prism.low D.x.land.isFull D.x.pos
  refine ⟨max (2*B) (H.slope+(infinity P).card),?_⟩
  have he := H.edge_pos
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (by positivity : (0:ℝ) < min 1 (min (H.edge:ℝ) (d/2))))]
    with δ lt η s rfl hk h z
  obtain ⟨bd,kk⟩ := max_le_iff.mp hk
  obtain ⟨one,lt⟩ := lt_min_iff.mp lt
  obtain ⟨edge,half⟩ := lt_min_iff.mp lt
  have low x (reg : P.Regular x) (ht : P.ht x = 0) :
      ∃ j : Test P a, j.point = x ∧ j.fst.t = s.α ∧ j.snd.t = s.b ∧
        ∃ c, Sheet.Cost (D.op j) c ∧ c.width ≤ 2*η := by
    have pa : 0 < s.α := Rat.cast_pos.mp s.α_pos
    have pb : 0 < s.b := Rat.cast_pos.mp s.b_pos
    have le : s.α ≤ d := Rat.cast_le (K:=ℝ) |>.mp (by linarith [s.α_le])
    obtain ⟨u,hx,hu,wu⟩ := cheap s.α pa le x reg ht _ pa.le le_rfl
    obtain ⟨v,hy,hv,wv⟩ := cheap s.α pa le x reg ht _ pb.le
      (Rat.cast_le.mp (s.b_lt.trans s.lt_α).le)
    refine ⟨⟨u,v,hu.symm ▸ pa.le,hv.symm ▸ pb.le,hy.trans hx.symm⟩,hx,hu,hv,_,D.cost _,?_⟩
    rw [Pole.width_add]
    dsimp
    linarith only [wu,wv,smallWindow hB.le bd one h]
  let n := s.tests z
  let e := (Fin.valEmbedding (n:=n)).trans (D.x.land.low.natEmbedding _)
  let pt := e.trans (Function.Embedding.subtype _)
  have reg i : P.Regular (pt i) := (e i).2.1
  have ht i : P.ht (pt i) = 0 := (e i).2.2
  choose tests points fst snd cost using fun i => low _ (reg i) (ht i)
  refine ⟨tests,fst,snd,cost,?_⟩
  intro f hf hz k
  refine rectangles H (T:=infinity P) (S:=Finset.univ.map pt) (b:=s.b)
    edge.le (fun x _ => hf x) ?_ ?_ ?_ _ k rfl k.property
  · rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
    exact Finsupp.notMem_support_iff.mpr (infy_zero (reg i).1 _)
  · intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨tests i,points i,by rw [snd],by rw [fst]; exact s.rect.le,hz i⟩
  · rw [Finset.card_map,Finset.card_univ,Fintype.card_fin, sum_base]
    unfold n
    push_cast
    linarith [s.lt_tests z, mul_le_mul_of_nonneg_right kk s.δ_pos.le]

end Duo
end BSD.P2.Diagonal

end
end OAI.NumberTheory.BirchSwinnertonDyer
