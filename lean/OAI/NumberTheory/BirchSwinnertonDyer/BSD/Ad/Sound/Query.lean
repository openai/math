module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound.Network
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Order

/-!
# Evaluation

Coarse and collar estimates from truncated Laurent expansions.
The latter allow switching freely, at sufficient tape depth and
bounded states, between truncated queries and actual holomorphic
queries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
open _root_.Filter Filter H.Row Mat
open scoped Topology

open Cloud H2 RS Note Set
open scoped Classical

variable {e : Env} {A P : Slot} [Live A]
variable {X : Type} [MetricSpace X] [Surface X]
variable {ι : Type} {H : Config X ι} {g : Note.Graph ι}

/-- Radius-bounded state (interleaved with zero). -/
def Box (r : ℝ) (x : Cloud e A) := x ∈ Icc (shift (-r) 0) (shift r 0)

/-- Band exponent; negative modes first, nonnegative modes next. -/
def tone {l m : ℕ} : Band l m → ℤ
  | .inl i => minus i.val
  | .inr j => j.val

variable (p : Pane H g)

/-- Log-depth at which the pane is accurate, and how accurate. -/
def Accuracy (α : ℝ) : Prop :=
  0 < α ∧ ∃ C : ℝ, ∀ i (w : ℂ),
    ‖w‖ ∈ Icc (Real.exp (-α)) (Real.exp α) →
    ‖p.read i w‖ ≤ C ∧ 1 ≤ C * ‖p.read i w‖ ∧
    ∀ M j m, ‖p.read i w * p.val ((H.hole i).map w) j m - lar g i M w j m‖ ≤
      C * Real.exp (-α * M)

theorem accuracy : ∃ α, Accuracy p α := p.collar


variable (L M : Run e)

/-- Laurent band sample. -/
def listen (w : ∀ n, P n → ℂ) : Op P (L.slot + M.slot) :=
  fun n => Matrix.of fun j k => w n j ^ tone k

@[simp] theorem listen_entry (w : ∀ n, P n → ℂ) (n j k) :
    listen L M w n j k = w n j ^ tone k := rfl


theorem sum_tape {P Q : Slot} {n : ℕ} (f : (P+Q).atIdx n → ℂ) :
    ∑ i, f i = ∑ j, f (.inl j) + ∑ k, f (.inr k) := Fintype.sum_sum_type _

theorem listen_neg (w : ∀ n, P n → ℂ) (n j k) :
    listen L M w n j (.inl k) = w n j ^ minus k.val := rfl

theorem listen_pos (w : ∀ n, P n → ℂ) (n j k) :
    listen L M w n j (.inr k) = w n j ^ k.val :=
  zpow_natCast ..

variable [Fintype ι]

/-- Actual column samples. -/
def query (y : ∀ n, P n → X) : Op P (L.lab ι) :=
  fun n => Matrix.of fun j k => p.val (y n j) k.1 k.2

@[simp] theorem query_entry (y : ∀ n, P n → X) (n j k) :
    query p L y n j k = p.val (y n j) k.1 k.2 := rfl

/-- Truncated samples. -/
def snap (g : Note.Graph ι) (L M : Run e) (i : ι) (w : ∀ n, P n → ℂ) :=
  listen L M w ◆ ear g L M i

variable {p L M} {w : ∀ n, P n → ℂ} {y : ∀ n, P n → X}

theorem snap_entry (i : ι) (n j k) :
    snap g L M i w n j k = lar g i (M n) (w n j) k.1 k.2 := by
  rw [← play_key (f:=snap g L M i w), snap, play_mm, play_sum_entries, sum_tape]
  simp -index only [listen_neg,listen_pos, play_ear_neg,play_ear_pos,lar]
  simp only [play_key,grid_entry]
  congr 1
  rcases k with ⟨u,v⟩
  have eq (l) : ((i,l) : (L.lab ι).atIdx n) = (u,v) ↔ i=u ∧ l=v := Prod.ext_iff
  simp [key,Pi.single_apply,eq,ite_and]


variable [Live P] [Span e P]

theorem cost_listen {s : ℝ} (hs : 0 ≤ s)
    (hw : ∀ᶠ n in e.u, ∀ j, ‖w n j‖ ∈ Icc (Real.exp (-s)) (Real.exp s)) :
    e.Cost (listen L M w) (s * (L.w + M.w)) := by
  apply cost_entries (pays_exp (f:=fun n => s * ((L n : ℝ) + M n)) (by
    simp_rw [mul_left_comm _ s, mul_add (e.lam _)]
    exact (L.limit.add M.limit).const_mul s))
  filter_upwards [hw] with n hn i j
  rcases j with j|j
  · have b : ‖w n i‖⁻¹ ≤ Real.exp s := by
      rw [← neg_neg s,Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (hn i).1
    rw [listen_neg,show minus j.val = -((j.val+1 : ℕ) : ℤ) by simp [minus]; omega,
        zpow_neg,zpow_natCast,norm_inv,norm_pow, ← inv_pow]
    apply (pow_le_pow_left₀ (by positivity) b _).trans
    rw [← Real.exp_nat_mul,mul_comm _ s]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
      exact_mod_cast (Nat.le_add_right_of_le (show j.val + 1 ≤ L n from j.isLt))) hs)
  · rw [listen_pos,norm_pow]
    apply (pow_le_pow_left₀ (by positivity) (hn i).2 _).trans
    rw [← Real.exp_nat_mul,mul_comm _ s]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
      exact_mod_cast (Nat.le_add_left_of_le (le_of_lt j.isLt))) hs)


variable [Nonempty ι]

theorem crude_query (p : Pane H g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {e : Env} {P : Slot} [Live P] [Span e P] (L : Run e)
      {y : ∀ n, P n → X},
      (∀ᶠ n in e.u, ∀ i, y n i ∈ p.domain) → e.Cost (query p L y) (C*L.w) := by
  obtain ⟨c,hc⟩ := p.crude
  refine ⟨|c|, abs_nonneg _, fun {e P} _ _ L {y} hy => ?_⟩
  apply cost_entries ((L.pays_growth |c|).pref (abs_nonneg c))
  filter_upwards [hy] with n hn i j
  apply (hc _ (hn i) j.1 j.2).trans
  refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
  exact mul_le_mul (le_abs_self _) (by exact_mod_cast j.2.isLt.le) (by positivity) (abs_nonneg _)

theorem tame_query (hy : ∀ᶠ n in e.u, ∀ i, y n i ∈ p.domain) :
    e.Tame (query p L y) := by
  obtain ⟨_,_,hc⟩ := crude_query p
  exact (hc L hy).tame

variable {α : ℝ} {i : ι}


omit [Live P] [Span e P] in
theorem diag_cost_pair {d : ∀ n, P n → ℂ} {k : ℕ → ℝ} {s : ℝ} (hk : e.Pays k s)
    (hd : ∀ᶠ n in e.u, ∀ i, ‖d n i‖ ≤ k n ∧ 1 ≤ k n * ‖d n i‖) :
    e.Cost (diagOp d) s ∧
      ∃ r, e.Cost r s ∧
        (∀ᶠ n in e.u, (r ◆ diagOp d) n = (1 : Op P P) n) ∧
        (∀ᶠ n in e.u, (diagOp d ◆ r) n = (1 : Op P P) n) := by
  have pos : ∀ᶠ n in e.u, ∀ i, d n i ≠ 0 :=
    hd.mono fun n hn i z => by have t := (hn i).2; norm_num [z] at t
  refine ⟨.diag (fun t ht => ?_), diagOp (fun n i => (d n i)⁻¹), .diag (fun t ht => ?_), ?_,?_⟩
  · filter_upwards [hd,hk t ht] with n hn h i
    exact (hn i).1.trans h
  · filter_upwards [hd,pos,hk t ht] with n hn hp h i
    rw [norm_inv,← one_div]
    exact ((div_le_iff₀ (norm_pos_iff.mpr (hp i))).mpr (hn i).2).trans h
  all_goals
    filter_upwards [pos] with n hp
    rw [mm_apply,diagOp_apply,diagOp_apply,Matrix.diagonal_mul_diagonal,one_apply]
    ext a b : 2
    simp [Matrix.diagonal_apply,Matrix.one_apply,hp]


variable {x : ι → Cloud e A} {r : ℝ} {u : Cloud e A}

theorem Accuracy.swap (ha : Accuracy p α)
    (hy : ∀ᶠ n in e.u, ∀ j,
      ‖w n j‖ ∈ Icc (Real.exp (-α)) (Real.exp α) ∧
      y n j = (H.hole i).map (w n j))
    (deep : 2*r ≤ α*M.w)
    (hx : ∀ j, x j ≤ shift r 0) (hu : shift (-r) 0 ≤ u) :
    Send (desk g L M x) (query p L y) (batch P u) ↔
      Send (desk g L M x) (snap g L M i w) (batch P u) := by
  obtain ⟨_,C,hC⟩ := ha
  let d n j := p.read i (w n j)
  let D := diagOp d
  have hd : ∀ᶠ n in e.u, ∀ j, ‖d n j‖ ≤ C ∧ 1 ≤ C * ‖d n j‖ := by
    filter_upwards [hy] with n hn j
    obtain ⟨a,b,_⟩ := hC i _ (hn j).1
    exact ⟨a,b⟩
  obtain ⟨cd,S,cs,id,_⟩ := diag_cost_pair (.const _) hd
  have e0 : e.Cost (D ◆ query p L y - snap g L M i w) (-α*M.w) := by
    apply cost_entries ((M.pays_growth (-α)).pref (abs_nonneg C))
    filter_upwards [hy] with n hn j k
    rw [Mat.sub_apply,Matrix.sub_apply, snap_entry, mm_apply]
    unfold D
    rw [diagOp_apply, Matrix.diagonal_mul, query_entry,(hn j).2]
    exact ((hC i _ (hn j).1).2.2 (M n) _ _).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

  have er := Send.tiny e0 (t:=-r) (by linarith) ((mild p).desk_upper (M:=M) hx)
    (Y:=batch P u) (by simpa [batch_shift] using (batch_mono (P:=P) hu))
  constructor
  · intro h
    have t := h.mixFree cd
    convert t.sub er using 1
    unfold D
    abel
  · intro h
    have t := er.add h
    rw [sub_add_cancel] at t
    refine (t.mixFree cs).congr ?_
    filter_upwards [id] with n hn
    rw [← mm_assoc,mm_apply]
    rw [show (S ◆ D) n = _ from hn,one_apply,Matrix.one_mul]


/-- Boundary reading all rows in a common collar. -/
theorem Accuracy.collar (ha : Accuracy p α) {s}
    (hs : 0 ≤ s) (hs' : s ≤ α)
    (deep : 2*r ≤ α*M.w)
    (hx : ∀ j, Box r (x j))
    (hy : ∀ᶠ n in e.u, ∀ j, ∃ w : ℂ, ‖w‖ ∈ Icc (Real.exp (-s)) (Real.exp s) ∧
      y n j = (H.hole i).map w) :
    Send (desk g L M x) (query p L y) (batch P (shift (s * (L.w + M.w)) (x i))) := by
  obtain ⟨w,hw⟩ := eventually_select (hy.mono fun _ => Classical.skolem.mp)
  refine (ha.swap (i:=i) (w:=w) ?_ deep (fun j => (hx j).2) ((hx i).1.trans ?_)).mpr ?_
  · filter_upwards [hw] with n hn j
    exact ⟨Icc_subset_Icc (Real.exp_le_exp.mpr (neg_le_neg hs'))
      (Real.exp_le_exp.mpr hs') (hn j).1,(hn j).2⟩
  · simpa using shift_mono (mul_nonneg hs (add_pos L.wp M.wp).le) (le_refl (x i))
  · exact ((mild p).gives i).mix (cost_listen hs (hw.mono fun n hn j => (hn j).1))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sound
