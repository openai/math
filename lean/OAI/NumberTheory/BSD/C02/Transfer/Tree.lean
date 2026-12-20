module

public import OAI.NumberTheory.BSD.C02.Transfer.Reading
public import OAI.NumberTheory.BSD.C02.Compare.Average
public import OAI.NumberTheory.BSD.C02.Sync.Mesh
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02.Transfer

open Filter Topology RankCircuits

/-- Node type at each depth. -/
def Node : ℕ → Type
  | 0 => Unit
  | n+1 => Node n × ℕ

def root : Node 0 := ()

def Node.child {n : ℕ} (p : Node n) (j : ℕ) : Node (n+1) := (p, j)

/-- A choice tree, with prescribed admissibility relation along edges. -/
lemma exists_tree {X : ℕ → Sort*}
    (P : ∀ n, X n → Prop)
    (step : ∀ n, X n → ℕ → X (n+1) → Prop)
    (h0 : ∃ x, P 0 x)
    (hs : ∀ n x, P n x → ∀ j, ∃ y, P (n+1) y ∧ step n x j y) :
    ∃ f : ∀ n, Node n → X n,
      (∀ n p, P n (f n p)) ∧ ∀ n p j, step n (f n p) j (f (n+1) (p.child j)) := by
  obtain ⟨x, hx⟩ := h0
  choose g hg eg using hs
  let f : ∀ n, Node n → {x // P n x} := Nat.rec
    (fun _ => ⟨x, hx⟩)
    (fun n fn p => ⟨g n (fn p.1).1 (fn p.1).2 p.2, hg ..⟩)
  exact ⟨fun n p => (f n p).1, fun n p => (f n p).2,
    fun n p j => eg n (f n p).1 (f n p).2 j⟩

def serial : (n : ℕ) → Ultrafilter (Node n)
  | 0 => pure root
  | n+1 => (serial n).bind fun p => Ultrafilter.of atTop |>.map (p.child ·)

lemma serial_succ {n : ℕ} {P : Node (n+1) → Prop}
    (h : ∀ᶠ p in (serial n : Filter (Node n)), ∀ᶠ j in atTop, P (p.child j)) :
    ∀ᶠ p in (serial (n+1) : Filter (Node (n+1))), P p := by
  rw [serial]
  exact h.mono fun p hp => hp.filter_mono (Ultrafilter.of_le atTop)

/-- Analytic parameter of edge. -/
def wallJ (j : ℕ) : ℝ := j + 2

lemma wallJ_ge (j : ℕ) : 2 ≤ wallJ j := by unfold wallJ; simp

lemma wallJ_pos (j : ℕ) : 0 < wallJ j := (by norm_num : (0 : ℝ) < 2).trans_le (wallJ_ge j)

lemma tendsto_wallJ : Tendsto wallJ atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro j
  unfold wallJ
  simp

def ratioGear : ℕ → Gear
  | 0 => ⟨1, by simp⟩
  | n+1 => ⟨(ratioGear n).1 / wallJ n, div_pos (ratioGear n).2 (wallJ_pos n)⟩

lemma gear_lt (n : ℕ) : ratioGear (n+1) < ratioGear n := by
  rw [ratioGear]
  exact div_lt_self (ratioGear n).2 ((by norm_num : (1 : ℝ) < 2).trans_le (wallJ_ge _))

def far : Ultrafilter Gear := Ultrafilter.of atTop

lemma far_tendsto : Tendsto (fun a : Gear => a.1) far atTop := by
  apply tendsto_atTop.2
  intro t
  let b : Gear := ⟨max 1 t, by change (0 : ℝ) < max 1 t; positivity⟩
  exact ((eventually_ge_atTop b).filter_mono (Ultrafilter.of_le _)).mono
    fun _ h => (le_max_right 1 t).trans h

variable {B : Bench} (R : Run B)

abbrev PairAt (v : B.V) := Σ _ : Gear, R.sample v

def base (v : B.V) : Mean (PairAt R v) :=
  (Mean.ofUltra far).bindSigma fun _ => R.mean v

abbrev Outer (v : B.V) := ↥(base R v).support

def tree : Sync.Mesh B.wt where
  pos := B.wt_pos
  scale n := (ratioGear n).1
  spos n := (ratioGear n).2
  ratio := by
    apply ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_wallJ).congr
    intro n
    rw [ratioGear]
    have hr : 0 < (ratioGear n).1 := (ratioGear n).2
    change 1 / wallJ n = ((ratioGear n).1 / wallJ n) / (ratioGear n).1
    field_simp
  sample n v := Σ _ : Node n, Outer R v
  mean n v := (Mean.ofUltra (serial n)).bindSigma fun _ => (base R v).supportMean

variable {R}

lemma outer_far {v : B.V} (u : Outer R v) : u.val.map Sigma.fst = far := by
  classical
  have ee (s : Set Gear) :
      (base R v).mass (Sigma.fst ⁻¹' s) = (Mean.ofUltra far).mass s := by
    unfold Mean.mass base
    rw [Mean.bindSigma_avg]
    congr 1
    ext a
    exact (R.mean v).const (s.indicator (fun _ => 1) a)
  refine (Ultrafilter.eq_of_le (f := far) ?_).symm
  intro s hs
  have h := u.2 (Sigma.fst ⁻¹' s) hs
  rw [ee, Mean.mass_ofUltra] at h
  change s ∈ far
  exact of_not_not fun k => by rw [ite_eq_right k] at h; exact lt_irrefl _ h

/-- Point index. -/
abbrev Leaf (R : Run B) := (tree R).Ω

/-- Expectation within one node, including place average. -/
def nodeAvg (f : Leaf R → ℝ) {n : ℕ} (p : Node n) :=
  B.placeMean.avg fun v => (base R v).supportMean.avg (fun u => f ⟨n,v,p,u⟩)

lemma Bench_avg_tendsto {α : Type*} {l : Filter α} {f : α → B.V → ℝ} {g : B.V → ℝ}
    (h : ∀ v, Tendsto (fun t => f t v) l (𝓝 (g v))) :
    Tendsto (fun t => B.placeMean.avg (f t)) l (𝓝 (B.placeMean.avg g)) :=
  (tendsto_finsetSum _ (fun v _ => (h v).const_mul _)).div_const _

lemma nodeAvg_serial {f : Leaf R → ℝ} (hb : Mean.Bounded f) (n : ℕ) :
    Tendsto (nodeAvg f (n := n)) (serial n) (𝓝 ((tree R).expect n f)) := by
  let g (p : Node n) (v : B.V) := (base R v).supportMean.avg (fun u => f ⟨n,v,p,u⟩)
  let h (v : B.V) := (Mean.ofUltra (serial n)).avg fun p => g p v
  apply Bench_avg_tendsto (f := g) (g := h)
  intro v
  apply Mean.tendsto_ofUltra_avg
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, fun p => Mean.abs_avg_le_of_forall _ fun _ => hC _⟩

lemma compare_of_eventual {f : Leaf R → ℝ} {c : ℝ} (hb : Mean.Bounded f)
    (h : ∀ n (p : Node n) t, nodeAvg f p + (ratioGear n).1 * c / B.W < t →
      ∀ᶠ j in atTop, ∀ v u, f ⟨n+1,v,p.child j,u⟩ ≤ t) :
    (tree R).Compare f c := by
  intro n v
  let limit := (tree R).expect n f + (ratioGear n).1 * c / B.W
  let z (q : Node (n+1)) (u : Outer R v) := max (f ⟨n+1,v,q,u⟩ - limit) 0
  let g q := (base R v).supportMean.avg (z q)
  change (Mean.ofUltra (serial (n+1))).avg g = 0
  have t := (nodeAvg_serial hb n).add_const ((ratioGear n).1 * c / B.W)
  obtain ⟨C, hC⟩ := hb.sub (.const limit)
  have hz q u : |z q u| ≤ C := by cash only [hC ⟨n+1,v,q,u⟩] unfold [z]
  have tg := Mean.tendsto_ofUltra_avg (serial (n+1))
    (f := g) ⟨C, fun q => Mean.abs_avg_le_of_forall _ (hz q)⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => le_of_tendsto tg ?_)
    (ge_of_tendsto tg (.of_forall fun q => Mean.ge_const _ ⟨C, hz q⟩
      (fun _ => le_max_right ..)))
  apply serial_succ
  filter_upwards [t.eventually (eventually_lt_nhds
    (show limit < ε + limit by cash))] with p hp
  filter_upwards [h n p _ hp] with j hj
  exact Mean.le_const _ ⟨C, hz _⟩ fun u =>
    max_le (sub_le_iff_le_add.mpr (hj v u)) hε.le

/-- Raw adjusted prices against a pattern, per node, parameters J and L,
marking distance, and run sample. -/
structure RowPrice (R : Run B) where
  raw {n : ℕ} (p : Node n) : ℝ → ℝ → Gear → R.All → ℝ

namespace RowPrice

variable (g : RowPrice R) {n : ℕ}

def here (p : Node n) (J L : ℝ) (v : B.V) (e : PairAt R v) :=
  g.raw p J L e.1 ⟨v,e.2⟩

def outer (ω : Leaf R) (J L : ℝ) :=
  limUnder ω.2.2.2.val (g.here ω.2.2.1 J L ω.2.1)

def FiniteAt (p : Node n) (J L : ℝ) : Prop :=
  ∀ v, Mean.Bounded (g.here p J L v)

/-- Edge comparison at prescribed lengths, with toll. -/
structure Step (parent child : ℕ → ℝ) (toll : ℕ → ℕ → ℝ) (c : ℝ) : Prop where
  parent_top : Tendsto parent atTop atTop
  child_top : Tendsto child atTop atTop
  tendsto_toll n : Tendsto (fun j => wallJ j * toll n j) atTop
      (𝓝 ((ratioGear n).1 * c / B.W))
  finite_parent {n : ℕ} (p : Node n) j : g.FiniteAt p (wallJ j) (parent j)
  finite_child {n : ℕ} (p : Node n) j : g.FiniteAt (p.child j) (wallJ j) (child j)
  edge {n : ℕ} (p : Node n) j a m : g.raw (p.child j) (wallJ j) (child j) a m ≤
    R.allMean.avg (g.raw p (wallJ j) (parent j) a) + toll n j

variable {g}
variable {p : Node n} {J L : ℝ}

lemma tendsto_here (h : g.FiniteAt p J L) (v : B.V) (u : Outer R v) :
    Tendsto (g.here p J L v) u.val (𝓝 (g.outer ⟨n,v,p,u⟩ J L)) :=
  (h v).tendsto_limUnder _

lemma continuous_here (h : g.FiniteAt p J L) (v : B.V) :
    Continuous (fun u => g.outer ⟨n,v,p,u⟩ J L) :=
  (h v).continuous_limUnder.comp continuous_subtype_val

lemma tendsto_raw_avg (h : g.FiniteAt p J L) :
    Tendsto (fun a => R.allMean.avg (g.raw p J L a)) far
      (𝓝 (nodeAvg (fun ω => g.outer ω J L) p)) := by
  let m a v := (R.mean v).avg (fun s => g.here p J L v ⟨a,s⟩)
  let m₀ v := (base R v).supportMean.avg (fun u => limUnder u.val (g.here p J L v))
  apply Bench_avg_tendsto (f := m) (g := m₀)
  intro v
  rw [show m₀ v = _ from (base R v).supportMean_avg (h v)]
  exact Mean.tendsto_ofUltra_avg far ((h v).sigmaAvg _)

namespace Step

variable {parent child : ℕ → ℝ} {toll : ℕ → ℕ → ℝ} {c : ℝ}

lemma outer_le (h : g.Step parent child toll c) (p : Node n) (j : ℕ) (v : B.V) (u : Outer R v) :
    g.outer ⟨n+1,v,p.child j,u⟩ (wallJ j) (child j) ≤
      nodeAvg (fun ω => g.outer ω (wallJ j) (parent j)) p + toll n j := by
  have t : Tendsto (fun e : PairAt R v => e.1) u.val (far : Filter Gear) := by
    rw [← outer_far u]
    exact le_rfl
  apply le_of_tendsto_of_tendsto' (tendsto_here (h.finite_child p j) v u)
    (((tendsto_raw_avg (h.finite_parent p j)).comp t).add_const _)
  intro e
  exact h.edge p j _ _

lemma corrected_le (h : g.Step parent child toll c) (d : Desk)
    (p : Node n) (j : ℕ) (v : B.V) (u : Outer R v) :
    d.corrected (g.outer ⟨n+1,v,p.child j,u⟩) (wallJ j) (child j) ≤
      nodeAvg (fun ω => d.corrected (g.outer ω) (wallJ j) (parent j)) p +
        wallJ j * toll n j := by
  have hi := h.outer_le p j v u
  unfold Desk.corrected
  unfold nodeAvg at *
  simp only [Mean.add, Mean.sub, Mean.const_mul, Mean.const]
  cash only [hi, wallJ_pos j]

lemma tendsto_avg_corrected (h : g.Step parent child toll c) (d : Desk)
    {f : Leaf R → ℝ} (hr : ∀ ω, d.Reads (g.outer ω) (f ω))
    (p : Node n) :
    Tendsto (fun j => nodeAvg (fun ω => d.corrected (g.outer ω) (wallJ j) (parent j)) p)
      atTop (𝓝 (nodeAvg f p)) := by
  unfold nodeAvg
  apply Bench_avg_tendsto
  intro v
  have reg : d.Regular := by
    obtain ⟨u⟩ := (base R v).supportMean.nonempty
    exact (hr ⟨n,v,p,u⟩).regular
  obtain ⟨C, hC⟩ := reg.eventually_bound
  have t := tendsto_wallJ.prodMk h.parent_top
  apply (base R v).supportMean_dct _ _ C
  · intro j
    exact (continuous_const.mul
      ((continuous_here (h.finite_parent p j) v).sub continuous_const)).add continuous_const
  · filter_upwards [t.eventually hC] with j hj
    exact fun u => hj _ _ (hr _)
  · intro u
    exact (hr _).pointwise.comp t

theorem compare (h : g.Step parent child toll c) (d : Desk)
    {f : Leaf R → ℝ} (hr : ∀ ω, d.Reads (g.outer ω) (f ω)) :
    (tree R).Compare f c := by
  apply compare_of_eventual ⟨_, fun ω => (hr ω).bound⟩
  intro n p t ht
  have reg : d.Regular := by
    obtain ⟨v⟩ := (inferInstance : Nonempty B.V)
    obtain ⟨u⟩ := (base R v).supportMean.nonempty
    exact (hr ⟨n,v,p,u⟩).regular
  have hav := ((h.tendsto_avg_corrected d hr p).add (h.tendsto_toll n)).add
    (reg.tendsto_error.comp (tendsto_wallJ.prodMk h.child_top))
  rw [add_zero] at hav
  filter_upwards [hav.eventually (ge_mem_nhds ht),
    h.child_top.eventually (eventually_gt_atTop 0)] with j hj hpos v u
  exact ((hr _).lower (wallJ_pos j) hpos).trans
    ((add_le_add (h.corrected_le d p j v u) le_rfl).trans hj)

end Step
end RowPrice
end OAI.NumberTheory.BSD.C02.Transfer
