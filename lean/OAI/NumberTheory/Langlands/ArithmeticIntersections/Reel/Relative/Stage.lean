module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Retreat
import OAI.NumberTheory.Langlands.BLine.PSH

/-!
# Directional mean in the limit

Configuration of theaters with the same box. Theater open must cover
the trunk; any boundary vertices can be present or missing. A center and one
vertex per boundary point, read on classical points in a disk direction
(if vertex present) or in the trunk (if missing).

Given snapshot tickets for each perturbation, a limiting mean inequality
for gaps, subtracting a harmonic background separately at each perturbation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative

open BLine Set Filter Topology MeasureTheory Theater


section

variable {ι : Type} {l : Filter ι} {f g : ι → ℝ} {a b : ℝ}

/-- An upper limit estimate. -/
def High (l : Filter ι) (f : ι → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, f i ≤ a + ε

namespace High

lemma const (a : ℝ) : High l (fun _ => a) a :=
  fun _ h => Eventually.of_forall (fun _ => le_add_of_nonneg_right h.le)

lemma mono (h : High l g a) (hfg : ∀ i, f i ≤ g i) : High l f a :=
  fun ε hε => (h ε hε).mono fun i => (hfg i).trans

lemma le (h : High l f a) (hab : a ≤ b) : High l f b :=
  fun ε hε => (h ε hε).mono fun _ k => k.trans (add_le_add hab le_rfl)

lemma add (h : High l f a) (k : High l g b) : High l (fun i => f i + g i) (a + b) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with i hf hg
  linarith

lemma const_mul (h : High l f a) (hb : 0 ≤ b) : High l (fun i => b * f i) (b * a) := by
  rcases hb.eq_or_lt with e|p
  · subst b; simpa using const (l := l) 0
  intro ε hε
  filter_upwards [h _ (div_pos hε p)] with i hf
  simpa only [mul_add, mul_div_cancel₀ _ p.ne'] using mul_le_mul_of_nonneg_left hf hb

lemma of_tendsto (h : Tendsto f l (𝓝 a)) : High l f a :=
  fun _ hε => h.eventually (ge_mem_nhds (by linarith))

end High

end

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
  {C : Ac.{0}} [Tensor C] [Rows C] (S : LMS C)

structure Stage where
  b : Box K
  x : K
  H : Option ↥b.bd → ℝ
  T : ℕ → Theater K S
  disk : ℕ → ↥b.bd → Disk K

variable {K S}

namespace Stage

variable (s : Stage K S)

abbrev Vertex := ↥s.b.bd
abbrev Site := Option s.Vertex

open Classical in
def viewer (n : ℕ) (v : s.Vertex) :=
  if v.val ∈ (s.T n).U then (s.disk n v).opened else s.b.trunk

def readout (v : s.Vertex) : Filter (ℕ × K) :=
  atTop.bind (fun n => map (Prod.mk n)
    (v.val.cn ⊓ principal {z | pt z ∈ s.viewer n v}))

lemma eventually_readout {v : s.Vertex} {P : ℕ × K → Prop} : (∀ᶠ i in s.readout v, P i) ↔
    ∀ᶠ n in atTop, ∀ᶠ z in v.val.cn, pt z ∈ s.viewer n v → P (n, z) := by
  simp only [readout, eventually_bind, eventually_map, eventually_inf_principal, mem_ofPred]

def Reaches (W : ℕ → Set K) := ∀ v, ∀ᶠ i in s.readout v, i.2 ∈ W i.1

open Classical in
def extendVertex (f : s.Vertex → ℝ) (y : BLine K) :=
  if h : y ∈ s.b.bd then f ⟨y, h⟩ else 0

lemma at_vertex (f) (v : s.Vertex) : s.extendVertex f v = f v := by
  simp [extendVertex, v.property]

variable [IsAlgClosed K]

def mean (f : s.Vertex → ℝ) := s.b.avg (s.extendVertex f) (pt s.x)

lemma mean_add (f g) : s.mean (fun v => f v + g v) = s.mean f + s.mean g := by
  rw [mean, mean, mean, ← Box.avg_add]
  exact s.b.avg_congr fun y h => by simp [extendVertex, h]

lemma mean_const_mul (c : ℝ) (f) : s.mean (fun v => c * f v) = c * s.mean f := by
  rw [mean, mean, ← Box.avg_const_mul]
  exact s.b.avg_congr fun y h => by simp [extendVertex, h]

structure Good : Prop where
  sep : s.b.Sep
  inside : pt s.x ∈ s.b.trunk
  height (q) : 0 ≤ s.H q
  harmonic : s.mean (fun v => s.H (some v)) = s.H none
  valid (n) : (s.T n).Valid
  sub (n) : s.b.trunk ⊆ (s.T n).U
  expandable (n) (c : Box K) : c.set ⊆ s.b.set → c.set ⊆ (s.T n).U →
    (s.T n).study.Expandable c
  vertex (n v) : (s.disk n v).g = v.val
  pass (n) : (s.T n).Pass
  film (n) : (s.T n).Rich

variable {s} {A : Row C}

lemma Good.on (g : s.Good) (v : s.Vertex) :
    ∀ᶠ i in s.readout v, pt i.2 ∈ (s.T i.1).U := by
  apply s.eventually_readout.mpr
  refine .of_forall fun n => ?_
  by_cases h : v.val ∈ (s.T n).U
  · filter_upwards [tendsto_pt_cn _ ((g.valid n).isOpen.mem_nhds h)] with z hz using fun _ => hz
  · rw [viewer, ite_eq_right h]
    exact .of_forall fun _ m => g.sub n m

private lemma Good.intercept (g : s.Good) {n : ℕ} {P : K → Prop}
    (h : ∀ v : s.Vertex, ∀ᶠ z in v.val.cn, pt z ∈ s.viewer n v → P z) :
    ∃ c : Box K, pt s.x ∈ c.set ∧ c.set ⊆ s.b.set ∧ c.set ⊆ (s.T n).U ∧
      ∀ y ∈ c.bd, ∃ d : Disk K, d.g = y ∧
        ∀ᶠ z in y.cn, pt z ∈ d.opened → P z := by
  let R := {y : BLine K | (∀ᶠ z in y.cn, P z) ∨
    ∃ d : Disk K, d.g = y ∧ ∀ᶠ z in y.cn, pt z ∈ d.opened → P z}
  have pres y (hy : y ∈ s.b.bd) (m : y ∈ (s.T n).U) : y ∈ R := by
    refine .inr ⟨_, g.vertex n ⟨y, hy⟩, ?_⟩
    simpa only [viewer, ite_eq_left m] using h ⟨y, hy⟩
  have miss y (hy : y ∈ s.b.bd) (m : y ∉ (s.T n).U) :
      ∀ᶠ t in 𝓝 y, t ∈ s.b.trunk → t ∈ R := by
    have r := h ⟨y, hy⟩
    rw [viewer, ite_eq_right m] at r
    filter_upwards [eventually_cn r] with t ht
    intro mem
    exact .inl (Eventually.mp (tendsto_pt_cn _ (s.b.isOpen_trunk.mem_nhds mem)) ht)
  obtain ⟨c, x, b, u, t⟩ := retreat g.sep g.inside (g.valid n).isOpen (g.sub n) pres miss
  refine ⟨c, x, b, u, fun y hy => ?_⟩
  rcases t y hy with m|d
  · have k (d : Disk K) : ∀ᶠ z in y.cn, pt z ∈ d.opened → P z :=
      m.mono fun _ q _ => q
    rcases c.mem_bd.mp hy with e|⟨_, _, e⟩
    · exact ⟨_, e.symm, k _⟩
    · exact ⟨_, e, k _⟩
  · exact d

/-- Directional snapshot through the perturbation. -/
theorem Good.snapshot (g : s.Good)
    {W : ℕ → Set K} {e r F : S A} {q : ℕ → ℝ} {m : ℕ → K → ℝ} {u G : ℕ → K → S A}
    {a : ℝ} {f : s.Vertex → ℝ}
    (reaches : s.Reaches W)
    (ticket : ∀ n, (s.T n).TicketOn (W n) s.x (Measure.dirac 0) r e (q n) (u n) (m n))
    (ref : r ≤ F)
    (pos : ∀ n, (s.T n).Pos (G n))
    (harm : ∀ n, HarmOn (s.T n).U (fun z => rk (G n z)))
    (pay : High atTop (fun n => -q n) (-a))
    (center : High atTop (fun n => gap (G n s.x) F) 0)
    (bd : ∀ v, High (s.readout v) (fun i => gap (u i.1 i.2) (G i.1 i.2) + m i.1 i.2) (f v)) :
    gap e F + a ≤ s.mean f := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ := ε / 4
  have p : 0 < δ := by unfold δ; positivity
  obtain ⟨n, ⟨hp, hc⟩, hv⟩ := (((pay δ p).and (center δ p)).and (eventually_all.mpr fun v =>
    s.eventually_readout.mp ((reaches v).and (bd v δ p)))).exists

  let j := s.b.interp (s.extendVertex f)
  have hj : HarmOn s.b.set j := s.b.harmOn_interp _
  have bound : ∀ v : s.Vertex, ∀ᶠ z in v.val.cn, pt z ∈ s.viewer n v →
      z ∈ W n ∧ gap (u n z) (G n z) + m n z ≤ j z + 2 * δ := by
    intro v
    have lim := (hj _ (s.b.bd_subset v.property)).tendsto
    have jv : extend j v = f v :=
      (s.b.extend_interp_of_mem_bd _ v.property).trans (s.at_vertex f v)
    rw [jv] at lim
    filter_upwards [hv v, lim.eventually
      (lt_mem_nhds (sub_lt_self (f v) p))] with z hz hz'
    intro i
    refine ⟨(hz i).1, (hz i).2.trans ?_⟩
    change _ < j z at hz'
    linarith only [hz']
  obtain ⟨c, x, b, on, ports⟩ := g.intercept bound
  let t z := rk (G n z)
  have val := (harm n).mono on
  let target y := extend j y + extend t y + 2 * δ
  have h := (g.pass n).directional (g := 0) (r := r) (F := F) (s := target)
    (g.expandable n c b on) on x (by rw [neg_zero]; exact ticket n)
    (by rw [shift_zero]; exact ref) (pos n)
  have h := h (fun y hy => by
    obtain ⟨d, eq, k⟩ := ports y hy
    refine ⟨_, eq, fun η hη => ?_⟩
    have hy' := c.bd_subset hy
    have high : High y.cn (fun z => j z + t z) (extend j y + extend t y) :=
      .of_tendsto ((hj y (b hy')).tendsto.add (val y hy').tendsto)
    filter_upwards [k, high η hη] with z hz k
    intro dz
    obtain ⟨i, lim⟩ := hz dz
    refine ⟨i, ?_⟩
    rw [gap_eq] at lim
    unfold target
    unfold t at k ⊢
    linarith only [lim, k])

  have av : c.avg (extend t) (pt s.x) = t s.x :=
    (val.extend_eq_sum x).symm.trans (val _ x).extend_pt
  have av' : c.avg (extend j) (pt s.x) = s.mean f :=
    ((hj.mono b).extend_eq_sum x).symm.trans (s.b.extend_interp _ (b x))
  unfold target at h
  rw [Box.avg_add, Box.avg_const _ x, Box.avg_add, av, av'] at h
  simp only [gap_eq] at h hc ⊢
  rw [sup_comm] at hc
  unfold t δ at *
  linarith only [hp, hc, h]

end Stage

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative
