module

public import OAI.NumberTheory.BSD.C02.Graphs.API
import OAI.NumberTheory.BSD.C02.Fence.Assist

/-!
# Retention of integral matrix graphs

Boreal stability of `HasGraphs`, allowing also the set of places to vary
in an ultralimit step. No change in literal `D`-indexing. Registers always
come with the associativity gates of `Regs`.

* dup, scale, rebase: a fixed-frame transfer principle (after decorating by
  zero in the rebase case). Scaling compensated by choosing the original
  graph scale. Focus projection is isometric on registers marked by zero.
* trim: the heights are finite thanks to `Sq.growth`.
* ultralimit: bounded flags on the varying registers, so take tight limits.
  Rank ultrafilter found by composition. Height bounds apply pointwise.
-/

namespace OAI.NumberTheory.BSD.C02.Graphs
open HeckeWeil G AR
open Transcendence.Schanuel.CAT UL

noncomputable section

variable {F : NF} {C : Set F.Pl} {S : Stage F.wt} {σ τ : ℝ}

section Port

/-! Transfer principle for changes of stage on the same frame. -/

/-- Mapping forward, with scale change from σ to τ. Only some ("safe")
registers are required to be isometric with full lattice and reduction laws. -/
structure Port (d : GraphData F C S σ) (τ : ℝ)
    (V : Web S.F) [Lat V] [Blocks V]
    (height : ∀ {A}, V A → WithTop ℝ)
    (agree : ∀ {A}, F.Pl → ℝ → V A → V A → Prop) where
  Safe : S.F → Prop
  reg (i) : Safe (d.r.reg i)
  pair {A} : Safe A → Safe (pairReg A)
  go : ∀ {A}, S.X A → V A
  zero {A} : go (0 : S.X A) = 0
  anch {A} : go (anchor 1 : S.X A) = anchor 1
  act {A B} (g : A ⟶ᵍ B) (x : S.X A) : go (g ▷ᵍ x) = g ▷ᵍ go x
  ten {A B} (x : S.X A) (y : S.X B) : go (x ⊗ᵍ y) = go x ⊗ᵍ go y
  stk {A} (I : Slots) (x : I → S.X A) : go (stack I x) = stack I (fun i => go (x i))
  mix_go {A} (I : Slots) (g : I.GLQ) (x : S.X (S.F.copy I ▣ A)) :
    go (mix I g x) = mix I g (go x)
  inf_go {A} : Safe A → ∀ x y : S.X A, go (x ⊓ y) = go x ⊓ go y
  sup_go {A} : Safe A → ∀ x y : S.X A, go (x ⊔ y) = go x ⊔ go y
  dist_go {A} : Safe A → ∀ x y : S.X A, dist (go x) (go y) = dist x y
  height_go {A} (x : S.X A) (b k : ℝ) (h : S.h x ≤ ↑(σ * b / k)) :
    height (go x) ≤ ↑(τ * b / k)
  red {A} : Safe A → ∀ v t (x y : S.X A),
    S.R v (dil (σ*t) x) = S.R v (dil (σ*t) y) →
    agree v (τ*t) (go x) (go y)

variable {d : GraphData F C S σ}
variable {V : Web S.F} [Lat V] [Blocks V]
variable {height : ∀ {A}, V A → WithTop ℝ} {agree : ∀ {A}, F.Pl → ℝ → V A → V A → Prop}
variable (p : Port d τ V height agree) {A : S.F}

lemma Port.mono (h : p.Safe A) : Monotone (fun x : S.X A => p.go x) :=
  fun _ _ hxy => inf_eq_left.mp (by rw [← p.inf_go h, inf_eq_left.mpr hxy])

lemma Port.sum_go (x y : S.X A) : p.go (x ⊕ᵍ y) = p.go x ⊕ᵍ p.go y := by
  unfold pairStack
  rw [p.stk]
  exact stack_congr _ (by rintro (_|_) <;> rfl)

lemma Port.size_go (h : p.Safe A) (x : S.X A) : size (p.go x) = size x := by
  rw [size, ← p.zero, p.dist_go h]
  rfl

lemma Port.len_go (h : p.Safe A) (x : S.X A) : len (p.go x) = len x := by
  have e : AR.pair (p.go x) (p.go (anchor 1)) = AR.pair x (anchor 1) := by
    simp only [AR.pair, p.size_go h, p.dist_go h]
  simpa [p.anch] using e

lemma Port.ind_go [AllTight V] [Conic V] (h : p.Safe A) {x : S.X A} (hx : IsInd x) : IsInd (p.go x) :=
  ⟨p.zero.symm.trans_le (p.mono h hx.1), (p.mono h hx.2.1).trans_eq p.anch,
    by rw [p.size_go h, p.len_go h]; exact hx.2.2⟩

lemma Port.safe1 (i) : p.Safe (pairReg (d.r.reg i)) := p.pair (p.reg i)
lemma Port.safe2 (i) : p.Safe (pairReg (pairReg (d.r.reg i))) := p.pair (p.safe1 i)

end Port

/- A Port specifies data on the target web, over the fixed frame (with
copies). For applying this in stage-to-stage transfer we just need to
transport its type constructor along an identity of frames (always refl
in our applications). Then `via` can use equality induction. -/
abbrev Sig (F : NF) (t : Σ A : Frame, Copies A) := letI := t.2
  ∀ (V : Web t.1) [Lat V] [Blocks V]
    (_height : ∀ {A}, V A → WithTop ℝ)
    (_agree : ∀ {A}, F.Pl → ℝ → V A → V A → Prop), Type 1

abbrev base (S : Stage F.wt) : Σ A : Frame, Copies A := ⟨S.F, inferInstance⟩

def PortTo (d : GraphData F C S σ) (τ : ℝ) (T : Stage F.wt)
    (h : base S = base T) : Type 1 :=
  (h.rec (motive := fun t _ => Sig F t) (Port d τ)) T.X T.h
    (fun v r x y => T.R v (dil r x) = T.R v (dil r y))

lemma via (d : GraphData F C S σ) {T : Stage F.wt}
    (h : base S = base T) (p : PortTo d τ T h) :
    Nonempty (GraphData F C T τ) := by
  cases T with | mk B k H =>
  cases B
  cases h
  unfold PortTo at p
  dsimp only at p
  exact ⟨{
    U := d.U
    large := d.large
    r := d.r
    graph := fun M => p.go (d.graph M)
    fork := fun M N => p.go (d.fork M N)
    graph_ind := fun M => p.ind_go (p.safe1 _) (d.graph_ind M)
    graph_len := fun M => (p.len_go (p.safe1 _) _).trans (d.graph_len M)
    graph_h := fun hM => p.height_go _ _ _ (d.graph_h hM)
    graph_inf := fun M => by
      simpa only [p.inf_go (p.safe1 _), p.sum_go, p.zero, p.anch] using
        congrArg p.go (d.graph_inf M)
    rank := fun M => by
      have e := p.len_go (p.safe1 _) (d.graph M ⊔ (anchor 1 ⊕ᵍ 0))
      rw [p.sup_go (p.safe1 _), p.sum_go, p.anch, p.zero] at e
      rw [e]
      exact d.rank M
    cylinder := fun h => by rw [d.cylinder h, p.act, p.ten, p.zero]
    swap := fun h => by rw [d.swap h, p.act, shear, p.mix_go, p.sum_go, p.anch, p.zero]
    depth := fun hv ht hm => by
      simpa only [p.sum_go, p.anch, p.zero] using
        p.red (p.safe1 _) _ _ _ _ (d.depth hv ht hm)
    fork_ind := fun M N => p.ind_go (p.safe2 _) (d.fork_ind M N)
    fork_len := fun M N => (p.len_go (p.safe2 _) _).trans (d.fork_len M N)
    fork_h := fun h k => p.height_go _ _ _ (d.fork_h h k)
    fork_graph := fun M N => by rw [← p.sum_go]; exact p.mono (p.safe2 _) (d.fork_graph M N)
    fork_diag := fun M N => by
      simpa only [p.act, p.sum_go, shear, p.mix_go, p.anch, p.zero] using
        p.mono (p.safe2 _) (d.fork_diag M N)
    fork_mul := fun h => by
      simpa only [p.act, p.sum_go, p.anch] using p.mono (p.safe2 _) (d.fork_mul h)
    fork_add := fun h => by
      simpa only [p.mix_go, p.sum_go, p.anch] using p.mono (p.safe2 _) (d.fork_add h)
  }⟩

open Dup in
lemma dup [Rich S.F] (h : HasGraphs F C S) : HasGraphs F C (stage S) := by
  intro σ hσ
  obtain ⟨d⟩ := h σ hσ
  exact via d rfl {
    Safe := fun _ => True
    reg := fun _ => trivial
    pair := fun _ => trivial
    go := (inject S.X).map
    zero := (inject S.X).zero _
    anch := inject_law.anchor _
    act := (inject S.X).act
    ten := (inject S.X).ten
    stk := inject_stack
    mix_go := inject_mix
    inf_go := fun _ => inject_law.inf
    sup_go := fun _ => inject_law.sup
    dist_go := fun _ => (inject S.X).dist
    height_go := fun x _ _ hx => (height_inject S x).trans_le hx
    red := fun _ v t x y hxy => by
      rw [← Emb.dil, ← Emb.dil, R_inject, R_inject, hxy]
  }

open Rescale Scaled in
lemma scale [RescaleAPI.{1}] (h : HasGraphs F C S) (c : ℝ) :
    HasGraphs F C (S.scaled c) := by
  intro τ hτ
  have hc := factor_pos c
  obtain ⟨d⟩ := h (τ / factor c) (div_pos hτ hc)
  exact via d rfl {
    Safe := fun _ => True
    reg := fun _ => trivial
    pair := fun _ => trivial
    go := (inlay S.X c).map
    zero := (inlay S.X c).zero _
    anch := (inlay_law c).anchor _
    act := (inlay S.X c).act
    ten := (inlay S.X c).ten
    stk := inlay_stack c
    mix_go := inlay_mix c
    inf_go := fun _ => (inlay_law c).inf
    sup_go := fun _ => (inlay_law c).sup
    dist_go := fun _ => (inlay S.X c).dist
    height_go := fun x b k hx => by
      refine (height_inlay c S x).trans_le ((WT.mul_le hc.le hx).trans_eq ?_)
      rw [← WithTop.coe_mul, ← mul_div_assoc, ← mul_assoc, mul_div_cancel₀ _ hc.ne']
    red := fun _ v t x y hxy => by
      rcases le_total (τ*t) 0 with h|h
      · rw [dil_nonpos h, dil_nonpos h]
      have e : (τ*t) * (factor c)⁻¹ = (τ / factor c) * t := by ring
      refine Rescale.ext ?_
      rw [val_R, val_R, Scaled.val_dil, Scaled.val_dil, val_inlay, val_inlay,
        dil_dil h (inv_pos.mpr hc).le, dil_dil h (inv_pos.mpr hc).le, e, hxy]
  }

set_option backward.isDefEq.respectTransparency false in
lemma rebase [TransverseAPI.{1}] [ResetAPI] (f : Focus S) (ht : S.Trimmed)
    (d : GraphData F C S σ) (h : ∀ i, f.d (d.r.reg i) = 0) :
    Nonempty (GraphData F C (f.stage ht) σ) :=
  via d rfl {
    Safe := fun A => f.d A = 0
    reg := h
    pair := fun hA => by rw [pairReg, ← f.ten, f.copy, hA, Web.ten_zero]
    go := f.gx.project
    zero := f.gx.project_zero
    anch := f.project_anchor ..
    act := f.gx.project_act
    ten := f.gx.project_ten
    stk := f.gx.project_stack
    mix_go := f.gx.project_mix
    inf_go := f.project_inf_zero
    sup_go := f.project_sup_zero
    dist_go := f.dist_project_zero
    height_go := fun x _ _ hx => (f.h_project ht x).trans hx
    red := fun hA v t x y hxy => by
      change f.R v _ = f.R v _
      rw [← f.project_dil, ← f.project_dil, f.R_project_zero hA ht,
        f.R_project_zero hA ht, hxy]
  }

lemma pin_gate {A : S.pinned.F} (g : A ⟶ᵍ A) : (sndGate g).1 = sndGate g.1 := by
  show S.F.ctrl _ _ = S.F.ctrl _ _
  exact congrArg (S.F.ctrl _) (funext (by rintro (_|_) <;> rfl))

def pinRegs (r : Regs S.F) : Regs S.pinned.F where
  reg i := ⟨r.reg i, 0, center_zero, S.h_zero⟩
  merge e := ⟨r.merge e, by
    change _ ▷ᵍ (0 ⊗ᵍ 0) = 0
    rw [Web.ten_zero, Web.act_zero]⟩
  unit := ⟨r.unit, Web.act_zero ..⟩
  merge_assoc e f g h := Subtype.ext (r.merge_assoc e f g h)
  merge_unit i := Subtype.ext (r.merge_unit i)

def pin (d : GraphData F C S σ) : GraphData F C S.pinned σ where
  U := d.U
  large := d.large
  r := pinRegs d.r
  graph := d.graph
  fork := d.fork
  graph_ind := d.graph_ind
  graph_len := d.graph_len
  graph_h := d.graph_h
  graph_inf := d.graph_inf
  rank := d.rank
  cylinder := d.cylinder
  swap {i j k e e' M} h := by
    change d.graph M = (sndGate ((pinRegs d.r).swapGate e e')).1 ▷ᵍ shear (anchor 1) 0
    rw [pin_gate]
    exact d.swap h
  depth := d.depth
  fork_ind := d.fork_ind
  fork_len := d.fork_len
  fork_h := d.fork_h
  fork_graph := d.fork_graph
  fork_diag := d.fork_diag
  fork_mul := d.fork_mul
  fork_add := d.fork_add

lemma growth_mono {j} {M : Sq F j} {a b} (h : Growth M a) (hab : a ≤ b) :
    Growth M b :=
  ⟨h.1.trans hab, fun _ hε => (h.2 _ hε).mono fun _ h' f x y =>
    (h' f x y).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by gcongr) (by positivity)))⟩

open Subweb

lemma trim_le {A : S.F} {x y : S.trim.X A} (h : x.val ≤ y.val) : x ≤ y := h

lemma trim_len {A : S.F} (x : S.trim.X A) : len x = len x.val := rfl

lemma trim_R {A : S.F} (v) (x : S.trim.X A) : S.trim.R v x = S.R v x.val := rfl

def trim (d : GraphData F C S σ) : GraphData F C S.trim σ where
  U := d.U
  large := d.large
  r := d.r
  graph M := ⟨d.graph M, by
    obtain ⟨b,hb⟩ := M.growth
    exact S.mem_trimSet (ne_top_of_le_ne_top WithTop.coe_ne_top (d.graph_h hb))⟩
  fork M N := ⟨d.fork M N, by
    obtain ⟨a,ha⟩ := M.growth
    obtain ⟨b,hb⟩ := N.growth
    exact S.mem_trimSet (ne_top_of_le_ne_top WithTop.coe_ne_top
      (d.fork_h (growth_mono ha (le_max_left a b)) (growth_mono hb (le_max_right a b))))⟩
  graph_ind := d.graph_ind
  graph_len := d.graph_len
  graph_h := d.graph_h
  graph_inf M := by
    apply Region.ext
    rw [val_inf, val_pairStack]
    exact d.graph_inf M
  rank M := by
    rw [trim_len, val_sup, val_pairStack]
    exact d.rank M
  cylinder h := Region.ext (d.cylinder h)
  swap h := by
    apply Region.ext
    erw [val_act, shear, val_mix, val_pairStack]
    exact d.swap h
  depth {M v t} hv ht hm := by
    rw [trim_R, trim_R, val_dil, val_dil, val_pairStack]
    exact d.depth hv ht hm
  fork_ind := d.fork_ind
  fork_len := d.fork_len
  fork_h := d.fork_h
  fork_graph M N := by
    apply trim_le
    rw [val_pairStack]
    exact d.fork_graph M N
  fork_diag M N := by
    apply trim_le
    rw [val_pairStack, shear, val_mix, val_pairStack]
    exact d.fork_diag M N
  fork_mul h := by
    apply trim_le
    rw [val_pairStack]
    exact d.fork_mul h
  fork_add h := by
    apply trim_le
    rw [val_pairStack]
    exact d.fork_add h

section Ultralimit

open Ultra Filter
open scoped Topology

variable {ι : Type 1} {U : Ultrafilter ι} {T : ι → Frame} {j k l : ℕ}

def limitRegs (U : Ultrafilter ι) (r : ∀ i, Regs (T i)) : Regs (frame U T) where
  reg j i := (r i).reg j
  merge e := total U fun i => (r i).merge e
  unit := total U fun i => (r i).unit
  merge_assoc e f g h := by
    rw [id_total, id_total, assoc_total, par_total, par_total,
      seq_total, seq_total, seq_total]
    exact total_eq.mpr (.of_forall fun i => (r i).merge_assoc e f g h)
  merge_unit j := by
    rw [id_total, unitor_total, par_total, seq_total]
    exact total_eq.mpr (.of_forall fun i => (r i).merge_unit j)

section Gates
variable [∀ i, Copies (T i)]

lemma transpose_total (A : frame U T) :
    transposeGate A = total U fun i => transposeGate (A i) := by
  rw [transposeGate, assoc_total, inv_total, swap_total, id_total,
    par_total, seq_total, seq_total]
  rfl

lemma snd_total {A : frame U T} (g : ∀ i, A i ⟶ᵍ A i) :
    sndGate (total U g) = total U fun i => sndGate (g i) := by
  let h (b : Bool) (i) : A i ⟶ᵍ A i := (fun | false => (T i).id _ | true => g i) b
  refine Eq.trans ?_ (ctrl_total .two h)
  refine congrArg ((frame U T).ctrl _) (funext ?_)
  rintro (_|_)
  · exact id_total _
  · rfl

lemma cyl_total (r : ∀ i, Regs (T i)) (e : j + k = l) :
    (limitRegs U r).cylGate e = total U fun i => (r i).cylGate e := by
  rw [Regs.cylGate]
  simp only [limitRegs]
  rw [assoc_total, id_total, par_total, seq_total]
  rfl

lemma snd_swap_total (r : ∀ i, Regs (T i)) (e : j + k = l) (e' : k + j = l) :
    sndGate ((limitRegs U r).swapGate e e') =
      total U fun i => sndGate ((r i).swapGate e e') := by
  rw [Regs.swapGate]
  simp only [limitRegs]
  rw [inv_total, swap_total, seq_total, seq_total]
  exact snd_total _

end Gates

variable [ResetAPI] [Free U] {s : ι → Stage F.wt}

section Ops
variable {A B : (stage U s).F}

/-- Convergence, with limit in the generic (tight) part. -/
structure L (x : ∀ i, (s i).X (A i)) (a : (stage U s).X A) : Prop where
  lim : Lim x a.val

namespace L

variable {x y : ∀ i, (s i).X (A i)} {a b : (stage U s).X A}

lemma eq (hx : L x a) (hy : L y b) (h : ∀ i, x i = y i) : a = b :=
  Region.ext (hx.lim.eq hy.lim h)

lemma le (hx : L x a) (hy : L y b) (h : ∀ i, x i ≤ y i) : a ≤ b :=
  hx.lim.le' hy.lim h

lemma len (hx : L x a) : Tendsto (fun i => len (x i)) U (𝓝 (len a)) :=
  hx.lim.len

lemma zero : L (fun _ => 0) (0 : (stage U s).X A) := ⟨lim_zero⟩

lemma one : L (fun _ => anchor 1) (anchor 1 : (stage U s).X A) :=
  ⟨lim_anchor tendsto_const_nhds⟩

lemma inf (hx : L x a) (hy : L y b) : L (fun i => x i ⊓ y i) (a ⊓ b) :=
  ⟨hx.lim.inf hy.lim⟩

lemma sup (hx : L x a) (hy : L y b) : L (fun i => x i ⊔ y i) (a ⊔ b) :=
  ⟨hx.lim.sup hy.lim⟩

lemma act (hx : L x a) (g : ∀ i, A i ⟶ᵍ B i) {h : A ⟶ᵍ B} (eh : h = total U g) :
    L (fun i => g i ▷ᵍ x i) (h ▷ᵍ a) := by
  rw [eh]
  exact ⟨hx.lim.gact _⟩

lemma ten (hx : L x a) {z : ∀ i, (s i).X (B i)} {c : (stage U s).X B} (hz : L z c) :
    L (fun i => x i ⊗ᵍ z i) (a ⊗ᵍ c) :=
  ⟨hx.lim.gten hz.lim⟩

lemma sum (hx : L x a) (hy : L y b) : L (fun i => x i ⊕ᵍ y i) (a ⊕ᵍ b) := by
  constructor
  apply lim_stack
  rintro (_|_)
  · exact hx.lim
  · exact hy.lim

lemma sh {z : ∀ i, (s i).X (pairReg (A i))} {c : (stage U s).X (pairReg A)} (hz : L z c) :
    L (fun i => mix .two Slots.boolShear (z i)) (mix .two Slots.boolShear c) :=
  ⟨hz.lim.gmix ..⟩

lemma R (hx : L x a) (v t) :
    Lim (fun i => (s i).R v (dil t (x i))) ((stage U s).R v (dil t a)) :=
  lim_R_dil hx.lim v t

lemma ind (hx : L x a) (h : ∀ i, IsInd (x i)) : IsInd a :=
  ⟨zero.le hx (fun i => (h i).1), hx.le one (fun i => (h i).2.1),
    unique_real (hx.lim.size.pow 2) hx.len fun i => (h i).2.2⟩

lemma exists_of_ind (h : ∀ i, IsInd (x i)) : ∃ a, L x a := by
  let V := web U fun i => (s i).X
  have hl : Lim (fun _ => 0) (0 : V A) := lim_zero
  have hu : Lim (fun _ => anchor 1) (anchor 1 : V A) := lim_anchor tendsto_const_nhds
  have hb : Near U x 0 :=
    Near.of_le_lim hu (hl.dist hu) (.of_forall fun i => dist_mono_right (h i).1 (h i).2.1)
  let a : V A := point U 0 x
  have ha : Lim x a := hb.lim_point
  have hl' : anchor 0 ≤ a := by rw [anchor_zero]; exact hl.le' ha fun i => (h i).1
  have hu' : a ≤ anchor 1 := ha.le' hu fun i => (h i).2.1
  exact ⟨⟨a, Capped.tight ⟨0, 1, hl', hu'⟩⟩, ⟨ha⟩⟩

end L
end Ops

omit [ResetAPI] [Free U] in
lemma tendsto_rank {u : ι → Ultrafilter ℕ+} {x : ℕ+ → ℝ} {a : ι → ℝ} {b : ℝ}
    (hx : ∀ i, Tendsto x (u i) (𝓝 (a i))) (ha : Tendsto a U (𝓝 b)) :
    Tendsto x (U.bind u) (𝓝 b) := by
  intro t ht
  change ∀ᶠ i in U, x ⁻¹' t ∈ u i
  filter_upwards [ha.eventually (eventually_eventually_nhds.mpr ht)] with i hi
  exact hx i hi

lemma ultraData {cs : ι → Set F.Pl} (hC : ∀ v ∈ C, ∀ᶠ i in U, v ∈ cs i)
    (d : ∀ i, GraphData F (cs i) (s i) σ) :
    Nonempty (GraphData F C (stage U s) σ) := by
  let r : Regs (stage U s).F := limitRegs U fun i => (d i).r
  choose g hg using fun {j} (M : Sq F j) =>
    L.exists_of_ind (A := pairReg (r.reg j)) (fun i => (d i).graph_ind M)
  choose f hf using fun {j} (M N : Sq F j) =>
    L.exists_of_ind (A := pairReg (pairReg (r.reg j))) (fun i => (d i).fork_ind M N)
  exact ⟨{
    U := U.bind fun i => (d i).U
    large := by
      intro t ht
      change ∀ᶠ i in U, t ∈ (d i).U
      exact .of_forall fun i => (d i).large ht
    r := r
    graph := g
    fork := f
    graph_ind := fun M => (hg M).ind fun i => (d i).graph_ind M
    graph_len := fun M => unique_real (hg M).len tendsto_const_nhds fun i => (d i).graph_len M
    graph_h := fun h => stage_le (hg _).lim (.of_forall fun i => (d i).graph_h h)
    graph_inf := fun M =>
      ((hg M).inf (L.zero.sum L.one)).eq L.zero fun i => (d i).graph_inf M
    rank := fun M =>
      tendsto_rank (fun i => (d i).rank M)
        ((((hg M).sup (L.one.sum L.zero)).len.const_mul 2).sub_const 1)
    cylinder := fun h =>
      (hg _).eq (((hg _).ten L.zero).act _ (cyl_total ..)) fun i => (d i).cylinder h
    swap := fun h =>
      (hg _).eq ((L.one.sum L.zero).sh.act _ (snd_swap_total ..)) fun i => (d i).swap h
    depth := fun hv ht hm =>
      ((hg _).R ..).eq_of_ae ((L.one.sum L.zero).R ..)
        ((hC _ hv).mono fun i hi => (d i).depth hi ht hm)
    fork_ind := fun M N => (hf M N).ind fun i => (d i).fork_ind M N
    fork_len := fun M N =>
      unique_real (hf M N).len tendsto_const_nhds fun i => (d i).fork_len M N
    fork_h := fun h k => stage_le (hf ..).lim (.of_forall fun i => (d i).fork_h h k)
    fork_graph := fun M N => (hf M N).le ((hg M).sum (hg N)) fun i => (d i).fork_graph M N
    fork_diag := fun M N =>
      ((hf M N).act _ (transpose_total _)).le ((L.one.sum L.zero).sh.sum L.one)
        fun i => (d i).fork_diag M N
    fork_mul := fun h =>
      ((hf ..).act _ (transpose_total _)).le (L.one.sum (hg _)) fun i => (d i).fork_mul h
    fork_add := fun h =>
      (hf ..).sh.le (L.one.sum (hg _)) fun i => (d i).fork_add h
  }⟩

lemma ultra {cs : ι → Set F.Pl}
    (h : ∀ i, HasGraphs F (cs i) (s i)) (hC : ∀ v ∈ C, ∀ᶠ i in U, v ∈ cs i) :
    HasGraphs F C (Ultra.stage U s) :=
  fun σ hσ => ultraData hC fun i => (h i σ hσ).some

end Ultralimit

public theorem stableAPI : GraphsAPI where
  stable _ _ := {
    trim := fun h σ hσ => ⟨trim (h σ hσ).some⟩
    scale := fun h _ => scale h _
    dup := dup
    rebase := fun h ht σ hσ => rebase _ ht.pinned (pin (h σ hσ).some) fun _ => rfl
    ultra := fun _ _ _ h => ultra h fun _ hv => .of_forall fun _ => hv
  }
  ultra _ := ultra

end
end OAI.NumberTheory.BSD.C02.Graphs
