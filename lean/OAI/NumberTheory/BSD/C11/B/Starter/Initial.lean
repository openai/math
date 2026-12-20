module

public import OAI.NumberTheory.BSD.C11.B.Initial.Probes
public import OAI.NumberTheory.BSD.C11.B.Initial.Seed
public import OAI.NumberTheory.BSD.C11.D.Display.Degree
public import OAI.NumberTheory.BSD.C11.B.Correct
public import OAI.NumberTheory.BSD.C11.A.Slate.Blue
public import OAI.NumberTheory.BSD.C11.E.Grid.Integral
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR Filter D
open scoped Topology

namespace Table

private lemma tendsto_round (x : ℝ) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * x⌋ : ℝ) / n) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ => x - 1 / (n : ℝ)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds (x := x) |>.sub
      (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', mul_comm x]
    exact (Int.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm x]
    exact Int.floor_le _

variable (T : Table) (δ : Bits T.P)

lemma orient_eq_sign (i : T.P) :
    T.orient δ (.inl i) = (Pencil.sign (δ i) : ℝ) := by
  simp [orient, Pencil.sign]

/-- Rationality of first-sided d-probes can be arranged by perturbing
just the frame entries for that side. `J` indexes columns; the denominator
can even be taken common. -/
lemma dense_dprobe (J : Type*) :
    Dense {u : J → T.P → ℝ | ∃ b : ℕ, 0 < b ∧
      ∀ j i, ∃ z : ℤ, (z : ℝ) = b * T.dprobe δ (u j, 0) i} := by
  let c i := T.dscale * T.orient δ (.inl i)
  have hc (i) : c i ≠ 0 := by
    unfold c
    apply mul_ne_zero T.dscale_pos.ne'
    intro h
    simpa [h] using T.orient_sq δ (.inl i)
  intro u
  let v (n : ℕ) (j : J) (i : T.P) := (⌊(n : ℝ) * (c i * u j i)⌋ : ℝ) / n / c i
  have hv : Tendsto v atTop (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_
    simpa only [mul_div_cancel_left₀ _ (hc i)] using (tendsto_round (c i * u j i)).div_const (c i)
  apply mem_closure_of_tendsto hv
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨n, hn, fun j => ?_⟩
  rintro (i|i)
  · refine ⟨⌊(n : ℝ) * (c i * u j i)⌋, ?_⟩
    change _ = n * (c i * v n j i)
    rw [show c i * v n j i = (⌊(n : ℝ) * (c i * u j i)⌋ : ℝ) / n from
      mul_div_cancel₀ _ (hc i)]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  · exact ⟨0, by simp [dprobe_inr]⟩

end Table

/-! ## Pre-pencil data -/

structure Kit (C : Stage) [C.Full] [C.Tensor] where
  tab : Table
  X : C.Obj
  slate : Slate X tab.Ax
  grid : PowGrid X tab.Ax tab.Both tab.Row
  lanes : tab.Row → C.Obj
  split : X ≅ₒ C.pi lanes
  q : QHerm Bool
  debit : ℝ
  n : ℕ

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol]

namespace Kit
variable (k : Kit C)

/-- Torsion grid on the letter. -/
abbrev g : Display k.X k.tab.Both k.tab.Row := k.grid.one

/-- Quaternionic degree on the letter. -/
abbrev h : QDegree k.tab.Ax k.X.Cut := k.slate.base.base

structure Good (σ : C.KLin Kalg) (a : ℝ) (β : Set.Ioc (0 : ℝ) 1) (ε : ℝ) : Prop where
  eps : 0 ≤ ε
  n_pos : 0 < k.n
  loss : k.tab.loss ≤ ε
  amp : a / 40 ≤ Table.amplitude k.q
  debit : 0 ≤ k.debit ∧ k.debit ≤ ε
  blue : k.slate.Blue β
  euler_eq : k.slate.e (.one ..) = k.tab.sched.correct a k.debit k.q
  coherent : k.grid.Coherent
  integral : k.grid.Integral k.slate
  scal : k.g.scal = σ.toScalars
  vol (s) : (k.lanes s).vol = k.tab.sched.wt.weight s
  mask (I) :
    k.split.hom ∘ₒ k.g.proj I = maskHom k.lanes I ∘ₒ k.split.hom
  lane_reg (s) : k.h.reg (k.g.sector {s})
  lane_degree (s) :
    k.h.d (k.g.sector {s}) = k.tab.sched.wt.weight s •
      (k.tab.sched.mu k.q s - k.tab.sched.center k.q)
  htrace_upper {F : k.X.Flt} (hf : Simple F) (hr : ∀ t, k.h.reg (cut F t)) :
    k.tab.htrace k.q k.h F ≤ ε * size F

namespace Good

variable {k} {σ : C.KLin Kalg} {a : ℝ} {β : Set.Ioc (0 : ℝ) 1} {ε : ℝ}
  (hk : k.Good σ a β ε)
include hk

lemma mono {ε' : ℝ} (he : ε ≤ ε') : k.Good σ a β ε' :=
  { hk with
    eps := hk.eps.trans he
    loss := hk.loss.trans he
    debit := ⟨hk.debit.1, hk.debit.2.trans he⟩
    htrace_upper hf hr :=
      (hk.htrace_upper hf hr).trans <| mul_le_mul_of_nonneg_right he (size_nonneg _) }

lemma h_top : k.h.d ⊤ = 0 := hk.blue.top (.one ..) _

lemma split_sector (I : Set k.tab.Row) :
    k.split.cut (k.g.sector I) = (sectors k.lanes).mask I := by
  rw [sectors_mask]
  change k.split.hom.map (k.g.proj I).range = _
  rw [← Hom.range_comp, hk.mask, Hom.range_comp, Iso.range_hom, Hom.map_top]

lemma len_lane (s : k.tab.Row) :
    len (k.g.sector {s}) = k.tab.sched.wt.weight s := by
  rw [← k.split.len_cut, hk.split_sector, Blocks.mask_singleton, len_sectors_block, hk.vol]

open StrongArtin.Marked in
lemma lane_top : k.h.d ⊤ = ∑ s, k.h.d (k.g.sector {s}) := by
  simp_rw [hk.h_top, hk.lane_degree]
  rw [← Law.avg_eq_sum _ (fun s => _ - _) _ (Finset.subset_univ _),
    Law.avg_sub, Law.avg_const, C10.Schedule.center, sub_self]

lemma splits_probe (x : QCol k.tab.Ax) : (k.h.probe x).SplitsBlocks k.g.blocks where
  reg s := by rw [QDegree.reg_probe, Display.blocks_block]; exact hk.lane_reg s
  top := by
    simp only [QDegree.d_probe, hk.lane_top, Display.blocks_block, ← QHerm.inner_rankOne, sum_inner]

lemma vol_X : k.X.vol = 1 := hk.blue.vol

end Good
end Kit

/-! ## One term in an initial sequence -/

structure Initial (C : Stage) [C.Full] [C.Tensor] extends Kit C where
  δ : Bits tab.P
  F : X.Flt

namespace Initial
variable (k : Initial C)

abbrev lines : Lines k.tab.Both k.tab.Row := Pencil.lines k.tab.π k.δ

/-- Scalar degrees for the d-block. -/
abbrev d : (k.tab.Both → ℤ) → Degree k.X.Cut := k.g.degree k.lines

/-- The d-block covariance test, evaluated on a simple flag. -/
def dtrace (F : k.X.Flt) : ℝ :=
  k.tab.dscale ^ 2 * ∑ i, spread (k.d (Pi.single i 1)).d F

structure Good (σ : C.KLin Kalg) (a : ℝ) (β : Set.Ioc (0 : ℝ) 1) (K ε : ℝ) : Prop
    extends k.toKit.Good σ a β ε where
  lines : k.lines.Good
  seed : k.tab.Seed k.q k.h k.split k.F k.n K ε
  dreg (x t) : (k.d x).reg (cut k.F t)
  dtrace_lower : -(ε * √k.n) ≤ k.dtrace k.F

end Initial

/-! ## Series -/

structure InitialSeries (C : ℕ → Stage) [∀ i, (C i).Full] [∀ i, (C i).Tensor] where
  stage (i) : Initial (C i)
  K : ℝ
  err : ℕ → ℝ

variable {M : ℕ → Stage} [∀ i, (M i).Full] [∀ i, (M i).Tensor]
  [∀ i, (M i).TensorFlat] [∀ i, (M i).TensorVol]

structure InitialSeries.Good (S : InitialSeries M)
    (σ : ∀ i, (M i).KLin Kalg) (scale : ℝ) (β : Set.Ioc (0 : ℝ) 1) : Prop where
  a : 1 ≤ scale
  beta : β.val = scale⁻¹
  bound : 1 ≤ S.K
  stage (i) : (S.stage i).Good (σ i) scale β S.K (S.err i)
  tendsto_err : Tendsto S.err atTop (𝓝 0)
  tendsto_n : Tendsto (fun i => (S.stage i).n) atTop atTop

end OAI.NumberTheory.BSD.C11
