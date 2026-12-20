module

public import OAI.NumberTheory.BSD.C10.Sec.Volumes
import OAI.NumberTheory.BSD.C09.Center.Properties
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open C09 Function Filter Topology

section
variable {α β γ : Type} [Fintype α] [Fintype β]

/-- Volume after restricting the graphs-with-actual-widths along f,
and shortening the designated vertex by t. -/
def restrictVol (N : Numerics) (B : WGraph γ) (w : γ → ℝ)
    [DecidableEq α] (f : α ↪ γ) (j : α) (t : ℝ) : ℝ :=
  N.vol (B.sub f) ((B.sub f).eff (w ∘ f) - Pi.single j t)

theorem restrictVol_nonneg (N : Numerics) [N.Basic] (B : WGraph γ) (w : γ → ℝ)
    [DecidableEq α] (f : α ↪ γ) (j : α) (t : ℝ) :
    0 ≤ restrictVol N B w f j t :=
  N.vol_nonneg ..

theorem restrictVol_eq_zero (N : Numerics) [N.Basic] (B : WGraph γ) (w : γ → ℝ)
    [DecidableEq α] (f : α ↪ γ) (j : α) {t : ℝ}
    (h : (B.sub f).eff (w ∘ f) j ≤ t) :
    restrictVol N B w f j t = 0 :=
  N.vol_eq_zero (i := j) _ (by simpa only [Pi.sub_apply, Pi.single_eq_same, sub_nonpos] using h)

theorem restrict_eff_partition [Fintype γ]
    (B : WGraph γ) (w : γ → ℝ) {f : α ↪ γ} {g : β ↪ γ} (b : Partition f g) (j : α) :
    (B.sub f).eff (w ∘ f) j = B.eff w (f j) + ∑ l, (B (g l) (f j)).mass := by
  rw [Edges.eff_apply, Edges.eff_apply, Edges.mass, Edges.mass, ← b.equiv.sum_comp,
    Fintype.sum_sum_type, ← sub_sub]
  simp

end

namespace Config

variable (c : Cfg)

/-- For a restriction retaining every anchor, shortening by at least
the full exit length at one non-anchor vertex gives zero volume. This
will allow us to prove monicity of full exits. -/
theorem restrictVol_full_any (N : Numerics) [N.Basic] (i : Ind)
    {B : WGraph (c.NodeAll (spanN i))}
    (hB : ∀ y x, B (c.viaAnc y) (c.viaNode x) = c.graph N.a i (c.viaAnc y) (c.viaNode x))
    {α : Type} [Fintype α] [DecidableEq α]
    {f : α ↪ c.NodeAll (spanN i)}
    (hf : ∀ y, c.viaAnc y ∈ Set.range f)
    {j : α} {x : c.Node (spanN i)} (hj : f j = c.viaNode x)
    {t : ℝ} (ht : c.fullWidth N.a x ≤ t) :
    restrictVol N B (c.widthAll N.a i) f j t = 0 := by
  choose g hg using hf
  let e : c.A × Fin (spanN i) ↪ α :=
    ⟨g, fun y z h => c.viaAnc.injective (by rw [← hg, ← hg, h])⟩
  have hsum :
      c.cost N.a i x ≤ (B.sub f).mass j := by
    rw [Edges.mass]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ => WaveSum.mass_nonneg _))
    rw [cost_eq_sum, Finset.sum_map]
    exact Finset.sum_le_sum fun y _ => le_of_eq (by
      rw [Edges.sub_apply, hj, ← hB, ← hg y]
      rfl)
  apply restrictVol_eq_zero
  refine le_trans ?_ ht
  rw [Edges.eff_apply, Function.comp_apply, hj, widthAll_node, Pack.width]
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl hsum)

theorem restrictVol_full (N : Numerics) [N.Basic] (i : Ind)
    {α : Type} [Fintype α] [DecidableEq α]
    {f : α ↪ c.NodeAll (spanN i)}
    (hf : ∀ y, c.viaAnc y ∈ Set.range f)
    {j : α} {x : c.Node (spanN i)} (hj : f j = c.viaNode x)
    {t : ℝ} (ht : c.fullWidth N.a x ≤ t) :
    restrictVol N (c.graph N.a i) (c.widthAll N.a i) f j t = 0 :=
  c.restrictVol_full_any N i (fun _ _ => rfl) hf hj ht

open SpreadExit

/-- A vertex of the exiting auxiliary group j. -/
def clone {n : ℕ} (j : c.aux.ix) : Fin n ↪ c.NodeAll n where
  toFun k := c.viaNode (.inr (j,k))
  inj' := by intro k l h; simpa only [EmbeddingLike.apply_eq_iff_eq,
    Sum.inr.injEq, Prod.mk.injEq, true_and] using h

/-- Remaining vertices at the k-th step (remove clones with index > k).
This indexing matches `QHerm.shorten`. -/
abbrev Rest (j : c.aux.ix) {n : ℕ} (k : Fin n) :=
  c.Vert ⊕ Upto (κ := c.Spd) (.inr j) k

variable (j : c.aux.ix) {n : ℕ} (k : Fin n)

def remVert : c.Rest j k ↪ c.NodeAll n :=
  (Embedding.refl _).sumMap (Embedding.subtype _)

def lastVert : c.Rest j k := .inr (Upto.last _ _)

@[simp] theorem remVert_last :
    c.remVert j k (c.lastVert j k) = c.clone j k := rfl

def peeled : (Set.Ioi k) ↪ c.NodeAll n :=
  (Embedding.subtype _).trans (c.clone j)

theorem peeled_apply (l : Set.Ioi k) :
    c.peeled j k l = c.clone j l := rfl

theorem step_partition : Partition (c.remVert j k) (c.peeled j k) where
  disjoint := by
    rintro (v | ⟨⟨s,m⟩,h⟩) ⟨l,hl⟩ he
    · exact Sum.inl_ne_inr he
    rcases Prod.mk.inj (Sum.inr.inj he) with ⟨rfl,rfl⟩
    exact not_le.mpr hl (h rfl)
  cover := by
    rintro (v | ⟨s,m⟩)
    · exact .inl ⟨.inl v,rfl⟩
    by_cases h : s = .inr j → m ≤ k
    · exact .inl ⟨.inr ⟨(s,m),h⟩,rfl⟩
    · push Not at h
      rcases h with ⟨rfl,hm⟩
      exact .inr ⟨⟨m,hm⟩,rfl⟩

theorem bg_remVert (B : WGraph c.Vert) :
    (B.join 0).sub (c.remVert j k) = B.join 0 := by
  exact Edges.ext (by rintro (_ | _) (_ | _) <;> rfl)

variable {k}

/-- Outgoing waves from an auxiliary vertex have mass tending to zero. -/
theorem mass_clone_tendsto (a : ℕ) (k : Fin (n+1)) (z : c.NodeAll (n+1)) :
    Tendsto (fun w => (c.graph a (n,w) (c.clone j k) z).mass) free (𝓝 0) := by
  change Tendsto (fun w => (c.graph a (n,w) (c.viaNode (.inr (j,k))) z).mass) _ _
  cases z using viaRec with
  | viaAnc y =>
      simp only [graph_node_anc]
      exact c.tendsto_beam_mass a n y.1 (.inr (j,k))
  | viaNode x => cases x <;> simp

theorem eff_remVert_tendsto (N : Numerics) (k : Fin (n+1)) (z : c.Rest j k) :
    Tendsto
      (fun w => ((c.graph N.a (n,w)).sub (c.remVert j k)).eff
        (c.widthAll N.a (n,w) ∘ c.remVert j k) z)
      free
      (𝓝 (N.width ((c.centered N.a n).submatrix (c.remVert j k)) z)) := by
  simp only [restrict_eff_partition _ _ (c.step_partition j k)]
  rw [← add_zero (N.width ..)]
  refine Tendsto.add ((c.centering N n).width (c.remVert j k z)) ?_
  rw [← Finset.sum_const_zero (s := Finset.univ (α := Set.Ioi k))]
  refine tendsto_finsetSum _ fun l _ => ?_
  simp only [peeled_apply]
  exact c.mass_clone_tendsto j N.a l.val (c.remVert j k z)

theorem centering_remVert (N : Numerics) (k : Fin (n+1)) :
    N.Centering free (c.level ∘ c.remVert j k)
      (fun w => (c.rays N.a (n,w)).sub (c.remVert j k))
      (fun w => ((c.graph N.a (n,w)).sub (c.remVert j k)).eff
        (c.widthAll N.a (n,w) ∘ c.remVert j k))
      ((c.centered N.a n).submatrix (c.remVert j k)) :=
  { (c.centering N n).sub _ (c.remVert j k).injective with
    width := c.eff_remVert_tendsto j N k }

theorem restrictVol_step (N : Numerics) [N.CenterLimit] (k : Fin (n+1)) (t : ℝ) :
    Tendsto
      (fun w => restrictVol N (c.graph N.a (n,w)) (c.widthAll N.a (n,w))
        (c.remVert j k) (c.lastVert j k) t)
      free
      (𝓝 (N.V (c.bg.join 0)
        ((c.centered N.a n).submatrix (c.remVert j k) -
          .spike (c.lastVert j k) (t / N.a)))) := by
  rw [← c.bg_remVert j k]
  simp only [restrictVol]
  have h := N.V_tendsto ((c.bg.join 0).sub (c.remVert j k))
    (centering_sub_spike (c.centering_remVert j N k) (c.lastVert j k) t)
  simp only [graph, Edges.sub_add_edges] at h ⊢
  exact h

variable (k)

theorem postFactor_peeled (a : ℕ) (l : Set.Ioi k) :
    c.postFactor a (c.peeled j k l) = 1 := by
  have h : (l.val : ℕ) ≠ 0 := (Nat.zero_le _ |>.trans_lt
    (show (k : ℕ) < (l.val : ℕ) from l.property)).ne'
  change c.postFactor a (.inr (.inr j, l.val)) = _
  rw [postFactor_aux, AuxClone.baseLen_eq_one _ _ h, Real.sqrt_one]

theorem prod_postFactor_remVert (a : ℕ) :
    ∏ z, c.postFactor a (c.remVert j k z) ^ 2 = c.multiplier a := by
  rw [← c.prod_postFactor a (Fin.pos k), ← (c.step_partition j k).equiv.prod_comp
    (fun z => c.postFactor a z ^ 2)]
  symm
  rw [Fintype.prod_sum_type]
  simp only [Partition.equiv_inl, Partition.equiv_inr, postFactor_peeled, one_pow,
    Finset.prod_const_one, mul_one]

theorem V_weight_remVert (N : Numerics) [N.CenterBasic] (E : QHerm (c.Rest j k)) :
    N.V (c.bg.join 0) (E.weight (c.postFactor N.a ∘ c.remVert j k)) =
      c.multiplier N.a * N.V (c.bg.join 0) E := by
  rw [← c.bg_remVert j k]
  rw [N.V_weight ((c.bg.join 0).sub (c.remVert j k)) E (w := c.postFactor N.a ∘ c.remVert j k)
    (fun z => c.postFactor_pos N.a (c.remVert j k z))
    (fun x y => c.postFactor_bg c.bg N.a (c.remVert j k x) (c.remVert j k y))]
  simp only [Function.comp_apply, prod_postFactor_remVert]

private theorem weight_sub_spike {ι : Type} (D : QHerm ι)
    (i : ι) (t : ℝ) (w : ι → ℝ) :
    (D - .spike i t).weight w = D.weight w - .spike i (w i ^ 2 * t) := by
  classical
  refine QHerm.ext (Matrix.ext fun x y => ?_)
  simp only [QHerm.weight_apply, QHerm.sub_m, Matrix.sub_apply, smul_sub, QHerm.spike_apply]
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    rw [← sq, Quaternion.smul_coe]
  next => rw [smul_zero]

theorem shorten_expanded (a : ℕ) (D : QHerm c.Axis) (r : ℝ) :
    (c.expanded a n D).submatrix (c.remVert j k) -
        .spike (c.lastVert j k) (AuxClone.len a (c.auxDiag j) r k / a) =
      ((D.weight c.preFactor).shorten a (.inr j) (r / c.auxDiag j) k).weight
        (c.postFactor a ∘ c.remVert j k) := by
  rw [expanded, QHerm.submatrix_weight]
  let T := ((D.weight c.preFactor).expand a n).submatrix (c.remVert j k)
  change _ =
    (T - .spike (c.lastVert j k) (exitLength a (r / c.auxDiag j) k / a)).weight _
  have hw : c.postFactor a (c.remVert j k (c.lastVert j k)) ^ 2 =
      AuxClone.baseLen a (c.auxDiag j) k :=
    c.postFactor_sq a j k
  rw [weight_sub_spike, Function.comp_apply, hw, ← mul_div_assoc]
  rfl

end Config

namespace Config
variable (c : Cfg) (N : Numerics) (j : c.aux.ix) (r : ℝ)

/-- Step volume bound for a kernel. -/
def slip (i : Ind) (k : Fin (spanN i)) : ℝ :=
  restrictVol N (c.graph N.a i) (c.widthAll N.a i)
    (c.remVert j k) (c.lastVert j k) (AuxClone.len N.a (c.auxDiag j) r k)

/-- Total bound for exiting auxiliary j, sum over the steps. -/
def budget (i : Ind) : ℝ :=
  ∑ k, c.slip N j r i k * ∏ l ∈ Finset.Ioi k, AuxClone.len N.a (c.auxDiag j) r l

variable [N.CenterLimit] [N.CenterBasic]

theorem slip_tendsto {n : ℕ} (k : Fin (n+1)) :
    Tendsto (fun w => c.slip N j r (n,w) k) free
      (𝓝 (c.multiplier N.a * N.V (c.bg.join 0)
        (((c.matFix n).weight c.preFactor).shorten N.a (.inr j) (r / c.auxDiag j) k))) := by
  have h := c.restrictVol_step j N k (AuxClone.len N.a (c.auxDiag j) r k)
  rw [centered, shorten_expanded, V_weight_remVert] at h
  exact h

theorem budget_tendsto (n : ℕ) :
    Tendsto (fun w => c.budget N j r (n,w)) free
      (𝓝 (c.multiplier N.a * N.exitError c.bg
        ((c.matFix n).weight c.preFactor) (.inr j) (r / c.auxDiag j) (n+1))) := by
  simp only [budget, spanN, AuxClone.prod_len_Ioi, Numerics.exitError,
    Finset.mul_sum, ← mul_assoc]
  exact tendsto_finsetSum _ fun k _ => (c.slip_tendsto N j r k).mul tendsto_const_nhds

variable [N.Spread] {r}

/-- The budget is asymptotically bounded by one exit test. -/
theorem budget_asymptotic (hr : 0 < r) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, ∀ s : ℝ, N.exitBound c.bg c.mat (.inr j) r x < s →
      ∀ᶠ i in indFilter, c.budget N j r i < s := by
  obtain ⟨x,hx,he⟩ := N.exitError_asymptotic c.bg (.inr j)
    (c.preFactor_tendsto c.tendsto_matFix)
    (div_pos hr (c.auxDiag_pos _)) tendsto_const_nhds tendsto_spanN
  refine ⟨x,hx,fun s hs => ?_⟩
  rw [← c.multiplier_exitBound] at hs
  let test := N.exitBound c.bg (c.mat.weight c.preFactor) (.inr j) (r / c.auxDiag j) x
  have hm := c.multiplier_pos N.a
  obtain ⟨t,ht,ht'⟩ := exists_between (show test < s / c.multiplier N.a from
    (lt_div_iff₀' hm).mpr hs)
  rw [eventually_indFilter]
  refine (he (t - test) (sub_pos.mpr ht)).mono fun n hn => ?_
  rw [add_sub_cancel _ t] at hn
  exact (c.budget_tendsto N j r n).eventually
    (gt_mem_nhds ((lt_div_iff₀' hm).mp (hn.trans_lt ht')))

theorem le_exitBound (hr : 0 < r) {f : Ind → ℝ} {b : ℝ}
    (hb : Tendsto f indFilter (𝓝 b)) (hf : ∀ i, f i ≤ c.budget N j r i) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, b ≤ N.exitBound c.bg c.mat (.inr j) r x := by
  obtain ⟨x,hx,he⟩ := c.budget_asymptotic N j hr
  refine ⟨x,hx,?_⟩
  by_contra! hn
  obtain ⟨t,h₁,h₂⟩ := exists_between hn
  obtain ⟨i,hi,hi'⟩ := ((hb.eventually (lt_mem_nhds h₂)).and (he t h₁)).exists
  exact lt_asymm hi ((hf i).trans_lt hi')

end Config

end OAI.NumberTheory.BSD.C10
