module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.GridChange

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
# Real block shears

Dyadic lower shears already act exactly by staggered grids.
The finite small-shear estimate yields continuity at zero on
localized points, hence all Pad. This extends us to real lower
shears. By symmetry, upper as well.

Crucial naturality law with respect to staggered-grid changes:
for dyadic blocks we can align a whole commuting square of lattices.
Then take limits. This implements conjugation by staggered-grid
changes; we don't yet need any general group law.
-/

open EquivLike _root_.Matrix Matrix CAT _root_.Filter Filter Topology Labels

namespace World.Pad

variable {S : World} {I : Span}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g g' : Matrix α α ℝ} {h : Matrix β β ℝ}

section

variable {f k : Matrix β α ℝ}

omit [DecidableEq α] [DecidableEq β] in
private lemma shear_align (hf : DyMat f) (hk : DyMat k) :
    ∃ r : α ⊕ β → ℤ,
      GridMap f (r ∘ Sum.inl) (r ∘ Sum.inr) ∧ GridMap k (r ∘ Sum.inl) (r ∘ Sum.inr) := by
  obtain ⟨m,p,q⟩ := ((hf.send 0).and (hk.send 0)).exists
  exact ⟨Sum.elim 0 (fun _ => m),p,q⟩

private lemma shear_add_exact (hf : DyMat f) (hk : DyMat k) (z : S.Pad I (α ⊕ β)) :
    z.exactGrid (shearMatrix (f+k)) =
      (z.exactGrid (shearMatrix k)).exactGrid (shearMatrix f) := by
  obtain ⟨r,p,q⟩ := shear_align hf hk
  rw [shearMatrix_add, mul_exactGrid (.shear p) (.shear q)]

omit [DecidableEq α] [DecidableEq β] in
private lemma contains_box {P : Matrix β α ℝ → Prop} (hP : ∀ᶠ f in 𝓝 0, P f) :
    ∃ δ, 0 < δ ∧ ∀ f, EntryBound f δ → P f := by
  have : ∀ᶠ f : β → α → ℝ in 𝓝 0, P (of f) := hP
  obtain ⟨δ,pos,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp this
  refine ⟨δ,pos,fun f hf => h (show (fun i j => f i j) ∈ _ from ?_)⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff pos.le]
  intro i
  rw [dist_pi_le_iff pos.le]
  simpa [Real.dist_eq] using hf i

private lemma orbit_small (z : S.Pad I (α ⊕ β)) (hz : z.Local) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ f : Matrix β α ℝ, DyMat f → EntryBound f δ →
      dist z (z.exactGrid (shearMatrix f)) < ε := by
  obtain ⟨K,hc,hw⟩ := hz
  obtain ⟨δ,pos,h⟩ := contains_box (α:=α) (β:=β)
    (Sky.eventually_small_shear (S:=S) (I:=I) K (half_pos hε))
  refine ⟨δ,pos,fun f hf bd => ?_⟩
  obtain ⟨r,p,_⟩ := shear_align hf hf
  refine lt_of_le_of_lt (le_of_tendsto' (lim_view_dist (tendsto_stagger r) _ _) ?_) (half_lt_self hε)
  intro n
  rw [view_exactGrid ((GridIso.shear p).stagger n)]
  exact @h f bd (stagger r n) (p.stagger n) _ (z.caps_view _) (hc _) (hw _)

private lemma lower_spec :
    Continuous (Function.uncurry (lowerGate (S:=S) (I:=I) (α:=α) (β:=β))) ∧
      ∀ {f : Matrix β α ℝ} {r}, GridIso (shearMatrix f) r r →
        lowerGate (S:=S) (I:=I) f = exactGrid (shearMatrix f) := by
  let p (f : Matrix β α ℝ) := exactGrid (S:=S) (I:=I) (shearMatrix f)
  have hi : ∀ {f}, DyMat f → Isometry (p f) := fun hf => isometry_exactGrid hf.shear
  obtain ⟨q,qc,_,qe,_⟩ := exists_extend_dy p hi shear_add_exact
    (uniform_dy_orbit p hi shear_add_exact dense_local orbit_small)
  apply Classical.epsilon_spec (p:=fun w => Continuous (Function.uncurry w) ∧
    ∀ {f : Matrix β α ℝ} {r}, GridIso (shearMatrix f) r r → w f = p f)
  exact ⟨q,qc,fun {f} {_} h => qe f (fun i j => h.fwd.dyMat (.inr i) (.inl j))⟩

lemma lower_dy (hf : DyMat f) : lowerGate (S:=S) (I:=I) f = exactGrid (shearMatrix f) := by
  obtain ⟨r,p,_⟩ := shear_align hf hf
  exact lower_spec.2 (.shear p)

lemma upper_dy (hf : DyMat f) : upperGate (S:=S) (I:=I) f = exactGrid (upperMatrix f) := by
  funext z
  rw [upperGate, lower_dy hf, ← shearMatrix_swap,
    ← reindex_exactGrid _ hf.shear,
    show (z.perm (Equiv.sumComm β α)).perm (Equiv.sumComm α β) = z from perm_symm_perm _ z]

end

section

variable {ι : Type*} {l : Filter ι}

omit [DecidableEq α] [DecidableEq β] in
lemma tends_perm (e : α ≃ β) {x : S.Pad I α} {X : ι → S.Pad I α}
    (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => (X i).perm e) l (𝓝 (x.perm e)) :=
  ((isometry_perm e).continuous.tendsto x).comp hx

omit [DecidableEq α] [DecidableEq β] in
lemma tends_ten {x : S.Pad I α} {X : ι → S.Pad I α}
    {y : S.Pad I β} {Y : ι → S.Pad I β}
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (X i).ten (Y i)) l (𝓝 (x.ten y)) :=
  (preserves_ten.continuous.tendsto _).comp (hx.prodMk_nhds hy)

variable {z : S.Pad I (α ⊕ β)} {Z : ι → S.Pad I (α ⊕ β)}

omit [DecidableEq α] [DecidableEq β] in
lemma tends_head (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (Z i).head) l (𝓝 z.head) :=
  (lipschitz_head.continuous.tendsto _).comp hz

omit [DecidableEq α] [DecidableEq β] in
lemma tends_tail (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (Z i).tail) l (𝓝 z.tail) :=
  (lipschitz_tail.continuous.tendsto _).comp hz

lemma tends_lower {F : ι → Matrix β α ℝ} {f}
    (hf : Tendsto F l (𝓝 f)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (Z i).lowerGate (F i)) l (𝓝 (z.lowerGate f)) :=
  (lower_spec.1.tendsto _).comp (hf.prodMk_nhds hz)

lemma tends_upper {F : ι → Matrix α β ℝ} {f}
    (hf : Tendsto F l (𝓝 f)) (hz : Tendsto Z l (𝓝 z)) :
    Tendsto (fun i => (Z i).upperGate (F i)) l (𝓝 (z.upperGate f)) :=
  tends_perm _ (tends_lower hf (tends_perm _ hz))

end

section Naturality

variable (hg : StaggerIso g) (hh : StaggerIso h)
include hg hh

lemma lower_natural (f : Matrix β α ℝ) (z : S.Pad I (α ⊕ β)) :
    (z.exactGrid (blockSum g h)).lowerGate (h*f) =
    (z.lowerGate (f*g)).exactGrid (blockSum g h) := by
  induction f using Dense.induction DyMat.dense with
  | mem f hf =>
      obtain ⟨_,_,d,p,q⟩ := DyMat.natural hf hg hh
      rw [lower_spec.2 p, lower_spec.2 q, ← mul_exactGrid p d, ← mul_exactGrid d q,
        shearMatrix_natural]
  | isClosed =>
      apply isClosed_eq
      · exact lower_spec.1.comp ((continuous_const.matrix_mul continuous_id').prodMk continuous_const)
      · exact (isometry_exactGrid (hg.block hh)).continuous.comp
          (lower_spec.1.comp ((continuous_id'.matrix_mul continuous_const).prodMk continuous_const))

lemma upper_natural (f : Matrix α β ℝ) (z : S.Pad I (α ⊕ β)) :
    (z.exactGrid (blockSum g h)).upperGate (g*f) =
    (z.upperGate (f*h)).exactGrid (blockSum g h) := by
  rw [upperGate, upperGate, ← reindex_exactGrid _ (hg.block hh),
    blockSum_swap, lower_natural hh hg, ← reindex_exactGrid _ (hh.block hg), blockSum_swap]

end Naturality

section

variable {γ δ : Type} [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]

lemma tensor_lower (f : Matrix β α ℝ) (k : Matrix δ γ ℝ)
    (x : S.Pad I (α ⊕ β)) (y : S.Pad I (γ ⊕ δ)) :
    ((x.ten y).perm (Equiv.sumSumSumComm ..)).lowerGate (blockSum f k) =
    ((x.lowerGate f).ten (y.lowerGate k)).perm (Equiv.sumSumSumComm ..) := by
  obtain ⟨p,hp,pt⟩ := DyMat.approx f
  obtain ⟨q,hq,qt⟩ := DyMat.approx k
  refine tendsto_nhds_unique_of_eventuallyEq
    (tends_lower (pt.blockSum qt) tendsto_const_nhds)
    (tends_perm _ (tends_ten (tends_lower pt tendsto_const_nhds)
      (tends_lower qt tendsto_const_nhds))) (.of_forall fun n => ?_)
  beta_reduce
  rw [lower_dy ((hp n).block (hq n)), lower_dy (hp n), lower_dy (hq n),
    ← shearMatrix_shuffle, reindex_exactGrid _ ((hp n).shear.block (hq n).shear),
    tensor_exactGrid (hp n).shear (hq n).shear]

lemma reindex_lower (e : α ≃ γ) (d : β ≃ δ) (f : Matrix β α ℝ) (x : S.Pad I (α ⊕ β)) :
    (x.perm (e.sumCongr d)).lowerGate (reindex d e f) =
      (x.lowerGate f).perm (e.sumCongr d) := by
  obtain ⟨p,hp,pt⟩ := DyMat.approx f
  have qt : Tendsto (fun n => reindex d e (p n)) atTop (𝓝 (reindex d e f)) :=
    ((continuous_id'.matrix_reindex d e).tendsto _).comp pt
  refine tendsto_nhds_unique_of_eventuallyEq (tends_lower qt tendsto_const_nhds)
    (tends_perm _ (tends_lower pt tendsto_const_nhds)) (.of_forall fun n => ?_)
  beta_reduce
  rw [lower_dy ((hp n).reindex d e), lower_dy (hp n),
    ← reindex_shearMatrix, reindex_exactGrid _ (hp n).shear]

lemma tensor_upper (f : Matrix α β ℝ) (k : Matrix γ δ ℝ)
    (x : S.Pad I (α ⊕ β)) (y : S.Pad I (γ ⊕ δ)) :
    ((x.ten y).perm (Equiv.sumSumSumComm ..)).upperGate (blockSum f k) =
    ((x.upperGate f).ten (y.upperGate k)).perm (Equiv.sumSumSumComm ..) := by
  obtain ⟨p,hp,pt⟩ := DyMat.approx f
  obtain ⟨q,hq,qt⟩ := DyMat.approx k
  refine tendsto_nhds_unique_of_eventuallyEq
    (tends_upper (pt.blockSum qt) tendsto_const_nhds)
    (tends_perm _ (tends_ten (tends_upper pt tendsto_const_nhds)
      (tends_upper qt tendsto_const_nhds))) (.of_forall fun n => ?_)
  beta_reduce
  rw [upper_dy ((hp n).block (hq n)), upper_dy (hp n), upper_dy (hq n),
    ← upperMatrix_shuffle, reindex_exactGrid _ ((hp n).upper.block (hq n).upper),
    tensor_exactGrid (hp n).upper (hq n).upper]

lemma reindex_upper (e : α ≃ γ) (d : β ≃ δ) (f : Matrix α β ℝ) (x : S.Pad I (α ⊕ β)) :
    (x.perm (e.sumCongr d)).upperGate (reindex e d f) =
      (x.upperGate f).perm (e.sumCongr d) := by
  obtain ⟨p,hp,pt⟩ := DyMat.approx f
  have qt : Tendsto (fun n => reindex e d (p n)) atTop (𝓝 (reindex e d f)) :=
    ((continuous_id'.matrix_reindex e d).tendsto _).comp pt
  refine tendsto_nhds_unique_of_eventuallyEq (tends_upper qt tendsto_const_nhds)
    (tends_perm _ (tends_upper pt tendsto_const_nhds)) (.of_forall fun n => ?_)
  beta_reduce
  rw [upper_dy ((hp n).reindex e d), upper_dy (hp n),
    ← reindex_upperMatrix, reindex_exactGrid _ (hp n).upper]

end

lemma rate_lower (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (B K : ℝ) :
    ∃ K', ∀ {f : Matrix β α ℝ}, EntryBound f B →
      ∀ {S : World} {I : Span}, TailMap K K' (lowerGate (S:=S) (I:=I) f) := by
  obtain ⟨K',H⟩ := rate_exactGrid (α ⊕ β) (max 1 (B+1)) K
  refine ⟨K', ?_⟩
  intro f hf S I z t
  obtain ⟨p,hp,pt⟩ := DyMat.approx f
  have h : ∀ᶠ n in atTop, TailMap K K' (lowerGate (S:=S) (I:=I) (p n)) := by
    filter_upwards [pt.eventually hf.eventually] with n hn
    rw [lower_dy (hp n)]
    exact H (hp n).shear hn.shear (by rw [inv_shearMatrix]; exact hn.neg.shear)
  have q := tends_lower pt (tendsto_const_nhds (x:=z))
  exact ⟨fun hc => (cool_stable _ _).closed.mem_of_tendsto q (h.mono fun _ a => a.1 hc),
    fun hw => (warm_stable _ _).closed.mem_of_tendsto q (h.mono fun _ a => a.2 hw)⟩

lemma rate_upper (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (B K : ℝ) :
    ∃ K', ∀ {f : Matrix α β ℝ}, EntryBound f B →
      ∀ {S : World} {I : Span}, TailMap K K' (upperGate (S:=S) (I:=I) f) := by
  obtain ⟨K',H⟩ := rate_lower β α B K
  refine ⟨K',?_⟩
  intro f hf S I z t
  exact ⟨fun hc => ((H hf).1 (hc.perm _)).perm _, fun hw => ((H hf).2 (hw.perm _)).perm _⟩

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
