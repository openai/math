module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.ApiLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.FiniteChange

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Changes of variables compatible with staggered grids

For g carrying one product of dyadic meshes onto another,
we can always take band sequences growing on the two sides
on which g acts by label isomorphisms.

We act on localized points by a Cauchy-sequence argument:
after moving a large view, peel everything outside a fixed
large band (using the preserved quantitative tails).
On that fixed restriction the convergence follows from
exact compatibility with the finite cuts, including their
carry by section independence for caps.

By density the resulting isometry extends to the pad.
It is characterized by views *wherever* g carries the grids
at both endpoints. We deduce the functoriality properties,
for now with composition restricted to the case of matching
intermediate meshes.
-/

open EquivLike _root_.Matrix Matrix CAT _root_.Filter Filter Topology Labels

namespace World.Pad

variable {S : World} {I : Span}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g g' : Matrix α α ℝ} {h : Matrix β β ℝ}

section

variable {b c : ℕ → α → Band} {x : S.Pad I α}

omit [DecidableEq α] in
private lemma limit_of_cuts (Y : ∀ n, S.Sky (Labels (c n))) (hc : Tendsto c atTop atTop)
    (hy : ∀ n, (Y n).BoundedBy I)
    {K : ℝ} (hr : ∀ n, (Y n).Cool I.lo K 0 ∧ (Y n).Warm I.hi K 0)
    (hl : ∀ m, Tendsto (fun n => (Y n).restrict (c m)) atTop (𝓝 (Y m))) :
    ∃ y : S.Pad I α, y.Rated Y := by
  let f n := Ambient.insertBand I (Y n)
  have : ∃ v, Tendsto f atTop (𝓝 v) ∧ Tendsto f atTop (𝓝 v) := by
    apply exists_common_target
    intro ε hε
    let e (n : ℕ) := 8 * decay (decay.total K) (n - 0) * √(Nat.card α)
    have he : Tendsto e atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (((tendsto_decay_offset (decay.total K) 0).const_mul 8).mul_const
        (√(Nat.card α)))
    obtain ⟨r,hr'⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
    filter_upwards [tendsto_atTop.mp hc (window α r)] with m hm
    filter_upwards [tendsto_atTop.mp hc (c m), Metric.tendsto_nhds.mp (hl m) _ (half_pos hε)]
      with n hn h
    unfold f
    rw [← add_halves ε]
    refine (dist_triangle _ (Ambient.insertBand I ((Y n).restrict (c m))) _).trans
      (add_le_add ?_ ?_)
    · rw [← Ambient.insertBand_expand hn I ((Y n).restrict (c m)), Ambient.dist_insertBand]
      exact (Sky.peel_window (a:=0) (hy n) (by simpa using (hr n).1) (hr n).2
        (Nat.cast_nonneg _) hm hn).1.trans (le_of_lt hr')
    · simpa using h.le
  obtain ⟨v,hv,_⟩ := this
  obtain ⟨y,_,H⟩ := rated_exists ⟨hc,hv⟩ (.of_forall hy) (.of_forall hr)
  exact ⟨y,H⟩

private def Match (g : Matrix α α ℝ) (x y : S.Pad I α) : Prop :=
  ∀ {b c} (p : FitsBands g b c),
    y.view c = (x.view b).perm (toEquiv p.map)

private lemma exists_match (p : ∀ n, FitsBands g (b n) (c n))
    (hb : Tendsto b atTop atTop) (hc : Tendsto c atTop atTop)
    (hx : x.Local) : ∃ y, Match g x y := by
  let Y n := (x.view (b n)).perm (toEquiv (p n).map)
  have hy n : (Y n).BoundedBy I := Sky.caps_fit_impl _ (x.caps_view _)
  have hl {d e} (q : FitsBands g d e) :
      Tendsto (fun n => (Y n).restrict e) atTop (𝓝 ((x.view d).perm (toEquiv q.map))) := by
    refine (((Sky.isometry_perm _).continuous.tendsto _).comp
      ((x.approx_view hb).toConv.restrict_lim d)).congr' ?_
    filter_upwards [tendsto_atTop.mp hb d,tendsto_atTop.mp hc e] with n h h'
    exact (Sky.restrict_fit h h' (p n) q ⟨_,_,x.caps_view _⟩).symm
  obtain ⟨K,hK,hK'⟩ := hx
  obtain ⟨B,H⟩ := eventually_bound_both g (p 0).det
  obtain ⟨hg,hg'⟩ := H.self_of_nhds
  obtain ⟨L,F⟩ := Sky.fit_rate_impl α B K
  obtain ⟨y,hy⟩ := limit_of_cuts (K:=L) Y hc hy (fun n =>
    let t := F (p n) hg hg' (t:=0) (x.caps_view _)
    ⟨t.1 (hK _),t.2 (hK' _)⟩) (fun n => hl (p n))
  exact ⟨y, fun {_ e} q => tendsto_nhds_unique (hy.toConv.restrict_lim e) (hl q)⟩

omit [DecidableEq α] in
lemma lim_view_dist (hb : Tendsto b atTop atTop) (x y : S.Pad I α) :
    Tendsto (fun n => dist (x.view (b n)) (y.view (b n))) atTop (𝓝 (dist x y)) :=
  (x.approx_view hb).toConv.dist_lim (y.approx_view hb).toConv

omit [DecidableEq α] in
lemma view_ext_wide (hb : Tendsto b atTop atTop) {x y : S.Pad I α}
    (h : ∀ n, x.view (b n) = y.view (b n)) : x = y :=
  ext ((x.approx_view hb).toConv.eq (y.approx_view hb).toConv h)

end

private lemma match_dist (hg : StaggerIso g) {x y x' y' : S.Pad I α}
    (h : Match g x y) (h' : Match g x' y') : dist y y' = dist x x' := by
  obtain ⟨r,s,p⟩ := hg
  refine tendsto_nhds_unique_of_eventuallyEq (lim_view_dist (tendsto_stagger s) y y')
    (lim_view_dist (tendsto_stagger r) x x') (.of_forall fun n => ?_)
  beta_reduce
  rw [h (p.stagger n),h' (p.stagger n),Sky.dist_perm]

lemma view_exactGrid {b c} (p : FitsBands g b c) (x : S.Pad I α) :
    (x.exactGrid g).view c = (x.view b).perm (toEquiv p.map) := by
  have hg := p.staggerIso
  obtain ⟨r,s,a⟩ := hg
  have hd : Dense {x : S.Pad I α | ∃ y, Match g x y} :=
    dense_local.mono fun _ => exists_match (fun n => a.stagger n)
      (tendsto_stagger r) (tendsto_stagger s)
  obtain ⟨f,hf,hm⟩ := extend_isometry (Match g) hd (match_dist p.staggerIso)
  have : ∃ f : S.Pad I α → S.Pad I α, ∀ {b c} (p : FitsBands g b c) x,
      (f x).view c = (x.view b).perm (toEquiv p.map) := by
    refine ⟨f, ?_⟩
    intro b c q
    refine congrFun (Continuous.ext_on hd ((continuous_view c).comp hf.continuous)
      ((Sky.isometry_perm _).continuous.comp (continuous_view b)) ?_)
    rintro z ⟨w,hw⟩
    simp only [hm hw]
    exact hw q
  exact Classical.epsilon_spec this p x

lemma isometry_exactGrid (hg : StaggerIso g) :
    Isometry (exactGrid (S:=S) (I:=I) g) :=
  Isometry.of_dist_eq (fun x y => match_dist hg (fun p => view_exactGrid p x)
    (fun p => view_exactGrid p y))

lemma conv_exactGrid {b c : ℕ → α → Band} (hc : Tendsto c atTop atTop)
    (p : ∀ n, FitsBands g (b n) (c n)) {x : S.Pad I α} {X : ∀ n, S.Sky (Labels (b n))}
    (hx : x.val.Conv X) :
    (x.exactGrid g).val.Conv (fun n => (X n).perm (toEquiv (p n).map)) := by
  refine ⟨hc, ((x.exactGrid g).approx_view hc).tends.congr_dist ?_⟩
  rw [← dist_self x.val]
  refine ((x.approx_view hx.wide).toConv.dist_lim hx).congr fun n => ?_
  rw [Ambient.dist_insertBand, view_exactGrid (p n), Sky.dist_perm]

omit [DecidableEq α] in
open RS in
private lemma solve_conv {b : ℕ → α → Band}
    {R : Type} [MetricSpace R] [Surface R] [GoodMetric R] [CompactSpace R] [ConnectedSpace R]
    {ι : Type} [Finite ι] [Nonempty ι] (H : Config R ι)
    {x : ι → S.Pad I α} {X : ι → ∀ n, S.Sky (Labels (b n))}
    (hx : ∀ i, (x i).val.Conv (X i)) (z : R) :
    (W.solve H x z).val.Conv (fun n => W.solve H (fun i => X i n) z) := by
  rw [preserves_val.map_solve]
  exact Ambient.Conv.solve H hx z

lemma preserves_exactGrid (hg : StaggerIso g) :
    W.Preserves (exactGrid (S:=S) (I:=I) g) := by
  apply W.Preserves.of_solve (isometry_exactGrid hg).continuous
  intro _ _ _ _ _ _ _ _ _ H x z
  obtain ⟨r,s,a⟩ := hg
  have p n := a.stagger n
  have hs := tendsto_stagger s
  have X i := ((x i).approx_view (tendsto_stagger r)).toConv
  apply ext
  exact (conv_exactGrid hs p (solve_conv H X z)).eq
    (solve_conv H (fun i => conv_exactGrid hs p (X i)) z)
    (fun n => (Sky.preserves_perm _).map_solve ..)

lemma perm_exactGrid (e : α ≃ α) (x : S.Pad I α) :
    x.exactGrid ((1 : Matrix α α ℝ).submatrix id e) = x.perm e := by
  refine view_ext fun b => ?_
  rw [view_exactGrid (FitsBands.perm e b), Sky.perm_fit, view_perm]

lemma one_exactGrid (x : S.Pad I α) : x.exactGrid 1 = x := by
  simpa using perm_exactGrid (Equiv.refl α) x

lemma mul_exactGrid {r s t} (p : GridIso g s t) (q : GridIso g' r s)
    (x : S.Pad I α) :
    x.exactGrid (g*g') = (x.exactGrid g').exactGrid g := by
  refine view_ext_wide (tendsto_stagger t) fun n => ?_
  have a := p.stagger n
  have b := q.stagger n
  rw [view_exactGrid (a.mul b), view_exactGrid a, view_exactGrid b, a.mul_map b]
  exact Sky.perm_trans (toEquiv b.map) (toEquiv a.map) _

lemma surjective_exactGrid (hg : StaggerIso g) :
    Function.Surjective (exactGrid (S:=S) (I:=I) g) := by
  obtain ⟨_,_,p⟩ := hg
  intro x
  refine ⟨x.exactGrid g⁻¹, ?_⟩
  rw [← mul_exactGrid p p.inv, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det), one_exactGrid]

omit [Fintype β] [DecidableEq β] in
private lemma reindex_bands (e : α ≃ β) (hg : StaggerIso g) :
    ∃ r s : β → ℤ, GridIso g (r ∘ e) (s ∘ e) := by
  obtain ⟨r,s,p⟩ := hg
  exact ⟨r ∘ e.symm,s ∘ e.symm, by simpa [Function.comp_assoc]⟩

lemma reindex_exactGrid (e : α ≃ β) (hg : StaggerIso g) (x : S.Pad I α) :
    (x.perm e).exactGrid (reindex e e g) = (x.exactGrid g).perm e := by
  obtain ⟨r,s,p⟩ := reindex_bands e hg
  refine view_ext_wide (tendsto_stagger s) fun n => ?_
  have a : FitsBands g (stagger r n ∘ e) (stagger s n ∘ e) := p.stagger n
  rw [view_exactGrid (a.reindex e), view_perm, Sky.reindex_fit, view_perm, view_exactGrid a]

private lemma block_bands (hg : StaggerIso g) (hh : StaggerIso h) :
    ∃ b c : ℕ → α ⊕ β → Band, Tendsto b atTop atTop ∧ Tendsto c atTop atTop ∧
      (∀ n, FitsBands g (b n ∘ Sum.inl) (c n ∘ Sum.inl)) ∧
      (∀ n, FitsBands h (b n ∘ Sum.inr) (c n ∘ Sum.inr)) := by
  obtain ⟨r,s,p⟩ := hg
  obtain ⟨u,v,q⟩ := hh
  exact ⟨_,_,tendsto_sum (tendsto_stagger r) (tendsto_stagger u),
    tendsto_sum (tendsto_stagger s) (tendsto_stagger v),
    fun n => p.stagger n, fun n => q.stagger n⟩

lemma tensor_exactGrid (hg : StaggerIso g) (hh : StaggerIso h)
    (x : S.Pad I α) (y : S.Pad I β) :
    (x.ten y).exactGrid (blockSum g h) = (x.exactGrid g).ten (y.exactGrid h) := by
  obtain ⟨b,c,_,hc,p,q⟩ := block_bands hg hh
  refine view_ext_wide hc fun n => ?_
  rw [view_exactGrid ((p n).block (q n)), view_ten, view_ten,
    view_exactGrid (p n), view_exactGrid (q n)]
  exact Sky.pair_fit (p n) (q n) ..

lemma grade_exactGrid (hg : StaggerIso g) (hh : StaggerIso h)
    (z : S.Pad I (α ⊕ β)) :
    (z.exactGrid (blockSum g h)).head = z.head.exactGrid g ∧
    (z.exactGrid (blockSum g h)).tail = z.tail.exactGrid h := by
  obtain ⟨b,c,hb,hc,p,q⟩ := block_bands hg hh
  have hz := (z.approx_view hb).toConv
  have ha := conv_exactGrid hc (fun n => (p n).block (q n)) hz
  have e n := Sky.grade_block_fit (p n) (q n) (z.view (b n))
  constructor
  · exact ext (ha.head.eq
      (conv_exactGrid (x:=z.head) (Labels.tendsto_comp hc _) p hz.head) (fun n => (e n).1))
  · exact ext (ha.tail.eq
      (conv_exactGrid (x:=z.tail) (Labels.tendsto_comp hc _) q hz.tail) (fun n => (e n).2))

lemma shear_exactGrid {f : Matrix β α ℝ} {r} (p : GridIso (shearMatrix f) r r)
    (z : S.Pad I (α ⊕ β)) :
    (z.exactGrid (shearMatrix f)).head = z.head ∧
    (z.exactGrid (shearMatrix f)).tail = z.tail := by
  have hz := (z.approx_view (tendsto_stagger r)).toConv
  have ha := conv_exactGrid (tendsto_stagger r) (fun n => p.stagger n) hz
  have e n := Sky.grade_shear_fit (p.stagger n) ⟨_,_,z.caps_view _⟩
  exact ⟨ext (ha.head.eq hz.head fun n => (e n).1),
    ext (ha.tail.eq hz.tail fun n => (e n).2)⟩

omit [DecidableEq α] in
def TailMap (K K' : ℝ) (f : S.Pad I α → S.Pad I α) : Prop :=
  ∀ {x t}, (x.Cool K t → (f x).Cool K' t) ∧ (x.Warm K t → (f x).Warm K' t)

lemma rate_exactGrid (α : Type) [Fintype α] [DecidableEq α] (B K : ℝ) :
    ∃ K', ∀ {g : Matrix α α ℝ}, StaggerIso g → EntryBound g B → EntryBound g⁻¹ B →
      ∀ {S : World} {I : Span}, TailMap K K' (exactGrid (S:=S) (I:=I) g) := by
  obtain ⟨K',F⟩ := Sky.fit_rate_impl α B K
  refine ⟨K',?_⟩
  rintro g ⟨r,s,p⟩ b b' S I x t
  have h := (x.exactGrid g).approx_view (tendsto_stagger s)
  have H n := F (p.stagger n) b b' (t:=t) (x.caps_view _)
  constructor
  · exact fun hc => h.cool (.of_forall fun n => by rw [view_exactGrid (p.stagger n)]; exact (H n).1 (hc _))
  · exact fun hw => h.warm (.of_forall fun n => by rw [view_exactGrid (p.stagger n)]; exact (H n).2 (hw _))

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
