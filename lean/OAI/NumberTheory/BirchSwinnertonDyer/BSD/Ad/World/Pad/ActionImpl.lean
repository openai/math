module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Reflection

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-!
# Grading equivariance and quantitative properties

On staggered-grid changes these follow from exact implementation.
The grading property for the block diagonal extends by density of
words in the balanced case, then by doubling in general.

Equi-bounded changes uniformize the estimates on tails: use the
reflect formula in terms of shears, passing to limits for shears.

For length, we now have continuity of changes on localized points.
After the balanced case, doubling with independent arguments shows
that the length change is independent of point. That character is
determined by its balanced values and by doubling the mesh.
-/

open EquivLike _root_.Matrix Matrix CAT _root_.Filter Filter Topology Labels

namespace World.Pad

variable {S : World} {I : Span}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {g g' : Matrix α α ℝ} {h : Matrix β β ℝ}

private def DiagonalOK (S : World) (I : Span) (g : Matrix α α ℝ) (h : Matrix β β ℝ) : Prop :=
  ∀ z : S.Pad I (α ⊕ β), (z.act (blockSum g h)).head = z.head.act g ∧
    (z.act (blockSum g h)).tail = z.tail.act h

namespace DiagonalOK

private lemma mul {h' : Matrix β β ℝ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (hg' : g'.det ≠ 0) (hh' : h'.det ≠ 0)
    (p : DiagonalOK S I g h) (q : DiagonalOK S I g' h') : DiagonalOK S I (g*g') (h*h') := by
  intro z
  rw [← blockSum_mul, act_mul_impl (bd_det hg hh) (bd_det hg' hh'),
    act_mul_impl hg hg', act_mul_impl hh hh', ← (q z).1, ← (q z).2]
  exact p _

private lemma stagger (hg : StaggerIso g) (hh : StaggerIso h) : DiagonalOK S I g h := by
  intro z
  rw [action_exact (hg.block hh), action_exact hg, action_exact hh]
  exact grade_exactGrid hg hh z

private lemma word (hg : GridWord g) (hh : GridWord h) : DiagonalOK S I g h := by
  have a : DiagonalOK S I g (1 : Matrix β β ℝ) := by
    induction hg with
    | of p => exact stagger p.staggerIso .one
    | mul a b x y => simpa using mul a.det (by simp) b.det (by simp) x y
  have b : DiagonalOK S I (1 : Matrix α α ℝ) h := by
    induction hh with
    | of p => exact stagger .one p.staggerIso
    | mul a b x y => simpa using mul (by simp) a.det (by simp) b.det x y
  simpa using mul hg.det (by simp) (by simp) hh.det a b

private lemma balanced (hg : |g.det| = 1) (hh : |h.det| = 1) : DiagonalOK S I g h := by
  obtain ⟨p,hp,pt⟩ := GridWord.approx hg
  obtain ⟨q,hq,qt⟩ := GridWord.approx hh
  have a := det_ne_of_abs_one hg
  have b := det_ne_of_abs_one hh
  intro z
  have t := tends_action (pt.blockSum qt) (bd_det a b) (tendsto_const_nhds (x:=z))
  have e n := word (hp n) (hq n) z
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (tends_head t)
    (tends_action pt a tendsto_const_nhds) (.of_forall fun n => (e n).1),
    tendsto_nhds_unique_of_eventuallyEq (tends_tail t)
      (tends_action qt b tendsto_const_nhds) (.of_forall fun n => (e n).2)⟩

private lemma all (hg : g.det ≠ 0) (hh : h.det ≠ 0) : DiagonalOK S I g h := by
  intro z
  have a : g⁻¹.det ≠ 0 := by simp [hg]
  have b : h⁻¹.det ≠ 0 := by simp [hh]
  have e := balanced (balanced_det hg) (balanced_det hh)
    ((z.ten z).perm (Equiv.sumSumSumComm ..))
  rw [← blockSum_shuffle, act_reindex_impl,
    act_blockSum_impl (bd_det hg hh) (bd_det a b),
    head_shuffle, head_shuffle, tail_shuffle, tail_shuffle,
    act_blockSum_impl hg a, act_blockSum_impl hh b, ten_eq_ten, ten_eq_ten] at e
  exact ⟨e.1.1,e.2.1⟩

end DiagonalOK

private lemma grade_shear (f : Matrix β α ℝ) (z : S.Pad I (α ⊕ β)) :
    (z.act (shearMatrix f)).head = z.head ∧ (z.act (shearMatrix f)).tail = z.tail := by
  obtain ⟨p,hp,pt⟩ := DyMat.approx f
  have c : Continuous (shearMatrix (α:=α) (β:=β) (K:=ℝ)) :=
    continuous_const.matrix_fromBlocks continuous_const continuous_id' continuous_const
  have t : Tendsto (fun n => z.act (shearMatrix (p n))) atTop (𝓝 (z.act (shearMatrix f))) :=
    tends_action ((c.tendsto _).comp pt) (by simp) tendsto_const_nhds
  have e (n) : (z.act (shearMatrix (p n))).head = z.head ∧
      (z.act (shearMatrix (p n))).tail = z.tail := by
    rw [action_exact (hp n).shear]
    obtain ⟨k,H⟩ := ((hp n).send 0).exists
    exact shear_exactGrid (r:=Sum.elim 0 (fun _ => k)) (.shear H) z
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (tends_head t) tendsto_const_nhds
    (.of_forall fun n => (e n).1),
    tendsto_nhds_unique_of_eventuallyEq (tends_tail t) tendsto_const_nhds
      (.of_forall fun n => (e n).2)⟩

lemma grade_act_impl : g.det ≠ 0 → h.det ≠ 0 →
    ∀ (f : Matrix β α ℝ) (z : S.Pad I (α ⊕ β)),
    (z.act (fromBlocks g 0 f h)).head = z.head.act g ∧
    (z.act (fromBlocks g 0 f h)).tail = z.tail.act h := by
  intro hg hh f z
  rw [lower_factor _ _ _ hg, act_mul_impl (by simp) (bd_det hg hh),
    (grade_shear _ _).1, (grade_shear _ _).2]
  exact DiagonalOK.all hg hh z

lemma act_rate_impl : ∀ (α : Type) [Fintype α] [DecidableEq α] (B K : ℝ),
    ∃ K', ∀ {g : Matrix α α ℝ}, (∀ i j, |g i j| ≤ B) → (∀ i j, |g⁻¹ i j| ≤ B) →
    ∀ {S : World} {I : Span} {x : S.Pad I α} {t},
    (x.Cool K t → (x.act g).Cool K' t) ∧
    (x.Warm K t → (x.act g).Warm K' t) := by
  intro α _ _ B K
  obtain ⟨L,F⟩ := rate_upper α α B K
  obtain ⟨L',G⟩ := rate_lower α α B L
  obtain ⟨L'',H⟩ := rate_upper α α B L'
  obtain ⟨R,D⟩ := grade_rate α α L''
  refine ⟨max R K,?_⟩
  intro g b b' S I x t
  by_cases hg : g.det = 0
  · rw [act_singular hg]
    exact ⟨fun h => h.mono (le_max_right ..) le_rfl, fun h => h.mono (le_max_right ..) le_rfl⟩
  rw [act_eq_reflect hg]
  have n := EntryBound.neg b'
  exact ⟨fun h => (D.1 ((H b).1 ((G n).1 ((F b).1 (h.ten h))))).1.mono (le_max_left ..) le_rfl,
    fun h => (D.2 ((H b).2 ((G n).2 ((F b).2 (h.ten h))))).1.mono (le_max_left ..) le_rfl⟩

private lemma shift_stagger (S : World) (k : ℤ) :
    StaggerIso ((2:ℝ)^k • (1 : Matrix α α ℝ)) := by
  obtain ⟨_,p,_⟩ := Sky.shift_fit S (window α 0) k
  exact p.staggerIso

private lemma shift_rate (k : ℤ) {x : S.Pad I α} {K t : ℝ} :
    (x.Cool K t → (x.act ((2:ℝ)^k • 1)).Cool K (t+k)) ∧
    (x.Warm K t → (x.act ((2:ℝ)^k • 1)).Warm K (t+k)) := by
  constructor <;> intro h c <;> obtain ⟨b,p,H⟩ := Sky.shift_fit S c k
  · change ((x.act ((2:ℝ)^k • 1)).view c).Cool ..
    rw [view_act_impl p]
    exact H.1 (h b)
  · change ((x.act ((2:ℝ)^k • 1)).view c).Warm ..
    rw [view_act_impl p]
    exact H.2 (h b)

lemma act_scalar_rate_impl : ∀ (α : Type) [Fintype α] [DecidableEq α] (K : ℝ),
    ∃ K', ∀ (s : ℝ) {S : World} {I : Span} {x : S.Pad I α} {t},
    (x.Cool K t → (x.act (Real.exp s • 1)).Cool K' (t + s / Real.log 2)) ∧
    (x.Warm K t → (x.act (Real.exp s • 1)).Warm K' (t + s / Real.log 2)) := by
  intro α _ _ K
  obtain ⟨L,F⟩ := act_rate_impl α 2 K
  refine ⟨decay.pull 1 1 L,?_⟩
  intro s S I x t
  obtain ⟨k,g,h,e,hg,b,b'⟩ := factor_scalar (α:=α) s
  rw [e, act_mul_impl (shift_stagger S k).det hg]
  have := abs_le.mp h
  exact ⟨fun hc => ((shift_rate k).1 ((F b b').1 hc)).retarget _ (by linarith),
    fun hw => ((shift_rate k).2 ((F b b').2 hw)).retarget _ (by linarith)⟩

section

variable {x : S.Pad I α}

private lemma local_length (hx : x.Local) (hg : g.det ≠ 0) :
    (x.act g).Local ∧ ContinuousAt (fun a => (x.act a).len) g := by
  obtain ⟨K,hc,hw⟩ := hx
  obtain ⟨B,H⟩ := eventually_bound_both g hg
  obtain ⟨L,F⟩ := act_rate_impl α B K
  let s := {z : S.Pad I α | z.Cool L 0 ∧ z.Warm L 0}
  have r : ∀ᶠ a in 𝓝 g, x.act a ∈ s := H.mono fun _ h =>
    ⟨(F h.1 h.2).1 hc,(F h.1 h.2).2 hw⟩
  have t : Tendsto (fun a => x.act a) (𝓝 g) (𝓝[s] (x.act g)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tends_action tendsto_id hg tendsto_const_nhds,r⟩
  exact ⟨⟨L,r.self_of_nhds⟩,((continuousOn_len L 0 0) _ r.self_of_nhds).tendsto.comp t⟩

private lemma len_stagger (hx : x.Local) (hg : StaggerIso g) :
    (x.act g).len = x.len - I.width * Real.log |g.det| := by
  have hy := (local_length hx hg.det).1
  obtain ⟨r,s,p⟩ := hg
  refine tendsto_nhds_unique_of_eventuallyEq (hy.rated_view (tendsto_stagger s)).len_lim
    ((hx.rated_view (tendsto_stagger r)).len_lim.sub_const _) (.of_forall fun n => ?_)
  beta_reduce
  rw [view_act_impl (p.stagger n), Sky.netLen_fit]

private lemma length_balanced (hg : |g.det| = 1) :
    ∀ x : S.Pad I α, x.Local → (x.act g).len = x.len := by
  refine GridWord.extend (fun a => ∀ y : S.Pad I α, y.Local → (y.act a).len = y.len) ?_ ?_ ?_ hg
  · intro a da w hw _ h y hy
    exact tendsto_nhds_unique_of_eventuallyEq
      ((local_length hy (det_ne_of_abs_one da)).2.tendsto.comp hw)
      tendsto_const_nhds (.of_forall fun n => h n y hy)
  · intro a b da db h k y hy
    have d := det_ne_of_abs_one db
    rw [act_mul_impl (det_ne_of_abs_one da) d, h _ (local_length hy d).1, k _ hy]
  · intro a r p y hy
    rw [len_stagger hy p.staggerIso, p.abs_det_eq_one, Real.log_one, mul_zero, sub_zero]

private lemma length_balance (hg : g.det ≠ 0) (hx : x.Local)
    {y : S.Pad I α} (hy : y.Local) :
    (x.act g).len + (y.act g⁻¹).len = x.len + y.len := by
  have d : g⁻¹.det ≠ 0 := by simp [hg]
  rw [← len_ten (local_length hx hg).1 (local_length hy d).1, ← len_ten hx hy,
    ← act_blockSum_impl hg d]
  exact length_balanced (balanced_det hg) _ (hx.ten hy)

end

lemma len_act_impl : ∀ {x : S.Pad I α}, x.Local → ∀ g : Matrix α α ℝ,
    (x.act g).len = x.len - I.width * Real.log |g.det| := by
  intro x hx g
  by_cases hg : g.det = 0
  · simp [act_singular hg, hg]
  apply sub_eq_zero.mp
  let χ (a : Matrix α α ℝ) := (x.act a).len - (x.len - I.width * Real.log |a.det|)
  refine vanish_gl_character χ ?_ ?_ ?_ ?_ g hg
  · intro a ha
    exact (local_length hx ha).2.sub (continuousAt_const.sub (continuousAt_const.mul
      (continuous_id'.matrix_det.abs.continuousAt.log (abs_ne_zero.mpr ha))))
  · intro a b ha hb
    unfold χ
    rw [act_mul_impl ha hb, det_mul, abs_mul,
      Real.log_mul (abs_ne_zero.mpr ha) (abs_ne_zero.mpr hb), mul_add]
    linarith [length_balance ha hx hx, length_balance ha (local_length hx hb).1 hx]
  · intro a ha
    unfold χ
    rw [length_balanced ha x hx, ha, Real.log_one, mul_zero, sub_zero, sub_self]
  · have h : StaggerIso ((2:ℝ) • (1 : Matrix α α ℝ)) := by
      simpa using (shift_stagger (α:=α) S 1)
    exact sub_eq_zero.mpr (len_stagger hx h)

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
