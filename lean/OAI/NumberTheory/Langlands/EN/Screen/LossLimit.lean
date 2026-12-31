module

public import OAI.NumberTheory.Langlands.EN.Screen.ScreenLimit
public import OAI.NumberTheory.Langlands.ScreenBasic
import OAI.NumberTheory.Langlands.BTProb.Limit.ProbLimitBasic
import OAI.NumberTheory.Langlands.EN.Screen.Keys

/-!
# The view in an ultralimit still has residual distance
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.EN.Screen

noncomputable section

open Filter
open scoped Topology

variable {I : Type} {F : LabelFamily I} {K : LabelKit} {E : LabLens F K}
variable {Gs : (i : I) → Geo (F.K i)} {G : Geo K}
variable {Xs : I → BTProb} {X : BTProb} {D : I → PosReal} {σ : ULScale I}
variable {A : Lab K}

variable (L : GeoUL E σ Gs G) (H : BTProb.Limit F.U D Xs X)
  (s : ∀ i, Screen (Gs i) (E.seq A i) (Xs i))

/-- Candidate limit view. -/
structure Views (f : State G A → X) : Prop where
  scale (i) : σ.D i = D i
  rep {xs} {x : State G A} : L.Rep xs x → H.Rep (fun i => (s i).view (xs i)) (f x)

namespace Views

variable {L H s} {f : State G A → X} (h : Views L H s f)
include h

lemma zero : f 0 = 0 := by
  have v := h.rep (L.zero A)
  simp only [Screen.zero] at v
  exact v.unique H.zero

lemma dist_le (x y) : dist (f x) (f y) ≤ dist x y := by
  obtain ⟨xs, hx⟩ := L.exists_rep x
  obtain ⟨ys, hy⟩ := L.exists_rep y
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  refine ge_of_tendsto (hx.dist hy) ?_
  filter_upwards [(h.rep hx).lt_dist (h.rep hy) hr] with i hi
  rw [h.scale]
  exact hi.le.trans (div_le_div_of_nonneg_right ((s i).dist_le ..) (D i).property.le)

/-- At finite strike, the loss passes continuously even in the
presence of tails carrying a positive portion of the mass. -/
lemma tendsto_tailed {xs ys} {x y : State G A}
    (hx : L.Rep xs x) (hy : L.Rep ys y) {t} (ht : 0 ≤ t) :
    Tendsto (fun i =>
      tailedResidual (s i).view (xs i) (ys i) (t * D i) / D i)
      F.U.f (𝓝 (tailedResidual f x y t)) := by
  have d := hx.dist hy
  simp only [h.scale] at d
  have e := (d.pow 2).sub (H.tendsto_truncated (h.rep hx) (h.rep hy) t ht)
  rw [sub_sub_eq_add_sub, add_sub_right_comm,
    ← tailedResidual_sq _ _ _ _ (h.dist_le x y)] at e
  have k := e.sqrt
  rw [Real.sqrt_sq (tailedResidual_nonneg ..)] at k
  apply k.congr
  intro i
  rw [← Real.sqrt_sq (div_nonneg (tailedResidual_nonneg ..) (D i).property.le)]
  congr 1
  simp only [div_pow, tailedResidual_sq _ _ _ _ ((s i).dist_le ..)]
  ring

lemma residual : HasResidual f := by
  refine ⟨h.dist_le, fun x y z => ?_⟩
  obtain ⟨_, hx⟩ := L.exists_rep x
  obtain ⟨_, hy⟩ := L.exists_rep y
  obtain ⟨_, hz⟩ := L.exists_rep z
  refine le_of_tendsto_of_tendsto
    ((tendsto_tailedResidual f x z).comp (tendsto_id.atTop_add_atTop tendsto_id))
    ((tendsto_tailedResidual f x y).add (tendsto_tailedResidual f y z))
    ((eventually_ge_atTop 0).mono fun t ht => ?_)
  refine le_of_tendsto_of_tendsto'
    (h.tendsto_tailed hx hz (add_nonneg ht ht))
    ((h.tendsto_tailed hx hy ht).add (h.tendsto_tailed hy hz ht)) (fun i => ?_)
  rw [add_mul, ← add_div]
  exact div_le_div_of_nonneg_right ((s i).hasResidual.tailedResidual_triangle ..)
    (D i).property.le

lemma strong {xs} {x : State G A}
    (hx : L.Rep xs x) (ht : dist (f x) 0 = dist x 0) :
    H.Strong (fun i => (s i).view (xs i)) (f x) := by
  refine ⟨h.rep hx, (h.rep hx).tendsto_dist H.zero ?_⟩
  rw [ht]
  intro r hr
  filter_upwards [(hx.dist (L.zero _)).eventually (gt_mem_nhds hr)] with i hi
  rw [h.scale] at hi
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right ((s i).dist_zero_le _) (D i).property.le) hi

end Views

theorem exists_views (h : ∀ i, σ.D i = D i) : ∃ f, Views L H s f := by
  have lim {xs} {x : State G A} (hx : L.Rep xs x) :
      ∃ p, H.Rep (fun i => (s i).view (xs i)) p := by
    obtain ⟨r, hr⟩ := exists_gt (dist x 0)
    refine H.exists_lim ⟨r, ?_⟩
    filter_upwards [(hx.dist (L.zero _)).eventually (gt_mem_nhds hr)] with i hi
    rw [h] at hi
    exact (div_le_div_of_nonneg_right ((s i).dist_zero_le _) (D i).property.le).trans hi.le
  choose xs hx using fun (x : State G A) => L.exists_rep x
  choose p hp using fun x => lim (hx x)
  refine ⟨p, h, fun {ys x} hy => ?_⟩
  obtain ⟨q, hq⟩ := lim hy
  suffices q = p x by rwa [← this]
  refine hq.eq_of_dist (hp x) ?_
  have t := hy.dist (hx x)
  rw [dist_self] at t
  simp only [h] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun i => div_nonneg dist_nonneg (D i).property.le)
    (fun i => div_le_div_of_nonneg_right ((s i).dist_le ..) (D i).property.le)

theorem exists_screen (h : ∀ i, σ.D i = D i) :
    ∃ S : Screen G A X, Views L H s S.view := by
  obtain ⟨f, hf⟩ := exists_views L H s h
  exact ⟨⟨f, hf.zero, hf.residual⟩, hf⟩

end

end OAI.NumberTheory.Langlands.EN.Screen

namespace OAI.NumberTheory.Langlands.EN.Screen

open Lab Filter
open scoped Topology

/-! ### Fixed keys limit -/

variable {I : Type} {Gs : I → Geo finiteKit} {G : Geo finiteKit}
variable {Xs : I → BTProb} {X : BTProb} {D : I → PosReal} {σ : ULScale I}
variable {U : UFrame I} {L : GeoUL U.fixedLens σ Gs G} {H : BTProb.Limit U D Xs X}
variable {A : Lab finiteKit} {s : ∀ i, Screen (Gs i) A (Xs i)} {S : Screen G A X}

private lemma key_map (H : BTProb.Limit U D Xs X) (ks : ∀ i, (s i).Keys) (e : Gate A A) :
    ∃ f : X → X, ∀ ⦃xs x⦄, H.Rep xs x →
      H.Rep (fun i => (ks i).act e (xs i)) (f x) := by
  have eq (i) (x) : dist ((ks i).act e x) 0 = dist x 0 := by
    simpa only [Keys.zero] using (ks i).act_dist e x 0
  have lim {xs x} (hx : H.Rep xs x) :
      ∃ y, H.Rep (fun i => (ks i).act e (xs i)) y := by
    apply H.exists_lim
    obtain ⟨c, h⟩ := hx.bounded
    exact ⟨c, by simpa only [eq]⟩
  choose r hr using H.surj
  choose f hf using fun x => lim (hr x)
  refine ⟨f, fun {xs x} hx => ?_⟩
  obtain ⟨y, hy⟩ := lim hx
  suffices y = f x by rwa [← this]
  have q := hx.rdist (hr x)
  rw [rdist_self] at q
  exact hy.eq_of_rdist (hf x) (by simpa only [rdist, Keys.act_gap] using q)

theorem Limit.keys (t : Limit L H s S) (ks : ∀ i, (s i).Keys) :
    ∃ k : S.Keys, Keys.Limit H ks k := by
  choose f hf using key_map H ks
  let k : S.Keys := {
    act := f
    refl x := by
      obtain ⟨_, hx⟩ := H.surj x
      have h := hf (.refl _) hx
      simp only [Keys.refl] at h
      exact h.unique hx
    trans e g x := by
      obtain ⟨_, hx⟩ := H.surj x
      have h := hf (e.trans g) hx
      simp only [Keys.trans] at h
      exact h.unique (hf _ (hf _ hx))
    view e x := by
      obtain ⟨_, hx⟩ := L.exists_rep x
      have h := t.view (hx.push_const e)
      simp only [(ks _).view] at h
      exact h.unique (hf _ (t.view hx))
    zero e := by
      have h := hf e H.zero
      simp only [Keys.zero] at h
      exact h.unique H.zero
    mono e := by
      intro x y h
      obtain ⟨_, hx⟩ := H.surj x
      obtain ⟨_, hy⟩ := H.surj y
      have q := hx.gap hy
      rw [gap_eq_zero.mpr h] at q
      exact gap_eq_zero.mp (tendsto_nhds_unique ((hf e hx).gap (hf e hy))
        (by simpa only [Keys.act_gap]))
    map_shift e x t := by
      obtain ⟨_, hx⟩ := H.surj x
      have h := hf e (hx.shift_mul t)
      simp only [Keys.map_shift] at h
      exact h.unique ((hf e hx).shift_mul t)
    map_rk e x := by
      obtain ⟨_, hx⟩ := H.surj x
      have h := (hf e hx).rank
      simp only [Keys.map_rk] at h
      exact tendsto_nhds_unique h hx.rank
  }
  refine ⟨k, hf, ?_⟩
  intro e xs x hx
  refine ⟨hf e hx.rep, ?_⟩
  have eq (i) (x) : dist ((ks i).act e x) 0 = dist x 0 := by
    simpa only [Keys.zero] using (ks i).act_dist e x 0
  have q : dist (k.act e x) 0 = dist x 0 := by simpa only [Keys.zero] using k.act_dist e x 0
  simpa only [eq, q] using hx.tendsto_dist_zero

end OAI.NumberTheory.Langlands.EN.Screen
