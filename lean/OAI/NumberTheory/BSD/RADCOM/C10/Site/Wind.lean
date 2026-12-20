module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Model
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.OfSky
public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Recover

/-!
# Pair volume asymptotics

The net is supplied as a centering background `wind n`.
Compute three limits by absorbing this background.
All numerical quantities are normalized in preparation
for reverse differential comparison and tightness.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle

open C09 Filter Topology

variable (a : ℕ)

def code : Leaves a ↪ ℕ :=
  (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding

def wind (n : ℕ) : Edges (Leaves a) Packet :=
  Edges.recover (code a) (net a) n

theorem wind_zero (n : ℕ) {i j : Leaves a}
    (h : wish i.1 j.1 = 0) : wind a n i j = 0 := by
  apply Edges.recover_of_zero
  rw [← (net a).star_apply i j]
  by_cases e : i = j
  · rw [e, net_diag, star_zero]
  · rw [net_offdiag a e, h, star_zero]

variable {a}

theorem wind_center (ha : 0 < a) :
    Centering a atTop (code a) (wind a) 0 (net a) := by
  have h : widths a (net a) = 0 := by
    funext i
    rw [widths, HMat.diagonal, net_diag]; exact mul_zero _
  have t := Edges.centering_recover ha (code a).injective (net a)
  rw [h] at t
  exact t

theorem wind_center' (ha : 0 < a) :
    Centering a atTop (Sum.elim (code a) 0) (fun n => (wind a n).block 0 0)
      0 ((net a).aug 0 0) := by
  have t : Centering a (atTop : Filter ℕ) 0 0 0 (0 : HMat Unit) := by
    rw [← wdiag_zero a]
    exact Centering.zero_edges tendsto_const_nhds
  have h : Sum.elim (0 : Leaves a → ℝ) (0 : Unit → ℝ) = 0 := by
    funext i
    cases i <;> rfl
  simpa only [Pi.zero_apply, h, HMat.aug, HMat.scalar_zero] using! (wind_center ha).block_zero t

section repeatVol

variable {G : QGroup} (S : Sky G a) [S.MatrixLaw]

private theorem center_copy {d : HMat Axes} (hd : d.PosDef) :
    S.center 0 (d.select (Prod.fst : Leaves a → Axes)) =
      copies a * d.det ^ a := by
  let m : HMat (Axes ⊕ Empty) := d.block 0 0
  have h := S.center_repeat 0 m (Prod.fst : Leaves a → Axes) (by simp)
  rw [S.spreadVol_all_spread, HMat.ul_block, hd.detP_eq] at h
  have r := S.center_reindex 0 (d.select Prod.fst)
    (Equiv.sumEmpty (Leaves a) Empty)
  have e : (d.select Prod.fst).select (Equiv.sumEmpty (Leaves a) Empty) =
      m.select (Sum.map Prod.fst id) := by
    apply HMat.ext_apply
    rintro (i|_) (j|_)
    · simp [m]
    all_goals contradiction
  rw [← r, e]
  simpa [copies] using h

private theorem center_border (ha : 0 < a) {T : Mat} (hT : T.PosDef) (x : QCol Bool) :
    S.center 0 (bordered a T x + (net a).aug 0 0) = 0 := by
  have h := S.center_repeat 0 ((priorD T).aug (rim T x) (last a T x))
    (Prod.fst : Leaves a → Axes) (by simp)
  have z : S.center 0 (0 : HMat Unit) = 0 :=
    S.center_eq_zero _ (i := ()) (by simp)
  rw [HMat.aug, Sky.spreadVol_block, schur_last ha hT, z, mul_zero, mul_zero] at h
  rw [bordered_net]
  simpa [HMat.aug] using h

end repeatVol

variable (s : Kit)

/-- At installed pins. -/
def volStart (n : ℕ) : ℝ :=
  s.indVol (wind s.a n) (installed s.a) / scale s.a

/-- Before pins. -/
def volCap (n : ℕ) (S : Mat) : ℝ :=
  S.det ^ s.a * s.indVol (wind s.a n) (early s.a S) / scale s.a

/-- Also a shortened query. -/
def volErr (n : ℕ) (S : Mat) (x : QCol Bool) : ℝ :=
  S.det ^ s.a *
    s.indVol ((wind s.a n).block 0 0) (bordered s.a S x) / scale s.a

variable [s.OfSky]

theorem tendsto_start : Tendsto (volStart s) atTop (𝓝 1) := by
  obtain ⟨_, Sky, _, h⟩ := Kit.OfSky.sky (s := s)
  unfold volStart; simp only [h.indVol_eq]
  have t := Sky.tendsto_center_add 0 (wind_center s.pos)
    (tendsto_const_nhds (x := installed s.a))
  rw [installed_net, center_copy Sky D_pd] at t
  simpa only [zero_add, show copies s.a * D.det ^ s.a = scale s.a from rfl,
    div_self (scale_pos _).ne'] using t.div_const (scale s.a)

variable {α : Type} {l : Filter α} {n : α → ℕ} {T : α → Mat} {S : Mat}

omit [s.OfSky] in
private theorem tendsto_early (hS : S.PosDef) (hT : Tendsto T l (𝓝 S)) :
    Tendsto (fun i => early s.a (T i)) l (𝓝 (early s.a S)) := by
  have hc : Continuous fun T => installed s.a + HMat.pull T (mask s.a) := by fun_prop
  exact (hc.tendsto _).comp (hS.continuousAt_inv.tendsto.comp hT)

theorem tendsto_cap (hn : Tendsto n l atTop)
    (hS : S.PosDef) (hT : Tendsto T l (𝓝 S)) :
    Tendsto (fun i => volCap s (n i) (T i)) l (𝓝 (goal s.a S)) := by
  obtain ⟨_, Sky, _, h⟩ := Kit.OfSky.sky (s := s)
  simp only [volCap, h.indVol_eq]
  have hC := (wind_center s.pos).comp hn
  have t := Sky.tendsto_center_add 0 hC (tendsto_early s hS hT)
  rw [early_net, center_copy _ (priorD_pd hS)] at t
  have e : S.det ^ s.a * (copies s.a * (priorD S).det ^ s.a) / scale s.a = goal s.a S := by
    rw [div_eq_iff (scale_pos _).ne', mul_left_comm, ← mul_pow, priorD_det hS, mul_pow,
      ← mul_assoc]
    exact mul_comm _ _
  rw [← e]
  simpa using ((((HMat.continuous_det.tendsto _).comp hT).pow s.a).mul t).div_const (scale s.a)

theorem tendsto_err (hn : Tendsto n l atTop)
    (hS : S.PosDef) (hT : Tendsto T l (𝓝 S))
    {x : α → QCol Bool} {x₀} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => volErr s (n i) (T i) (x i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => bordered s.a (T i) (x i)) l
      (𝓝 (bordered s.a S x₀)) := by
    have hc : Continuous fun p : HMat (Leaves s.a) × Mat × Mat × QCol Bool =>
      p.1.aug ((mask s.a).adj * p.2.1.mat * p.2.2.2)
        (p.2.1.quad p.2.2.2 - ((s.a : ℝ) • p.2.2.1).quad p.2.2.2 / s.a) := by
      unfold HMat.aug; fun_prop
    have z := (hc.tendsto _).comp ((tendsto_early s hS hT).prodMk_nhds
      ((hS.continuousAt_inv.tendsto.comp hT).prodMk_nhds
        (((add_offset_pd hS).continuousAt_inv.tendsto.comp
          (hT.add tendsto_const_nhds)).prodMk_nhds hx)))
    simpa only [bordered, last, drift, Function.comp_def] using z
  obtain ⟨_, Sky, _, h⟩ := Kit.OfSky.sky (s := s)
  simp only [volErr, h.indVol_eq]
  have hC := (wind_center' s.pos).comp hn
  have t := Sky.tendsto_center_add 0 hC ht
  rw [center_border _ s.pos hS] at t
  simpa using ((((HMat.continuous_det.tendsto _).comp hT).pow s.a).mul t).div_const
    (scale s.a)

theorem goal_cont (a : ℕ) : Continuous (goal a) := by unfold goal; fun_prop

theorem pocket {X : Type} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {p : α → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ z in l ×ˢ 𝓝 x, p z.1 z.2) :
    ∀ᶠ i in l, ∀ x ∈ K, p i x := by
  refine hK.induction_on (p := fun U => ∀ᶠ i in l, ∀ x ∈ U, p i x)
    (by simp) (fun _ _ e hu => hu.mono fun i hi x hx => hi x (e hx))
    (fun _ _ hu hv => (hu.and hv).mono fun i hi x hx =>
      hx.elim (hi.1 x) (hi.2 x)) ?_
  intro x hx
  obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.mp (h x hx)
  exact ⟨v, mem_nhdsWithin_of_mem_nhds hv,
    mem_of_superset hu fun i hi x hx => huv (show (i, x) ∈ _ from ⟨hi,hx⟩)⟩

variable {K : Set Mat} {δ : ℝ}

theorem eventually_cap (hK : IsCompact K) (h : ∀ S ∈ K, S.PosDef) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ S ∈ K, volCap s n S ≤ (1 + δ) * goal s.a S := by
  apply pocket hK
  intro S hS
  refine Eventually.mono ?_ fun z hz => le_of_lt hz
  exact (tendsto_cap s tendsto_fst (h S hS) tendsto_snd).eventually_lt
    ((((goal_cont s.a).tendsto _).comp tendsto_snd).const_mul _)
    (by rw [add_mul, one_mul]; exact lt_add_of_pos_right _ (mul_pos hδ (goal_pos (h S hS) _)))

theorem eventually_err (hK : IsCompact K) (h : ∀ S ∈ K, S.PosDef) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ S ∈ K, ∀ x : QCol Bool, ‖x‖ = 1 →
      volErr s n S x ≤ δ * goal s.a S := by
  have z : ∀ᶠ n in atTop, ∀ p ∈ K ×ˢ Metric.sphere 0 1,
      volErr s n p.1 p.2 < δ * goal s.a p.1 := by
    apply pocket (hK.prod (isCompact_sphere ..))
    intro p hp
    have t : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 p) (𝓝 p) := tendsto_snd
    have t₁ := (continuous_fst.tendsto _).comp t
    have t₂ := (continuous_snd.tendsto _).comp t
    exact (tendsto_err s tendsto_fst (h p.1 hp.1) t₁ t₂).eventually_lt
      ((((goal_cont s.a).tendsto _).comp t₁).const_mul δ)
      (mul_pos hδ (goal_pos (h p.1 hp.1) _))
  exact z.mono fun n hn S hS x hx => (hn (S,x) ⟨hS, by simpa using hx⟩).le

end OAI.NumberTheory.BSD.RADCOM.C10.Isle
