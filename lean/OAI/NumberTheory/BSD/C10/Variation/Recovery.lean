module

public import OAI.NumberTheory.BSD.C10.Variation.Theater

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Var

variable {ι : Type} [Fintype ι] {L M : Type*} [RankLat L] [RankLat M]

/-- Data on one template lattice: reading at zero, effective degree,
distinguished endpoint templates. -/
structure Canvas (M T : Type*) where
  f : T → M
  d : T → ℝ
  K : T
  S : T

variable (a : ℝ) (G : QHerm ι) (m : QHerm ι → ℝ)
    (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    (i : L → M) (Y : QHerm ι) (E : Degree M)

structure Canvas.Good {T : Type*} [Lattice T] (c : Canvas M T) : Prop where
  reg x : E.reg (c.f x)
  inf x y : c.f (x ⊓ y) = c.f x ⊓ c.f y
  sup x y : c.f (x ⊔ y) = c.f x ⊔ c.f y
  upper x : c.d x ≤ E.d (c.f x)
  pair x y : c.d (x ⊓ y) + c.d (x ⊔ y) = c.d x + c.d y
  le : c.K ≤ c.S
  fK : c.f c.K = i ⊥
  fS : c.f c.S = i ⊤
  dK : c.d c.K = E.d (i ⊥)
  dS : c.d c.S = E.d (i ⊤)
  realize (w : Pad L → T) : Monotone w → w ⊥ = c.K → w ⊤ = c.S →
    ∃ s : Surface ι L, s.Good a G m D W i Y E ∧
      (∀ C, i (s.α C) = c.f (w C)) ∧
      (∀ C, effective (s.ρ C) Y = c.d (w C))

variable {J : Type*} {T : J → Type*} [∀ j, Lattice (T j)]

/-- Setup for single-cut recovery: a family of canvases,
with sufficiently late ones approximating any given regular cut. -/
structure Stock (l : Filter J) (c : ∀ j, Canvas M (T j)) : Prop where
  usc : E.RegularUSC
  nonneg : 0 ≤ Y
  crop : E.Crops i (D.scalar Y nonneg) (-⟪G,Y⟫)
  good j : (c j).Good a G m D W i Y E
  ne : NeBot l
  dense u : E.reg u → ∀ ε > 0, ∀ᶠ j in l,
    ∃ x, dist ((c j).f x) u < ε ∧ dist ((c j).d x) (E.d u) < ε

variable {a G m D W i Y E}

/-- Monotone envelope from a finite set. If a relation recovers joins
with a predecessor and is total on the selected labels, we can recover
the selected values simultaneously via the envelope. -/
private theorem envelope {P X : Type*} [PartialOrder P] [BoundedOrder P] [SemilatticeSup X]
    (r : P → X → Prop)
    (hsup : ∀ {c d x y}, c ≤ d → r c x → r d y → r d (x ⊔ y))
    (v : P → X) (hi : ∀ c, v c ≤ v ⊤)
    (s : Finset P) (bot : ⊥ ∈ s) (top : ⊤ ∈ s) (hv : ∀ c ∈ s, r c (v c)) :
    ∃ w, Monotone w ∧ w ⊥ = v ⊥ ∧ w ⊤ = v ⊤ ∧ ∀ c ∈ s, r c (w c) := by
  classical
  let t c := s.filter (· ≤ c)
  have ne c : (t c).Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨bot,bot_le⟩⟩
  let w c := (t c).sup' (ne c) v
  have vle {c} (hc : c ∈ s) : v c ≤ w c :=
    Finset.le_sup' v (show c ∈ t c from Finset.mem_filter.mpr ⟨hc,le_rfl⟩)
  refine ⟨w, ?_, le_antisymm ?_ (vle bot), le_antisymm ?_ (vle top), ?_⟩
  · intro c d h
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hx,hxc⟩ := Finset.mem_filter.mp hx
    exact Finset.le_sup' v (show x ∈ t d from Finset.mem_filter.mpr ⟨hx,hxc.trans h⟩)
  · exact Finset.sup'_le _ _ fun _ hx => le_of_eq
      (congrArg v (le_bot_iff.mp (Finset.mem_filter.mp hx).2))
  · exact Finset.sup'_le _ _ fun _ _ => hi _
  · intro c hc
    have p : ∀ x, r c x → r c (w c ⊔ x) := by
      refine Finset.sup'_induction _ _ (p := fun y => ∀ x, r c x → r c (y ⊔ x)) ?_ ?_
      · intro _ h₁ _ h₂ _ hx
        rw [sup_assoc]
        exact h₁ _ (h₂ _ hx)
      · intro d hd _ hx
        obtain ⟨hd,hdc⟩ := Finset.mem_filter.mp hd
        exact hsup hdc (hv _ hd) hx
    simpa only [sup_eq_left.mpr (vle hc)] using p _ (hv _ hc)

private theorem split_le {f g : J → ℝ} {u v : ℝ} {l : Filter J}
    (hf : AtMost f l u) (hg : AtMost g l v)
    (hs : Tendsto (fun j => f j + g j) l (𝓝 (u+v))) : Tendsto f l (𝓝 u) := by
  apply hf.tendsto
  simpa using hg.sub hs

namespace Stock

variable {l : Filter J} {c : ∀ j, Canvas M (T j)}
    (h : Stock a G m D W i Y E l c)

private abbrev Seq (T : J → Type*) := ∀ j : ℝ × J, T j.2
private def lim (l : Filter J) := (𝓝[>] (0 : ℝ)).curry l

/-- Sequence here means family indexed by tolerance and canvas. -/
private structure Rec (_h : Stock a G m D W i Y E l c)
    (u : M) (x : Seq T) : Prop where
  reg : E.reg u
  image : Tendsto (fun j => (c j.2).f (x j)) (lim l) (𝓝 u)
  deg : Tendsto (fun j => (c j.2).d (x j)) (lim l) (𝓝 (E.d u))

private theorem recK : h.Rec (i ⊥) (fun j => (c j.2).K) where
  reg := h.crop.reg_bot
  image := tendsto_const_nhds.congr (fun _ => (h.good _).fK.symm)
  deg := tendsto_const_nhds.congr (fun _ => (h.good _).dK.symm)

private theorem recS : h.Rec (i ⊤) (fun j => (c j.2).S) where
  reg := h.crop.reg_top
  image := tendsto_const_nhds.congr (fun _ => (h.good _).fS.symm)
  deg := tendsto_const_nhds.congr (fun _ => (h.good _).dS.symm)

private theorem single (u : M) (ru : E.reg u) :
    ∃ x, h.Rec u x := by
  classical
  let p (j : ℝ × J) (x : T j.2) :=
    dist ((c j.2).f x) u < j.1 ∧ dist ((c j.2).d x) (E.d u) < j.1
  let x : Seq T := fun j => if e : ∃ x, p j x then e.choose else (c j.2).K
  have event : ∀ᶠ j in lim l, ∃ x, p j x :=
    eventually_curry_iff.mpr (eventually_mem_nhdsWithin.mono fun ε hε => h.dense _ ru ε hε)
  have spec : ∀ᶠ j in lim l, p j (x j) := event.mono fun j e => by
    simpa only [x, dite_eq_left e] using e.choose_spec
  have tt : Tendsto Prod.fst (lim l) (𝓝 (0 : ℝ)) :=
    (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds
  refine ⟨x, ru, tendsto_iff_dist_tendsto_zero.mpr ?_, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  · exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (spec.mono fun _ e => e.1.le) tt
  · exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (spec.mono fun _ e => e.2.le) tt

include h in
private theorem upper {u : M} (ru : E.reg u) {x : Seq T}
    (hx : Tendsto (fun j => (c j.2).f (x j)) (lim l) (𝓝 u)) :
    AtMost (fun j => (c j.2).d (x j)) (lim l) (E.d u) := by
  intro r hr
  filter_upwards [hx.eventually (eventually_nhdsWithin_iff.mp (h.usc u ru r hr))]
    with j e
  exact ((h.good _).upper (x j)).trans_lt (e ((h.good _).reg _))

private theorem pair {u v} (le : u ≤ v) {x y} (hx : h.Rec u x) (hy : h.Rec v y) :
    h.Rec u (x ⊓ y) ∧ h.Rec v (x ⊔ y) := by
  have h1 := hx.image.inf_nhds hy.image
  have h2 := hx.image.sup_nhds hy.image
  rw [inf_eq_left.mpr le] at h1
  rw [sup_eq_right.mpr le] at h2
  have h1' : Tendsto (fun j => (c j.2).f ((x ⊓ y) j)) (lim l) (𝓝 u) :=
    h1.congr (fun _ => ((h.good _).inf _ _).symm)
  have h2' : Tendsto (fun j => (c j.2).f ((x ⊔ y) j)) (lim l) (𝓝 v) :=
    h2.congr (fun _ => ((h.good _).sup _ _).symm)
  have k1 := h.upper hx.reg h1'
  have k2 := h.upper hy.reg h2'
  refine ⟨⟨hx.reg,h1',split_le k1 k2 ?_⟩,⟨hy.reg,h2',split_le k2 k1 ?_⟩⟩
  · exact (hx.deg.add hy.deg).congr fun _ => ((h.good _).pair _ _).symm
  · rw [add_comm (E.d v)]
    exact (hx.deg.add hy.deg).congr fun _ => ((h.good _).pair _ _).symm.trans (add_comm ..)

private theorem simultaneously (s : Finset (Pad L)) :
    ∃ w : Pad L → Seq T, Monotone w ∧
      w ⊥ = (fun (j : ℝ × J) => (c j.2).K) ∧ w ⊤ = (fun (j : ℝ × J) => (c j.2).S) ∧
      ∀ C ∈ s, D.reg (melt C) → h.Rec (i (melt C)) (w C) := by
  classical
  let k : Seq T := fun j => (c j.2).K
  let t : Seq T := fun j => (c j.2).S
  have kt : k ≤ t := fun j => (h.good _).le
  have one (x : L) : ∃ y, y ≤ t ∧ (D.reg x → h.Rec (i x) y) := by
    by_cases rx : D.reg x
    · obtain ⟨z,hz⟩ := h.single _ (h.crop.reg rx)
      exact ⟨z ⊓ t, inf_le_right, fun _ => (h.pair (h.crop.hi x) hz h.recS).1⟩
    · exact ⟨t, le_rfl, fun r => (rx r).elim⟩
  choose f hi recovers using one
  let v : Pad L → Seq T := Pad.wrap k t f
  let r (C : Pad L) := h.Rec (i (melt C))
  let s' := (insert ⊥ (insert ⊤ s)).filter fun C => D.reg (melt C)
  have hhi (C) : v C ≤ v ⊤ := by
    cases C using Pad.cases
    · exact kt
    · exact le_rfl
    · exact hi _
  have hr : ∀ C ∈ s', r C (v C) := by
    intro C hc
    cases C using Pad.cases
    · exact h.recK
    · exact h.recS
    · exact recovers _ (Finset.mem_filter.mp hc).2
  obtain ⟨w,wm,wk,wt,wr⟩ := envelope r
    (fun le hx hy => (h.pair (h.crop.mono (monotone_melt le)) hx hy).2)
    v hhi s' (by simp [s']) (by simp [s']) hr
  exact ⟨w,wm,wk,wt,fun C hc hreg => wr C (Finset.mem_filter.mpr ⟨by simp [hc], hreg⟩)⟩

include h

theorem theater : ∃ f, Theater a G m D W i Y E f := by
  choose w wm wk wt wr using h.simultaneously
  have realize s (j : ℝ × J) :=
    (h.good j.2).realize (fun C => w s C j) (fun _ _ le => wm s le j)
      (congrFun (wk s) j) (congrFun (wt s) j)
  choose v good alpha eff using realize
  have := h.ne
  have : NeBot (lim l) := curry_neBot _ _
  have := curry_neBot (atTop : Filter (Finset (Pad L))) (lim l)
  refine ⟨(atTop.curry (lim l)).map (Function.uncurry v), h.usc, h.nonneg, h.crop,
    inferInstance, eventually_map.mpr (Eventually.of_forall (fun _ => good _ _)), ?_, ?_⟩
  · intro C hc
    rw [tendsto_map'_iff]
    apply tendsto_curry tendsto_const_nhds
    filter_upwards [eventually_finset_mem_atTop C] with s hs
    have ht := tendsto_iff_dist_tendsto_zero.mp (wr s C hs hc).image
    refine tendsto_iff_dist_tendsto_zero.mpr (ht.congr fun j => ?_)
    rw [← alpha s j C, h.crop.dist_eq]
    rfl
  · intro C hc
    rw [tendsto_map'_iff]
    apply tendsto_curry tendsto_const_nhds
    filter_upwards [eventually_finset_mem_atTop C] with s hs
    exact (wr s C hs hc).deg.congr (fun _ => (eff ..).symm)

end Stock

/-- For the `upper` field on a Canvas: a shadow in the zero fiber
preserves rank and controls the right derivative, and tends to
the original cut, where the degree is relatively upper semicontinuous. -/
theorem effective_upper (usc : E.RegularUSC)
    (x : M) (rx : E.reg x)
    {r : QHerm ι → ℝ} (hl : RadLip r) (h0 : r 0 = len x)
    (shadow : ∀ᶠ Z in 𝓝[pdCone] 0, ∃ u, E.reg u ∧ u ≤ x ∧ r Z = len u ∧
      AtMost (fun t => (r (Z + t • Y) - r Z)/t) (𝓝[>] 0) (E.d u)) :
    effective r Y ≤ E.d x := by
  have h : Tendsto r (𝓝[pdCone] 0) (𝓝 (len x)) := by
    obtain ⟨C,s,hs,hc⟩ := id hl
    rw [← h0]
    exact (hc.continuousOn _ (mem_of_mem_nhdsWithin le_rfl hs)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (pd_nhds_le hs)))
  by_contra! hlt
  obtain ⟨k,hk,hk'⟩ := exists_between hlt
  apply hk'.not_ge
  apply hl.effective_le
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp (usc x rx k hk)
  filter_upwards [shadow, h.eventually (lt_mem_nhds (sub_lt_self _ hδ))] with Z hs hz
  obtain ⟨u,ru,le,he,hr⟩ := hs
  apply hr.mono
  refine le_of_lt (hd ⟨?_, ru⟩)
  rw [Metric.mem_ball, dist_rank_of_le le, ← he]
  exact sub_lt_comm.mp hz

end OAI.NumberTheory.BSD.C10.Var
