module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.DegDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg

open Filter Set Topology

variable {ι : Type*} {L : ι → Type*} {X : Type*}
variable (l : Filter ι) (rep : (∀ i, L i) → X → Prop)
  (d : ∀ i, Deg (L i) ℝ) (D : Deg X ℝ)

/-- Uniform eventual upper bound on degrees. -/
def RelaxBdd : Prop :=
  ∃ C : ℝ, ∀ᶠ i in l, ∀ ⦃x⦄, (d i).Reg x → (d i).deg x ≤ C

/-- Recovering representatives: regular and attaining relaxed degree. -/
structure Recover (xs : ∀ i, L i) (x : X) : Prop where
  rep : rep xs x
  reg : D.Reg x
  ev : ∀ᶠ i in l, (d i).Reg (xs i)
  lim : Tendsto (fun i => (d i).deg (xs i)) l (𝓝 (D.deg x))

structure Relax : Prop where
  bdd : RelaxBdd l d
  lower {xs x s} (h : rep xs x) (ev : ∀ᶠ i in l, (d i).Reg (xs i))
    (lim : Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s)) :
    D.Reg x ∧ s ≤ D.deg x
  upper {x} (hx : D.Reg x) : ∃ xs, Recover l rep d D xs x

/-- Values attainable at representatives of x. -/
def realizable (x : X) : Set ℝ :=
  {s | ∃ xs, rep xs x ∧ (∀ᶠ i in l, (d i).Reg (xs i)) ∧
      Tendsto (fun i => (d i).deg (xs i)) l (𝓝 s)}

/-- Concrete relaxed degree (works when suprema are attained). -/
def relax : Deg X ℝ where
  Reg x := (realizable l rep d x).Nonempty
  deg x := sSup (realizable l rep d x)

variable {l rep d D} {xs : ∀ i, L i} {x : X}

lemma Relax.lower' (h : Relax l rep d D) {s} (hs : s ∈ realizable l rep d x) :
    D.Reg x ∧ s ≤ D.deg x := by
  obtain ⟨_, hrep, hev, hlim⟩ := hs
  exact h.lower hrep hev hlim

lemma Recover.mem (h : Recover l rep d D xs x) : D.deg x ∈ realizable l rep d x :=
  ⟨xs, h.rep, h.ev, h.lim⟩

lemma Relax.greatest (h : Relax l rep d D) (hx : D.Reg x) :
    IsGreatest (realizable l rep d x) (D.deg x) := by
  obtain ⟨_, hxs⟩ := h.upper hx
  exact ⟨hxs.mem, fun _ hs => (h.lower' hs).2⟩

lemma Relax.same_relax (h : Relax l rep d D) : D.Same (relax l rep d) where
  iff _ := ⟨fun hx => ⟨_, (h.greatest hx).1⟩, fun ⟨_, hs⟩ => (h.lower' hs).1⟩
  eq hx := (h.greatest hx).csSup_eq.symm

lemma Relax.same {E} (h : Relax l rep d D) (h' : Relax l rep d E) : D.Same E := by
  have h1 x := (h.same_relax.iff x).trans (h'.same_relax.iff x).symm
  exact ⟨h1, fun {x} hx => (h.same_relax.eq hx).trans (h'.same_relax.eq ((h1 x).mp hx)).symm⟩

lemma Recover.congr (h : Recover l rep d D xs x)
    {rep' : (∀ i, L i) → X → Prop} {d' : ∀ i, Deg (L i) ℝ} {E : Deg X ℝ}
    (hrep : rep' xs x) (hs : ∀ᶠ i in l, (d i).Same (d' i)) (he : D.Same E) :
    Recover l rep' d' E xs x where
  rep := hrep
  reg := (he.iff x).mp h.reg
  ev := (h.ev.and hs).mono fun _ hi => (hi.2.iff _).mp hi.1
  lim := by
    rw [← he.eq h.reg]
    exact h.lim.congr' ((h.ev.and hs).mono fun _ hi => hi.2.eq hi.1)

lemma Recover.congr_xs (h : Recover l rep d D xs x)
    {ys : ∀ i, L i} (e : ∀ᶠ i in l, xs i = ys i) (hrep : rep ys x) :
    Recover l rep d D ys x where
  rep := hrep
  reg := h.reg
  ev := by
    filter_upwards [h.ev, e] with i hi ei using ei ▸ hi
  lim := h.lim.congr' (e.mono fun _ hi => congrArg _ hi)

lemma Relax.congr (h : Relax l rep d D) {d' : ∀ i, Deg (L i) ℝ} {E : Deg X ℝ}
    (hs : ∀ᶠ i in l, (d i).Same (d' i)) (he : D.Same E) :
    Relax l rep d' E where
  bdd := by
    obtain ⟨C, hc⟩ := h.bdd
    refine ⟨C, ?_⟩
    filter_upwards [hc, hs] with i hi ei
    intro x hx
    have hx' := (ei.iff _).mpr hx
    exact (ei.eq hx').ge.trans (hi hx')
  lower hrep ev lim := by
    have ev' := (ev.and hs).mono fun _ hi => (hi.2.iff _).mpr hi.1
    obtain ⟨hx, le⟩ := h.lower hrep ev'
      (lim.congr' ((ev'.and hs).mono fun _ hi => (hi.2.eq hi.1).symm))
    exact ⟨(he.iff _).mp hx, le.trans_eq (he.eq hx)⟩
  upper hx := by
    obtain ⟨xs, hxs⟩ := h.upper ((he.iff _).mpr hx)
    exact ⟨xs, hxs.congr hxs.rep hs he⟩

section Bound
variable [l.NeBot]

lemma RelaxBdd.realizable_bound (h : RelaxBdd l d) (rep : (∀ i, L i) → X → Prop) :
    ∃ C : ℝ, ∀ x, C ∈ upperBounds (realizable l rep d x) := by
  obtain ⟨C, hc⟩ := h
  refine ⟨C, ?_⟩
  rintro x s ⟨xs, -, ev, lim⟩
  exact le_of_tendsto lim ((hc.and ev).mono fun _ hi => hi.1 hi.2)

lemma Relax.bounded (h : Relax l rep d D) : ∃ C : ℝ, ∀ ⦃x⦄, D.Reg x → D.deg x ≤ C := by
  obtain ⟨C, hc⟩ := h.bdd.realizable_bound rep
  exact ⟨C, fun _ hx => hc _ (h.greatest hx).1⟩

lemma RelaxBdd.relax_of_closed (h : RelaxBdd l d)
    (closed : ∀ x, IsClosed (realizable l rep d x)) :
    Relax l rep d (relax l rep d) := by
  obtain ⟨C, hc⟩ := h.realizable_bound rep
  have hb x : BddAbove (realizable l rep d x) := ⟨C, hc x⟩
  refine ⟨h, ?_, ?_⟩
  · intro xs x s hrep ev lim
    have hs : s ∈ realizable l rep d x := ⟨xs, hrep, ev, lim⟩
    exact ⟨⟨s, hs⟩, le_csSup (hb x) hs⟩
  · intro x hx
    obtain ⟨xs, hrep, ev, lim⟩ := (closed x).csSup_mem hx (hb x)
    exact ⟨xs, hrep, hx, ev, lim⟩

end Bound

section Ultra
variable {u : Ultrafilter ι}

lemma Relax.finite_limit (h : Relax u rep d D)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ} {s : ℝ}
    (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    ∃ t, s ≤ t ∧ Tendsto (fun i => (d i).deg (xs i)) u (𝓝 t) := by
  obtain ⟨C, hc⟩ := h.bdd
  have hs : s - 1 < s := sub_one_lt _
  let g i := (d i).deg (xs i)
  have mem : ((u.map g : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (s - 1) C) := by
    rw [le_principal_iff]
    change ∀ᶠ i in (u : Filter ι), g i ∈ Icc (s - 1) C
    filter_upwards [ev, hc, lim.eventually (lt_mem_nhds hs), le] with i hr hb h₁ h₂
    exact ⟨(le_of_lt h₁).trans h₂, hb hr⟩
  obtain ⟨t, -, lim'⟩ := isCompact_Icc.ultrafilter_le_nhds _ mem
  have lim' : Tendsto g u (𝓝 t) := lim'
  exact ⟨t, le_of_tendsto_of_tendsto lim lim' le, lim'⟩

lemma Relax.lower_bound (h : Relax u rep d D) (hrep : rep xs x)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ} {s : ℝ}
    (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    D.Reg x ∧ s ≤ D.deg x := by
  obtain ⟨t, hst, ht⟩ := h.finite_limit ev lim le
  obtain ⟨hx, hx'⟩ := h.lower hrep ev ht
  exact ⟨hx, hst.trans hx'⟩

lemma Relax.recover_of_ge (h : Relax u rep d D) (hrep : rep xs x)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) {f : ι → ℝ}
    (lim : Tendsto f u (𝓝 (D.deg x)))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i)) :
    Recover u rep d D xs x := by
  obtain ⟨t, hst, ht⟩ := h.finite_limit ev lim le
  obtain ⟨hx, hx'⟩ := h.lower hrep ev ht
  cases hx'.antisymm hst
  exact ⟨hrep, hx, ev, ht⟩

variable {M : ι → Type*} {Y : Type*}
  {rep' : (∀ i, M i) → Y → Prop}
  {d' : ∀ i, Deg (M i) ℝ} {E : Deg Y ℝ}
  {ys : ∀ i, M i} {y : Y}

/-- The sum of two degree terms dominates any limit of lower bounds at
representatives. In case of equality both representatives recover.
Useful for supermodularity, separation in biproducts, etc. -/
lemma Relax.lower_two (h : Relax u rep d D) (h' : Relax u rep' d' E)
    (hx : rep xs x) (hy : rep' ys y)
    (ev : ∀ᶠ i in u, (d i).Reg (xs i)) (ev' : ∀ᶠ i in u, (d' i).Reg (ys i))
    {f : ι → ℝ} {s : ℝ} (lim : Tendsto f u (𝓝 s))
    (le : ∀ᶠ i in u, f i ≤ (d i).deg (xs i) + (d' i).deg (ys i)) :
    D.Reg x ∧ E.Reg y ∧ s ≤ D.deg x + E.deg y ∧
    (D.deg x + E.deg y ≤ s → Recover u rep d D xs x ∧ Recover u rep' d' E ys y) := by
  obtain ⟨C, hc⟩ := h'.bdd
  obtain ⟨t, -, ht⟩ := h.finite_limit ev (lim.sub_const C) (by
    filter_upwards [le, hc, ev'] with i hle hb hr
    exact sub_le_iff_le_add.mpr (hle.trans (add_le_add le_rfl (hb hr))))
  obtain ⟨t', hst, ht'⟩ := h'.finite_limit ev' (lim.sub ht) (by
    filter_upwards [le] with i hle
    exact sub_le_iff_le_add'.mpr hle)
  have hs := sub_le_iff_le_add'.mp hst
  obtain ⟨hxD, htx⟩ := h.lower hx ev ht
  obtain ⟨hyE, hty⟩ := h'.lower hy ev' ht'
  refine ⟨hxD, hyE, hs.trans (add_le_add htx hty), fun he => ?_⟩
  have e : t = D.deg x := htx.eq_of_not_lt fun hl =>
    (he.trans hs).not_gt (add_lt_add_of_lt_of_le hl hty)
  have e' : t' = E.deg y := hty.eq_of_not_lt fun hl =>
    (he.trans hs).not_gt (add_lt_add_of_le_of_lt htx hl)
  rw [e] at ht
  rw [e'] at ht'
  exact ⟨⟨hx, hxD, ev, ht⟩, ⟨hy, hyE, ev', ht'⟩⟩

end Ultra

section Lattice

variable [∀ i, Lattice (L i)] [Lattice X]

structure RepLat (rep : (∀ i, L i) → X → Prop) : Prop where
  sup {xs ys x y} : rep xs x → rep ys y → rep (xs ⊔ ys) (x ⊔ y)
  inf {xs ys x y} : rep xs x → rep ys y → rep (xs ⊓ ys) (x ⊓ y)

variable [∀ i, Bot (L i)] {u : Ultrafilter ι}

variable (h : Relax u rep d D) (hl : RepLat rep)
  (hlaw : ∀ᶠ i in u, (d i).Law)
include h hl hlaw

lemma Relax.supermod {ys : ∀ i, L i} {y : X}
    (hx : Recover u rep d D xs x) (hy : Recover u rep d D ys y) :
    D.Reg (x ⊓ y) ∧ D.Reg (x ⊔ y) ∧ D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y) ∧
    (D.deg (x ⊓ y) + D.deg (x ⊔ y) ≤ D.deg x + D.deg y →
      Recover u rep d D (xs ⊓ ys) (x ⊓ y) ∧ Recover u rep d D (xs ⊔ ys) (x ⊔ y)) := by
  have hev := hlaw.and (hx.ev.and hy.ev)
  exact h.lower_two h (hl.inf hx.rep hy.rep) (hl.sup hx.rep hy.rep)
    (hev.mono fun _ hi => hi.1.inf hi.2.1 hi.2.2)
    (hev.mono fun _ hi => hi.1.sup hi.2.1 hi.2.2)
    (hx.lim.add hy.lim)
    (hev.mono fun _ hi => hi.1.supermod hi.2.1 hi.2.2)

lemma Relax.supermod' {y : X} (hx : D.Reg x) (hy : D.Reg y) :
    D.Reg (x ⊓ y) ∧ D.Reg (x ⊔ y) ∧ D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y) := by
  obtain ⟨_, hx'⟩ := h.upper hx
  obtain ⟨_, hy'⟩ := h.upper hy
  obtain ⟨hr, hs, hd, -⟩ := h.supermod hl hlaw hx' hy'
  exact ⟨hr, hs, hd⟩

lemma Relax.law [Bot X] (hb : Recover u rep d D ⊥ ⊥) : D.Law where
  bot := hb.reg
  deg_bot := tendsto_nhds_unique hb.lim (tendsto_const_nhds.congr'
    (hlaw.mono fun _ hi => hi.deg_bot.symm))
  sup hx hy := (h.supermod' hl hlaw hx hy).2.1
  inf hx hy := (h.supermod' hl hlaw hx hy).1
  supermod hx hy := (h.supermod' hl hlaw hx hy).2.2

lemma Relax.recover_inf_sup {ys : ∀ i, L i} {y : X}
    (hx : Recover u rep d D xs x) (hy : Recover u rep d D ys y) (le : x ≤ y) :
    Recover u rep d D (xs ⊓ ys) x ∧ Recover u rep d D (xs ⊔ ys) y := by
  have hh := (h.supermod hl hlaw hx hy).2.2.2
  rw [inf_of_le_left le, sup_of_le_right le] at hh
  exact hh le_rfl

lemma Relax.recover_between {al bs : ∀ i, L i} {a b : X}
    (ha : Recover u rep d D al a) (hb : Recover u rep d D bs b)
    (hx : D.Reg x) (lo : a ≤ x) (hi : x ≤ b) :
    ∃ xs, Recover u rep d D xs x ∧ ∀ i, al i ≤ bs i → xs i ∈ Icc (al i) (bs i) := by
  obtain ⟨xs, hx'⟩ := h.upper hx
  have h₁ := (h.recover_inf_sup hl hlaw ha hx' lo).2
  have h₂ := (h.recover_inf_sup hl hlaw h₁ hb hi).1
  exact ⟨_, h₂, fun i le => ⟨le_inf le_sup_left le, inf_le_right⟩⟩

end Lattice

end OAI.NumberTheory.BSD.RADCOM.Deg
