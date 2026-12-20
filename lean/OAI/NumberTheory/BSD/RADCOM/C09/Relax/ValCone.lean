module
public import OAI.NumberTheory.BSD.RADCOM.C09.Relax.Basic
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ValConeAPI

/-!
# Degree relaxation on a value cone

* Derived rules for relaxation (restriction, intervals, perturbation).
* Existence and closed hypograph in rank ultralimits (`ValCone`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg

open Filter Set Topology OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type*} {L : ι → Type*} {X : Type*}
variable {rep : (∀ i, L i) → X → Prop}
  {d : ∀ i, Deg (L i) ℝ} {D : Deg X ℝ}

section
variable {l : Filter ι}

/-- Restriction to subdomains: closedness and recovery criterion. -/
lemma Relax.restrict (h : Relax l rep d D)
    {p : ∀ i, L i → Prop} {P : X → Prop}
    (closed : ∀ {xs x}, rep xs x → (∀ᶠ i in l, p i (xs i)) → P x)
    (lift : ∀ {x}, D.Reg x → P x →
      ∃ xs, Recover l rep d D xs x ∧ ∀ᶠ i in l, p i (xs i)) :
    Relax l rep (fun i => (d i).restrict (p i)) (D.restrict P) where
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    exact ⟨c, hc.mono fun _ hi _ hx => hi hx.1⟩
  lower r ev lim := by
    have H := h.lower r (ev.mono fun _ hi => hi.1) lim
    exact ⟨⟨H.1, closed r (ev.mono fun _ hi => hi.2)⟩, H.2⟩
  upper hx := by
    obtain ⟨xs, s, e⟩ := lift hx.1 hx.2
    exact ⟨xs, s.rep, hx, s.ev.and e, s.lim⟩

lemma Relax.rep_congr (h : Relax l rep d D)
    {rep' : (∀ i, L i) → X → Prop}
    (he : ∀ xs x, (∀ᶠ i in l, (d i).Reg (xs i)) → (rep xs x ↔ rep' xs x)) :
    Relax l rep' d D where
  bdd := h.bdd
  lower r ev lim := h.lower ((he _ _ ev).mpr r) ev lim
  upper hx := by
    obtain ⟨xs, s⟩ := h.upper hx
    exact ⟨xs, (he _ _ s.ev).mp s.rep, hx, s.ev, s.lim⟩

lemma Relax.plus (h : Relax l rep d D)
    {f : ∀ i, L i → ℝ} {F : X → ℝ}
    (bdd : ∃ c, ∀ᶠ i in l, ∀ ⦃x⦄, (d i).Reg x → f i x ≤ c)
    (cont : ∀ {xs x}, rep xs x → Tendsto (fun i => f i (xs i)) l (𝓝 (F x))) :
    Relax l rep (fun i => (d i).plus (f i)) (D.plus F) where
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    obtain ⟨b, hb⟩ := bdd
    exact ⟨c + b, (hc.and hb).mono fun _ hi _ hx => add_le_add (hi.1 hx) (hi.2 hx)⟩
  lower r ev lim := by
    have H := h.lower r ev <| (lim.sub (cont r)).congr' <|
      .of_forall fun _ => add_sub_cancel_right _ _
    exact ⟨H.1, sub_le_iff_le_add.mp H.2⟩
  upper hx := by
    obtain ⟨xs, s⟩ := h.upper hx
    exact ⟨xs, s.rep, hx, s.ev, s.lim.add (cont s.rep)⟩

end

variable {u : Ultrafilter ι}

section
variable [∀ i, Lattice (L i)] [Lattice X] [∀ i, Bot (L i)]
  {as' bs : ∀ i, L i} {a b : X}

lemma Relax.restrict_Icc
    (h : Relax u rep d D) (hl : RepLat rep)
    (hlaw : ∀ᶠ i in u, (d i).Law)
    (hord : ∀ {xs ys x y}, rep xs x → rep ys y → (∀ᶠ i in u, xs i ≤ ys i) → x ≤ y)
    (ha : Recover u rep d D as' a) (hb : Recover u rep d D bs b)
    (le : ∀ᶠ i in u, as' i ≤ bs i) :
    Relax u rep (fun i => (d i).restrict (· ∈ Icc (as' i) (bs i)))
      (D.restrict (· ∈ Icc a b)) := by
  refine h.restrict ?_ ?_
  · exact fun r ev =>
      ⟨hord ha.rep r (ev.mono fun _ hi => hi.1), hord r hb.rep (ev.mono fun _ hi => hi.2)⟩
  · intro x hx he
    obtain ⟨xs, s, hw⟩ := h.recover_between hl hlaw ha hb hx he.1 he.2
    exact ⟨xs, s, le.mono hw⟩

lemma Relax.interval
    (h : Relax u rep d D) (hl : RepLat rep)
    (hlaw : ∀ᶠ i in u, (d i).Law)
    (ha : Recover u rep d D as' a) (hb : Recover u rep d D bs b)
    (le : ∀ i, as' i ≤ bs i) :
    Relax u (fun xs x => rep (fun i => Subtype.val (xs i)) x.val)
      (fun i => (d i).interval (as' i) (bs i)) (D.interval a b) where
  bdd := by
    obtain ⟨c, hc⟩ := h.bdd
    refine ⟨c - (D.deg a - 1), ?_⟩
    filter_upwards [hc, ha.lim.eventually_const_lt (sub_one_lt _)] with i hi hl'
    exact fun _ hx => sub_le_sub (hi hx) hl'.le
  lower r ev lim := by
    have H := h.lower r ev <| (lim.add ha.lim).congr' <|
      .of_forall fun _ => sub_add_cancel _ _
    exact ⟨H.1, le_sub_iff_add_le.mpr H.2⟩
  upper {x} hx := by
    obtain ⟨xs, s, hw⟩ := h.recover_between hl hlaw ha hb hx x.2.1 x.2.2
    exact ⟨fun i => ⟨_, hw i (le i)⟩, s.rep, hx, s.ev, s.lim.sub ha.lim⟩

end

section Closed

/-- Closedness from closedness of the graph of realizable values. -/
lemma Relax.closed_of_graph [PseudoMetricSpace X] {l : Filter ι} [l.NeBot]
    (h : Relax l rep d D)
    (hg : IsClosed {p : X × ℝ | p.2 ∈ realizable l rep d p.1}) :
    IsClosed {p : X × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1} := by
  refine IsSeqClosed.isClosed ?_
  intro x p hx lim
  rw [nhds_prod_eq] at lim
  obtain ⟨C, hC⟩ := h.bounded
  let y n := D.deg (x n).1
  have hy : ∀ᶠ n in atTop, y n ∈ Icc (p.2 - 1) C :=
    (lim.snd.eventually_const_lt (sub_one_lt _)).mono fun n hn =>
      ⟨hn.le.trans (hx n).2, hC (hx n).1⟩
  obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq' hy.frequently
  have hpt : p.2 ≤ t :=
    le_of_tendsto_of_tendsto (lim.snd.comp hφ.tendsto_atTop) ht
      (.of_forall fun n => (hx (φ n)).2)
  have hm : t ∈ realizable l rep d p.1 :=
    hg.mem_of_tendsto ((lim.fst.comp hφ.tendsto_atTop).prodMk_nhds ht)
      (.of_forall fun n => (h.greatest (hx (φ n)).1).1)
  exact ⟨(h.lower' hm).1, hpt.trans (h.lower' hm).2⟩

variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat X] [OrderBot X]
  {s : ∀ i, L i} {t : X} {r : ι → ℝ}

lemma _root_.OAI.NumberTheory.BSD.RADCOM.ValCone.repLat {l : Filter ι} (hc : ValCone l s t rep r) :
    RepLat rep := ⟨hc.sup, hc.inf⟩

variable [MetricSpace X] [FreeUl u]

lemma closed_graph (d : ∀ i, Deg (L i) ℝ)
    (hc : ValCone u s t rep r) (hd : ∀ x y : X, dist x y = d1 x y) :
    IsClosed {p : X × ℝ | p.2 ∈ realizable u rep d p.1} :=
  hc.isClosed_graph hd (fun i => (d i).Reg) (fun i => (d i).deg)

lemma RelaxBdd.relax (h : RelaxBdd u d)
    (hc : ValCone u s t rep r) (hd : ∀ x y : X, dist x y = d1 x y) :
    Relax u rep d (Deg.relax u rep d) :=
  h.relax_of_closed fun x => (closed_graph d hc hd).preimage <|
    (continuous_const (y := x)).prodMk continuous_id

lemma Relax.closed (h : Relax u rep d D)
    (hc : ValCone u s t rep r) (hd : ∀ x y : X, dist x y = d1 x y) :
    IsClosed {p : X × ℝ | D.Reg p.1 ∧ p.2 ≤ D.deg p.1} :=
  h.closed_of_graph (closed_graph d hc hd)

lemma Relax.good (h : Relax u rep d D)
    (hc : ValCone u s t rep r) (hd : ∀ x y : X, dist x y = d1 x y)
    (hlaw : ∀ᶠ i in u, (d i).Law)
    (hb : Recover u rep d D ⊥ ⊥) :
    D.Good where
  toLaw := h.law hc.repLat hlaw hb
  closed := h.closed hc hd
  bdd := h.bounded
  host := by
    refine ⟨t, ?_⟩
    intro x hx
    obtain ⟨_, hxs⟩ := h.upper hx
    exact hc.tgt hxs.rep

end Closed

end OAI.NumberTheory.BSD.RADCOM.Deg
