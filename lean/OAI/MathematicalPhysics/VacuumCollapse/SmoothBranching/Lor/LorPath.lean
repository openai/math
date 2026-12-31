module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase

/-!
# Causal paths

Causal paths are tested against local C¹ functions increasing in the closed
future cone (`WTimeAt`).  Thus we need no choice of speed (or auxiliary
metric), and paths can have pauses. In continuous spacetimes this is the
usual notion up to monotone reparametrization: locally one can use a temporal
coordinate as parameter, obtaining a Lipschitz curve, with tangent in the
closed future cone wherever defined.

Timelike paths use the piecewise-C¹ definition (both one-sided velocities
at a break point are future timelike).

We use these definitions also on subsets of an ambient spacetime,
including for low-regularity conformal metrics specified only on a closed
set. Accordingly `Causal` and `Chron`, the causal and chronological
relations, always take a region argument. No assumed good behavior beyond
the region is needed.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

noncomputable section

open Matrix Filter Set
open scoped Topology

variable {M : Mfd 4} (g : Lor M)

/-- Local C¹ scalar test: its differential at the point is nonnegative on
the future cone there. -/
structure WTimeAt (f : M → ℝ) (x : M) : Prop where
  cdAt : CdAt M line 1 f x
  nonneg : ∀ v, g.causal x v → 0 ≤ (jac M line f x *ᵥ v) 0

/-- Local C¹ scalar test: its differential at the point is positive on the
nonzero future cone there. -/
structure TemporalAt (f : M → ℝ) (x : M) : Prop where
  cdAt : CdAt M line 1 f x
  pos : ∀ v, g.causal x v → v ≠ 0 → 0 < (jac M line f x *ᵥ v) 0

def TemporalOn (f : M → ℝ) (U : Set M) :=
  ∀ x ∈ U, g.TemporalAt f x

/-- Continuous future causal curve (up to pauses). Intended for intervals;
on other sets tests are imposed on interval segments only. -/
structure CausalOn (p : ℝ → M) (I : Set ℝ) : Prop where
  continuousOn : ContinuousOn p I
  test_le : ∀ (f : M → ℝ) {a b : ℝ}, a ≤ b → Icc a b ⊆ I →
    (∀ t ∈ Icc a b, g.WTimeAt f (p t)) → f (p a) ≤ f (p b)

/-- The germ of `p` on a set at `t` agrees with a C¹ curve whose velocity
at `t` is future timelike. For timelike paths we test the right and left
germ at each point of the interval (can use either witness if it's the end
of the interval). To avoid a regularity hypothesis for reparameterization of
timelike paths, we ask that the velocity be timelike up to positive scaling
(automatic simplification for actual Lorentzian metrics). -/
def TimelikeGerm (p : ℝ → M) (I : Set ℝ) (t : ℝ) :=
  ∃ q : ℝ → M, (p =ᶠ[𝓝[I] t] q) ∧ CdAt line M 1 q t ∧
    ∃ c : ℝ, 0 < c ∧ g.time (q t) (c • vel M q t)

/-- Piecewise-C¹ future timelike curve. -/
structure TimelikeOn (p : ℝ → M) (I : Set ℝ) : Prop where
  left : ∀ t ∈ I, g.TimelikeGerm p (I ∩ Iic t) t
  right : ∀ t ∈ I, g.TimelikeGerm p (I ∩ Ici t) t

def Causal (U : Set M) (x y : M) : Prop :=
  ∃ p : ℝ → M, g.CausalOn p (Icc 0 1) ∧ MapsTo p (Icc 0 1) U ∧ p 0 = x ∧ p 1 = y

def Chron (U : Set M) (x y : M) : Prop :=
  ∃ p : ℝ → M, g.TimelikeOn p (Icc 0 1) ∧ MapsTo p (Icc 0 1) U ∧ p 0 = x ∧ p 1 = y

/-- Chaining lemma; e.g. chain relations between endpoints along a path. -/
lemma chain_Icc (P : ℝ → ℝ → Prop) {a b : ℝ} (hab : a < b)
    (trans : ∀ {x y z}, P x y → P y z → P x z)
    (h : ∀ t ∈ Icc a b, ∀ᶠ s in 𝓝[Icc a b] t,
      (s < t → P s t) ∧ (t < s → P t s)) :
    P a b := by
  have step (t) (ht : t ∈ Icc a b) (htb : t < b) :
      ∃ u ∈ Icc a b, t < u ∧ P t u := by
    have le : 𝓝[>] t ≤ 𝓝[Icc a b] t :=
      nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT htb) fun x hx =>
        ⟨ht.1.trans hx.1.le, hx.2⟩)
    apply Eventually.exists (f := 𝓝[>] t)
    filter_upwards [le self_mem_nhdsWithin, self_mem_nhdsWithin, (h t ht).filter_mono le]
      with _ hi hlt hP
    exact ⟨hi, hlt, hP.2 hlt⟩
  let S := {t | t ∈ Icc a b ∧ P a t}
  have he : S.Nonempty := by
    obtain ⟨u, hu, _, pu⟩ := step a ⟨le_rfl, hab.le⟩ hab
    exact ⟨u, hu, pu⟩
  let t := sSup S
  have ht : IsLUB S t := isLUB_csSup he ⟨b, fun _ hx => hx.1.2⟩
  have ht' : t ∈ Icc a b :=
    closure_minimal (fun _ hx => hx.1) isClosed_Icc (ht.mem_closure he)
  have pt : P a t := by
    have ev := (eventually_nhdsWithin_iff.mp (h t ht')).filter_mono
      (nhdsWithin_le_nhds (s := Iic t))
    obtain ⟨u, hu, huv⟩ := ((ht.frequently_mem he).and_eventually ev).exists
    rcases (ht.1 hu).eq_or_lt with e|lt
    · exact e ▸ hu.2
    · exact trans hu.2 ((huv hu.1).1 lt)
  rcases ht'.2.eq_or_lt with e|lt
  · exact e ▸ pt
  obtain ⟨u, hu, htu, pu⟩ := step t ht' lt
  exact (htu.not_ge (ht.1 ⟨hu, trans pt pu⟩)).elim

variable {g} {a b t : ℝ} {p q : ℝ → M} {I J : Set ℝ} {U V : Set M} {x y z : M}

lemma chain_Icc_of_local (P : ℝ → ℝ → Prop) (hab : a < b)
    (trans : ∀ {x y z}, P x y → P y z → P x z)
    (h : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝[Icc a b] t,
      ∀ x y, x < y → Icc x y ⊆ U → P x y) :
    P a b := by
  refine chain_Icc P hab trans fun t ht => ?_
  obtain ⟨U, hU, hp⟩ := h t ht
  obtain ⟨⟨l, r⟩, ⟨hl, hr⟩, sub⟩ :=
    ((nhds_basis_Ioo t).inf_principal (Icc a b)).mem_iff.mp hU
  have k := (@ordConnected_Ioo ℝ _ l r).inter (@ordConnected_Icc ℝ _ a b)
  have ht' : t ∈ Ioo l r ∩ Icc a b := ⟨⟨hl, hr⟩, ht⟩
  filter_upwards [inter_mem_nhdsWithin _ (Ioo_mem_nhds hl hr)] with u hu₀
  have hu : u ∈ Ioo l r ∩ Icc a b := ⟨hu₀.2, hu₀.1⟩
  exact ⟨fun lt => hp u t lt ((k.out hu ht').trans sub),
    fun lt => hp t u lt ((k.out ht' hu).trans sub)⟩

lemma TemporalAt.wTimeAt {f : M → ℝ} (hf : g.TemporalAt f x) : g.WTimeAt f x := by
  refine ⟨hf.cdAt, fun v hv => ?_⟩
  by_cases h : v = 0
  · simp [h]
  · exact (hf.pos v hv h).le

lemma TemporalOn.mono {f : M → ℝ} (hf : g.TemporalOn f U) (h : V ⊆ U) :
    g.TemporalOn f V := fun x hx => hf x (h hx)

lemma causalOn_const : g.CausalOn (fun _ => x) I :=
  ⟨continuousOn_const, fun _ _ _ _ _ _ => le_rfl⟩

lemma CausalOn.mono (hp : g.CausalOn p I) (h : J ⊆ I) : g.CausalOn p J :=
  ⟨hp.continuousOn.mono h, fun f _ _ i k => hp.test_le f i (k.trans h)⟩

lemma CausalOn.congr (hp : g.CausalOn p I) (h : EqOn q p I) : g.CausalOn q I := by
  refine ⟨hp.continuousOn.congr h, ?_⟩
  intro f a b hab hI hf
  rw [h (hI (left_mem_Icc.mpr hab)), h (hI (right_mem_Icc.mpr hab))]
  apply hp.test_le f hab hI
  intro t ht
  rw [← h (hI ht)]
  exact hf t ht

lemma CausalOn.reparam {φ : ℝ → ℝ} (hp : g.CausalOn p I)
    (hi : MapsTo φ J I) (hc : ContinuousOn φ J) (hm : MonotoneOn φ J) :
    g.CausalOn (p ∘ φ) J := by
  refine ⟨hp.continuousOn.comp hc hi, ?_⟩
  intro f a b hab hJ hf
  have hs := intermediate_value_Icc hab (hc.mono hJ)
  refine hp.test_le f (hm (hJ (left_mem_Icc.mpr hab)) (hJ (right_mem_Icc.mpr hab)) hab)
    (hs.trans (hi.mono_left hJ).image_subset) ?_
  intro t ht
  obtain ⟨x, hx, rfl⟩ := hs ht
  exact hf _ hx

lemma CausalOn.of_reparam_Icc {φ : ℝ → ℝ} (hp : g.CausalOn (p ∘ φ) (Icc a b))
    (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b)) (hm : MonotoneOn φ (Icc a b)) :
    g.CausalOn p (Icc (φ a) (φ b)) := by
  have hs := intermediate_value_Icc hab hc
  constructor
  · have c := hc.mapsToRestrict hm.mapsTo_Icc
    rw [continuousOn_iff_continuous_domRestrict]
    refine (c.isClosedMap.isQuotientMap c ?_).continuous_iff.mpr ?_
    · intro y
      obtain ⟨x, hx, h⟩ := hs y.property
      exact ⟨⟨x,hx⟩, Subtype.ext h⟩
    · exact continuousOn_iff_continuous_domRestrict.mp hp.continuousOn
  intro f u v huv hI hf
  rcases huv.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨x, hx, rfl⟩ := hs (hI (left_mem_Icc.mpr huv))
  obtain ⟨y, hy, rfl⟩ := hs (hI (right_mem_Icc.mpr huv))
  have hxy : x ≤ y := le_of_not_gt fun gt => lt.not_ge (hm hy hx gt.le)
  have sub := Icc_subset_Icc hx.1 hy.2
  exact hp.test_le f hxy sub fun t ht => hf _ ((hm.mono sub).mapsTo_Icc ht)

lemma CausalOn.of_local (h : ∀ t ∈ I, ∃ K ∈ 𝓝[I] t, g.CausalOn p K) :
    g.CausalOn p I := by
  constructor
  · intro t ht
    obtain ⟨K, kn, hk⟩ := h t ht
    exact (hk.continuousOn t (mem_of_mem_nhdsWithin ht kn)).mono_of_mem_nhdsWithin kn
  intro f a b hab sub hf
  rcases hab.eq_or_lt with rfl|lt
  · exact le_rfl
  refine chain_Icc_of_local (fun a b => f (p a) ≤ f (p b)) lt (fun h => le_trans h) ?_
  intro t ht
  obtain ⟨K, kn, hk⟩ := h t (sub ht)
  refine ⟨K ∩ Icc a b, inter_mem (nhdsWithin_mono t sub kn) self_mem_nhdsWithin, ?_⟩
  intro x y hxy sxy
  exact hk.test_le f hxy.le (fun _ h => (sxy h).1) fun _ h => hf _ (sxy h).2

lemma CausalOn.join (hl : g.CausalOn p (I ∩ Iic t)) (hr : g.CausalOn p (I ∩ Ici t)) :
    g.CausalOn p I := by
  constructor
  · intro s hs
    rcases lt_trichotomy s t with h|rfl|h
    · exact (hl.continuousOn s ⟨hs, h.le⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (Iic_mem_nhds h))
    · apply ((hl.continuousOn _ ⟨hs, le_refl s⟩).union (hr.continuousOn _ ⟨hs, le_refl s⟩)).mono
      rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]
    · exact (hr.continuousOn s ⟨hs, h.le⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (Ici_mem_nhds h))
  intro f a b hab sub hf
  rcases le_total b t with h|h
  · exact hl.test_le f hab (fun _ hx => ⟨sub hx, hx.2.trans h⟩) hf
  rcases le_total t a with k|k
  · exact hr.test_le f hab (fun _ hx => ⟨sub hx, k.trans hx.1⟩) hf
  have l := Icc_subset_Icc (le_refl a) h
  have r := Icc_subset_Icc k (le_refl b)
  exact le_trans
    (hl.test_le f k (fun _ hx => ⟨sub (l hx), hx.2⟩) (fun _ hx => hf _ (l hx)))
    (hr.test_le f h (fun _ hx => ⟨sub (r hx), hx.1⟩) (fun _ hx => hf _ (r hx)))

lemma TimelikeGerm.mono_of_mem_nhdsWithin (hp : g.TimelikeGerm p I t)
    (h : I ∈ 𝓝[J] t) : g.TimelikeGerm p J t := by
  obtain ⟨r, eq, hr⟩ := hp
  exact ⟨r, eq.filter_mono (nhdsWithin_le_of_mem h), hr⟩

lemma TimelikeGerm.mono (hp : g.TimelikeGerm p I t)
    (h : J ⊆ I) : g.TimelikeGerm p J t :=
  hp.mono_of_mem_nhdsWithin (mem_of_superset self_mem_nhdsWithin h)

lemma TimelikeGerm.congr (hp : g.TimelikeGerm p I t)
    (h : EqOn q p I) : g.TimelikeGerm q I t := by
  obtain ⟨r, eq, hr⟩ := hp
  exact ⟨r, EventuallyEq.trans (eventually_nhdsWithin_of_forall h) eq, hr⟩

lemma TimelikeOn.mono (hp : g.TimelikeOn p I) (h : J ⊆ I) : g.TimelikeOn p J :=
  ⟨fun t ht => (hp.left t (h ht)).mono (inter_subset_inter_left _ h),
   fun t ht => (hp.right t (h ht)).mono (inter_subset_inter_left _ h)⟩

lemma TimelikeOn.congr (hp : g.TimelikeOn p I) (h : EqOn q p I) : g.TimelikeOn q I :=
  ⟨fun t ht => (hp.left t ht).congr (h.mono inter_subset_left),
   fun t ht => (hp.right t ht).congr (h.mono inter_subset_left)⟩

lemma TimelikeGerm.continuousWithinAt (hp : g.TimelikeGerm p I t) (ht : t ∈ I) :
    ContinuousWithinAt p I t := by
  obtain ⟨r, eq, hr, _⟩ := hp
  exact (hr.1.mono (subset_univ I)).congr_of_eventuallyEq eq (eq.eq_of_nhdsWithin ht)

lemma TimelikeOn.continuousOn (hp : g.TimelikeOn p I) :
    ContinuousOn p I := by
  intro t ht
  apply (((hp.left t ht).continuousWithinAt ⟨ht, le_refl t⟩).union
         ((hp.right t ht).continuousWithinAt ⟨ht, le_refl t⟩)).mono
  rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ]

lemma TimelikeOn.of_vel (hc : ∀ t ∈ I, CdAt line M 1 p t)
    (hv : ∀ t ∈ I, g.time (p t) (vel M p t)) :
    g.TimelikeOn p I :=
  ⟨fun t ht => ⟨p, EventuallyEq.rfl, hc t ht, 1, zero_lt_one,
    by simpa using hv t ht⟩,
   fun t ht => ⟨p, EventuallyEq.rfl, hc t ht, 1, zero_lt_one,
    by simpa using hv t ht⟩⟩

private lemma TimelikeGerm.transfer {A : Set ℝ} (hp : g.TimelikeGerm p (J ∩ A) t)
    (h : J ∈ 𝓝[I] t) : g.TimelikeGerm p (I ∩ A) t :=
  hp.mono_of_mem_nhdsWithin (inter_mem (nhdsWithin_mono _ inter_subset_left h)
    (mem_of_superset self_mem_nhdsWithin inter_subset_right))

lemma TimelikeOn.of_local (h : ∀ t ∈ I, ∃ K ∈ 𝓝[I] t, g.TimelikeOn p K) :
    g.TimelikeOn p I := by
  constructor
  · intro t ht
    obtain ⟨K, kn, hk⟩ := h t ht
    exact (hk.left t (mem_of_mem_nhdsWithin ht kn)).transfer kn
  · intro t ht
    obtain ⟨K, kn, hk⟩ := h t ht
    exact (hk.right t (mem_of_mem_nhdsWithin ht kn)).transfer kn

lemma TimelikeOn.join (hl : g.TimelikeOn p (I ∩ Iic t)) (hr : g.TimelikeOn p (I ∩ Ici t)) :
    g.TimelikeOn p I := by
  constructor
  · intro s hs
    rcases le_or_gt s t with h|h
    · exact (hl.left s ⟨hs, h⟩).mono (fun _ hx => ⟨⟨hx.1, le_trans hx.2 h⟩, hx.2⟩)
    · exact (hr.left s ⟨hs, h.le⟩).transfer (inter_mem_nhdsWithin _ (Ici_mem_nhds h))
  · intro s hs
    rcases le_or_gt t s with h|h
    · exact (hr.right s ⟨hs, h⟩).mono (fun _ hx => ⟨⟨hx.1, le_trans h hx.2⟩, hx.2⟩)
    · exact (hl.right s ⟨hs, h.le⟩).transfer (inter_mem_nhdsWithin _ (Iic_mem_nhds h))

/-- Splice over a shared parameter. -/
def splice {X : Type*} (p q : ℝ → X) (t : ℝ) : ℝ → X :=
  fun s => if s ≤ t then p s else q s

lemma splice_left {X : Type*} {p q : ℝ → X} {s : ℝ} (hs : s ≤ t) :
    splice p q t s = p s := ite_eq_left hs

lemma splice_right {X : Type*} {p q : ℝ → X} (h : p t = q t) {s : ℝ} (hs : t ≤ s) :
    splice p q t s = q s := by
  rcases hs.eq_or_lt with rfl|lt
  · exact (splice_left le_rfl).trans h
  · exact ite_eq_right lt.not_ge

lemma mapsTo_splice {X : Type*} {p q : ℝ → X} {U : Set X}
    (hl : MapsTo p (I ∩ Iic t) U) (hr : MapsTo q (I ∩ Ici t) U) :
    MapsTo (splice p q t) I U := by
  intro s hs
  unfold splice
  split
  · exact hl ⟨hs, ‹s ≤ t›⟩
  · exact hr ⟨hs, (not_le.mp ‹_›).le⟩

lemma CausalOn.splice (hl : g.CausalOn p (I ∩ Iic t)) (hr : g.CausalOn q (I ∩ Ici t))
    (h : p t = q t) : g.CausalOn (splice p q t) I :=
  (hl.congr fun _ hs => splice_left hs.2).join (hr.congr fun _ hs => splice_right h hs.2)

lemma TimelikeOn.splice (hl : g.TimelikeOn p (I ∩ Iic t)) (hr : g.TimelikeOn q (I ∩ Ici t))
    (h : p t = q t) : g.TimelikeOn (splice p q t) I :=
  (hl.congr fun _ hs => splice_left hs.2).join (hr.congr fun _ hs => splice_right h hs.2)

lemma Causal.refl (h : x ∈ U) : g.Causal U x x :=
  ⟨fun _ => x, causalOn_const, fun _ _ => h, rfl, rfl⟩

lemma Causal.left_mem (h : g.Causal U x y) : x ∈ U := by
  obtain ⟨_, _, m, rfl, _⟩ := h
  exact m (left_mem_Icc.mpr zero_le_one)

lemma Causal.right_mem (h : g.Causal U x y) : y ∈ U := by
  obtain ⟨_, _, m, _, rfl⟩ := h
  exact m (right_mem_Icc.mpr zero_le_one)

lemma Causal.mono (h : g.Causal U x y) (hs : U ⊆ V) : g.Causal V x y := by
  obtain ⟨p, hp, m, e⟩ := h
  exact ⟨p, hp, m.mono_right hs, e⟩

lemma Chron.left_mem (h : g.Chron U x y) : x ∈ U := by
  obtain ⟨_, _, m, rfl, _⟩ := h
  exact m (left_mem_Icc.mpr zero_le_one)

lemma Chron.right_mem (h : g.Chron U x y) : y ∈ U := by
  obtain ⟨_, _, m, _, rfl⟩ := h
  exact m (right_mem_Icc.mpr zero_le_one)

lemma Chron.mono (h : g.Chron U x y) (hs : U ⊆ V) : g.Chron V x y := by
  obtain ⟨p, hp, m, e⟩ := h
  exact ⟨p, hp, m.mono_right hs, e⟩

lemma CausalOn.causal (hp : g.CausalOn p (Icc a b)) (hab : a ≤ b)
    (m : MapsTo p (Icc a b) U) : g.Causal U (p a) (p b) := by
  let φ : ℝ → ℝ := AffineMap.lineMap a b
  have hm : Monotone φ := AffineMap.lineMap_mono hab
  have hs : MapsTo φ (Icc 0 1) (Icc a b) := by
    simpa [φ] using hm.mapsTo_Icc (a := 0) (b := 1)
  refine ⟨p ∘ φ, hp.reparam hs AffineMap.lineMap_continuous.continuousOn (hm.monotoneOn _),
    m.comp hs, ?_, ?_⟩ <;> simp [φ]

lemma Causal.trans (h : g.Causal U x y) (k : g.Causal U y z) : g.Causal U x z := by
  obtain ⟨p, hp, mp, rfl, e⟩ := h
  obtain ⟨q, hq, mq, e', rfl⟩ := k
  let φ (t : ℝ) := t - 1
  have hl : Icc 0 2 ∩ Iic 1 ⊆ Icc (0:ℝ) 1 := fun _ ht => ⟨ht.1.1, ht.2⟩
  have hr : MapsTo φ (Icc 0 2 ∩ Ici 1) (Icc 0 1) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_iff_le_add.mpr (by rw [one_add_one_eq_two]; exact ht.1.2)⟩
  have eq : p 1 = (q ∘ φ) 1 := by simpa [φ] using e.trans e'.symm
  have hqr := hq.reparam hr (continuousOn_id.sub continuousOn_const)
    (fun _ _ _ _ l => sub_le_sub l le_rfl)
  have r := ((hp.mono hl).splice hqr eq).causal (show (0:ℝ) ≤ 2 by norm_num)
    (mapsTo_splice (mp.mono_left hl) (mq.comp hr))
  rw [splice_left zero_le_one, splice_right eq (show (1:ℝ) ≤ 2 by norm_num)] at r
  simpa [φ, ← one_add_one_eq_two] using r

lemma Causal.of_local (h : g.Causal U x y) (R : M → M → Prop)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (k : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ a b, g.Causal (U ∩ V) a b → R a b) :
    R x y := by
  obtain ⟨p, hp, mp, rfl, rfl⟩ := h
  refine chain_Icc_of_local (fun a b => R (p a) (p b)) zero_lt_one (fun i => trans i) ?_
  intro t ht
  obtain ⟨V, vn, vk⟩ := k _ (mp ht)
  refine ⟨Icc 0 1 ∩ p ⁻¹' V, inter_mem self_mem_nhdsWithin
    ((hp.continuousOn _ ht) vn), ?_⟩
  intro a b hab s
  exact vk _ _ ((hp.mono (s.trans inter_subset_left)).causal hab.le fun _ ht =>
    ⟨mp (s ht).1, (s ht).2⟩)

/-- First exit along a continuous path. -/
lemma firstExit {X : Type*} [TopologicalSpace X] {V : Set X} {p : ℝ → X}
    (hp : ContinuousOn p (Icc a b)) (hab : a ≤ b) (hv : IsOpen V)
    (ha : p a ∈ V) (hb : p b ∉ V) :
    ∃ c ∈ Ioc a b, p c ∈ frontier V ∧ MapsTo p (Ico a c) V := by
  have hc := isCompact_Icc.of_isClosed_subset
    (hp.preimage_isClosed_of_isClosed isClosed_Icc hv.isClosed_compl) inter_subset_left
  obtain ⟨c, h⟩ := hc.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hc : a ≠ c := by
    rintro rfl
    exact h.1.2 ha
  have sub : Ico a c ⊆ Icc a b := fun _ ht => ⟨ht.1, ht.2.le.trans h.1.1.2⟩
  have m : MapsTo p (Ico a c) V := by
    intro t ht
    by_contra n
    exact ht.2.not_ge (h.2 ⟨sub ht, n⟩)
  refine ⟨c, ⟨lt_of_le_of_ne h.1.1.1 hc, h.1.1.2⟩, ?_, m⟩
  rw [hv.frontier_eq]
  refine ⟨closure_mono m.image_subset (((hp c h.1.1).mono sub).mem_closure_image ?_), h.1.2⟩
  rw [closure_Ico hc]
  exact ⟨h.1.1.1, le_rfl⟩

lemma Causal.exit (h : g.Causal U x y) (hv : IsOpen V) (hx : x ∈ V) (hy : y ∉ V) :
    ∃ z ∈ frontier V, g.Causal (U ∩ closure V) x z ∧ g.Causal U z y := by
  obtain ⟨p, hp, mp, rfl, rfl⟩ := h
  obtain ⟨t, ht, hf, m⟩ := firstExit hp.continuousOn zero_le_one hv hx hy
  have l := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have r := Icc_subset_Icc ht.1.le (le_refl 1)
  refine ⟨_, hf, (hp.mono l).causal ht.1.le ?_, (hp.mono r).causal ht.2 (mp.mono_left r)⟩
  intro s hs
  refine ⟨mp (l hs), ?_⟩
  rcases hs.2.eq_or_lt with rfl|lt
  · exact frontier_subset_closure hf
  · exact subset_closure (m ⟨hs.1, lt⟩)

section Change
variable {h : Lor M}

/-- Cone enlargement (without any continuity assumptions). -/
lemma CausalOn.change (hp : g.CausalOn p I)
    (k : ∀ t ∈ I, ∀ v, g.causal (p t) v → h.causal (p t) v) :
    h.CausalOn p I := by
  refine ⟨hp.continuousOn, ?_⟩
  intro f a b hab sub hf
  apply hp.test_le f hab sub
  exact fun t ht => ⟨(hf t ht).cdAt, fun v hv => (hf t ht).nonneg v (k t (sub ht) v hv)⟩

lemma Causal.change (hp : g.Causal U x y)
    (k : ∀ x ∈ U, ∀ v, g.causal x v → h.causal x v) :
    h.Causal U x y := by
  obtain ⟨p, hp, m, e⟩ := hp
  exact ⟨p, hp.change fun _ ht => k _ (m ht), m, e⟩

lemma TimelikeGerm.change (hp : g.TimelikeGerm p I t) (ht : t ∈ I)
    (k : ∀ v, g.time (p t) v → h.time (p t) v) : h.TimelikeGerm p I t := by
  obtain ⟨q, eq, hc, c, cp, hv⟩ := hp
  rw [eq.eq_of_nhdsWithin ht] at k
  exact ⟨q, eq, hc, c, cp, k _ hv⟩

lemma TimelikeOn.change (hp : g.TimelikeOn p I)
    (k : ∀ t ∈ I, ∀ v, g.time (p t) v → h.time (p t) v) :
    h.TimelikeOn p I :=
  ⟨fun t ht => (hp.left t ht).change ⟨ht, le_refl t⟩ (k t ht),
   fun t ht => (hp.right t ht).change ⟨ht, le_refl t⟩ (k t ht)⟩

lemma Chron.change (hp : g.Chron U x y)
    (k : ∀ x ∈ U, ∀ v, g.time x v → h.time x v) :
    h.Chron U x y := by
  obtain ⟨p, hp, m, e⟩ := hp
  exact ⟨p, hp.change fun _ ht => k _ (m ht), m, e⟩

structure SameCones (g h : Lor M) : Prop where
  time : g.time = h.time
  causal : g.causal = h.causal

lemma SameCones.symm (k : g.SameCones h) : h.SameCones g :=
  ⟨k.time.symm, k.causal.symm⟩

lemma SameCones.causalOn (k : g.SameCones h) : g.CausalOn = h.CausalOn := by
  ext p I
  constructor <;> intro hp <;> apply hp.change <;> rw [k.causal] <;> exact fun _ _ _ => id

lemma SameCones.timelikeOn (k : g.SameCones h) : g.TimelikeOn = h.TimelikeOn := by
  ext p I
  constructor <;> intro hp <;> apply hp.change <;> rw [k.time] <;> exact fun _ _ _ => id

lemma SameCones.causal_rel (k : g.SameCones h) : g.Causal = h.Causal := by
  unfold Causal
  rw [k.causalOn]

lemma SameCones.chron (k : g.SameCones h) : g.Chron = h.Chron := by
  unfold Chron
  rw [k.timelikeOn]

end Change

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
