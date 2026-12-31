module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
# Theory of causal paths: interface

Use with `[PathTheory]`. Includes `PathCalc` for elementary calculus
(no regularity of the metric needed for most of these lemmas).
See also `Lor.Path`, for the purely topological API.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Filter Set
open scoped Topology

/-- Internal sub-interface; downstream use `[PathTheory]`, not `[PathCalc]`. -/
class PathCalc : Prop where
  map_causalOn {M N : Mfd 4} {g : Lor M} {h : Lor N} {p : ℝ → M} {I : Set ℝ} {F : M → N}
    (hp : g.CausalOn p I)
    (cd : ∀ t ∈ I, CdAt M N 1 F (p t))
    (k : ∀ t ∈ I, ∀ v, g.causal (p t) v → h.causal (F (p t)) (jac M N F (p t) *ᵥ v)) :
    h.CausalOn (F ∘ p) I

  map_timelikeOn {M N : Mfd 4} {g : Lor M} {h : Lor N} {p : ℝ → M} {I : Set ℝ} {F : M → N}
    (hp : g.TimelikeOn p I)
    (cd : ∀ t ∈ I, CdAt M N 1 F (p t))
    (k : ∀ t ∈ I, ∀ v, g.time (p t) v → h.time (F (p t)) (jac M N F (p t) *ᵥ v)) :
    h.TimelikeOn (F ∘ p) I

  pull_temporalAt {M N : Mfd 4} {g : Lor M} {h : Lor N} {F : M → N} {f : N → ℝ} {x : M}
    (hf : h.TemporalAt f (F x)) (cd : CdAt M N 1 F x)
    (k : ∀ v, g.causal x v → v ≠ 0 →
      h.causal (F x) (jac M N F x *ᵥ v) ∧ jac M N F x *ᵥ v ≠ 0) :
    g.TemporalAt (f ∘ F) x

  reverse_temporalAt {M : Mfd 4} {g : Lor M} {f : M → ℝ} {x : M}
    (hf : g.TemporalAt f x) :
    g.reverse.TemporalAt (-f) x

  timelikeOn_reparam {M : Mfd 4} {g : Lor M} {p : ℝ → M} {I J : Set ℝ} {φ : ℝ → ℝ}
    (hp : g.TimelikeOn p I) (hi : MapsTo φ J I)
    (hc : ∀ t ∈ J, ContDiffAt ℝ 1 φ t) (hd : ∀ t ∈ J, 0 < deriv φ t) :
    g.TimelikeOn (p ∘ φ) J

  timelikeOn_reverse {M : Mfd 4} {g : Lor M} {p : ℝ → M} {I : Set ℝ}
    (hp : g.TimelikeOn p I) :
    g.reverse.TimelikeOn (fun t => p (-t)) ((fun t => -t) ⁻¹' I)

  causalOn_reverse {M : Mfd 4} {g : Lor M} {p : ℝ → M} {I : Set ℝ}
    (hp : g.CausalOn p I) :
    g.reverse.CausalOn (fun t => p (-t)) ((fun t => -t) ⁻¹' I)

  causalOn_of_hasVelWithinAt {M : Mfd 4} {g : Lor M} {p : ℝ → M} {I : Set ℝ}
    (hv : ∀ t ∈ I, ∃ v, HasVelWithinAt M p v I t ∧ g.causal (p t) v) :
    g.CausalOn p I

  causalOn_of_vel {M : Mfd 4} {g : Lor M} {p : ℝ → M} {I : Set ℝ}
    (hc : ∀ t ∈ I, CdAt line M 1 p t)
    (hv : ∀ t ∈ I, g.causal (p t) (vel M p t)) :
    g.CausalOn p I

  timelikeGerm_velocity {M : Mfd 4} {g : Lor M} {p : ℝ → M} {I : Set ℝ} {t : ℝ}
    (hp : g.TimelikeGerm p I t) (ht : t ∈ I) (hg : (g.cone (p t)).Good) :
    ∃ v, HasVelWithinAt M p v I t ∧ g.time (p t) v

  timelikeOn_causalOn {M : Mfd 4} {g : Lor M} {p : ℝ → M} {I : Set ℝ}
    (hp : g.TimelikeOn p I) (hg : ∀ t ∈ I, (g.cone (p t)).Good) :
    g.CausalOn p I

  causalOn_of_deriv {g : Lor (flat 4)} {p : ℝ → V 4} {I : Set ℝ}
    (hc : ∀ t ∈ I, DifferentiableAt ℝ p t)
    (hv : ∀ t ∈ I, g.causal (p t) (deriv p t)) :
    g.CausalOn p I

  timelikeOn_of_deriv {g : Lor (flat 4)} {p : ℝ → V 4} {I : Set ℝ}
    (hc : ∀ t ∈ I, ContDiffAt ℝ 1 p t)
    (hv : ∀ t ∈ I, g.time (p t) (deriv p t)) :
    g.TimelikeOn p I

alias CausalOn.map := PathCalc.map_causalOn
alias TimelikeOn.map := PathCalc.map_timelikeOn
alias TemporalAt.pull := PathCalc.pull_temporalAt
alias TemporalAt.reverse := PathCalc.reverse_temporalAt
alias TimelikeOn.reparam := PathCalc.timelikeOn_reparam
alias TimelikeOn.reverse := PathCalc.timelikeOn_reverse
alias CausalOn.reverse := PathCalc.causalOn_reverse
alias CausalOn.of_hasVelWithinAt := PathCalc.causalOn_of_hasVelWithinAt
alias CausalOn.of_vel := PathCalc.causalOn_of_vel
alias TimelikeGerm.velocity := PathCalc.timelikeGerm_velocity
alias TimelikeOn.causalOn := PathCalc.timelikeOn_causalOn
alias CausalOn.of_deriv := PathCalc.causalOn_of_deriv
alias TimelikeOn.of_deriv := PathCalc.timelikeOn_of_deriv

variable {M N : Mfd 4} {g : Lor M} {h : Lor N}
  {a b : ℝ} {p : ℝ → M} {I : Set ℝ} {U : Set M} {W : Set N}
  {x y z : M} {f : M → ℝ}

lemma CausalOn.join_Icc {c : ℝ}
    (hl : g.CausalOn p (Icc a b)) (hr : g.CausalOn p (Icc b c)) :
    g.CausalOn p (Icc a c) :=
  .join (t := b) (hl.mono fun _ h => ⟨h.1.1, h.2⟩) (hr.mono fun _ h => ⟨h.2, h.1.2⟩)

lemma TimelikeOn.join_Icc {c : ℝ}
    (hl : g.TimelikeOn p (Icc a b)) (hr : g.TimelikeOn p (Icc b c)) :
    g.TimelikeOn p (Icc a c) :=
  .join (t := b) (hl.mono fun _ h => ⟨h.1.1, h.2⟩) (hr.mono fun _ h => ⟨h.2, h.1.2⟩)

lemma CausalOn.causal_of_le (hp : g.CausalOn p I)
    (m : MapsTo p I U) (hab : a ≤ b) (sub : Icc a b ⊆ I) :
    g.Causal U (p a) (p b) :=
  (hp.mono sub).causal hab (m.mono_left sub)

lemma Causal.test_le (hxy : g.Causal U x y) (hf : ∀ x ∈ U, g.WTimeAt f x) :
    f x ≤ f y := by
  obtain ⟨_, hp, m, rfl, rfl⟩ := hxy
  exact hp.test_le f zero_le_one Subset.rfl fun t ht => hf _ (m ht)

lemma Causal.temporal_le (hxy : g.Causal U x y) (hf : g.TemporalOn f U) :
    f x ≤ f y :=
  hxy.test_le fun x hx => (hf x hx).wTimeAt

lemma Causal.exit_or {V : Set M}
    (hxy : g.Causal U x y) (hv : IsOpen V) (hx : x ∈ V) :
    g.Causal (U ∩ V) x y ∨
      ∃ z ∈ frontier V, g.Causal (U ∩ closure V) x z ∧ g.Causal U z y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  by_cases h : ∀ t ∈ Icc 0 1, p t ∈ V
  · exact .inl (hp.causal zero_le_one fun t ht => ⟨m ht, h t ht⟩)
  right
  obtain ⟨t, h⟩ := not_forall.mp h
  obtain ⟨ht, n⟩ := Classical.not_imp.mp h
  obtain ⟨z, hz, l, r⟩ :=
    (hp.causal_of_le m ht.1 (Icc_subset_Icc le_rfl ht.2)).exit hv hx n
  exact ⟨z, hz, l, r.trans (hp.causal_of_le m ht.2 (Icc_subset_Icc ht.1 le_rfl))⟩

lemma CausalOn.of_interior (hp : g.CausalOn p (interior I)) (hc : ContinuousOn p I) :
    g.CausalOn p I := by
  refine ⟨hc, ?_⟩
  intro f a b hab sub hf
  rcases hab.eq_or_lt with rfl|lt
  · exact le_rfl
  have lim (t) (ht : t ∈ Icc a b) : Tendsto (fun u => f (p u)) (𝓝[Ioo a b] t) (𝓝 (f (p t))) :=
    ((continuousWithinAt_univ f _).mp (hf _ ht).cdAt.1).tendsto.comp
      ((hc t (sub ht)).mono (Ioo_subset_Icc_self.trans sub))
  have la := lim a (left_mem_Icc.mpr hab)
  have lb := lim b (right_mem_Icc.mpr hab)
  rw [nhdsWithin_Ioo_eq_nhdsGT lt] at la
  rw [nhdsWithin_Ioo_eq_nhdsLT lt] at lb
  have s := interior_mono sub
  rw [interior_Icc] at s
  refine le_of_tendsto la ?_
  filter_upwards [Ioo_mem_nhdsGT lt] with u hu
  refine ge_of_tendsto lb ?_
  filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
  exact hp.test_le f hv.1.le ((Icc_subset_Ioo hu.1 hv.2).trans s) fun t ht =>
    hf t (Icc_subset_Icc hu.1.le hv.2.le ht)

lemma CausalOn.of_Ioo (hp : g.CausalOn p (Ioo a b)) (hc : ContinuousOn p (Icc a b)) :
    g.CausalOn p (Icc a b) :=
  .of_interior (by rwa [interior_Icc]) hc

private lemma revrev : g.reverse.reverse = g := by
  cases g with | mk c =>
  unfold Lor.reverse
  simp only
  congr 1
  funext x
  refine Cone.ext rfl ?_
  funext v
  change (c x).time (- - v) = _
  rw [neg_neg]

section Calculus
variable [PathCalc]

lemma Causal.map {F : M → N} (hxy : g.Causal U x y) (m : MapsTo F U W)
    (cd : ∀ x ∈ U, CdAt M N 1 F x)
    (k : ∀ x ∈ U, ∀ v, g.causal x v → h.causal (F x) (jac M N F x *ᵥ v)) :
    h.Causal W (F x) (F y) := by
  obtain ⟨p, hp, mp, rfl, rfl⟩ := hxy
  exact ⟨_, hp.map (fun _ ht => cd _ (mp ht)) (fun _ ht => k _ (mp ht)), m.comp mp, rfl, rfl⟩

lemma Chron.map {F : M → N} (hxy : g.Chron U x y) (m : MapsTo F U W)
    (cd : ∀ x ∈ U, CdAt M N 1 F x)
    (k : ∀ x ∈ U, ∀ v, g.time x v → h.time (F x) (jac M N F x *ᵥ v)) :
    h.Chron W (F x) (F y) := by
  obtain ⟨p, hp, mp, rfl, rfl⟩ := hxy
  exact ⟨_, hp.map (fun _ ht => cd _ (mp ht)) (fun _ ht => k _ (mp ht)), m.comp mp, rfl, rfl⟩

lemma TimelikeOn.chron (hp : g.TimelikeOn p (Icc a b)) (hab : a < b)
    (m : MapsTo p (Icc a b) U) : g.Chron U (p a) (p b) := by
  let φ : ℝ → ℝ := AffineMap.lineMap a b
  have hm : Monotone φ := AffineMap.lineMap_mono hab.le
  have hs : MapsTo φ (Icc 0 1) (Icc a b) := by
    simpa [φ] using hm.mapsTo_Icc (a := 0) (b := 1)
  refine ⟨p ∘ φ, hp.reparam hs (fun _ _ => (AffineMap.contDiff_lineMap _ _).contDiffAt)
    ?_, m.comp hs, by simp [φ], by simp [φ]⟩
  intro t _
  simpa only [φ, AffineMap.hasDerivAt_lineMap.deriv] using sub_pos.mpr hab

lemma TimelikeOn.chron_of_lt (hp : g.TimelikeOn p I)
    (m : MapsTo p I U) (hab : a < b) (sub : Icc a b ⊆ I) :
    g.Chron U (p a) (p b) :=
  (hp.mono sub).chron hab (m.mono_left sub)

lemma Chron.causal' (hxy : g.Chron U x y) (hg : ∀ x ∈ U, (g.cone x).Good) :
    g.Causal U x y := by
  obtain ⟨p, hp, m, e⟩ := hxy
  exact ⟨p, hp.causalOn fun _ ht => hg _ (m ht), m, e⟩

lemma Chron.causal (hxy : g.Chron U x y) (hg : g.GoodOn U) : g.Causal U x y :=
  hxy.causal' hg.good

lemma Chron.trans (h : g.Chron U x y) (k : g.Chron U y z) : g.Chron U x z := by
  obtain ⟨p, hp, mp, rfl, e⟩ := h
  obtain ⟨q, hq, mq, e', rfl⟩ := k
  let φ (t : ℝ) := t - 1
  have hl : Icc 0 2 ∩ Iic 1 ⊆ Icc (0:ℝ) 1 := fun _ ht => ⟨ht.1.1, ht.2⟩
  have hr : MapsTo φ (Icc 0 2 ∩ Ici 1) (Icc 0 1) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_iff_le_add.mpr (by rw [one_add_one_eq_two]; exact ht.1.2)⟩
  have eq : p 1 = (q ∘ φ) 1 := by simpa [φ] using e.trans e'.symm
  have hqr := hq.reparam hr (fun _ _ => contDiffAt_id.sub contDiffAt_const)
    (fun _ _ => by simp [φ])
  have r := ((hp.mono hl).splice hqr eq).chron (show (0:ℝ) < 2 by norm_num)
    (mapsTo_splice (mp.mono_left hl) (mq.comp hr))
  rw [splice_left zero_le_one, splice_right eq (show (1:ℝ) ≤ 2 by norm_num)] at r
  simpa [φ, ← one_add_one_eq_two] using r

lemma Chron.of_local (h : g.Chron U x y) (R : M → M → Prop)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (k : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∀ a b, g.Chron (U ∩ V) a b → R a b) :
    R x y := by
  obtain ⟨p, hp, mp, rfl, rfl⟩ := h
  refine chain_Icc_of_local (fun a b => R (p a) (p b)) zero_lt_one (fun i => trans i) ?_
  intro t ht
  obtain ⟨V, vn, vk⟩ := k _ (mp ht)
  refine ⟨Icc 0 1 ∩ p ⁻¹' V, inter_mem self_mem_nhdsWithin
    ((hp.continuousOn _ ht) vn), ?_⟩
  intro a b hab s
  exact vk _ _ ((hp.mono (s.trans inter_subset_left)).chron hab fun _ ht =>
    ⟨mp (s ht).1, (s ht).2⟩)

lemma Chron.split_left {V : Set M}
    (hxy : g.Chron U x y) (hv : V ∈ 𝓝[U] x) :
    ∃ z, g.Chron (U ∩ V) x z ∧ g.Chron U z y := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  have hc := (hp.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).tendsto_nhdsWithin m
  rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at hc
  obtain ⟨t, ht, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (inter_mem (Ico_mem_nhdsGE zero_lt_one) (hc hv))
  have lt := (sub (right_mem_Icc.mpr ht.le)).1.2
  have l := Icc_subset_Icc (le_refl (0:ℝ)) lt.le
  exact ⟨p t, (hp.mono l).chron ht (fun _ hs => ⟨m (l hs), (sub hs).2⟩),
    hp.chron_of_lt m lt (Icc_subset_Icc ht.le le_rfl)⟩

lemma Causal.reverse (hxy : g.Causal U x y) : g.reverse.Causal U y x := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  have s : MapsTo (fun t : ℝ => -t) (Icc (-1) 0) (Icc 0 1) :=
    fun _ ht => ⟨neg_nonneg.mpr ht.2, neg_le.mpr ht.1⟩
  simpa using (hp.reverse.mono s).causal (by norm_num) (m.comp s)

lemma Chron.reverse (hxy : g.Chron U x y) : g.reverse.Chron U y x := by
  obtain ⟨p, hp, m, rfl, rfl⟩ := hxy
  have s : MapsTo (fun t : ℝ => -t) (Icc (-1) 0) (Icc 0 1) :=
    fun _ ht => ⟨neg_nonneg.mpr ht.2, neg_le.mpr ht.1⟩
  simpa using (hp.reverse.mono s).chron (by norm_num) (m.comp s)

lemma Causal.of_reverse (hxy : g.reverse.Causal U x y) : g.Causal U y x := by
  simpa only [revrev] using hxy.reverse

lemma Chron.of_reverse (hxy : g.reverse.Chron U x y) : g.Chron U y x := by
  simpa only [revrev] using hxy.reverse

lemma Chron.split_right {V : Set M}
    (hxy : g.Chron U x y) (hv : V ∈ 𝓝[U] y) :
    ∃ z, g.Chron U x z ∧ g.Chron (U ∩ V) z y := by
  obtain ⟨z, r, l⟩ := hxy.reverse.split_left hv
  exact ⟨z, l.of_reverse, r.of_reverse⟩

lemma Chron.split (hxy : g.Chron U x y) :
    ∃ z, g.Chron U x z ∧ g.Chron U z y := by
  simpa using hxy.split_left self_mem_nhdsWithin

lemma TemporalOn.reverse (hf : g.TemporalOn f U) : g.reverse.TemporalOn (-f) U :=
  fun x hx => (hf x hx).reverse

lemma Causal.enter {V : Set M}
    (hxy : g.Causal U x y) (hv : IsOpen V) (hx : x ∉ V) (hy : y ∈ V) :
    ∃ z ∈ frontier V, g.Causal U x z ∧ g.Causal (U ∩ closure V) z y := by
  obtain ⟨z, hz, r, l⟩ := hxy.reverse.exit hv hy hx
  exact ⟨z, hz, l.of_reverse, r.of_reverse⟩

lemma Causal.of_vel (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, CdAt line M 1 p t)
    (m : MapsTo p (Icc a b) U)
    (hv : ∀ t ∈ Icc a b, g.causal (p t) (vel M p t)) :
    g.Causal U (p a) (p b) :=
  (CausalOn.of_vel hc hv).causal hab m

lemma Chron.of_vel (hab : a < b)
    (hc : ∀ t ∈ Icc a b, CdAt line M 1 p t)
    (m : MapsTo p (Icc a b) U)
    (hv : ∀ t ∈ Icc a b, g.time (p t) (vel M p t)) :
    g.Chron U (p a) (p b) :=
  (TimelikeOn.of_vel hc hv).chron hab m

section Flat
variable {G : Lor (flat 4)} {q : ℝ → V 4} {S : Set (V 4)} {u v : V 4}

lemma Causal.of_deriv (hab : a ≤ b)
    (hc : ∀ t ∈ Icc a b, DifferentiableAt ℝ q t)
    (m : MapsTo q (Icc a b) S)
    (hv : ∀ t ∈ Icc a b, G.causal (q t) (deriv q t)) :
    G.Causal S (q a) (q b) :=
  (CausalOn.of_deriv hc hv).causal hab m

lemma Chron.of_deriv (hab : a < b)
    (hc : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 q t)
    (m : MapsTo q (Icc a b) S)
    (hv : ∀ t ∈ Icc a b, G.time (q t) (deriv q t)) :
    G.Chron S (q a) (q b) :=
  (TimelikeOn.of_deriv hc hv).chron hab m

lemma Causal.of_segment (sub : segment ℝ u v ⊆ S)
    (hv : ∀ z ∈ segment ℝ u v, G.causal z (v - u)) :
    G.Causal S u v := by
  rw [segment_eq_image_lineMap] at sub hv
  rw [← AffineMap.lineMap_apply_zero (k := ℝ) u v]
  nth_rw 2 [← AffineMap.lineMap_apply_one (k := ℝ) u v]
  refine .of_deriv zero_le_one (fun _ _ => AffineMap.hasDerivAt_lineMap.differentiableAt)
    (mapsTo_iff_image_subset.2 sub) ?_
  intro t ht
  rw [AffineMap.hasDerivAt_lineMap.deriv]
  exact hv _ ⟨t, ht, rfl⟩

lemma Chron.of_segment (sub : segment ℝ u v ⊆ S)
    (hv : ∀ z ∈ segment ℝ u v, G.time z (v - u)) :
    G.Chron S u v := by
  rw [segment_eq_image_lineMap] at sub hv
  rw [← AffineMap.lineMap_apply_zero (k := ℝ) u v]
  nth_rw 2 [← AffineMap.lineMap_apply_one (k := ℝ) u v]
  refine .of_deriv zero_lt_one (fun _ _ => (AffineMap.contDiff_lineMap _ _).contDiffAt)
    (mapsTo_iff_image_subset.2 sub) ?_
  intro t ht
  rw [AffineMap.hasDerivAt_lineMap.deriv]
  exact hv _ ⟨t, ht, rfl⟩

end Flat
end Calculus

/-- Relation holds on short displacements (with one end at x) in an open cone. -/
def HoldsAlong (R : M → M → Prop) (U : Set M) (x : M) (v : V 4) :=
  ∃ D ∈ 𝓝 v, ∀ᶠ y in 𝓝[U] x, ∀ c : ℝ, c • (M.chart x y - M.chart x x) ∈ D →
    (0 < c → R x y) ∧ (c < 0 → R y x)

class PathTheory : Prop extends PathCalc where
  -- Also accessible directly in the metric API
  good_reverse {M : Mfd 4} {g : Lor M} {U : Set M}
    (hg : g.GoodOn U) : g.reverse.GoodOn U

  exists_temporalAt {M : Mfd 4} {g : Lor M} {x : M} (hg : (g.cone x).Good) :
    ∃ f, g.TemporalAt f x

  eventually_temporalAt {M : Mfd 4} {g : Lor M} {U : Set M} {τ : M → ℝ} {x : M}
    (hτ : g.TemporalAt τ x) (hg : g.GoodOn U) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[U] x, g.TemporalAt τ y

  perturb_temporalAt {M : Mfd 4} {g : Lor M} {x : M} {τ f : M → ℝ}
    (hτ : g.TemporalAt τ x) (hg : (g.cone x).Good) (hf : CdAt M line 1 f x) :
    ∀ᶠ ε : ℝ in 𝓝 0, g.TemporalAt (fun y => τ y + ε * f y) x

  perturb_temporalOn {M : Mfd 4} {g : Lor M} {U : Set M} {τ f : M → ℝ}
    (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) (hc : IsCompact U)
    (hf : ∀ x ∈ U, CdAt M line 1 f x) :
    ∀ᶠ ε : ℝ in 𝓝 0, g.TemporalOn (fun y => τ y + ε * f y) U

  limit_temporalAt {M : Mfd 4} {g : Lor M} {τ : M → ℝ} {x : M}
    {ι : Type} {l : Filter ι} {G : ι → Lor M} {X : ι → M}
    (hτ : g.TemporalAt τ x) (lim : g.ConeLimit l G X x) :
    ∀ᶠ i in l, (G i).TemporalAt τ (X i)

  temporal_lt_causal {M : Mfd 4} {g : Lor M} {τ : M → ℝ} {U : Set M} {x y : M}
    (h : g.Causal U x y) (hg : g.GoodOn U) (hτ : g.TemporalOn τ U) (hne : x ≠ y) :
    τ x < τ y

  temporal_lt_chron {M : Mfd 4} {g : Lor M} {τ : M → ℝ} {U : Set M} {x y : M}
    (h : g.Chron U x y) (hg : g.GoodOn U) (hτ : g.TemporalOn τ U) :
    τ x < τ y

  /-- Causality persists in a continuous limit of curves and metrics.
  `lim` includes continuous convergence of P to p in its `base` field. -/
  causalOn_limit {M : Mfd 4} {g : Lor M} {U : Set M} {p : ℝ → M} {I : Set ℝ}
    {ι : Type} {l : Filter ι} [l.NeBot]
    {G : ι → Lor M} {P : ι → ℝ → M} {J : ι → Set ℝ}
    (hg : g.GoodOn U) (m : MapsTo p I U) (hp : ContinuousOn p I)
    (hP : ∀ᶠ i in l, (G i).CausalOn (P i) (J i))
    (hJ : ∀ t ∈ I, ∀ᶠ z in l ×ˢ 𝓝[I] t, z.2 ∈ J z.1)
    (lim : ∀ t ∈ I, g.ConeLimit (l ×ˢ 𝓝[I] t)
      (fun z => G z.1) (fun z => P z.1 z.2) (p t)) :
    g.CausalOn p I

  causal_of_hasVel {M : Mfd 4} {g : Lor M} {U : Set M} {p : ℝ → M} {I : Set ℝ}
    {t : ℝ} {v : V 4}
    (hp : g.CausalOn p I) (hg : g.GoodOn U) (m : MapsTo p I U)
    (ht : I ∈ 𝓝 t) (hv : HasVelAt M p v t) :
    g.causal (p t) v

  /-- Chord induction for causal paths. -/
  of_chords_causal {M : Mfd 4} {g : Lor M} {U : Set M} {x y : M}
    (h : g.Causal U x y) (hg : g.GoodOn U) (hne : x ≠ y)
    (R : M → M → Prop) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (loc : ∀ x ∈ U, ∀ v, g.causal x v → v ≠ 0 → HoldsAlong R U x v) :
    R x y

  /-- Chord induction for timelike paths. -/
  of_chords_chron {M : Mfd 4} {g : Lor M} {U : Set M} {x y : M}
    (h : g.Chron U x y)
    (R : M → M → Prop) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (loc : ∀ x ∈ U, ∀ v, g.time x v → HoldsAlong R U x v) :
    R x y

  /-- Local open cones of timelike displacements, in any chart. -/
  chron_displacement {M : Mfd 4} {g : Lor M} {U : Set M} {x : M}
    {e : OpenPartialHomeomorph M (V 4)} {v : V 4}
    (hg : g.GoodOn U) (hx : U ∈ 𝓝 x) (he : IsChart M 1 e) (hs : x ∈ e.source)
    (hv : (g.inChart e).time (e x) v) :
    ∃ B ∈ 𝓝 x, ∃ D ∈ 𝓝 v, ∀ y ∈ B, ∀ z ∈ B, ∀ c : ℝ, 0 < c →
      c • (e z - e y) ∈ D → g.Chron U y z

  chron_displacement' {M : Mfd 4} {g : Lor M} {U : Set M} {x : M} {v : V 4}
    (hg : g.GoodOn U) (hx : U ∈ 𝓝 x) (hv : g.time x v) :
    ∃ B ∈ 𝓝 x, ∃ D ∈ 𝓝 v, ∀ y ∈ B, ∀ z ∈ B, ∀ c : ℝ, 0 < c →
      c • (M.chart x z - M.chart x y) ∈ D → g.Chron U y z

  eventually_chron_of_hasVel {M : Mfd 4} {g : Lor M} {U : Set M}
    {p q : ℝ → M} {t : ℝ} {v w : V 4}
    (hg : g.GoodOn U) (hp : HasVelAt M p v t) (hq : HasVelAt M q w t)
    (he : p t = q t) (hu : U ∈ 𝓝 (p t)) (hv : g.time (p t) (w - v)) :
    ∀ᶠ s in 𝓝[>] t, g.Chron U (p s) (q s)

  frequent_chron {M : Mfd 4} {g : Lor M} {U : Set M} {x : M}
    (hg : g.GoodOn U) (hx : U ∈ 𝓝 x) :
    (∃ᶠ y in 𝓝 x, g.Chron U x y) ∧ (∃ᶠ y in 𝓝 x, g.Chron U y x)

  /-- Sending all nonzero future vectors to timelike forces chronology. -/
  causal_map_strict {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {W : Set N}
    {x y : M} {F : M → N}
    (hxy : g.Causal U x y) (hne : x ≠ y) (hg : g.GoodOn U) (hh : h.GoodOn W)
    (ho : IsOpen W) (m : MapsTo F U W) (cd : ∀ x ∈ U, CdAt M N 1 F x)
    (k : ∀ x ∈ U, ∀ v, g.causal x v → v ≠ 0 → h.time (F x) (jac M N F x *ᵥ v)) :
    h.Chron W (F x) (F y)

export PathTheory (exists_temporalAt causalOn_limit)
alias TemporalAt.eventually := PathTheory.eventually_temporalAt
alias TemporalAt.perturb := PathTheory.perturb_temporalAt
alias TemporalOn.perturb := PathTheory.perturb_temporalOn
alias TemporalAt.eventually_limit := PathTheory.limit_temporalAt
alias Causal.temporal_lt := PathTheory.temporal_lt_causal
alias Chron.temporal_lt := PathTheory.temporal_lt_chron
alias CausalOn.causal_of_hasVel := PathTheory.causal_of_hasVel
alias Causal.of_chords := PathTheory.of_chords_causal
alias Chron.of_chords := PathTheory.of_chords_chron
alias Causal.map_strict := PathTheory.causal_map_strict
namespace GoodOn
export PathTheory (chron_displacement chron_displacement' eventually_chron_of_hasVel frequent_chron)
end GoodOn

variable [PathTheory]

/-- Transfer local robustness for timelike displacements to robustness
(with both endpoints free to vary) for the chronological relation.
Useful also in regions with boundary and with varying metrics. -/
lemma Chron.stable_of_local {ι : Type*} {l : Filter ι}
    (hxy : g.Chron U x y) (P : ι → M → M → Prop)
    (trans : ∀ i, ∀ {x y z}, P i x y → P i y z → P i x z)
    (loc : ∀ x ∈ U, ∀ v, g.time x v →
      ∃ B ∈ 𝓝[U] x, ∃ D ∈ 𝓝 v,
        ∀ᶠ i in l, ∀ y ∈ B, ∀ z ∈ B, ∀ c : ℝ, 0 < c →
          c • (M.chart x z - M.chart x y) ∈ D → P i y z) :
    ∃ A ∈ 𝓝[U] x, ∃ B ∈ 𝓝[U] y, ∀ᶠ i in l, ∀ y ∈ A, ∀ z ∈ B, P i y z := by
  let R x y := y ∈ U ∧
    ∃ A ∈ 𝓝[U] x, ∃ B ∈ 𝓝[U] y, ∀ᶠ i in l, ∀ y ∈ A, ∀ z ∈ B, P i y z
  refine (hxy.of_chords R ?_ ?_).2
  · rintro x y z ⟨hy, A, an, _, bn, h⟩ ⟨hz, _, cn, D, dn, k⟩
    refine ⟨hz, A, an, D, dn, ?_⟩
    filter_upwards [h, k] with i hi ki
    exact fun _ ha _ hd => trans i (hi _ ha _ (mem_of_mem_nhdsWithin hy bn))
      (ki _ (mem_of_mem_nhdsWithin hy cn) _ hd)
  intro x hx v hv
  obtain ⟨B, bn, D, dn, loc⟩ := loc x hx v hv
  let e := M.chart x
  have step {y z} (hz : z ∈ U) (ys : y ∈ e.source) (zs : z ∈ e.source)
      (yb : B ∈ 𝓝[U] y) (zb : B ∈ 𝓝[U] z)
      {c : ℝ} (cp : 0 < c) (hd : c • (e z - e y) ∈ interior D) :
      R y z := by
    let F (p : M × M) := c • (e p.2 - e p.1)
    have hc : ContinuousAt F (y, z) := (continuousAt_const (y := c)).smul
      (((e.continuousAt zs).comp (x := (y,z)) continuousAt_snd).sub
       ((e.continuousAt ys).comp (x := (y,z)) continuousAt_fst))
    obtain ⟨A, an, C, cn, sub⟩ := mem_nhds_prod_iff.mp
      (hc (mem_interior_iff_mem_nhds.mp hd))
    refine ⟨hz, A ∩ B, inter_mem (mem_nhdsWithin_of_mem_nhds an) yb,
      C ∩ B, inter_mem (mem_nhdsWithin_of_mem_nhds cn) zb, ?_⟩
    filter_upwards [loc] with i hi
    intro p hp q hq
    exact hi p hp.2 q hq.2 c cp (sub (a := (p,q)) ⟨hp.1, hq.1⟩)
  refine ⟨interior D, interior_mem_nhds.mpr dn, ?_⟩
  have xs := M.mem x
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds xs),
    eventually_eventually_nhdsWithin.mpr bn] with y hy ys yb
  intro c hd
  refine ⟨fun cp => step hy xs ys bn yb cp hd, fun cn => ?_⟩
  apply step hx ys xs yb bn (neg_pos.mpr cn)
  rwa [neg_smul, ← smul_neg, neg_sub]

lemma Chron.eventually (hxy : g.Chron U x y) (hg : g.GoodOn U) (ho : IsOpen U) :
    ∀ᶠ z in 𝓝 (x, y), g.Chron U z.1 z.2 := by
  let P (_ : Unit) := g.Chron U
  obtain ⟨A, an, B, bn, ev⟩ := hxy.stable_of_local (l := pure ()) P
    (fun _ _ _ _ h => Chron.trans h) fun x hx _ hv => by
      obtain ⟨B, bn, D, dn, h⟩ := hg.chron_displacement' (ho.mem_nhds hx) hv
      exact ⟨B, mem_nhdsWithin_of_mem_nhds bn, D, dn, eventually_pure.mpr h⟩
  rw [ho.nhdsWithin_eq hxy.left_mem] at an
  rw [ho.nhdsWithin_eq hxy.right_mem] at bn
  exact mem_nhds_prod_iff.mpr ⟨A, an, B, bn, fun _ hz => eventually_pure.mp ev _ hz.1 _ hz.2⟩

lemma Chron.eventually_left (hxy : g.Chron U x y) (hg : g.GoodOn U) (ho : IsOpen U) :
    ∀ᶠ z in 𝓝 x, g.Chron U z y :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hxy.eventually hg ho)

lemma Chron.eventually_right (hxy : g.Chron U x y) (hg : g.GoodOn U) (ho : IsOpen U) :
    ∀ᶠ z in 𝓝 y, g.Chron U x z :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hxy.eventually hg ho)

lemma GoodOn.isOpen_chron (hg : g.GoodOn U) (ho : IsOpen U) :
    IsOpen {z : M × M | g.Chron U z.1 z.2} :=
  isOpen_iff_mem_nhds.mpr fun _ hz => Chron.eventually hz hg ho

lemma GoodOn.exists_temporalOn (hg : g.GoodOn U) (hx : x ∈ U) :
    ∃ W ∈ 𝓝[U] x, ∃ f, g.TemporalOn f W := by
  obtain ⟨f, hf⟩ := exists_temporalAt (hg.good x hx)
  exact ⟨_, hf.eventually hg hx, f, fun _ h => h⟩

lemma TemporalOn.bound {τ : M → ℝ}
    (hτ : g.TemporalOn τ U) (hg : g.GoodOn U) (hc : IsCompact U)
    (hf : ∀ x ∈ U, CdAt M line 1 f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, g.Causal U x y → |f y - f x| ≤ C * (τ y - τ x) := by
  have ev := hτ.perturb hg hc hf
  have neg : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  obtain ⟨ε, hε, hp, hm⟩ :=
    ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))).and
      ((ev.and (neg.eventually ev)).filter_mono nhdsWithin_le_nhds)).exists
  have hε' : 0 < ε := hε
  refine ⟨ε⁻¹, inv_pos.mpr hε', fun x y h => ?_⟩
  rw [le_inv_mul_iff₀ hε', ← abs_of_pos hε', ← abs_mul, abs_le]
  constructor
  · linarith only [h.temporal_le hp]
  · linarith only [h.temporal_le hm]

lemma Chron.exists_right_ne (hxy : g.Chron U x y) (hg : g.GoodOn U) :
    ∃ z, z ≠ x ∧ g.Chron U x z ∧ g.Chron U z y := by
  obtain ⟨V, vn, τ, hτ⟩ := hg.exists_temporalOn hxy.left_mem
  obtain ⟨z, hl, hr⟩ := hxy.split_left vn
  have good : g.GoodOn (U ∩ V) :=
    ⟨fun _ hx => hg.good _ hx.1,
     fun _ hx _ hs => (hg.cont _ hx.1 _ hs).mono inter_subset_left⟩
  have lt := hl.temporal_lt good (hτ.mono inter_subset_right)
  exact ⟨z, ne_of_apply_ne τ lt.ne', hl.mono inter_subset_left, hr⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
