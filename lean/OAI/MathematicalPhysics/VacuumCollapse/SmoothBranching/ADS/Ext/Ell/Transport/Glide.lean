module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorEllTransportDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Sail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Sliding path stress

Contents:
* The offset compensation argument
* Accumulating arcs
* Sliding through path stress
* Conclusion at `Transport.kTheory`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false
public section
noncomputable section
open scoped Extensions.Matrix Ultra.Grow

/-!
## Moving the ray offset

To show sliding analyticity for one kernel slice, change the offset
integration variable. When the rays have already spread enough we
can keep the source position unchanged by an offset translation.
Earlier along the ray we move the source position too; the whole
excursion is still short enough to stay within the disc being moved.
Crucially the required offset change stays small even then, by the
difference estimate from analyticity.
-/

section
open ZoomCalc
open scoped Matrix

variable [Zoom]

structure Tick (e p : ℝ) (x : KV 4) (v : K → KV 4 → KV 4) (F : KFieldV) : Prop where
  pos : 0 < e
  deep : 0 ≤ p
  hol : Hol (Function.uncurry v) (delta ×ˢ disc p x)
  price : ∀ t ∈ delta, ∀ y ∈ disc p x, Price (p + 12*e) (v t y)
  moves : Moves p x v F

namespace Tick
variable {e p : ℝ} {x : KV 4} {v : K → KV 4 → KV 4} {F : KFieldV}
  (h : Tick e p x v F)
include h

variable [ArcTheory]

/-- Compensation at an offset slice. The condition on `b` and `σ`
just says that travel is bounded by spread divided by clearance. -/
lemma compensate {b : KV 4} {σ : K}
    (hb : ∀ r, Price r σ → Price (r - e) b) :
    ∃ w : K → KV 4 → KV 4,
      Hol (Function.uncurry w) (delta ×ˢ disc (-e) 0) ∧
      (∀ t ∈ delta, ∀ z ∈ disc (-e) 0, Price (6*e) (w t z)) ∧
      ∀ z ∈ disc (-e) 0, ∃ u : K → KV 4, Arc u ∧
        (∀ t ∈ delta, Price (6*e) (u t)) ∧
        (∀ t ∈ delta, v t x - σ • w t z = u t) ∧
        Arc (fun t => F (x - (b + σ • z) + u t)) := by
  let S := delta ×ˢ disc (-e) (0:KV 4)
  have e0 := h.pos
  have p0 := h.deep
  have hv : Hol (fun a => v a.1 x) S :=
    h.hol.comp (Hol.id.fst.pair (.const x)) (fun _ ha => ⟨ha.1, mem_disc_self⟩)
  by_cases lo : Low (p + 2*e) σ
  · refine ⟨fun t _ => σ⁻¹ • v t x, (Hol.const _).smul hv, ?_, ?_⟩
    · exact fun _ ht _ _ => (lo.inv.smul (h.price _ ht x mem_disc_self)).mono (by linarith)
    · exact fun z _ => ⟨fun _ => 0, .const _, fun _ _ => .zero,
        fun _ _ => by rw [smul_inv_smul₀ lo.ne_zero, sub_self], .const _⟩
  have hi : High (p + 2*e) σ := not_not.mp lo
  let a z := x - (b + σ • z)
  have ax {z} (hz : z ∈ disc (-e) 0) {r} (g : Price r σ) :
      Price (r-e) (x - a z) := by
    have hz' : High (-e) (z - 0) := hz
    rw [sub_zero] at hz'
    rw [show x - a z = _ from sub_sub_cancel _ _]
    exact (hb _ g).add ((g.smul hz'.price).mono (by linarith))
  have am {z} (hz : z ∈ disc (-e) 0) : a z ∈ disc p x :=
    ((ax hz hi.price).high (by linarith)).sub_symm
  have ha : Hol (fun q => v q.1 (a q.2)) S :=
    h.hol.comp (Hol.id.fst.pair
      ((Hol.const _).sub ((Hol.const _).add ((Hol.const _).smul Hol.id.snd))))
      (fun _ h => ⟨h.1, am h.2⟩)
  refine ⟨fun t z => σ⁻¹ • (v t x - v t (a z)), (Hol.const _).smul (hv.sub ha), ?_, ?_⟩
  · intro t ht z hz
    beta_reduce
    by_cases hs : σ = 0
    · rw [hs, inv_zero, zero_smul]
      exact .zero
    obtain ⟨r, g⟩ := exists_exact hs
    have ho : Hol (v t) (disc p x) :=
      h.hol.comp ((Hol.const t).pair Hol.id) (fun _ h => ⟨ht, h⟩)
    have diff := ho.price_sub_disc (h.price t ht) mem_disc_self (am hz) (ax hz g.price)
    exact (g.low.inv.smul diff).mono (by linarith)
  · intro z hz
    refine ⟨fun t => v t (a z),
      h.hol.arc (Arc.id.pair (.const _)) (fun _ h => ⟨h, am hz⟩),
      fun _ ht => (h.price _ ht _ (am hz)).mono (by linarith), ?_, h.moves _ (am hz)⟩
    intro t _
    beta_reduce
    by_cases hs : σ = 0
    · have he : x = a z := eq_of_price fun p =>
        (ax hz (show Price (p+e) σ from hs.symm ▸ Price.zero)).mono (by linarith)
      rw [← he, sub_self, smul_zero, smul_zero, sub_zero]
    rw [smul_inv_smul₀ hs, sub_sub_cancel]

variable [IntegrationTheory] [GenericTheory] [ChangeTheory]

@[expose] def shifted (y b : KV 4) (σ : K) (z : KV 4) : KV 4 :=
  y - (b + σ • z)

@[expose] def integrand (F : KFieldV) (A : KV 4 × KV 4 → KMat 4 4)
    (i : Fin 4) (b : KV 4) (σ : K) (y z : KV 4) :=
  F (shifted y b σ z) i • A (shifted y b σ z, z)

lemma slice {A : KV 4 × KV 4 → KMat 4 4}
    (lf : Lifts F) (la : Lifts A)
    (ha : ∀ q, Hol A (disc (4*e) q))
    {s : Set (KV 4)} (cs : CompactZ s) (hs : ∀ z ∈ s, Price 0 z)
    (sa : ∀ y z, A (y, z) ≠ 0 → z ∈ s)
    {b : KV 4} {σ : K} (hb : ∀ r, Price r σ → Price (r - e) b)
    (i : Fin 4) :
    Arc fun t => integralZ volumeZ (integrand F A i b σ (x + v t x)) := by
  obtain ⟨w, hw, pw, m⟩ := h.compensate hb
  have e0 := h.pos
  apply arc_moving_disc hw (fun _ ht => ⟨_, by linarith, pw _ ht⟩)
  · intro t _
    have l : LiftsOn (shifted (x + v t x) b σ) (disc (-e) 0) :=
      .sub (.const _) (.add (.const _) (.smul (.const _) .id))
    exact ((lf.comp l (Set.mapsTo_univ ..)).apply i).smul
      (la.comp (l.pair .id) (Set.mapsTo_univ ..))
  · intro t _
    refine ⟨s, cs, ?_, ?_⟩
    · intro z hz
      change High _ (z - 0)
      rw [sub_zero]
      exact (hs z hz).high (by linarith)
    · intro z hz
      apply sa (shifted (x + v t x) b σ z)
      exact fun e => hz (by rw [integrand, e, smul_zero])
  · intro z hz
    obtain ⟨u, au, pu, eu, mu⟩ := m z hz
    let y := shifted x b σ z
    have aw : Arc (w · z) :=
      hw.arc (Arc.id.pair (.const z)) (fun _ ht => ⟨ht, hz⟩)
    have aa : Arc fun t => A (y + u t, z + w t z) := by
      apply (ha (y, z)).arc (((Arc.const _).add au).pair ((Arc.const _).add aw))
      intro t ht
      change High _ ((y + u t, z + w t z) - (y, z))
      rw [Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
      exact ((pu _ ht).pair (pw _ ht _ hz)).high (by linarith)
    refine ((mu.apply i).smul aa).congr fun t ht => ?_
    have e : shifted (x + v t x) b σ (z + w t z) = y + u t := by
      rw [shifted, smul_add, ← add_assoc, add_sub_add_comm, eu _ ht]
      rfl
    rw [integrand, e]
    rfl

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [ChangeTheory] in
lemma rotate {M : KMat 4 4} (hm : Price 0 M) (hl : Mᵀ * M = 1)
    (hf : ∀ y, F (M *ᵥ y) = M *ᵥ F y) :
    ∃ w, Tick e p (M *ᵥ x) w F ∧ ∀ t, M *ᵥ (x + v t x) =
      M *ᵥ x + w t (M *ᵥ x) := by
  have hl' : M * Mᵀ = 1 := mul_eq_one_comm.mp hl
  have ht : Price 0 Mᵀ := fun i j => hm j i
  have maps : Set.MapsTo (Mᵀ.mulVec) (disc p (M *ᵥ x)) (disc p x) := by
    rintro y ⟨r, hr, hy⟩
    have g := ht.mulVec hy
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hl, Matrix.one_mulVec, zero_add] at g
    exact g.high hr
  refine ⟨fun t z => M *ᵥ v t (Mᵀ *ᵥ z), ⟨h.pos, h.deep, ?_, ?_, ?_⟩, ?_⟩
  · exact (h.hol.comp (Hol.id.fst.pair (Hol.id.snd.linear (Matrix.toLin' Mᵀ)))
      (fun _ hz => ⟨hz.1, maps hz.2⟩)).linear (Matrix.toLin' M)
  · exact fun _ hs _ hz => (hm.mulVec (h.price _ hs _ (maps hz))).mono (by linarith)
  · intro z hz
    apply ((h.moves _ (maps hz)).linear (Matrix.toLin' M)).congr
    intro t _
    simp only [Matrix.toLin'_apply, ← hf, Matrix.mulVec_add, Matrix.mulVec_mulVec, hl',
      Matrix.one_mulVec]
  · intro t
    simp [Matrix.mulVec_add, hl]

end Tick
end

/-!
## Accumulating arcs

Arcs pass through bounded real linear accumulations (e.g. integration
on a compact interval, even if there is no regularity in the integration
variable to lift). The key condition is arcwise dependence at *every*
hyperindex.
-/

section
open ZoomCalc Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Zoom]

/-- A choice of representatives along an arc. -/
@[expose] def ReadArc (f : K → Hy (Mat 4 4)) : Prop :=
  ∃ F : K → KMat 4 4, Arc F ∧ ∀ t ∈ delta, Reads (F t) (f t)

variable {ι : Type}
local notation "M" => Mat 4 4

namespace ReadArc

structure Sound (S : Set ι) (k : ℝ) (P : (ι → M) → M → Prop) : Prop where
  lin {f g f' g'} (c : ℝ) : P f g → P f' g' → P (f - c • f') (g - c • g')
  sup {f g} : P f g → ∃ i ∈ S, (∀ j ∈ S, ‖f j‖ ≤ ‖f i‖) ∧ ‖g‖ ≤ k * ‖f i‖

private abbrev Idx (S : Hy (Set ι)) := {i : Hy ι // Ev (i ∈ S)}

variable {S : Hy (Set ι)} {P : Hy ((ι → M) → M → Prop)}
    {k : Hy ℝ} {q : ℝ}

private def BindIdx (P : Hy ((ι → M) → M → Prop)) (F : Idx S → KMat 4 4)
    (G : KMat 4 4) : Prop :=
  ∃ f : Hy (ι → M), ∃ g : Hy M, (∀ i, Reads (F i) (f i.1)) ∧ Reads G g ∧ Ev (P f g)

variable (h : Ev (Sound S k P)) (hk : k ≲[thin] stepR q)
include h

private lemma BindIdx.lin {F F' : Idx S → KMat 4 4} {G G' : KMat 4 4}
    (u : BindIdx P F G) (v : BindIdx P F' G') (c : K) : BindIdx P (F - c • F') (G - c • G') := by
  obtain ⟨f, _, a, b, d⟩ := u
  obtain ⟨f', _, e, g, j⟩ := v
  obtain ⟨r, t⟩ := exists_reads c
  exact ⟨f - r • f', _, fun i => (a i).sub (t.smul (e i)), b.sub (t.smul g),
    ((h.and d).and j).mono fun ⟨⟨s, d⟩, j⟩ => s.lin r d j⟩

include hk

private lemma witness {f : Hy (ι → M)} {g : Hy M}
    (u : Ev (P f g)) :
    ∃ i : Idx S, (∀ j : Idx S, ‖f j.1‖ ≲[thin] ‖f i.1‖) ∧
      ‖g‖ ≲[thin] stepR q * ‖f i.1‖ := by
  obtain ⟨i, m⟩ := ev_exists.mp ((h.and u).mono fun t => t.1.sup t.2)
  refine ⟨⟨i, m.mono fun t => t.1⟩, fun j => ?_, ?_⟩
  · change ‖f j.1‖ ≲[thin] ‖f i‖
    ugrow [(m.and j.2).mono fun t => t.1.2.1 _ t.2]
  · change ‖g‖ ≲[thin] stepR q * ‖f i‖
    ugrow [hk, m.mono fun t => t.2.2]

private lemma billed {F : Idx S → KMat 4 4} {G p}
    (u : BindIdx P F G) (hb : ∀ i, Price (p-q) (F i)) : Price p G := by
  obtain ⟨f, g, a, b, d⟩ := u
  obtain ⟨i, _, w⟩ := witness h hk d
  have eq [UIdx] : stepR p = stepR q * stepR (p-q) := by
    rw [← stepR_add, add_sub_cancel]
  apply b.price_norm_iff.mpr
  simp only [eq]
  ugrow [w, (a i).price_norm_iff.mp (hb i)]

variable [ArcTheory]

theorem accumulate {f : K → Hy (ι → M)} {g : K → Hy M}
    (u : ∀ t ∈ delta, Ev (P (f t) (g t)))
    (a : ∀ i : Hy ι, Ev (i ∈ S) → ReadArc (fun t => f t i)) :
    ReadArc g := by
  have a' (i : Idx S) := a _ i.2
  choose F ha ra using a'
  have ex (t) (ht : t ∈ delta) : ∃ m : KMat 4 4, Reads m (g t) := by
    obtain ⟨i, _, w⟩ := witness h hk (u t ht)
    exact Moderate.exists_norm_value (((moderate_stepR q).mul
      (ra i t ht).moderate_norm).of_bound (w.mono thin_le_wide))
  choose! G rg using ex
  refine ⟨G, arc_of_linear ha ?_ ?_, rg⟩
  · intro t ht
    obtain ⟨i, m, -⟩ := witness h hk (u t ht)
    obtain ⟨p, hp⟩ := exists_price (F i t)
    exact ⟨p, fun j => (ra j t ht).price_norm_iff.mpr
      ((m j).trans ((ra i t ht).price_norm_iff.mp hp))⟩
  · let X t i := F i t
    have v t (ht : t ∈ delta) : BindIdx P (X t) (G t) :=
      ⟨f t, g t, fun i => ra i t ht, rg _ ht, u _ ht⟩
    intro p
    refine ⟨p-q, fun n t z c ht hz _ hb => ?_⟩
    have v' (s : Finset (Fin n)) : BindIdx P
        (X t - ∑ j ∈ s, c j • X (z j)) (G t - ∑ j ∈ s, c j • G (z j)) := by
      induction s using Finset.induction with
      | empty => simpa using v _ ht
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, sub_add_eq_sub_sub_swap,
          sub_add_eq_sub_sub_swap]
        exact ih.lin h (v _ (hz _)) _
    exact billed h hk (v' _) (by simpa [X] using hb)

end ReadArc
namespace ReadArc

variable {f g : K → Hy M}
lemma congr (a : ReadArc f) (h : ∀ t ∈ delta, Ev (f t = g t)) :
    ReadArc g :=
  let ⟨_, p, q⟩ := a
  ⟨_, p, fun t ht => (q t ht).congr (h t ht)⟩

lemma arc {G : K → KMat 4 4} (a : ReadArc f) (h : ∀ t ∈ delta, Reads (G t) (f t)) : Arc G :=
  let ⟨_, p, q⟩ := a
  p.congr (fun t ht => (q t ht).uniq (h t ht))

lemma zero : ReadArc (fun _ => 0) :=
  ⟨_, .const _, fun _ _ => .zero⟩
lemma add (a : ReadArc f) (b : ReadArc g) : ReadArc (fun t => f t + g t) :=
  let ⟨_, p, q⟩ := a
  let ⟨_, r, s⟩ := b
  ⟨_, p.add r, fun t ht => (q t ht).add (s t ht)⟩
lemma smul (a : ReadArc f) (c : ℝ) : ReadArc (fun t => c • f t) :=
  let ⟨_, p, q⟩ := a
  ⟨_, (Arc.const _).smul p, fun t ht => (Reads.real c).smul (q t ht)⟩

lemma sum (s : Finset ι) {f : K → ι → Hy M}
    (a : ∀ i, ReadArc (fun t => f t i)) :
    ReadArc (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (a _).add ih

open MeasureTheory

omit [Zoom] in
private lemma int_sound {s : Set ℝ} (hs : IsCompact s) (ne : s.Nonempty) :
    Sound s (volume.real s) (fun f g => Continuous f ∧ g = ∫ t in s, f t) where
  lin := by
    rintro f _ f' _ c ⟨h, rfl⟩ ⟨k, rfl⟩
    refine ⟨h.sub (k.const_smul c), ?_⟩
    rw [← integral_smul]
    exact (integral_sub (h.continuousOn.integrableOn_compact hs)
      ((k.const_smul c).continuousOn.integrableOn_compact hs)).symm
  sup := by
    rintro f _ ⟨h, rfl⟩
    obtain ⟨i, hi, m⟩ := hs.exists_isMaxOn ne h.norm.continuousOn
    refine ⟨i, hi, fun _ hj => m hj, ?_⟩
    rw [mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hs.measure_lt_top (fun _ hj => m hj)

omit [Zoom] in
private lemma sum_sound {s : Finset ι} (ne : s.Nonempty) :
    Sound (↑s) s.card (fun f g => g = ∑ i ∈ s, f i) where
  lin := by
    rintro f _ f' _ c rfl rfl
    simp [Finset.sum_sub_distrib, Finset.smul_sum]
  sup := by
    rintro f _ rfl
    obtain ⟨i, hi, m⟩ := s.exists_max_image (fun i => ‖f i‖) ne
    exact ⟨i, hi, m, (norm_sum_le ..).trans
      ((Finset.sum_le_sum (g := fun _ => ‖f i‖) m).trans_eq (by simp))⟩

variable [ArcTheory]

lemma finset {s : Hy (Finset ι)} {q} (hs : (fun [UIdx] => (s.card:ℝ)) ≲[thin] stepR q)
    {f : K → Hy (ι → M)}
    (a : ∀ i : Hy ι, Ev (i ∈ s) → ReadArc (fun t => f t i)) :
    ReadArc (fun t => ∑ i ∈ s, f t i) := by
  by_cases ne : Ev s.Nonempty
  · exact accumulate (ne.mono fun n => sum_sound n) hs
      (fun _ _ => .of_forall rfl) a
  · exact zero.congr (fun _ _ => (ev_not.mpr ne).mono fun hn =>
      by simp [Finset.not_nonempty_iff_eq_empty.mp hn])

lemma integral {s : Set ℝ} (hs : IsCompact s) (ne : s.Nonempty)
    {f : K → Hy (ℝ → M)}
    (c : ∀ t ∈ delta, Ev (Continuous (f t)))
    (a : ∀ i : Hy ℝ, Ev (i ∈ s) → ReadArc (fun t => f t i)) :
    ReadArc (fun t => ∫ i in s, f t i) := by
  have cost : volume.real s ≲[thin] stepR 0 := by
    simp only [stepR_zero]
    ugrow []
  exact accumulate (.of_forall (int_sound hs ne)) cost
    (fun t ht => (c t ht).mono fun h => ⟨h, rfl⟩) a

lemma mean {f : K → Hy (Bool → ℝ → M)}
    (c : ∀ t ∈ delta, Ev (∀ b, Continuous (f t b)))
    (a : ∀ (b : Bool) (z : Hy ℝ), Ev (z ∈ AxMean.arc) → ReadArc (fun t => f t b z)) :
    ReadArc (fun t => AxMean.mean (f t)) := by
  have h (b) := integral AxMean.compact ⟨0, le_rfl, by positivity⟩
    (f := fun t => f t b) (fun t ht => (c t ht).mono fun h => h b) (a b)
  exact ((h false).add (h true)).smul _

end ReadArc
end

/-!
## Sliding through path stress

Put the slice result through time integration, packet sum and abstract
axial average. This completes supported stress transport.
-/

section
open Pump Press Kernels Loom Ultra ZoomCalc MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ContDiff unitInterval
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Zoom]

private lemma box_rate {z : Hy (V 4)} (hz : Ev (z ∈ Pump.box 4)) :
    ‖z‖ ≲[thin] stepR 0 := by
  simp only [stepR_zero]
  ugrow [hz.mono fun h => (mem_closedBall_zero_iff.mp h)]

private lemma box_reads {z : Hy (V 4)} (hz : Ev (z ∈ Pump.box 4)) :
    ∃ x : KV 4, Reads x z :=
  Moderate.exists_norm_value ((moderate_stepR _).of_bound ((box_rate hz).mono thin_le_wide))

private lemma box_compact : CompactZ (hull (Pump.box 4)) := by
  refine ⟨Pump.box 4, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, r⟩ := box_reads hz
    exact ⟨_, ⟨z, r, hz⟩, r⟩
  · rintro x ⟨z, r, h⟩
    exact ⟨z, h, r⟩

private lemma box_read [RenderIntegrationTheory]
    {F : KFieldM} {f : Hy FieldM} (hm : ModelsOn F f Set.univ)
    (hi : Ev (IntegrableOn f (Pump.box 4)))
    (off : Ev (∀ z ∉ Pump.box 4, f z = 0)) :
    Reads (integralZ volumeZ F) (∫ z in Pump.box 4, f z) := by
  apply (reads_volumeZ_pi hm ?_
    ((hi.and off).mono fun h => h.1.integrable_of_forall_notMem_eq_zero h.2)).congr
  · exact off.mono fun h => (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm
  · exact fun z hz => box_reads ((hz.and off).mono fun h =>
      by_contradiction fun n => h.1 (h.2 _ n))

variable {e p : ℝ} {x : KV 4} {v : K → KV 4 → KV 4}
  {F : KFieldV} {f : Hy FieldV} {z : K → Hy (V 4)}

section
variable [IntegrationTheory] [RenderIntegrationTheory] [GenericTheory] [ArcTheory] [ChangeTheory]
variable {r : Hy (Ray 4)} {A : Hy (Kernel (Mat 4 4))} {t : Hy ℝ}

omit [Zoom] [IntegrationTheory] [RenderIntegrationTheory] [GenericTheory] [ArcTheory]
  [ChangeTheory] in
private lemma out_box {z : V 4} (h : z ∉ Pump.box 4) : 1/2 < ‖z‖ :=
  lt_trans (by norm_num : (1:ℝ)/2 < 1) (lt_of_not_ge fun h' =>
    h (mem_closedBall_zero_iff.mpr h'))

private lemma arc_slice (tick : Tick e p x v F)
    (hf : ModelsOn F f Set.univ) (cf : Ev (ContDiff ℝ ∞ f))
    {B : KV 4 × KV 4 → KMat 4 4}
    (ha : ModelsOn B (freeze t A) Set.univ)
    (ca : Ev (ContDiff ℝ ∞ A)) (sa : Ev (Small A))
    (ho : ∀ y, Hol B (disc (4*e) y))
    {b : KV 4} {spread : K} (rb : Reads b (r.ζ t)) (rs : Reads spread (t * r.width))
    (hb : ∀ u, Price u spread → Price (u - e) b)
    (rz : ∀ s ∈ delta, Reads (x + v s x) (z s)) (d : Dir) :
    ReadArc (fun s => r.slice (Pump.feed A (fun y => f y d)) t (z s)) := by
  refine ⟨_, tick.slice ⟨_, hf⟩ ⟨_, ha⟩ ho box_compact ?_ ?_ hb d, ?_⟩
  · rintro y ⟨w, h, u⟩
    exact h.price_norm_iff.mpr (box_rate u)
  · intro y h ne
    obtain ⟨yr, ry⟩ := exists_reads y
    obtain ⟨w, rw⟩ := exists_reads h
    refine ⟨w, rw, ?_⟩
    by_contra H
    apply ne
    apply (ha (Set.mem_univ _) (ry.pair rw)).eq .zero
    exact (sa.and (ev_not.mpr H)).mono fun h => h.1 _ _ _ (out_box h.2)
  · intro s hs
    apply box_read
    · intro y _ w rw
      have rx := (rz s hs).sub (rb.add (rs.smul rw))
      exact (hf (Set.mem_univ _) rx d).smul (ha (Set.mem_univ _) (rx.pair rw))
    · exact (ca.and cf).mono fun h => push_itg _ (input_cd d h.1 h.2) _ _
    · exact sa.mono fun h _ n => h.feed _ _ _ _ (out_box n)

end

variable {l : Hy Loom}

namespace Steady
variable (s : Steady l e)
include s

private lemma offset {i : Hy Track.Index} (hi : Ev (i ∈ l.net))
    {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    ∃ (b : KV 4) (spread : K), Reads b ((l.line i).ζ t) ∧
      Reads spread (t * (l.line i).width) ∧
      ∀ u, Price u spread → Price (u-e) b := by
  have h0 : t ≲[thin] 1 := by ugrow [ht.mono fun h => h.1, ht.mono fun h => h.2]
  have hz : ‖(l.line i).ζ t‖ ≲[thin] t := by
    have H : Ev (‖(l.line i).ζ t‖ ≤ 2 * |Real.log l.h| ^ (0.1:ℝ) * t) := by
      filter_upwards [s.exposure hi, ht] with i he ht
      simpa only [Ray.shift, smul_zero, add_zero] using Track.shift_bound he ht
        (show 0 ∈ Pump.box 4 by simp [Pump.box])
    ugrow [H, s.log]
  have hw : t * (l.line i).width ≲[thin] 1 := by
    ugrow [h0, s.width hi, s.pos, s.small]
  obtain ⟨b, rb⟩ := Moderate.exists_norm_value (A := KV 4)
    (show Moderate ‖(l.line i).ζ t‖ by unfold Moderate; exact (hz.trans h0).mono thin_le_wide)
  obtain ⟨spread, rs⟩ := Moderate.exists_value (hw.mono thin_le_wide)
  refine ⟨_, _, rb, rs, fun u hp => rb.price_norm_iff.mpr ?_⟩
  have he : Ev (stepR (u-e) * stepR e = stepR u) :=
    .of_forall (by intro; rw [← stepR_add, sub_add_cancel])
  ugrow [he, hz, s.width hi, s.pos, s.scale, rs.price_iff.mp hp]

private lemma cost_step (n : ℕ) :
    l.θ⁻¹^n ≲[thin] stepR (-n*e) := by
  change s.pitch.rate^n ≲[thin] _
  have w [UIdx] : stepR (-n*e) = stepR (-e) ^ n :=
    (note_pow s.ge n).symm
  simp only [w]
  exact s.pitch_rate.1.pow n

variable [AxK.Theory]

private lemma rate {i : Hy Track.Index} (hi : Ev (i ∈ l.net))
    (d) {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    RateZ (freeze t (l.warp i d)) (Set.univ : Set (KV 4 × KV 4)) (-5*e) (4*e) := by
  apply (rate_iff (by have := s.ge; positivity)).mpr
  intro _ _ x _ k
  apply (((s.blows k).warp.2 i hi d t ht x).mono_pitch s.high_scale.1).mono
  simpa using s.cost_step 5

end Steady

variable [AxK.Theory] [IntegrationTheory] [GenericTheory]
  [RenderIntegrationTheory] [ChangeTheory] [ArcTheory] [TransferTheory]

namespace Steady

variable (s : Steady l e)
  (hf : ModelsOn F f Set.univ) (cf : Ev (ContDiff ℝ ∞ f))
  (tick : Tick e p x v F) (rz : ∀ t ∈ delta, Reads (x + v t x) (z t))

include s hf cf tick rz

private lemma arc_fly {i : Hy Track.Index} (hi : Ev (i ∈ l.net)) (d) :
    ReadArc (fun t => fly (l.line i) (l.warp i d) false d f (z t)) := by
  have ha : Ev (Sound l.θ i (l.warp i d)) :=
    s.setup.mono fun h => h.warp _ d
  have cd := ha.mono fun h => h.cd
  apply ReadArc.integral isCompact_Icc ⟨0, unitInterval.zero_mem⟩
  · intro t _
    filter_upwards [cd, cf] with j a c
    have h := (l.line i).cd_slice (input_cd d a c)
    exact h.continuous.comp (continuous_id.prodMk continuous_const)
  intro time ht
  obtain ⟨_, _, rb, rs, hb⟩ := s.offset hi ht
  have r := s.rate hi d ht
  exact arc_slice tick hf cf r.tame.models_shadowZ cd (ha.mono fun h => h.small)
    (fun _ => (r.mono (Set.subset_univ _)).hol_shadowZ) rb rs hb rz d

private lemma arc_shuttle :
    ReadArc (fun t => l.shuttle l.warp false f (z t)) := by
  simp only [shuttle, Finset.sum_apply]
  apply ReadArc.finset ((Wind_card s.toWind).trans (s.cost_step 4))
  intro i hi
  exact ReadArc.sum _ (fun d => s.arc_fly hf cf tick rz hi d)

end Steady

open AxMean

private lemma Steady.arc_cloth (s : Steady l e)
    (hf : ModelsOn F f Set.univ) (u : Input l.W f)
    (tick : Tick e p x v F) (rz : ∀ t ∈ delta, Reads (x + v t x) (z t)) :
    ReadArc (fun t => l.cloth f (z t)) := by
  apply ReadArc.mean
  · intro t _
    exact (s.setup.and u.cd).mono fun h =>
      matAction.continuous_sample (h.1.warp.cd _ h.2) _
  intro b y hy
  have unit : ‖R b y‖ ≲[thin] stepR 0 := by
    simp only [stepR_zero]
    exact bound_arc (R_smooth b).continuous hy
  obtain ⟨M, r⟩ := Moderate.exists_norm_value (A := KMat 4 4)
    ((moderate_stepR _).of_bound (unit.mono thin_le_wide))
  have rt : Reads Mᵀ (R b y)ᵀ := fun i j => r j i
  have hl : Mᵀ * M = 1 :=
    (rt.mul r).eq .one (.of_forall (transpose_mul_R ..))
  have eq (x) : F (M *ᵥ x) = M *ᵥ F x := by
    obtain ⟨xr, rx⟩ := exists_reads x
    exact (hf (Set.mem_univ _) (r.mulVec rx)).eq (r.mulVec (hf (Set.mem_univ _) rx))
      (u.mono fun h => equiv h.1.toSymV ..)
  obtain ⟨w, tick', ew⟩ := tick.rotate (r.price_norm_iff.mpr unit) hl eq
  obtain ⟨_, a, ra⟩ := s.arc_shuttle hf u.cd tick'
    (z := fun t => R b y *ᵥ z t) (fun t ht => by rw [← ew]; exact r.mulVec (rz t ht))
  exact ⟨_, ((Arc.const _).mul a).mul (.const _), fun t ht => (rt.mul (ra t ht)).mul r⟩

lemma Steady.moves [EE.Theory] (s : Steady l e) (e0 : 0 < e)
    {G} (pair : Paired l.W l.right F G)
    (deep : (tieLoss : ℝ)*e ≤ p)
    (off : Disjoint (disc p x) (hull l.D))
    (slide : Slide p x v)
    (small : ∀ t ∈ delta, ∀ y ∈ disc p x, Price (p + (tieLoss : ℝ)*e) (v t y))
    (moves : Moves p x v F) :
    Moves p x v G := by
  have strong : 12*e ≤ (tieLoss : ℝ)*e :=
    mul_le_mul_of_nonneg_right (by norm_num [tieLoss]) e0.le
  have tick : Tick e p x v F :=
    ⟨e0, by linarith, slide.hol, fun _ ht _ hy =>
      (small _ ht _ hy).mono (add_le_add le_rfl strong), moves⟩
  intro y hy
  have tick' : Tick e p y v F := by
    refine ⟨e0, tick.deep, ?_, ?_, ?_⟩
    · rw [disc_eq hy]; exact tick.hol
    · rw [disc_eq hy]; exact tick.price
    · unfold Moves; rw [disc_eq hy]; exact moves
  choose z rz using fun t => exists_reads (y + v t y)
  obtain ⟨f, u, hf, hg⟩ := pair
  apply (s.arc_cloth hf u tick' (fun t _ => rz t)).arc
  intro t ht
  have ny : y + v t y ∈ disc p x := by
    change High p (y + v t y - x)
    rw [add_sub_right_comm]
    exact High.add hy ((tick.price t ht y hy).high (by linarith))
  have outside : Ev (z t ∉ l.D) :=
    ev_not.mpr fun h => (Set.disjoint_left.mp off) ny ⟨_, rz t, h⟩
  apply (hg (Set.mem_univ _) (rz t)).congr
  filter_upwards [u, s.setup, s.calm.ready, outside] with i u setup ready outside
  rw [right_eq setup ready u.1 u.2, Pi.add_apply, add_eq_left]
  obtain ⟨m, n⟩ := setup.error_good u.1 u.2
  exact not_ne_iff.mp fun h => outside (ready.support m setup.basin.terminal n h)

end

section
open ZoomCalc

theorem kTheory [Respond] [RawTheory] [SchwCloseTheory]
    [Kerr.BLTheory] [Kerr.BLExtraTheory] [EE.Theory]
    [AxK.Theory] [KerrK.Theory] [BoxTheory] [CRToolsTheory]
    [Cal.ZoomTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    [RenderIntegrationTheory] [ChangeTheory] [TransferTheory] :
    KTransportTheory := by
  constructor
  · intro _
    exact upright.exists_upright
  · intro _ _ _ _ _ _ _ h
    obtain ⟨_, _, _, s⟩ := sails h
    obtain ⟨I, hi⟩ := s.works
    refine ⟨I, fun hw => ⟨(hi hw).1, fun hf u _ _ _ deep _ off =>
      s.moves s.positive ((hi hw).2 hf u) deep off⟩⟩
  · intro _ _ _ _ _ _ _ h
    obtain ⟨_, _, _, s⟩ := sails h
    exact s.endcap

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Ell.Transport.kTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
