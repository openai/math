module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Cell
public import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.AnalyticDisc.DCoeffDisc
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.StandardScale.Cmag

/-!
# Loading in cell coordinates

Load an NI field along the address, repeating on all periodic copies.
The material field is given on an open patch and supported with a compact
buffer there. This works in families. We also identify the simplest slow
amplitudes of this kind, analytic throughout a cell; the corresponding
spool fields are leafwise analytic. Finally the fast packets and
frequency estimates after folding; in particular, extending to a
regular phase function on the spool for integration by parts.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.StandardScale
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WaveMatch

open Analysis.AsymptoticField Asymptotic.Wind MovingDomain Set Filter Function
open scoped Topology FastCol

variable [Scale]

namespace Room

variable (R : Room) {p x y : AsymptoticVector3}

/-- Compact cover of the allowed support in this room. -/
lemma compact : Inset R.zone (R.K ∩ R.zone) := by
  classical
  rcases R.zone.eq_empty_or_nonempty with e | ⟨x, hx⟩
  · rw [e, inter_empty]; exact .empty
  let c z := if z ∈ R.zone then z else x
  have hc : NearlyInternalOn c (R.a.zone false ∪ R.a.zone true) := by
    refine niOn_of_cover R.w.openRep
      (union_subset (subset_iUnion _ _) (subset_iUnion _ _)) (fun b => ?_)
    by_cases h : b = R.b
    · subst b
      exact NearlyInternalOn.id.congr fun _ hz => ite_eq_left hz.2
    · have d : Disjoint (R.a.zone b) R.zone := by
        unfold zone
        revert h; generalize R.b = i
        have := R.w.disjoint
        cases b <;> cases i <;> simp [*, disjoint_comm]
      exact (NearlyInternalOn.const x).congr fun _ hz => ite_eq_right (Set.disjoint_left.mp d hz.2)
  refine (R.w.cover.image hc).mono (image_subset_iff.mpr fun _ _ => ?_)
    (fun _ hz => ⟨_, hz.1, ite_eq_left hz.2⟩)
  change c _ ∈ R.zone
  unfold c
  split <;> assumption

lemma map_nhds (hp : p ∈ R.zone) : map R.q (𝓝 p) = 𝓝 (R.q p) :=
  R.reg.map_nhds (R.w.openRep _)
    (fun _ hx => bijective_fderiv_of_det (R.unit hx).ne_zero) hp

/-! ## Periodic fold -/

variable {S : Set AsymptoticVector3} {Y : Type}

abbrev image := Fold.Sat R.q

lemma image_nhds (hp : p ∈ R.zone) (hs : S ∈ 𝓝 p) (h : Same (R.q p) x) :
    R.image S ∈ 𝓝 x := by
  obtain ⟨n, hn, rfl⟩ := h
  change R.image S ∈ 𝓝 ((Homeomorph.addRight (mk3 0 n)) (R.q p))
  rw [← (Homeomorph.addRight _).map_nhds_eq, ← R.map_nhds hp]
  exact mem_map.mpr (mem_map.mpr (mem_of_superset hs fun _ hz => ⟨_, hz, n, hn, rfl⟩))

/-- Periodic fold as for winding (`Wind.Fold.load`). -/
abbrev fold (S) {Y : Type} [Zero Y] := Fold.load (Y := Y) R.q S

private lemma fits (sub : S ⊆ R.zone) (f : AsymptoticVector3 → Y) : Fold.Fits R.q S f :=
  fun _ _ hx hy e => congrArg _ (R.inj (sub hx) (sub hy) e)

lemma value [Zero Y] {f : AsymptoticVector3 → Y}
    (sub : S ⊆ R.zone) (hp : p ∈ S) (e : Same (R.q p) x) :
    R.fold S f x = f p :=
  (R.fits sub f).load_same hp e

variable {X : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

/-- A family of folds: at a given spool point we get a function on the parameter domain. -/
def batch (S) (f : X → AsymptoticVector3 → Y) (x : AsymptoticVector3) (t : X) := R.fold S (f t) x

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]

/-- Joint NI and boundedness, with bounded support in the parameter variable. -/
lemma family {T : Set X} {f : X → AsymptoticVector3 → Y}
    (sub : S ⊆ R.zone) (openS : IsOpen S)
    (ni : NearlyInternalOn (uncurry f) (T ×ˢ S))
    (buffer : Inset (T ×ˢ S) ((T ×ˢ S) ∩ support (uncurry f))) :
    NearlyInternalOn (uncurry (R.batch S f)) (univ ×ˢ T) ∧
      (∃ B, ∀ x t, t ∈ T → ‖R.batch S f x t‖ ≤ B) ∧
      (∃ A, ∀ x t, t ∈ T → A < ‖t‖ → R.batch S f x t = 0) := by
  obtain ⟨K, k, s, v⟩ := buffer
  obtain ⟨B, hb⟩ := (k.image (ni.mono v)).isBounded.exists_norm_le
  obtain ⟨A, ha⟩ := k.isBounded.exists_norm_le
  refine ⟨?_, ⟨max B 0, ?_⟩, A, ?_⟩
  · refine (Fold.ni_periodic_load (R.reg.ni.mono sub) ni (fun _ _ => R.fits sub _)
      (k.image NearlyInternalOn.id.snd) (image_subset_iff.mpr fun _ hp => (v hp).2) ?_).comp
        (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ h => ⟨h.2, h.1⟩)
    intro t ht p hp ne x e
    refine R.image_nhds (sub hp) ?_ e
    have n : NearlyInternalOn (f t) S := ni.holdLeft ht
    have u := openS.mem_nhds hp
    filter_upwards [u, (n.continuousOn.continuousAt u).eventually_ne ne] with p hp ne
    exact ⟨(t, p), s ⟨⟨ht, hp⟩, ne⟩, rfl⟩
  · intro x t ht
    exact Fold.load_bound (le_max_right ..) (fun p hp ne => le_max_of_le_left
      (hb _ ⟨(t, p), s ⟨⟨ht, hp⟩, ne⟩, rfl⟩)) _
  · intro x t ht h
    by_contra ne
    obtain ⟨p, hp, _, n⟩ := Fold.load_ne_zero ne
    exact h.not_ge ((norm_fst_le (t, p)).trans (ha _ (s ⟨⟨ht, hp⟩, n⟩)))

end Room

open scoped Room

namespace Cell

variable {R : Room} (C : Cell R) {p x h : AsymptoticVector3}
variable {Y : Type}

abbrev fold [Zero Y] : (AsymptoticVector3 → Y) → AsymptoticVector3 → Y := R.fold C.S

section
variable [Zero Y] {f : AsymptoticVector3 → Y}

lemma value (hp : p ∈ C.S) (e : Same (R.q p) x) :
    C.fold f x = f p := R.value C.here hp e

lemma zero (hx : x ∉ C.spindle) : C.fold f x = 0 := Fold.load_zero hx

lemma shift_fold (hh : ‖h‖ < R.r) :
    C.fold f (x + h) = C.fold (f ∘ R.slide h) x := by
  by_cases hx : x ∈ C.spindle
  · obtain ⟨_, hp, e⟩ := hx
    rw [C.value hp e, C.value (C.slide hp hh) (C.spindle_slide hp e hh)]
    rfl
  · rw [C.zero hx, C.zero (C.spindle_off hx hh)]

end

/-! ## Compact slow amplitudes -/

def Buffered [Zero Y] (f : AsymptoticVector3 → Y) : Prop :=
  Inset C.S (C.S ∩ support f)

variable {C}

lemma Buffered.mono [Zero Y] {Z : Type} [Zero Z]
    {f : AsymptoticVector3 → Y} {g : AsymptoticVector3 → Z}
    (b : C.Buffered f) (h : ∀ p ∈ C.S, f p = 0 → g p = 0) :
    C.Buffered g :=
  Inset.right b (fun _ hp => ⟨hp.1, mt (h _ hp.1) hp.2⟩)

lemma Buffered.slide [Zero Y] {f : AsymptoticVector3 → Y}
    (b : C.Buffered f) (hh : ‖h‖ < R.r) : C.Buffered (f ∘ R.slide h) := by
  have hn := (norm_neg h).trans_lt hh
  exact (Inset.image b (C.reg_slide hn).ni).mono
    (image_subset_iff.mpr (fun _ hp => C.slide hp hn))
    (fun _ hp => ⟨_, ⟨C.slide hp.1 hh, hp.2⟩, C.neg_slide hp.1 hh⟩)

variable {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] {f : AsymptoticVector3 → Y}

/-- Slow amplitude on a cell, cut off compactly within it. -/
structure Velvet (C : Cell R) (f : AsymptoticVector3 → Y) : Prop where
  ni : NearlyInternalOn f C.S
  buf : C.Buffered f
  rig : RigOn f C.S

lemma Buffered.profile [ModelVectorSpace Y Y₀] (b : C.Buffered f) (n : NearlyInternalOn f C.S) :
    NearlyInternal (C.fold f) ∧ ∃ B, ∀ x, ‖C.fold f x‖ ≤ B := by
  obtain ⟨ni, ⟨_, h⟩, _⟩ := R.family (T := {(0 : AsymptoticVector3)})
    (f := fun _ => f) C.here C.isOpen
    (n.comp NearlyInternalOn.id.snd fun _ hp => hp.2)
    (((Inset.of_kSet kSet_singleton .rfl).prod b).right fun _ hp => ⟨hp.1.1, hp.1.2, hp.2⟩)
  exact ⟨ni.holdRight (mem_singleton _), _, fun x => h x _ rfl⟩

namespace Velvet

lemma slide (v : C.Velvet f) (hh : ‖h‖ < R.r) : C.Velvet (f ∘ R.slide h) where
  ni := v.ni.comp (C.reg_slide hh).ni (fun _ hp => C.slide hp hh)
  buf := v.buf.slide hh
  rig _ dp hp := v.rig (C.disc_slide dp (.const h) hp (fun _ _ => hh))
    (fun _ ht => C.slide (hp _ ht) hh)

lemma smul [ModelVectorSpace Y Y₀] {g : AsymptoticVector3 → 𝓡}
    (v : C.Velvet g) (n : NearlyInternalOn f C.S) (r : RigOn f C.S) :
    C.Velvet (fun p => g p • f p) :=
  ⟨v.ni.smul n, v.buf.mono (fun _ _ h => by rw [h, zero_smul]), v.rig.smul r⟩

lemma leaf (v : C.Velvet f) : R.leaf.On (C.fold f) := by
  intro x
  by_cases hx : x ∈ C.spindle
  · obtain ⟨_, d, e⟩ := C.spindle_fly hx
    exact (v.rig d (fun _ ht => (e _ ht).1)).congr fun _ ht =>
      (C.value (e _ ht).1 (e _ ht).2).symm
  · exact (Disc.const _).congr fun _ ht => (C.zero (C.no_fly hx ht)).symm

end Velvet

variable [ModelVectorSpace Y Y₀]

omit [ModelVectorSpace Y Y₀] in
lemma disc_slide_line (r : RigOn f C.S) (hp : p ∈ C.S) {a : AsymptoticVector3} (ha : ‖a‖ ≤ R.r) :
    Disc (fun t => f (R.slide (t • a) p)) :=
  r (C.disc_slide (.const p) (Disc.id.smul (.const a)) (fun _ _ => hp)
    (fun _ ht => Fold.disc_small R.rp ha ht)) (fun _ ht => C.slide hp (Fold.disc_small R.rp ha ht))

lemma Buffered.width {r : ℝ} (v : C.Buffered f)
    (n : NearlyInternalOn f C.S) (hr : r ≤ R.r)
    (h : ∀ p ∈ C.S, ∀ a : AsymptoticVector3, ‖a‖ ≤ r →
      Disc (fun t => f (R.slide (t • a) p))) :
    NearlyInternal (C.fold f) ∧ ∃ B, DiscMap 𝓡 univ {a | ‖a‖ ≤ r} (C.fold f) B := by
  obtain ⟨ni, B, b⟩ := v.profile n
  refine ⟨ni, B, fun x _ a ha => Disc.bdisc ?_ (fun _ _ => b _)⟩
  have small t (ht : ‖t‖ < 1) : ‖(t : 𝓡) • a‖ < R.r := Fold.disc_small R.rp (le_trans ha hr) ht
  by_cases hx : x ∈ C.spindle
  · obtain ⟨_, hp, e⟩ := hx
    exact (h _ hp _ ha).congr fun _ ht =>
      (C.value (C.slide hp (small _ ht)) (C.spindle_slide hp e (small _ ht))).symm
  · exact (Disc.const _).congr fun _ ht => (C.zero (C.spindle_off hx (small _ ht))).symm

lemma Velvet.width (v : C.Velvet f) :
    NearlyInternal (C.fold f) ∧ ∃ B, DiscMap 𝓡 univ {a | ‖a‖ ≤ R.r} (C.fold f) B :=
  v.buf.width v.ni le_rfl (fun _ hp _ ha => disc_slide_line v.rig hp ha)

end Cell

/-! ## A cell-scale bell -/

structure Bell (R : Room) (b : AsymptoticVector3 → 𝓡) : Prop where
  ni : NearlyInternal b
  nonneg : ∀ x, 0 ≤ b x
  center : b 0 = 1
  rig : RigOn b R.wide
  buffer : Inset R.wide (support b)

private lemma step_disc {f : 𝓡 → 𝓡}
    (d : Disc f) (b : ∀ t, ‖t‖ < 1 → ‖f t‖ ≤ 1) :
    Disc (fun t => cstep (f t)) := by
  have reg : DiscRegion 𝓡 (univ : Set 𝓡) {v | ‖v‖ ≤ 1} :=
    .univ_norm one_pos
  exact ((DiscMap.of_cjet reg regular_cstep (fun _ _ => cjet_cstep _)).bdisc_comp reg
    (d.bdisc b) trivial).disc

/-- We can make a velvet cutoff dominating any given compact support.
Use a step function on the square radius in normalized box coordinates;
analyticity here only needs to hold at the open-disc scale within this box. -/
lemma Room.bell_cover (R : Room) {S : Set AsymptoticVector3} (k : KSet S) (sub : S ⊆ R.wide) :
    ∃ b, Bell R b ∧ ∀ x ∈ S, b x = 1 := by
  obtain ⟨A, hA⟩ := R.gauge
  let f x := A x ⬝ᵥ A x
  have n : NearlyInternal f :=
    (NearlyInternalOn.id.clm A.toContinuousLinearMap).dot
      (NearlyInternalOn.id.clm A.toContinuousLinearMap)
  have bound {x} (hx : x ∈ R.wide) : ‖f x‖ ≤ 1 := by
    rw [norm_dotProduct_self]
    exact pow_le_one₀ (norm_nonneg _) ((hA _).mpr hx)
  obtain ⟨x, hx, max⟩ := (kSet_singleton (y := (0 : AsymptoticVector3)) |>.union k).exists_isMaxOn
    ⟨0, Or.inl rfl⟩ (n.mono (subset_univ _))
  let u := f x + 1
  have ux : 1 ≤ u :=
    le_add_of_nonneg_left (asymptoticVector_dot_self_nonneg _)
  have xu : ‖u‖ ≤ 1 := um_add
    (bound ((union_subset (singleton_subset_iff.mpr R.disk.zero) sub) hx)) norm_one.le
  let b p := cstep (u - f p)
  have one p (hp : p ∈ {0} ∪ S) : b p = 1 := by
    refine cstep_one_of_one_le (le_sub_iff_add_le'.mpr ?_)
    exact add_le_add (max hp) le_rfl

  refine ⟨b, ⟨((NearlyInternalOn.const _).sub n).cstep, fun _ => cstep_nonneg _, one _ (.inl rfl),
    ?_, ?_⟩, fun _ hp => one _ (.inr hp)⟩
  · intro p d hp
    have a := d.map A.toContinuousLinearMap
    have df : Disc (fun t => f (p t)) := a.dot a
    refine step_disc ((Disc.const _).sub df) fun t ht => ?_
    exact um_sub xu (bound (hp t ht))
  have K : KSet {y : AsymptoticVector3 | cmag y ≤
    u} := by simpa using kSet_cmag_ball (0 : AsymptoticVector3) u
  refine ⟨_, K.image (NearlyInternalOn.id.clm A.symm.toContinuousLinearMap), ?_, ?_⟩
  · intro p hp
    have h : f p < u := lt_of_not_ge (fun le => hp (cstep_zero_of_nonpos (sub_nonpos.mpr le)))
    refine ⟨A p, (cmag_le_clen _).trans
      (le_of_sq_le_sq ?_ (zero_le_one.trans ux)), A.symm_apply_apply _⟩
    rw [sq_clen]
    exact h.le.trans (le_self_pow₀ ux (by decide : 2 ≠ 0))
  · rintro _ ⟨y, hy, rfl⟩
    apply (hA (A.symm y)).mp
    rw [A.apply_symm_apply, ← norm_cmag]
    exact (norm_mono (cmag_nonneg _) hy).trans xu

variable {R : Room}

lemma Room.bell (R : Room) : ∃ b, Bell R b :=
  let ⟨_, h, _⟩ := R.bell_cover kSet_empty (empty_subset _)
  ⟨_, h⟩

lemma Bell.small {b} (h : Bell R b) {x} (hx : b x ≠ 0) : x ∈ R.wide :=
  h.buffer.sub hx

lemma Bell.velvet {b} (h : Bell R b) {C : Cell R} {c} (hc : c ∈ C.S) :
    C.Velvet (fun p => b (c - p)) := by
  refine ⟨h.ni.after ((NearlyInternalOn.const c).sub .id), ?_,
    h.rig.comp ((RigOn.const c).sub .id) (fun _ hp => C.sub hc hp)⟩
  exact (h.buffer.image ((NearlyInternalOn.const c).sub .id)).mono
    (image_subset_iff.mpr fun _ hp => C.add hc (R.disk.neg hp))
    (fun _ hp => ⟨_, hp.2, sub_sub_cancel ..⟩)

lemma Cell.plateau (C : Cell R) {S : Set AsymptoticVector3} (k : KSet S) (v : S ⊆ C.S) :
    ∃ f : AsymptoticVector3 → 𝓡, C.Velvet f ∧ ∀ p ∈ S, f p = 1 := by
  obtain ⟨c, hc⟩ := C.nonempty
  obtain ⟨_, b, h⟩ := R.bell_cover (k.image ((NearlyInternalOn.const c).sub .id))
    (image_subset_iff.mpr fun _ hp => C.sub hc (v hp))
  exact ⟨_, b.velvet hc, fun _ hp => h _ ⟨_, hp, rfl⟩⟩

/-!
## The cell packet

Take a velvet amplitude, multiply by a wave whose phase is certified,
fold into spindle coordinates. In the slow case this only folds a velvet
field again. In the fast case the packet carries a definite high
horizontal frequency in those coordinates.
-/

namespace Cell

variable (C : Cell R)

def packet (ψ : AsymptoticVector3 → 𝓡) (a : AsymptoticVector3 → 𝓒) : AsymptoticVector3 → 𝓒 :=
  C.fold fun p => a p * wave (ψ p)

variable {C} {ψ φ : AsymptoticVector3 → 𝓡} {a b : AsymptoticVector3 → 𝓒} {p x : AsymptoticVector3}

lemma pzero (hx : x ∉ C.spindle) : C.packet ψ a x = 0 :=
  C.zero (f := fun p => a p * wave (ψ p)) hx

lemma pvalue (hp : p ∈ C.S) (e : Same (R.q p) x) :
    C.packet ψ a x = a p * wave (ψ p) :=
  C.value (f := fun p => a p * wave (ψ p)) hp e

lemma times :
    C.packet ψ a x * C.packet φ b x = C.packet (ψ + φ) (fun p => a p * b p) x := by
  by_cases hx : x ∈ C.spindle
  · obtain ⟨_, hp, e⟩ := hx
    rw [pvalue hp e, pvalue hp e, pvalue hp e, Pi.add_apply, wave_add]
    exact mul_mul_mul_comm ..
  · rw [pzero hx, zero_mul, pzero hx]

lemma star_packet :
    star (C.packet ψ a x) = C.packet (-ψ) (fun p => star (a p)) x := by
  by_cases hx : x ∈ C.spindle
  · obtain ⟨_, hp, e⟩ := hx
    rw [pvalue hp e, pvalue hp e, star_mul', Pi.neg_apply, star_wave]
  · rw [pzero hx, pzero hx, star_zero]

lemma Velvet.times (v : C.Velvet a)
    (n : NearlyInternalOn b C.S) (r : RigOn b C.S) :
    C.Velvet (fun p => a p * b p) :=
  ⟨v.ni.mul n, v.buf.mono (fun _ _ h => mul_eq_zero_of_left h _), v.rig.mul r⟩

lemma Velvet.star (v : C.Velvet a) : C.Velvet (fun p => star (a p)) :=
  ⟨v.ni.star, v.buf.mono (fun _ _ h => by rw [h, star_zero]), v.rig.star⟩

lemma slow (s : C.PitchBound ψ R.H (R.d ^ 2)) (v : C.Velvet a) :
    C.Velvet (fun p => a p * wave (ψ p)) :=
  v.times s.reg.ni.wave (fun _ dp hp =>
    (s.rig dp hp).wave (fun _ ht => s.unit (hp _ ht) (hp 0 (by simp))))

namespace Fast

variable {F : ℝ} (f : C.Fast ψ F)
include f

lemma gap : (R.d * F)⁻¹ < R.r := by unfold Room.r; trop [f.high]

lemma unit (hp : p ∈ C.S) {h : AsymptoticVector3} (hh : ‖h‖ ≤ (R.d * F)⁻¹) :
    ‖ψ (R.slide h p) - ψ p‖ ≤ 1 :=
  (f.slide_le hp (hh.trans_lt f.gap)).trans (by trop [hh, f.high])

lemma width (v : C.Velvet a) :
    NearlyInternal (C.packet ψ a) ∧ ∃ B, DiscMap 𝓡 univ {v | ‖v‖ ≤ (R.d * F)⁻¹} (C.packet ψ a) B := by
  let b p := a p * wave (ψ p)
  have buf : C.Buffered b := v.buf.mono (fun _ _ h => mul_eq_zero_of_left h _)
  refine buf.width (v.ni.mul f.pitch.reg.ni.wave) f.gap.le fun p hp h hh => ?_
  have hr := hh.trans f.gap.le
  have be t (ht : ‖t‖ < 1) := f.unit hp (h := (t : 𝓡) • h)
    (by rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) ht.le).trans hh)
  exact (disc_slide_line v.rig hp hr).mul
    ((disc_slide_line f.pitch.rig hp hr).wave (fun _ ht => um_trans' (be _ ht) (be 0 (by simp))))

/-- A small translation leaves us with the same phase: absorb the
unit-scale variation as a rigid wave in the amplitude. -/
lemma shift (v : C.Velvet a) {h : AsymptoticVector3} (hh : ‖h‖ ≤ (R.d * F)⁻¹) :
    ∃ b, C.Velvet b ∧ (fun x => C.packet ψ a (x + h)) = C.packet ψ b := by
  have hr := hh.trans_lt f.gap
  let r p := ψ (R.slide h p) - ψ p
  have n := f.pitch.reg.ni
  have rn : NearlyInternalOn r C.S :=
    (n.comp (C.reg_slide hr).ni (fun _ hp => C.slide hp hr)).sub n
  have rig : RigOn r C.S :=
    fun _ dp hp => (f.pitch.rig (C.disc_slide dp (.const _) hp (fun _ _ => hr))
      (fun _ ht => C.slide (hp _ ht) hr)).sub (f.pitch.rig dp hp)
  have w : RigOn (fun p => wave (r p)) C.S := by
    intro p dp hp
    refine (rig dp hp).wave fun z hz => ?_
    have hu t ht : ‖r (p t)‖ ≤ 1 := f.unit (hp t ht) hh
    exact um_sub (hu z hz) (hu 0 (by simp))
  refine ⟨_, (v.slide hr).times rn.wave w, ?_⟩
  funext x
  rw [packet, C.shift_fold hr, packet]
  congr 1
  funext p
  simp only [comp_apply, mul_assoc, ← wave_add, r, sub_add_cancel]

end Fast

/-! ### Extend fast phase to the spool for IBP -/

open Metric

private lemma Velvet.ball {g : AsymptoticVector3 → 𝓡} {w} (v : C.Velvet g) (x)
    (pos : 0 < w) (le : w ≤ R.r) :
    RigOn (C.fold g) (ball x w) :=
  let ⟨_, d⟩ := v.width.2
  DiscMap.rigOn_ball (fun _ _ _ h => d trivial (le_trans h le)) pos

theorem hor_dir (g : AsymptoticVector3 → 𝓡) (x v) :
    dirDerivWithin univ (inj2 v) g x = v ⬝ᵥ hor (cgrad univ g x) := by
  rw [← dotProduct_cgrad, dotProduct_hor, hor_inj2, inj2_two, zero_mul, add_zero]

open scoped Matrix

private lemma phase_lower {F} (f : C.Fast ψ F)
    (hp : p ∈ C.S) (v : AsymptoticVector3) {g : AsymptoticVector3 → 𝓡}
    (e : (fun p => g (R.q p + v)) =ᶠ[𝓝 p] ψ)
    (rg : Regular g) :
    R.d * F ≤ ‖hor (cgrad univ g (R.q p + v))‖ := by
  have rp := R.regAt (C.here hp)
  have c := RegularAt.const (p := p) v
  let u := hor (cgrad univ ψ p)
  have un : ‖u‖ = F := f.grad p hp
  have eq := (rg.regAt univ_mem).cdr.dirDerivWithin_comp (rp.add c).cdr (mapsTo_univ ..) (inj2 u)
  have he : dirDerivWithin univ (inj2 u)
    (fun p => g (R.q p + v)) p = dirDerivWithin univ (inj2 u) ψ p :=
    cds_congr_nhds e [_]
  rw [he, rp.cdr.dirDerivWithin_add c.cdr, dirDerivWithin_const,
    add_zero, hor_dir, ← dotProduct_cgrad, dotProduct_hor,
    R.dirDerivWithin_axial (C.here hp), inj2_two, mul_zero, zero_mul, add_zero] at eq
  let y := dirDerivWithin univ (inj2 u) R.q p
  have h := norm_dotProduct_le (hor y) (hor (cgrad univ g (R.q p + v)))
  rw [← eq, norm_dotProduct_self, un] at h
  have yn : ‖y‖ = R.d⁻¹ * F :=
    (R.w.scale _ (C.here hp) _ (inj2_two u)).trans (by rw [norm_inj2, un])
  trop [h, norm_hor_le y, yn, f.high]

/-- Phase on the spool, certified on a set (packet amplitude support).
Horizontal frequency at least `D`. All frequencies cost at most `D`,
in the sense of centered phase derivative bounds at smaller widths. -/
structure Carrier (r D : ℝ) (S : Set AsymptoticVector3) (g : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular g
  lower {x : AsymptoticVector3} : x ∈ S → D ≤ ‖hor (cgrad univ g x)‖
  jet {x : AsymptoticVector3} : x ∈ S → ∀ w ∈ Ioc 0 r,
    JetBound {u | ‖u‖ ≤ w} (fun y => g y - g x) x (D * w)

/-- Extension of phase for IBP: cut it off with another velvet
amplitude m that equals 1 where a ≠ 0. The frequency lower bound
comes from information on a germ there. To bound higher phase costs,
we know m is 1 even in the larger disc by analytic continuation,
so control variation in that disc, then use the Cauchy estimate. -/
lemma Fast.carrier {F} (f : C.Fast ψ F) (v : C.Velvet a) :
    ∃ g, Carrier R.r (R.d * F) (support (C.fold a)) g ∧
      ∀ x, C.packet ψ a x = C.fold a x * wave (g x) := by
  obtain ⟨_, k, s, t⟩ := v.buf
  obtain ⟨m, vm, one⟩ := C.plateau k t
  let g := C.fold (fun p => m p * ψ p)
  have vel : C.Velvet (fun p => m p * ψ p) :=
    vm.smul f.pitch.reg.ni f.pitch.rig
  obtain ⟨n, _, d⟩ := vel.width
  have reg : Regular g := d.regOn (.univ_norm R.rp) n
  have val {p x} (hp : p ∈ C.S) (e : Same (R.q p) x) (ne : a p ≠ 0) : g x = ψ p := by
    unfold g
    rw [C.value hp e, one _ (s ⟨hp, ne⟩), one_mul]

  refine ⟨g, ⟨reg, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, ⟨i, hi, rfl⟩, ne⟩ := Fold.load_ne_zero hx
    refine phase_lower f hp (mk3 0 i) ?_ reg
    have u := C.isOpen.mem_nhds hp
    filter_upwards [u, (v.ni.continuousOn.continuousAt u).eventually_ne ne] with p hp ne
    exact val hp ⟨i, hi, rfl⟩ ne
  · rintro x hx w ⟨wp, wr⟩
    obtain ⟨p, hp, e, ne⟩ := Fold.load_ne_zero hx
    have eq : C.fold m =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(continuousOn_univ.mp v.width.1.continuousOn).continuousAt.eventually_ne hx]
        with y hy
      obtain ⟨_, hp', e', ne'⟩ := Fold.load_ne_zero hy
      exact (C.value hp' e').trans (one _ (s ⟨hp', ne'⟩))
    refine cjet_of_rigOn_ball wp ((vel.ball x wp wr).sub (.const _))
      ((n.mono (subset_univ _)).sub (.const _)) (fun y hy => ?_)
    have my := (vm.ball x wp wr).extend (.const 1) (mem_ball_self wp) eq hy
    rw [mem_ball, dist_eq_norm] at hy
    have hh := hy.trans_le wr
    have t := C.slide hp hh
    have r := C.spindle_slide hp e hh
    rw [add_sub_cancel] at r
    change ‖g y - g x‖ ≤ _
    rw [val hp e ne]
    unfold g
    rw [C.value t r, (C.value t r).symm.trans my, one_mul]
    exact (f.slide_le hp hh).trans (mul_le_mul_of_nonneg_left hy.le (by trop [f.high]))
  · intro x
    by_cases hx : x ∈ C.spindle
    · obtain ⟨p, hp, e⟩ := hx
      rw [pvalue hp e, C.value hp e]
      by_cases h : a p = 0
      · rw [h, zero_mul, zero_mul]
      · rw [val hp e h]
    rw [pzero hx, C.zero hx, zero_mul]

end Cell

end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
