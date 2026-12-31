module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.RecipeCodec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysRollCall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawGhostCodec

/-!
# Codec proof for density jets

Combining ink coding and beat coding. Our inputs (ink- and
beat-resolved) have sums of two different kinds: ink splits are
genuinely finite; beat splits use tame integration in a fixed
external set. We need closure under multiplication, including joint
liftability. All syntheses and recovery are exact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

noncomputable section
section

open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom]

/-! ## Beat characters -/

theorem trill_zero (α : K × K) : trill 0 α = 1 := by simp [trill]

theorem trill_origin (i : Beat) : trill i 0 = 1 := by simp [trill]

theorem trill_eq (i : Beat) (α : K × K) :
    trill i α = KC.phase (pairZ i.pair α) := by
  rw [pairZ_prod, pairZ_k, pairZ_k]
  rfl

theorem trill_waveZ (i : Beat) (α : K × K) :
    trill i ((2 * K.pi) • α) = waveZ i.pair α := by
  rw [trill_eq, pairZ_smul_right]
  rfl

theorem trill_add (i j : Beat) (α : K × K) :
    trill (i + j) α = trill i α * trill j α := by
  rw [trill_eq, trill_eq, trill_eq, Beat.pair_add, pairZ_add_left, KC.phase_add]

variable {X R : Type} [Reps X R] {U : Set X}

theorem lifts_trill {i : X → Beat} {α : X → K × K}
    (hi : LiftsOn i U) (ha : LiftsOn α U) :
    LiftsOn (fun x => trill (i x) (α x)) U :=
  have h := Beat.lifts_pair_iff.mpr hi
  ((h.fst.mul ha.fst).add (h.snd.mul ha.snd)).phase

theorem lifts_harmonic {i : X → Beat} {α : X → K × K}
    (hi : LiftsOn i U) (ha : LiftsOn α U) :
    LiftsOn (fun x => waveZ (i x).pair (α x)) U := by
  simp only [← trill_waveZ]
  exact lifts_trill hi ((LiftsOn.const _).smul ha)

theorem pair_int (i : Beat) : CartInt i.pair :=
  cartInt_prod.mpr ⟨cartInt_k.mpr i.1.int, cartInt_k.mpr i.2.int⟩

variable [Request] [Design] [Forecast] {s : Stage} {b : Book}

/-! ## Beat synthesis at one ink -/

/-- Summing a beat spectrum at phase angle `α`. -/
def song (s : Stage) (α : K × K) (x : K4) : Bin →ₗ[KC] KC where
  toFun F := ∫ᶻ i, trill i α * F i x ∂s.beats
  map_add' F G := by simp only [Pi.add_apply, mul_add, integralZ_add]
  map_smul' z F := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm _ z, integralZ_mul_l]

variable [GenericTheory]

private theorem beats_at {f : Beat → KC} (h : ∀ i, f i ≠ 0 → s.Allows s.fullWidth i)
    (i) (one : ∀ j, j ≠ i → f j = 0) :
    integralZ s.beats f = f i := by
  classical
  by_cases hy : f i = 0
  · have z : f = 0 := funext fun j => if e : j = i then e ▸ hy else one j e
    rw [hy, z]
    exact integralZ_zero _
  · exact s.counts_beats.single ((h _ hy).mem_beats le_rfl) (fun j _ => one j)

theorem lifts_song {α : X → K × K} {x : X → K4} {f : X → Bin}
    (ha : LiftsOn α U)
    (hf : LiftsOn (fun t : X × Beat => f t.1 t.2 (x t.1)) (U ×ˢ s.beats.set)) :
    LiftsOn (fun t => song s (α t) (x t) (f t)) U :=
  LiftsOn.integralZ_finite ((lifts_trill (.snd .id)
    (ha.comp (.fst .id) (fun _ h => h.1))).mul hf)

section
variable {F G : Bin}

/-- Faithful spectral decoding for a single bin. -/
theorem Binned.coeff_song [IntegrationTheory] [FourierTheory]
    (hf : Binned s F) (x : K4) (i : Beat) :
    fourierCoeffZ (fun α => song s ((2 * K.pi) • α) x F) i.pair = F i x := by
  classical
  rw [fourierCoeffZ_apply]
  change ∫ᶻ α, waveZ (-i.pair) α * (∫ᶻ j, trill j ((2 * K.pi) • α) * F j x ∂s.beats)
    ∂unitZ = _
  simp only [trill_waveZ, ← integralZ_mul_l]
  rw [integralZ_swap_finite]
  · have A (j : Beat) :
        (∫ᶻ α, waveZ (-i.pair) α * (waveZ j.pair α * F j x) ∂unitZ) =
        if i = j then F j x else 0 := by
      simpa only [fourierCoeffZ_apply, smul_eq_mul, Beat.pair_injective.eq_iff] using
        fourierCoeffZ_waveZ_smul (F j x) (pair_int j) (pair_int i)
    simp only [A]
    rw [beats_at _ i (fun j ne => ite_eq_right (Ne.symm ne)), ite_eq_left rfl]
    intro j hn
    exact hf.width (fun z => hn (by simp [z]))
  · exact (lifts_harmonic (.const (-i)) (.fst .id)).mul
      ((lifts_harmonic (.snd .id) (.fst .id)).mul
        (.post (.pair (.snd .id) (.const x)) hf.lifts))

/-- Synthesis converts the beat convolution to pointwise product.
Support bounds allow translating the beat window without changing
the integral. -/
public theorem character_combo {F G χ : Beat → KC}
    (lift : Lifts χ) (mult : ∀ i j, χ (i + j) = χ i * χ j)
    (lf : Lifts F) (lg : Lifts G)
    (hf : ∀ i, F i ≠ 0 → s.Allows s.fullWidth i)
    (hg : ∀ i, G i ≠ 0 → s.Allows s.fullWidth i) :
    (∫ᶻ k, χ k * (∫ᶻ i, F i * G (k - i) ∂s.beats) ∂s.beats) =
      (∫ᶻ i, χ i * F i ∂s.beats) * (∫ᶻ i, χ i * G i ∂s.beats) := by
  conv_lhs => simp only [← integralZ_mul_l]
  rw [integralZ_swap_finite, ← integralZ_mul_const_c]
  · refine integralZ_congr fun i _ => ?_
    by_cases hz : F i = 0
    · simp [hz]
    rw [← Stage.beats_add (hf _ hz)]
    · simp only [mult, add_sub_cancel_right]
      exact (integralZ_congr fun k _ => show χ k * χ i * _ = χ i * F i * (χ k * G k) by ac_rfl).trans
        (integralZ_mul_l ..)
    · exact (LiftsOn.id.post lift).mul (.mul (.const _) (.post (.sub .id (.const _)) lg))
    · intro j hn
      simpa using (hg (j - i) (by intro e; exact hn (by rw [e, mul_zero, mul_zero]))).add (hf _ hz)
  · exact .mul (.post (.fst .id) lift)
      (.mul (.post (.snd .id) lf) (.post (.sub (.fst .id) (.snd .id)) lg))

theorem song_fuse (hf : Binned s F) (hg : Binned s G)
    (x : K4) (α : K × K) :
    song s α x (fuse s F G) = song s α x F * song s α x G :=
  character_combo (F := fun i => F i x) (G := fun i => G i x)
    (lifts_trill .id (.const α)) (fun _ _ => trill_add _ _ _)
    (.post (.pair .id (.const x)) hf.lifts)
    (.post (.pair .id (.const x)) hg.lifts)
    (fun _ h => hf.width (fun z => h (congrFun z x)))
    (fun _ h => hg.width (fun z => h (congrFun z x)))

theorem song_dc (u : K4 → KC) (x α) :
    song s α x (dc u) = u x := by
  change ∫ᶻ i, trill i α * dc u i x ∂s.beats = _
  rw [beats_at _ 0]
  · rw [trill_zero, one_mul, dc_zero]
  · intro i hi
    rw [dc_ne u hi, Pi.zero_apply, mul_zero]
  · intro i hz
    obtain rfl | ne := eq_or_ne i 0
    · exact .zero
    · simp [dc_ne u ne] at hz

omit [GenericTheory] in
theorem fuse_ne {i} (hz : fuse s F G i ≠ 0) :
    ∃ j, F j ≠ 0 ∧ G (i - j) ≠ 0 := by
  by_contra! h
  apply hz
  funext x
  refine (integralZ_congr fun j _ => ?_).trans (integralZ_zero _)
  by_cases e : F j = 0
  · simp [e]
  · simp [h _ e]

end

/-! ## Full closure -/

variable {F G : Cellar b} {n l : ℕ} {m : Ink b.Wave}

theorem Stocked.blend (hf : Stocked s b n F) (hg : Stocked s b l G) :
    Stocked s b (n + l) (cask s F G) where
  lifts := by
    simp only [cask, Finset.sum_apply]
    refine Ink.lifts_splits
      (H := fun (t : Ink b.Wave × Beat × K4) m m' => fuse s (F m) (G m') t.2.1 t.2.2)
      (.fst .id) ?_
    refine LiftsOn.integralZ_finite ?_
    exact .mul
      (.post (.pair (.fst (.snd (.fst .id)))
        (.pair (.snd .id) (.snd (.snd (.fst (.fst .id)))))) hf.lifts)
      (.post (.pair (.snd (.snd (.fst .id)))
        (.pair (.sub (.fst (.snd (.fst (.fst .id)))) (.snd .id))
          (.snd (.snd (.fst (.fst .id)))))) hg.lifts)
  width := by
    intro m i hz
    rw [cask, Finset.sum_apply] at hz
    obtain ⟨p, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨j, a, b⟩ := fuse_ne h
    exact add_sub_cancel j i ▸ Stage.Allows.add (hf.width a) (hg.width b)
  card := by
    intro m hz
    obtain ⟨p, hp, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    rw [← mem_tears.mp hp, Multiset.card_add]
    exact add_le_add
      (hf.card (fun z => h (by rw [z, fuse_zero_left])))
      (hg.card (fun z => h (by rw [z, fuse_zero_right])))

/-- Reading all inks at the given beat angles and point. -/
def choir (s : Stage) (α : K × K) (x : K4) (f : Cellar b) (m : Ink b.Wave) : KC :=
  song s α x (f m)

theorem Stocked.lifts_choir (hf : Stocked s b n F) (α x) : Lifts (choir s α x F) :=
  lifts_song (.const _) (.post (.pair (.fst .id) (.pair (.snd .id) (.const _))) hf.lifts)

omit [GenericTheory] in
theorem Stocked.card_choir (hf : Stocked s b n F) {α x}
    (hz : choir s α x F m ≠ 0) : m.card ≤ n :=
  hf.card (fun z => hz (by rw [choir, z, map_zero]))

theorem choir_cask (hf : Stocked s b n F) (hg : Stocked s b l G)
    (α x) :
    choir s α x (cask s F G) = Ghost.conv (choir s α x F) (choir s α x G) := by
  funext m
  rw [choir, cask, map_sum]
  exact Finset.sum_congr rfl (fun _ _ => song_fuse (hf.binned _) (hg.binned _) x α)

omit [GenericTheory] in
theorem spool_apply (a : Dials) (x) :
    spool s b F a x = Ghost.synth s.shelves (choir s a.2 x F) a.1 := rfl

theorem spool_cask (hf : Stocked s b n F) (hg : Stocked s b l G)
    (le : n + l ≤ s.shelves) :
    spool s b (cask s F G) = spool s b F * spool s b G := by
  funext a x
  rw [spool_apply, choir_cask hf hg]
  exact Ghost.synth_conv (hf.lifts_choir ..) (hg.lifts_choir ..)
    (fun _ _ p q => (add_le_add (hf.card_choir p) (hg.card_choir q)).trans le) _

omit [GenericTheory] in
theorem mont_apply (χ : Ink b.Wave → KC) (y : Coil) (x) :
    mont s b χ y x =
      ∫ᶻ m, χ m * choir s 0 x (monitor s b y) m ∂Ink.countZ b.Wave s.shelves := by
  simp [mont, choir, song, trill_origin, integralZ_mul_l]

/-! ## Constant signal -/

omit [GenericTheory] in
theorem ground_stocked {u : K4 → KC} (hu : Lifts u) : Stocked s b 0 (ground b u) where
  lifts := by
    classical
    simp only [ground, dc, ite_apply, Pi.zero_apply]
    exact .if_then_else (.eq (.fst .id) (.const _))
      (.if_then_else (.eq (.fst (.snd .id)) (.const _))
        (.post (.snd (.snd .id)) hu) (.const _))
      (.const _)
  width {m i} hz := by
    obtain rfl | ne := eq_or_ne i 0
    · exact .zero
    exact False.elim (hz (by simp [ground, dc_ne u ne, ite_apply]))
  card {m} hz := by
    obtain rfl | ne := eq_or_ne m 0
    · simp
    · exact False.elim (hz (ground_ne _ _ ne))

omit [GenericTheory] in
theorem choir_ground_ne (α x u) (hne : m ≠ 0) :
    choir s α x (ground b u) m = 0 := by
  rw [choir, ground_ne _ _ hne, map_zero]

theorem choir_ground (α x u) :
    choir s α x (ground b u) 0 = u x := by
  rw [choir, ground_zero, song_dc]

theorem spool_ground (u) :
    spool s b (ground b u) = fun _ => u := by
  funext a x
  rw [spool_apply, Ghost.synth_single (m := 0) (by simp) (fun _ _ ne => choir_ground_ne _ _ _ ne),
    Ghost.ph_zero, choir_ground, one_mul]

/-! ## Decoding and reassembling -/

variable [IntegrationTheory] [FourierTheory]

theorem decoded (hf : Stocked s b n F) (le : n ≤ s.shelves) :
    monitor s b (spool s b F) = F := by
  funext m i x
  simp only [monitor, listen, spool_apply,
    Ghost.rd_synth (hf.lifts_choir _ _) (fun _ hn => (hf.card_choir hn).trans le)]
  exact (hf.binned m).coeff_song x i

theorem product_decoded {x y} (hx : Spun s b n x)
    (hy : Spun s b l y) (le : n + l ≤ s.shelves) :
    Spun s b (n + l) (x * y) ∧ monitor s b (x * y) = cask s (monitor s b x) (monitor s b y) := by
  have h := hx.stocked.blend hy.stocked
  have r := spool_cask hx.stocked hy.stocked le
  rw [hx.spool, hy.spool] at r
  have q := decoded h le
  rw [r] at q
  exact ⟨⟨by rwa [q], by rwa [q]⟩, q⟩

public theorem recipe : RecipeTheory where
  lifts_spool h := by
    simp only [spool_apply]
    refine Ghost.lifts_synth _ ?_ (.fst (.fst (.snd .id)))
    exact lifts_song (.snd (.fst (.snd (.fst .id))))
      (.post (.pair (.fst (.fst (.fst .id)))
        (.pair (.snd (.fst .id)) (.pair (.snd .id) (.snd (.snd (.fst (.fst .id))))))) h)
  lifts_monitor h := by
    unfold monitor listen
    refine liftsOn_fourierCoeffZ ?_ (Beat.lifts_pair_iff.mpr (.fst (.snd (.snd .id))))
    unfold Function.uncurry
    refine Ghost.lifts_rd _ (.fst (.snd (.fst .id))) ?_
    unfold Function.uncurry
    exact .post (.pair (.fst (.fst (.fst .id)))
      (.pair (.pair (.snd .id) (.smul (.const (2 * K.pi)) (.snd (.fst .id))))
        (.snd (.snd (.snd (.fst (.fst .id))))))) h
  ground _ hu _ := ⟨ground_stocked hu, spool_ground _⟩
  read _ := decoded
  product _ := product_decoded
  reassemble_ground {s b χ u} _ z hu := by
    funext x
    have h := decoded (s := s) (b := b) (ground_stocked hu) (Nat.zero_le _)
    rw [spool_ground] at h
    rw [mont_apply, h, Ink.countZ_single (m := 0) (by simp)]
    · rw [z, choir_ground, one_mul]
    · intro m _ ne
      rw [choir_ground_ne _ _ _ ne, mul_zero]
  reassemble_mul _ h hx hy le := by
    funext x
    simp only [Pi.mul_apply, mont_apply, (product_decoded hx hy le).2,
      choir_cask hx.stocked hy.stocked, Ghost.conv_twist _ _ h.add]
    exact Ghost.countZ_conv (h.lifts.mul (hx.stocked.lifts_choir ..))
      (h.lifts.mul (hy.stocked.lifts_choir ..))
      fun _ _ p q => (add_le_add (hx.stocked.card_choir (right_ne_zero_of_mul p))
        (hy.stocked.card_choir (right_ne_zero_of_mul q))).trans le

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.recipe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
