module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pulse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Sound.TurnVel
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.RadialAmplitudes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ground


open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore.Sound
open Analysis.AsymptoticField Set Filter PhysicalExtension
open scoped Topology FastPack FastCol

variable [Scale]

/-! ## Jets of the demodulated shape function -/

section

open Function

abbrev Grain := 𝓡 × 𝓡 → 𝓒

/-- Jet control needed on the envelope. The center is (time, axial). -/
structure Mill (s z : 𝓡) (t d : ℝ) (f : Grain) (A : ℝ) : Prop where
  time : 0 ≤ t
  axial : 0 ≤ d
  reg : ∃ U, IsOpen U ∧ s ∈ U ∧ RegularOn f (U ×ˢ univ)
  jet : ∀ y, ‖y - z‖ ≤ 1 → JetBound (disk t ×ˢ disk d) f (s, y) A

section

variable {s z : 𝓡} {t d r A B : ℝ} {f : Grain}

theorem Mill.nonneg (h : Mill s z t d f A) : 0 ≤ A :=
  (h.jet z (by simp)).nonneg

variable [ExRad]

abbrev ann := (areaTile Side.inner).dom

/-- Symbol estimate. -/
structure Etch (g : 𝓡 → 𝓡 → 𝓒) (a : 𝓡) (r B : ℝ) : Prop where
  test : TestOn g ann
  band : ∀ y ∈ ann, Band (g y) 1
  jet : ∀ ξ, JetBound (disk r ×ˢ disk ‖ξ‖) (uncurry g) (a, ξ) B

theorem Etch.short {g : 𝓡 → 𝓡 → 𝓒} {a} (h : Etch g a r B) {y} (hy : y ∈ ann) :
    Short (icft (g y)) 1 :=
  (h.band y hy).short_icft (h.test.test hy) zero_le_one

theorem mul_est {g : 𝓡 → 𝓡 → 𝓒} {a} (ha : a ∈ ann) (hr : 0 ≤ r)
    (hg : Etch g a r B) (hf : Mill s z t d f A) :
    JetBound (scale t r d) (fun p => cmul (g p.2.2) (fun y => f (p.1, y)) p.2.1)
      (s, z, a) (B * A) := by
  obtain ⟨U, ho, hs, hf'⟩ := hf.reg
  let S := U ×ˢ (univ : Set 𝓡) ×ˢ ann
  let F (p : Param) (y : 𝓡) := f (p.1, p.2.1 + y)
  have hop : IsOpen ann := (areaTile Side.inner).isOpen
  have hS : IsOpen S := ho.prod (isOpen_univ.prod hop)
  have hp : (s, z, a) ∈ S := ⟨hs, trivial, ha⟩
  have hF : RegularOn (uncurry F) (S ×ˢ univ) :=
    hf'.comp (RegularOn.id.fst.fst.prod (RegularOn.id.fst.snd.fst.add RegularOn.id.snd))
      (fun _ h => ⟨h.1.1, trivial⟩)
  have ht : TestOn (fun p : Param => g p.2.2) S :=
    hg.test.comp RegularOn.id.snd.snd fun _ h => h.2.2
  let L := ContinuousLinearMap.fst 𝓡 𝓡 (𝓡 × 𝓡)
  let R := ContinuousLinearMap.snd 𝓡 𝓡 (𝓡 × 𝓡)
  refine (ht.cjet_cmul_kernel_short hF hS hp ?_ 1 zero_le_one
    (fun _ h => hg.short h.2.2) 0 ?_).congr ?_
  · intro x
    obtain ⟨C, hc, hc'⟩ := cjet_icft_param hg.test hop ha
      (show (0 : 𝓡) ∈ disk r from by simpa [disk]) hg.jet x
    exact ⟨C, hc.comp_linear (x := (s, z, a)) ((ContinuousLinearMap.snd 𝓡 _ _).comp R)
      (fun _ h => h.2.2), hc'⟩
  · intro x hx
    have hz : PositiveOrderJetBound (scale t r d) (fun p => p.2.1 + (0 - x)) (s, z, a) (disk d) :=
      (CJetOffset.of_clm ((ContinuousLinearMap.fst 𝓡 _ _).comp R) hf.axial
        (fun _ h => h.2.1)).toMap.add_const _
    have hm := ((CJetOffset.of_clm (P := scale t r d) L hf.time (fun _ h => h.1)).toMap.prod hz)
    exact ((hf.jet (z + (0 - x)) (by simpa)).comp
      (f := fun p : Param => (p.1, p.2.1 + (0 - x))) hm : _)
  · filter_upwards with p
    simpa using (cmul_translate (g p.2.2) (fun y => f (p.1, y)) p.2.1 0).symm

/-! ### Symbol bounds -/

abbrev mold := symAmp Side.inner

abbrev skin (k : 𝓡) := (max 1 ‖k‖)⁻¹

variable {a : 𝓡}

theorem mold_etch (m) (ha : a ∈ ann) : Etch (mold m) a depth 1 :=
  ⟨amp_testOn _ m, fun _ h => Flat.amp_band_inner ExteriorPotential.good m (mem_tube h),
    fun ξ => (amp_joint m ha ξ).mono_set fun _ h =>
      ⟨(show ‖_‖ ≤ depth from h.1).trans (swing_ge _), h.2⟩⟩

def comb (k : 𝓡) (m : ℤ) (a ξ : 𝓡) := (ccut 1 ξ : 𝓒) * mold m a (k + ξ)

def price (m : ℤ) (k : 𝓡) : ℝ := if m = 0 then 1 else skin k

theorem comb_jet (m) (ha : a ∈ ann) (k ξ : 𝓡) :
    JetBound (disk (skin k) ×ˢ disk ‖ξ‖) (uncurry (comb k m)) (a, ξ) (price m k) := by
  have cut := short_ccut (one_pos (α := 𝓡))
  rw [norm_one] at cut
  rcases lt_or_ge 1 ‖ξ‖ with h | h
  · refine ((JetBound.const 0).mono (by rw [norm_zero, price]; split <;> trop)).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (cut.eventually_zero h)] with x hx
    rw [uncurry_apply_pair, comb, hx, map_zero, zero_mul]
  have he : skin (k + ξ) = skin k := by
    have he : ‖k‖ ≤ max 1 ‖k + ξ‖ := by
      conv_lhs => rw [← add_sub_cancel_right k ξ]
      trop [h]
    trop [he, h]
  have hr : skin k ≤ Flat.reach ExteriorPotential.Λ a (k + ξ) := by
    unfold Flat.reach
    trop [he, ExteriorPotential.good.largeΛ]
  have ampj : JetBound (disk (Flat.reach ExteriorPotential.Λ a (k + ξ)) ×ˢ disk (max 1 ‖k + ξ‖))
      (uncurry (mold m)) (a, k + ξ) (price m k) := by
    rw [price]
    split
    · exact Flat.cjet_amp ExteriorPotential.good .inner m (mem_tube (s := .inner) (y := a) ha) _
    · rw [← he]
      exact Flat.cjet_amp_gain ExteriorPotential.good .inner ‹m ≠ 0›
        (mem_tube (s := .inner) (y := a) ha) _
  let P := disk (skin k) ×ˢ disk ‖ξ‖
  have f : CJetOffset P Prod.fst (a, ξ) (skin k) :=
    CJetOffset.of_clm (P := P) (A := skin k) (ContinuousLinearMap.fst _ _ _)
      (by trop) (fun _ v => v.1)
  have g : CJetOffset P Prod.snd (a, ξ) ‖ξ‖ :=
    CJetOffset.of_clm (P := P) (A := ‖ξ‖) (ContinuousLinearMap.snd _ _ _)
      (by trop) (fun _ v => v.2)
  have pm := ((f.mono hr).toMap.prod
    (((g.const_add k).mono (h.trans (le_max_left 1 ‖k + ξ‖))).toMap))
  have cj := cjet_ccut one_pos ξ
  rw [norm_one, max_eq_right h] at cj
  exact (((cj.comp (g.mono h).toMap).ofReal.mul (ampj.comp
    (f := fun p => (p.1, k + p.2)) pm)).mono (one_mul _).le : _)

theorem comb_etch (m) (ha : a ∈ ann) (k : 𝓡) :
    Etch (comb k m) a (skin k) (price m k) := by
  have hb : ∀ y ∈ ann, Band (comb k m y) 1 := by
    intro y hy
    have h1 := band_ccut (one_pos (α := 𝓡))
    have h2 := ((mold_etch m ha).band y hy).comp_affine 1 k
    simp only [one_mul, norm_one, add_comm _ k] at h2
    rw [norm_one, inv_one] at h1
    exact h1.mul h2
  refine ⟨⟨?_, ⟨‖(1 : 𝓡)‖, ?_⟩, ⟨1, hb⟩⟩, hb, comb_jet m ha k⟩
  · exact (((regular_ccut _).after RegularOn.id.snd).ofReal.mul
      ((amp_testOn .inner m).reg.comp (S := ann ×ˢ univ)
        (RegularOn.id.fst.prod ((RegularOn.const k).add RegularOn.id.snd))
        (fun _ h => ⟨h.1, trivial⟩)) : _)
  · intro _ _ x hx
    rw [comb, short_ccut one_pos hx, map_zero, zero_mul]

theorem comb_screen (m) (ha : a ∈ ann) {k} (hk : 1 < ‖k‖)
    (hd : skin k < ‖a - 1 / 2‖) : Etch (comb k m) a (skin k) 0 := by
  have h := comb_etch m ha k
  refine ⟨h.test, h.band, fun ξ => ?_⟩
  refine ((JetBound.const 0).mono (norm_zero.le)).congr ?_
  have ho : IsOpen ann := (areaTile Side.inner).isOpen
  have n : ∀ᶠ y in 𝓝 a, skin k < ‖y - 1 / 2‖ :=
    (continuousAt_id.sub continuousAt_const).norm.eventually (lt_mem_nhds hd)
  filter_upwards [continuous_fst.continuousAt.eventually (n.and (ho.eventually_mem ha))]
    with ⟨y, x⟩ ⟨hy, hya⟩
  change skin k < ‖y - 1 / 2‖ at hy
  change (ccut 1 x : 𝓒) * mold m y (k + x) = 0
  rcases lt_or_ge 1 ‖x‖ with hx | hx
  · rw [short_ccut one_pos (by simpa using hx), map_zero, zero_mul]
  · have he : ‖k + x‖ = ‖k‖ :=
      (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (hx.trans_lt hk).ne').trans (max_eq_left (hx.trans hk.le))
    exact mul_eq_zero_of_right _ (Flat.Bessel.amp_depth_screen ExteriorPotential.good m (mem_tube hya)
      (by rwa [he]) (by trop [he, hy, hk]))

/-! ### Sounding a single mode -/

def formed (m : ℤ) (f : Grain) (p : Param) := shapeH m (fun y => f (p.1, y)) p.2

def play (m : ℤ) (f : Grain) := shaped m (formed m f)

variable {p : BX}

theorem broad (hp : p.2 ∈ bore) (m : ℤ) (h : Mill p.1 (p.2 2) t depth f A) :
    JetBound (axes t depth depth) (play m f) p (Real.exp 1 * A) := by
  have hg := mkGrid (p := p) hp h.time depth_pos le_rfl depth_lt.le
  have hp' : area p.2 ∈ ann := hp
  have h1 : JetBound (scale t depth depth) (formed m f) (polar p) (1 * A) :=
    mul_est hp' depth_pos.le (mold_etch m hp') h
  have hj : Clear (axes t depth depth) 0 0 (play m f) p (Real.exp 1 * A) := by
    refine shaped_clear hg (by simp) m ?_
    rw [show stripPhase 0 0 (formed m f) = formed m f by funext q; simp [stripPhase]]
    exact h1.mono (by unfold depth; trop [h.nonneg])
  simpa only [demod_zero] using hj.jet

theorem shifted {ω k : 𝓡} {f e : Grain} {q : Param} (ha : q.2.2 ∈ ann)
    (hf : ∀ y, f (q.1, y) = wave (k * y - ω * q.1) * e (q.1, y))
    (he : Regular (fun y => e (q.1, y))) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hb : Band (fun y => e (q.1, y)) ρ) (m) :
    stripPhase ω k (formed m f) q =
      cmul (comb k m q.2.2) (fun y => e (q.1, y)) q.2.1 := by
  let f' (y) := f (q.1, y)
  let c := ω * q.1
  let m' := mold m q.2.2
  have ht : Test m' := amp_test m (s := .inner) (y := q.2.2) ha
  have hr : Regular f' := by
    unfold f'
    rw [funext hf]
    exact ((((RegularOn.const k).mul RegularOn.id).sub (.const c)).wave.mul he : _)
  have hd : (fun y => wave (-(k * y)) * f' y) = wave (-c) • (fun y => e (q.1, y)) := by
    funext y
    change wave _ * f _ = wave (-c) * _
    rw [hf, ← mul_assoc, ← wave_add, ← add_sub_assoc, neg_add_cancel, zero_sub]
  have hd' := cmul_demod ht hr k
  rw [hd, cmul_smul (ht.shift k) he] at hd'
  change wave (c - k * q.2.1) * cmul m' f' q.2.1 = _
  rw [sub_eq_add_neg, wave_add, mul_assoc]
  have hmul := congrFun hd' q.2.1
  dsimp only [Pi.smul_apply, smul_eq_mul] at hmul
  rw [hmul, ← mul_assoc, ← wave_add, add_neg_cancel, wave_zero, one_mul]
  refine congrFun (cmul_congr_of_band (ht.shift k)
    ((comb_etch m ha k).test.test ha) he hb hρ (fun ξ hξ => ?_)) _
  rw [comb, ccut_eq_one_of_lt one_pos (by rw [norm_one]; exact hξ.trans_lt hρ'),
    map_one, one_mul]

theorem narrow (hp : p.2 ∈ bore) {ω k : 𝓡} {m : ℤ} {e : Grain}
    (he : Mill p.1 (p.2 2) t 1 e A)
    (hf : ∀ᶠ s in 𝓝 p.1, ∀ y, f (s, y) = wave (k * y - ω * s) * e (s, y))
    (hb : ∀ᶠ s in 𝓝 p.1, ∃ ρ, 0 < ρ ∧ ρ < 1 ∧ Band (fun y => e (s, y)) ρ)
    (h : Etch (comb k m) (area p.2) (skin k) B)
    {M} (hm : B * A ≤ M * skin k) :
    Clear (axes t (skin k) 1) ω k (play m f) p M := by
  have hg : Grid p t (skin k) 1 := mkGrid hp he.time (by trop) (by trop) (by trop)
  refine shaped_clear hg (by trop) m (((mul_est hp hg.pos.le h he).mono hm).congr ?_)
  obtain ⟨U, ho, hs, hr⟩ := he.reg
  have hop : IsOpen ann := (areaTile Side.inner).isOpen
  have ha : ∀ᶠ q in 𝓝 (polar p), q.2.2 ∈ ann :=
    continuous_snd.snd.continuousAt.eventually (hop.eventually_mem hp)
  filter_upwards [ha, continuous_fst.continuousAt.eventually
    (hf.and (hb.and (ho.eventually_mem hs)))] with q hq ⟨h1, ⟨ρ, hρ, hρ', hb'⟩, hs'⟩
  exact shifted hq h1 (hr.comp ((RegularOn.const _).prod RegularOn.id)
    (fun _ _ => ⟨hs', trivial⟩)) hρ hρ' hb' m

theorem play_DC (hp : p.2 ∈ bore) {c} (hc : ∀ y, f (p.1, y) = c) :
    play 0 f p = ![0, 0, -2 * c] := by
  let x := (p.2 2, area p.2)
  have hop : IsOpen ann := (areaTile Side.inner).isOpen
  have he : (fun v => formed 0 f (p.1, v)) =ᶠ[𝓝 x] fun _ => -2 * c := by
    filter_upwards [continuous_snd.continuousAt.eventually (hop.eventually_mem hp)]
      with v hv
    change cmul (mold 0 v.2) (fun y => f (p.1, y)) v.1 = _
    have ht : Test (mold 0 v.2) := (mold_etch 0 hv).test.test hv
    have hd : mold 0 v.2 0 = -2 := Flat.amp_stream_zero ExteriorPotential.good (mem_tube hv)
    rw [funext hc, cmul_const ht, hd]
  have hv v : dirDerivWithin univ v (fun y => formed 0 f (p.1, y)) x = 0 :=
    (cds_congr_nhds he [v]).trans (dirDerivWithin_const ..)
  have hh : formed 0 f (p.1, x) = -2 * c := he.self_of_nhds
  simp [play, shaped, shapeVel, ← show x = (p.2 2, area p.2) from rfl, hv, hh]

end

/-! ### Broad application: comparison local to axial unit size -/

variable {τ υ : Tile 𝓡} {s t : 𝓡} {x : AsymptoticVector3} {M : ℝ}

theorem mill_broad (f : TrigonometricField (τ.prod zTile)) (hs : s ∈ τ.dom) (z : 𝓡)
    (hf : ∀ y, ‖y - z‖ ≤ 1 → ‖f (s, y)‖ ≤ M) :
    Mill s z 0 depth f M := by
  let S := {p : 𝓡 × 𝓡 | p.1 = s ∧ ‖p.2 - z‖ ≤ 1}
  have hs' : S ⊆ (τ.prod zTile).dom := fun _ h => ⟨by rwa [h.1], trivial⟩
  refine ⟨le_rfl, depth_pos.le, ⟨_, τ.isOpen, hs, f.reg⟩, fun y hy =>
    TrigonometricField.SafeDir.jet (S := S) ?_ ?_ ⟨hs, trivial⟩ ⟨rfl, hy⟩⟩
  · rintro ⟨t, v⟩ ⟨ht, hv⟩
    change ‖t‖ ≤ 0 at ht
    change ‖v‖ ≤ depth at hv
    simp at ht; subst t
    refine TrigonometricField.SafeDir.cap hs'
      ⟨mem_of_mem_nhds τ.cap_mem, hv.trans depth_le_z⟩ ?_
    intro p hp c hc _
    refine ⟨by simpa using hp.1, ?_⟩
    change ‖p.2 + c * v - z‖ ≤ _
    rw [add_sub_right_comm]
    trop [hp.2, hc, hv, depth_lt]
  · rintro ⟨t, v⟩ ⟨(ht : t = s), hv⟩
    subst t
    exact hf v hv

variable [ExRad] [Operator] [Meters] [Vacuum] [PhysicalExtension.Laws]

def sectionWind (m : ℤ) (f : TrigonometricField (τ.prod zTile))
    (s : 𝓡) (x : AsymptoticVector3) : CV :=
  fun j => bulkSpeed m j f (s, x)

theorem match_wind (m) (f : TrigonometricField (τ.prod zTile)) (g : TrigonometricField (υ.prod zTile))
    (hs : s ∈ τ.dom) (ht : t ∈ υ.dom)
    (he : ∀ z, f (s, z) = g (t, z)) (hx : x ∈ bore) :
    sectionWind m f s x = sectionWind m g t x := by
  funext j
  rw [sectionWind, sectionWind, speed_shape _ _ _ hs hx, speed_shape _ _ _ ht hx, funext he]

theorem wind_broad (m) (f : TrigonometricField (τ.prod zTile)) (hs : s ∈ τ.dom) (hx : x ∈ bore)
    (hf : ∀ z, ‖z - x 2‖ ≤ 1 → ‖f (s, z)‖ ≤ M) :
    JetBound {v | ‖v‖ ≤ depth} (sectionWind m f s) x (Real.exp 1 * M) := by
  have h := broad (p := (s, x)) hx m (mill_broad f hs _ hf)
  have g : JetBound {v | ‖v‖ ≤ depth} (fun y => play m f (s, y)) x (Real.exp 1 * M) := by
    refine h.right fun v hv => ?_
    have hj j := (norm_le_pi_norm v j).trans hv
    exact ⟨norm_zero.le, hj _, hj _, hj _⟩
  refine g.congr ?_
  filter_upwards [(cartTile Side.inner).isOpen.mem_nhds hx] with y hy
  exact funext fun j => speed_shape m j f hs hy

theorem wind_diff (m) (f : TrigonometricField (τ.prod zTile)) (g : TrigonometricField (υ.prod zTile))
    (hs : s ∈ τ.dom) (ht : t ∈ υ.dom) (hx : x ∈ bore)
    (hb : ∀ z, ‖z - x 2‖ ≤ 1 → ‖f (s, z) - g (t, z)‖ ≤ M) :
    JetBound {v | ‖v‖ ≤ depth} (fun y => sectionWind m f s y - sectionWind m g t y) x
      (Real.exp 1 * M) := by
  let g' : TrigonometricField (τ.prod zTile) := TrigonometricField.snd (TrigonometricField.lslice t g)
  have he z : g' (s, z) = g (t, z) := by
    have hz : z ∈ zTile.dom := trivial
    exact (TrigonometricField.snd_apply _ (show (s, z) ∈ (τ.prod zTile).dom from ⟨hs, hz⟩)).trans
      (TrigonometricField.lslice_apply _ ht hz)
  refine (wind_broad m (f - g') hs hx (fun z hz => ?_)).congr ?_
  · rw [TrigonometricField.sub_apply, he]
    exact hb z hz
  · filter_upwards [(cartTile Side.inner).isOpen.mem_nhds hx] with y hy
    rw [← match_wind m g' g hs ht he hy]
    funext j
    rw [Pi.sub_apply, sectionWind, sectionWind, sectionWind,
      ContinuousLinearMap.map_sub, TrigonometricField.sub_apply]

variable [Platform] [Aligned]

theorem local_sub {g : Packet (τ.prod zTile)} {h : Packet (υ.prod zTile)}
    (hs : s ∈ τ.dom) (ht : t ∈ υ.dom) (hx : x ∈ bore)
    (hb : ∀ i z, ‖z - x 2‖ ≤ 1 → ‖g i (s, z) - h i (t, z)‖ ≤ M) :
    JetBound {v | ‖v‖ ≤ depth}
      (fun y => combine (Vel g) (s, y) - combine (Vel h) (t, y)) x (Real.exp 1 * M) := by
  have h1 := (chorus (Vel g) (p := (s, x)) ⟨hs, hx⟩).slice
  have h2 := (chorus (Vel h) (p := (t, x)) ⟨ht, hx⟩).slice
  refine (h1.sub h2).jet fun i => ?_
  rw [strand_eq, strand_eq]
  refine (wind_diff (Label.m i) ((Packet.relax g) i) ((Packet.relax h) i) hs ht hx
    (fun z hz => ?_) : JetBound _ _ _ (Real.exp 1 * M))
  rw [Packet.relax_apply, Packet.relax_apply, TrigonometricField.smul_apply,
    TrigonometricField.smul_apply, ← smul_sub, norm_smul]
  trop [hb i z hz, Label.norm_inv_cr_le i]

theorem platform_law [MetersLaw] : PlatformLaw where
  strand_vel g i p := congrFun (strand_eq g i) p
  vel_star := vel_star
  read_combine := read_combine
  local_sub hs ht _ hx _ hb := local_sub hs ht hx hb
  raw_harm := raw_harm
  raw_jet := raw_jet

end

/-! ## Single-mode envelopes and velocity estimates -/

section

/-! ### The window used for estimates

A time span in a jet bound will be either the basic step, or zero for a
fixed-time estimate. The window is on the original slab.
-/

abbrev spanT := je (-100)
def Span (δ : ℝ) := δ = spanT ∨ δ = 0

structure Window (p : BX) (δ : ℝ) (y : 𝓡 × 𝓡) : Prop where
  mem : y ∈ slab.dom
  clock : ‖y.1 - emissionTimescale * p.1‖ ≤ ‖emissionTimescale‖ * δ
  axial : ‖y.2 - p.2 2‖ ≤ 1

abbrev Env := TrigonometricField slab

def Small (p : BX) (δ : ℝ) (f : Env) (M : ℝ) :=
  ∀ y, Window p δ y → ‖f y‖ ≤ M

variable {p : BX} {δ M : ℝ} {f : Env}

section

omit [Scale]

theorem span : Span spanT := .inl rfl
theorem fixedTime : Span 0 := .inr rfl

theorem Span.nonneg (h : Span δ) : 0 ≤ δ := by rcases h with rfl | rfl <;> trop

end

theorem window_center (hp : p ∈ region) (hδ : Span δ)
    {y} (hy : ‖y - p.2 2‖ ≤ 1) : Window p δ (emissionTimescale * p.1, y) :=
  ⟨⟨hp.1, trivial⟩, by simpa using mul_nonneg (norm_nonneg emissionTimescale) hδ.nonneg, hy⟩

theorem small (hf : ‖f‖ ≤ M) : Small p δ f M :=
  fun y _ => (f.norm_apply_le y).trans hf

theorem Window.fixedTime {y} (h : Window p 0 y) : y.1 = emissionTimescale * p.1 := by
  simpa [sub_eq_zero] using h.clock

def slowEnv (f : Env) (y : 𝓡 × 𝓡) := f (emissionTimescale * y.1, y.2)

def lift (f : Env) (p : BX) := slowEnv f (p.1, p.2 2)

theorem slow_reg (f : Env) : RegularOn (slowEnv f) (slow ×ˢ univ) :=
  f.reg.comp (((RegularOn.const emissionTimescale).mul RegularOn.id.fst).prod
    RegularOn.id.snd) fun _ hy => hy

structure Voice (f : Env) : Prop where
  time : f.Rate Frame.et (fun _ => ‖sig‖)
  axial : f.Rate Frame.ez (fun _ => ‖rho‖)

namespace Voice

theorem band (hf : Voice f) {s} (hs : s ∈ slow) :
    Band (fun y => slowEnv f (s, y)) ‖rho‖ := by
  have pos : 0 < ‖rho‖ := by trop
  refine ⟨‖f‖, fun y => ?_⟩
  have hx : (emissionTimescale * s, y) ∈ slab.dom := ⟨hs, trivial⟩
  have hi := hf.axial.rateAt (Panel.rate_z pos) hx
  exact ((TrigonometricField.rateAt_right_iff_cjet pos hx).mp hi).mono_set
    fun v hv => show ‖v‖ ≤ _ from by trop [show ‖v‖ * ‖rho‖ ≤ 1 from hv]

def window (p : BX) (δ : ℝ) := {y | Window p δ y}

theorem safe_axial (hf : Voice f) {z : 𝓡} (hz : ‖z‖ ≤ 1) :
    TrigonometricField.SafeDir (window p δ) f (z • Frame.ez) := by
  refine TrigonometricField.SafeDir.rate (Panel.rate_z one_pos)
    (hf.axial.mono (by intros; trop) (by intros; trop))
    (fun _ hy => hy.mem) (fun _ _ => by simpa) ?_
  intro y hy c hc h
  refine ⟨h, ?_, ?_⟩
  · change ‖y.1 + c * 0 - _‖ ≤ _
    simpa using hy.clock
  · change ‖y.2 + c * 1 - _‖ ≤ _
    rw [add_sub_right_comm]
    trop [hy.axial, hc]

theorem safe_time (hf : Voice f) (hδ : Span δ) {s : 𝓡} (hs : ‖s‖ ≤ ‖emissionTimescale‖ * δ) :
    TrigonometricField.SafeDir (window p δ) f (s • Frame.et) := by
  rcases hδ with rfl | rfl
  · refine TrigonometricField.SafeDir.rate Panel.rate_sig hf.time
      (fun _ hy => hy.mem) (fun _ _ => by trop [hs]) ?_
    intro y hy c hc h
    refine ⟨h, ?_, ?_⟩
    · change ‖y.1 + c * 1 - _‖ ≤ _
      rw [add_sub_right_comm]
      trop [hy.clock, hc]
    · change ‖y.2 + c * 0 - _‖ ≤ _
      simpa using hy.axial
  · simp at hs
    rw [hs, zero_smul]
    exact TrigonometricField.SafeDir.cap (fun _ hy => hy.mem) (mem_of_mem_nhds slab.cap_mem)
      (fun _ h _ _ _ => by simpa)

theorem window_jet (hf : Voice f) (hδ : Span δ) (hm : Small p δ f M)
    {x} (hx : Window p δ x) :
    JetBound (disk (‖emissionTimescale‖ * δ) ×ˢ disk 1) f x M := by
  refine TrigonometricField.SafeDir.jet (S := window p δ) ?_ hm hx.mem hx
  rintro ⟨s, z⟩ ⟨hs, hz⟩
  rw [show (s, z) = s • (1, 0) + z • (0, 1) by ext <;> simp]
  exact (hf.safe_time hδ hs).add (hf.safe_axial hz)

theorem mill (hf : Voice f) (hp : p ∈ region) (hδ : Span δ) (hm : Small p δ f M) :
    Mill p.1 (p.2 2) δ 1 (slowEnv f) M := by
  refine ⟨hδ.nonneg, zero_le_one, ⟨_, op_slow, hp.1, slow_reg f⟩, fun y hy => ?_⟩
  let L := emissionTimescale • ContinuousLinearMap.fst 𝓡 𝓡 𝓡
  refine (hf.window_jet hδ hm (window_center hp hδ hy)).comp_linear (x := (p.1, y))
    (L.prod (ContinuousLinearMap.snd _ _ _)) (fun v hv => ⟨?_, hv.2⟩)
  change ‖emissionTimescale * v.1‖ ≤ _
  exact (norm_mul ..).le.trans (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _))

theorem jet (hf : Voice f) (hp : p ∈ region) (hδ : Span δ) (hm : Small p δ f M)
    (r : ℝ) : JetBound (axes δ r 1) (lift f) p M :=
  ((hf.mill hp hδ hm).jet (p.2 2) (by simp)).comp_linear (x := p)
    ((ContinuousLinearMap.fst 𝓡 𝓡 AsymptoticVector3).prod (spatial 2)) (fun _ hv => ⟨hv.1, hv.2.2.2⟩)

end Voice

/-! ### Carrier bookkeeping -/

theorem tune (i : Label) (f : Env) {y} (hy : y ∈ slab.dom) :
    HarmonicTransfer.demod (-i) f y = wave (Label.k i * y.2 - Label.ω i * y.1) * f y := by
  rw [demod_apply _ _ hy, map_neg Label.k, map_neg Label.ω, neg_neg, neg_mul,
    ← mul_assoc, ← wave_add]
  rfl

theorem voice_macro {g : Skt} (hg : Packet.Macro .narrow g) (i) :
    Voice (HarmonicTransfer.demod i (g i)) :=
  ⟨(demod_t_iff (w := .narrow) i).mpr (hg.t i), (demod_z_iff ..).mpr
    ((hg.z i).rate.mono (fun _ _ => (zRate_pos _ _).le) (fun _ _ => min_le_left ..))⟩

theorem Voice.one : Voice 1 :=
  ⟨.one (fun _ _ => norm_nonneg _), .one (fun _ _ => norm_nonneg _)⟩

theorem Voice.sub {g} (hf : Voice f) (hg : Voice g) : Voice (f - g) :=
  ⟨hf.time.sub hg.time, hf.axial.sub hg.axial⟩

theorem Voice.smul (hf : Voice f) (c : 𝓒) : Voice (c • f) :=
  ⟨hf.time.smul c, hf.axial.smul c⟩

def pin (f : Env) (z : 𝓡) : Env := TrigonometricField.fst (TrigonometricField.slice z f)

theorem pin_apply (f : Env) (z) {y} (hy : y ∈ slab.dom) :
    pin f z y = f (y.1, z) :=
  (TrigonometricField.fst_apply _ hy).trans
    (TrigonometricField.slice_apply _ (show z ∈ zTile.dom from trivial) hy.1)

theorem Voice.of_pin (hf : Voice f) (z) : Voice (pin f z) :=
  ⟨Rectification.rate_t_fst (hf.time.map_const (TrigonometricField.slice z) 1
    (fun _ => TrigonometricField.pd_slice ..)),
    Rectification.ZR.fst _ (norm_nonneg _)⟩

theorem residue_small (hd : Small p δ (TrigonometricField.dz f) M) :
    Small p δ (f - pin f (p.2 2)) M := by
  intro y hy
  let x := (y.1, p.2 2)
  let v : 𝓡 × 𝓡 := (0, 1)
  let t := y.2 - p.2 2
  have hs (r) (hr : r ∈ uIcc 0 t) : Window p δ (x + r • v) :=
    ⟨⟨by simpa [x, v] using hy.mem.1, trivial⟩, by simpa [x, v] using hy.clock,
      by simpa [x, v] using (dc_norm_step hr).trans hy.axial⟩
  have hb r (hr : r ∈ uIcc 0 t) : ‖dirDerivWithin slab.dom v f (x + r • v)‖ ≤ M := by
    rw [← cds_singleton, cds_of_mem_nhds (slab.isOpen.mem_nhds (hs r hr).mem),
      cds_singleton, ← TrigonometricField.pd_apply _ _ (hs r hr).mem]
    exact hd _ (hs r hr)
  have h := f.reg.ni.dc_dirDerivWithin f.reg.diff (fun _ hr => (hs _ hr).mem) hb
  rw [show x + t • v = y by ext <;> simp [x, v, t]] at h
  rw [TrigonometricField.sub_apply, pin_apply _ _ hy.mem]
  exact h.trans (mul_le_of_le_one_left ((norm_nonneg _).trans (hd _ hy)) hy.axial)

/-! ### Single-mode velocity -/

def input (i : Label) : Env →L[𝓒] Env := (Label.cr i)⁻¹ • HarmonicTransfer.demod (-i)

section

variable [ExRad] [Operator]

def note (i : Label) (f : Env) (p : BX) : CV :=
  sectionWind (Label.m i) (input i f) (emissionTimescale * p.1) p.2

theorem note_sub (i) (f g : Env) (p) :
    note i (f - g) p = note i f p - note i g p := by
  funext j
  unfold note sectionWind
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
  rfl

theorem note_smul (i) (c : 𝓒) (f : Env) (p) :
    note i (c • f) p = c • note i f p := by
  funext j
  unfold note sectionWind
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  rfl

theorem stem_note [Platform] [Aligned] (g : Skt) (i) :
    stem g i = note i (HarmonicTransfer.demod i (g i)) := by
  have he : input i (HarmonicTransfer.demod i (g i)) = (Packet.relax g) i := by
    rw [Packet.relax_apply, input, smul_apply, demod_neg]
  funext p
  rw [stem, strand_eq, note, he]
  rfl

variable [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem note_play (hp : p ∈ region) (i) (f : Env) :
    note i f p = play (Label.m i) (slowEnv (input i f)) p :=
  funext fun j => speed_shape _ j _ hp.1 hp.2

theorem note_pin (hp : p ∈ region) (i) (f : Env) (z) :
    note i (pin f z) p = lift (pin f z) p • note i 1 p := by
  rw [← note_smul]
  apply match_wind _ _ _ hp.1 hp.1 _ hp.2
  intro y
  have hs v : (emissionTimescale * p.1, v) ∈ slab.dom := ⟨hp.1, trivial⟩
  have hl : lift (pin f z) p = f (emissionTimescale * p.1, z) := pin_apply f z (hs _)
  simp only [input, smul_apply, TrigonometricField.smul_apply, tune _ _ (hs y),
    TrigonometricField.one_apply, pin_apply _ _ (hs y), hl, smul_eq_mul, mul_one]

end

variable {i : Label}

theorem low_k (hi : Label.low i) : ‖Label.k i‖ ≤ 1 := by
  rcases eq_or_ne i 0 with rfl | h
  · simp
  exact (hi.norm_k h).le

abbrev grid (δ : ℝ) (i : Label) := axes δ (skin (Label.k i)) 1

theorem pays (i : Label) :
    price (Label.m i) (Label.k i) * ‖(Label.cr i)⁻¹‖ = skin (Label.k i) := by
  rw [price, Label.cr]
  by_cases h : Label.m i = 0
  · rcases Label.cases i with hi | hi | hi
    · simp only [h, hi, and_self, ↓reduceIte]
      trop [hi.norm_k]
    · simp only [h, hi, hi.not_isK, true_and, false_and, ↓reduceIte]
      trop [hi.norm_k]
    · simp only [h, hi.not_isK, hi.not_isD, false_and, ↓reduceIte]
      trop [low_k hi]
  · simp [h]

variable [ExRad] [Operator] [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem note_clear_aux (hf : Voice f) (hp : p ∈ region) (hδ : Span δ)
    (hm : Small p δ f M)
    {B} (he : Etch (comb (Label.k i) (Label.m i)) (area p.2) (skin (Label.k i)) B)
    {A} (hb : B * (‖(Label.cr i)⁻¹‖ * M) ≤ A * skin (Label.k i)) :
    Clear (grid δ i) (freq i) (Label.k i) (note i f) p A := by
  let c := (Label.cr i)⁻¹
  have hc : Small p δ (c • f) (‖c‖ * M) := by
    intro y hy
    rw [TrigonometricField.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hm _ hy) (norm_nonneg c)
  refine (narrow (f := slowEnv (input i f)) hp.2 ((hf.smul c).mill hp hδ hc) ?_ ?_ he hb).congr
    ((op_region.eventually_mem hp).mono fun _ h => note_play h _ _)
  · filter_upwards [op_slow.eventually_mem hp.1] with s hs y
    rw [slowEnv, input, smul_apply, TrigonometricField.smul_apply,
      tune _ _ (show (emissionTimescale * s, y) ∈ slab.dom
      from ⟨hs, trivial⟩), slowEnv, TrigonometricField.smul_apply]
    dsimp only
    rw [show freq i * s = Label.ω i *
      (emissionTimescale * s) by rw [freq, mul_comm emissionTimescale, mul_assoc]]
    exact mul_left_comm ..
  · exact (op_slow.eventually_mem hp.1).mono fun s hs =>
      ⟨‖rho‖, by trop, by trop, (hf.smul c).band hs⟩

theorem Voice.clear (hf : Voice f) (hp : p ∈ region) (hδ : Span δ)
    (hm : Small p δ f M) (i) :
    Clear (grid δ i) (freq i) (Label.k i) (note i f) p M :=
  note_clear_aux hf hp hδ hm (comb_etch _ hp.2 _) (by rw [← mul_assoc, pays, mul_comm])

theorem Voice.screen (hf : Voice f) (hp : p ∈ region) (hδ : Span δ) (hk : 1 < ‖Label.k i‖)
    (hd : skin (Label.k i) < ‖area p.2 - 1 / 2‖) :
    Clear (grid δ i) (freq i) (Label.k i) (note i f) p 0 :=
  note_clear_aux hf hp hδ (small le_rfl) (comb_screen _ hp.2 hk hd) (by simp)

def rem (i : Label) (f : Env) (p : BX) :=
  note i f p - lift f p • note i 1 p

theorem Voice.residual (hf : Voice f) (hp : p ∈ region) (hδ : Span δ)
    (hm : Small p δ (TrigonometricField.dz f) M) (i) :
    JetBound (grid δ i) (demod (freq i) (Label.k i) (rem i f)) p M := by
  let z := p.2 2
  have he := hf.sub (hf.of_pin z)
  have hs := residue_small hm
  have h1 := (he.clear hp hδ hs i).jet
  have hu : Small p δ 1 1 := small (by simp)
  have h2 := smul_jet (he.jet hp hδ hs (skin (Label.k i))) ((one.clear hp hδ hu i).jet)
  refine ((h1.sub h2).mono (by rw [mul_one, max_self])).congr ?_
  filter_upwards [op_region.eventually_mem hp] with q hq
  dsimp only [demod, rem]
  rw [note_sub, note_pin hq, smul_comm (lift _ q) (wave _), ← smul_sub, sub_sub,
    ← add_smul]
  rw [show lift (f - pin f z) q = lift f q - lift (pin f z) q from rfl, add_sub_cancel]

theorem note_dc_unit (hp : p ∈ region) : note 0 1 p = ![0, 0, -2] := by
  rw [note_play hp, show input 0 1 = 1 by simp [input], map_zero]
  rw [play_DC hp.2 (fun _ => show _ = 1 from rfl), mul_one]

variable [Platform] [Aligned] {g : Skt}

theorem clear (hg : Packet.Macro .narrow g) (hp : p ∈ region) (hδ : Span δ)
    (hm : Small p δ (g i) M) :
    Clear (grid δ i) (freq i) (Label.k i) (stem g i) p M := by
  rw [stem_note]
  refine (voice_macro hg i).clear hp hδ (fun y hy => ?_) _
  rw [norm_demod_apply]
  exact hm y hy

theorem screen (hg : Packet.Macro .narrow g) (hp : p ∈ region) (hδ : Span δ)
    (hk : 1 < ‖Label.k i‖) (hd : skin (Label.k i) < ‖area p.2 - 1 / 2‖) :
    Clear (grid δ i) (freq i) (Label.k i) (stem g i) p 0 := by
  rw [stem_note]
  exact (voice_macro hg i).screen hp hδ hk hd

end

end HarmonicTransfer.Bore.Sound

end

end OAI.MathematicalPhysics.NavierStokes
