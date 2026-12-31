module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloFoyerFrame

/-!
# Comparing optical readings in the annular join

In the compact phase of each stage we splice several gauges,
Hamiltonians and energy graphs. For comparing the resulting
Hamiltonians it pays to take the readings all against **one**
reference metric. We also have to respect momentum homogeneity;
in particular we use it in going from the aperture jet estimate (in
`Bridge`) to a graph comparison.

Throughout these calculations the invariant is that the reading
is exact — not a fixed-accuracy representative of a graph.
Cf. the discussion in `Foyer.Frame`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Plate Prize
open scoped Matrix

variable [Zoom]

/-! ## A little interpolation algebra -/

section
variable {E : Type} [AddCommGroup E] [Module K E]

def dye (c : K) (a b : E) : E := a + c • (b - a)

@[simp] theorem dye_zero (a b : E) : dye 0 a b = a := by simp [dye]
@[simp] theorem dye_one (a b : E) : dye 1 a b = b := by simp [dye]
@[simp] theorem dye_same (c : K) (a : E) : dye c a a = a := by simp [dye]

theorem dye_sub (c : K) (a b a' b' : E) :
    dye c a b - dye c a' b' = dye c (a-a') (b-b') := by
  simp only [dye, smul_sub]
  abel

theorem dye_reverse (c : K) (a b : E) :
    dye c a b = dye (1-c) b a := by
  simp only [dye, smul_sub, sub_smul, one_smul]
  abel

theorem dye_shift (c : K) (a b d : E) :
    dye c a (b + d) = dye c a b + c • d := by
  simp only [dye, smul_sub, smul_add]
  abel

theorem dye_smul (c s : K) (a b : E) :
    dye c (s • a) (s • b) = s • dye c a b := by
  rw [dye, dye, smul_add, ← smul_sub, smul_comm c s]

variable [Prices E] [PriceGroup E] [PriceSMul K E]
  {a b a' b' d : E} {q : ℝ} {c : K}

theorem dye_price (hc : Price 0 c) (ha : Price q a) (hb : Price q b) :
    Price q (dye c a b) :=
  ha.add (by simpa only [zero_add] using hc.smul (hb.sub ha))

theorem dye_compare (hc : Price 0 c) (ha : Price q (a - a')) (hb : Price q (b - b')) :
    Price q (dye c a b - dye c a' b') := by
  rw [dye_sub]
  exact dye_price hc ha hb

theorem dye_near (hc : Price 0 c) (ha : Price q (a - d)) (hb : Price q (b - d)) :
    Price q (dye c a b - d) := by
  simpa only [dye_same] using dye_compare hc ha hb
end

/-- A cutoff of width cost `w`. -/
structure Tint (w : ℝ) (c : KV 4 → K) : Prop extends UniformZ w c where
  price (x) : Price 0 (c x)

/-- Dilation law near the identity. -/
def Dil (n : ℕ) (H : FullFn K) : Prop :=
  ∀ z ∈ fullBand, ∀ c : K, High 0 (c-1) → H (z.1, c • z.2) = c ^ n * H z

variable {w r w' r' : ℝ} {n : ℕ} {k k' : BedFn K}
  {H H' : FullFn K} {z : Pt K} {c : KV 4 → K}

theorem Dil.euler (h : Dil n H) {z : Full K} (hz : z ∈ fullBand) :
    difZ H z (OpticK.euler z) = n * H z := by
  have d : HasDifZ (fun t : K => (1+t) ^ n * H z) 0 1 (n * H z) := by
    simpa using (((HasDifZ.const (1 : K)).add (HasDifZ.id (x := 0) (v := (1:K)))).pow n).mul
      (HasDifZ.const (H z))
  apply HasDifZ.difZ
  apply hasDifZ_line_iff.mp
  apply d.congr
  filter_upwards [disc_mem_nhdsZ (p := 0) (x := (0:K))] with t ht
  rw [← h z hz (1+t) (by simpa using mem_disc.mp ht), add_smul, one_smul]
  congr 1
  exact Prod.ext (by simp [OpticK.euler]) rfl

theorem Dil.central (h : Dil n H) : Central H := by
  intro z hz h0
  rw [h.euler hz, h0, mul_zero]

theorem Dil.add (h : Dil n H) (h' : Dil n H') : Dil n (H + H') := by
  intro z hz a ha
  rw [Pi.add_apply, h z hz a ha, h' z hz a ha, Pi.add_apply, mul_add]

theorem Dil.blend (h : Dil n H) (h' : Dil n H') (c : KV 4 → K) :
    Dil n (fun z => dye (c z.1) (H z) (H' z)) := by
  intro z hz a ha
  dsimp only
  rw [h z hz a ha, h' z hz a ha]
  exact dye_smul _ _ _ _

/-- Frame and dilation. -/
structure Lens (w r : ℝ) (k : BedFn K) (H : FullFn K) : Prop extends Frame w r k H where
  dil : Dil 2 H

/-- With a free variable. -/
structure Reel (w r : ℝ) (k : K → BedFn K) (H : K → FullFn K) : Prop extends Film w r k H where
  dil (v : K) : Dil 2 (H v)

theorem Lens.reel (h : Lens w r k H) : Reel w r (fun _ => k) (fun _ => H) :=
  ⟨h.toFrame.film, fun _ => h.dil⟩

namespace Reel
variable {k k' : K → BedFn K} {H H' : K → FullFn K}

theorem lens (h : Reel w r k H) (v : K) : Lens w r (k v) (H v) :=
  ⟨h.toFilm.frame v, h.dil v⟩

theorem mono (h : Reel w r k H) (hw : w ≤ w') (hr : r' ≤ r) (hp : 100 * w' ≤ r') :
    Reel w' r' k H where
  width_pos := h.width_pos.trans_le hw
  pay := hp
  healthy := h.healthy
  body := {
    lifts := h.body.lifts
    hol z := (h.body.hol z).mono (disc_anti hw) }
  hol z hz := (h.hol z hz).mono (disc_anti hw)
  lifts := h.lifts
  price v z hz := (h.price v z hz).mono hr
  dil := h.dil

theorem blend (h : Reel w r k H) (h' : Reel w r k H') (hc : Tint w c) :
    Reel w r k (fun v z => dye (c z.1) (H v z) (H' v z)) where
  width_pos := h.width_pos
  pay := h.pay
  healthy := h.healthy
  body := h.body
  hol z hz :=
    (h.hol z hz).add
      (((hc.hol z.2.1).comp (.fst (.snd .id)) (fun _ hz => hz.snd.fst)).smul
        ((h'.hol z hz).sub (h.hol z hz)))
  lifts := h.lifts.add ((hc.lifts.comp (.fst (.snd .id)) (fun _ _ => trivial)).smul
    (h'.lifts.sub h.lifts))
  price v z hz := dye_near (hc.price _) (h.price v z hz) (h'.price v z hz)
  dil v := (h.dil v).blend (h'.dil v) c

end Reel

theorem inverse_near {g g' : Matrix (Fin 4) (Fin 4) K} (h : Healthy g) (h' : Healthy g')
    (hd : Price r (g - g')) : Price r (g⁻¹ - g'⁻¹) := by
  have a := (h.inv_price.matMul hd.sub_symm).matMul h'.inv_price
  rwa [zero_add, add_zero, mul_sub, sub_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_neg.ne), one_mul, mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h'.det_neg.ne), mul_one] at a

theorem quad_near {g g' : Matrix (Fin 4) (Fin 4) K} (h : Healthy g) (h' : Healthy g')
    (hd : Price r (g - g')) {p : KV 4} (hp : Price w p) :
    Price (r + 2*w) (quadForm g p - quadForm g' p) := by
  rw [quadForm, quadForm, ← dotProduct_sub, ← Matrix.sub_mulVec]
  exact Price.sum fun _ _ => ((hp _).mul (((inverse_near h h' hd).mulVec hp) _)).mono (by linarith)

namespace Reel
variable {k k' : K → BedFn K} {H H' : K → FullFn K}

theorem replace (h : Reel w r k H) (hk : ∀ v x, Healthy (k' v x))
    (hb : UniformZ w (Function.uncurry k'))
    (hd : ∀ v x, Price r (k v x - k' v x)) :
    Reel w r k' H where
  width_pos := h.width_pos
  pay := h.pay
  healthy := hk
  body := hb
  hol := h.hol
  lifts := h.lifts
  price v z hz := (h.price v z hz).sub_trans
    (by
      simpa using quad_near (h.healthy _ _) (hk _ _) (hd v z.1)
        (show ExactPrice 0 z.2 from hz).price)
  dil := h.dil

theorem add (h : Reel w r k H)
    (ha : ∀ z : K × Full K, z.2 ∈ fullBand → Hol (Function.uncurry H') (disc w z))
    (hb : LiftsOn (Function.uncurry H') {z | z.2 ∈ fullBand})
    (hp : ∀ v, ∀ z ∈ fullBand, Price r (H' v z))
    (hd : ∀ v, Dil 2 (H' v)) :
    Reel w r k (H + H') where
  width_pos := h.width_pos
  pay := h.pay
  healthy := h.healthy
  body := h.body
  hol z hz := (h.hol z hz).add (ha z hz)
  lifts := h.lifts.add hb
  price v z hz := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_right_comm]
    exact (h.price v z hz).add (hp v z hz)
  dil v := (h.dil v).add (hd v)

end Reel

theorem Lens.mono (h : Lens w r k H) (hw : w ≤ w') (hr : r' ≤ r) (hp : 100 * w' ≤ r') :
    Lens w' r' k H :=
  (h.reel.mono hw hr hp).lens 0

theorem Lens.blend (h : Lens w r k H) (h' : Lens w r k H') (hc : Tint w c) :
    Lens w r k (fun z => dye (c z.1) (H z) (H' z)) :=
  (h.reel.blend h'.reel hc).lens 0

theorem Lens.replace (h : Lens w r k H) (hk : ∀ x, Healthy (k' x)) (hb : UniformZ w k')
    (hd : ∀ x, Price r (k x - k' x)) : Lens w r k' H := by
  have hb' : UniformZ w (Function.uncurry (fun _ : K => k')) := {
    lifts := hb.lifts.comp (.snd .id) (fun _ _ => trivial)
    hol := fun z => (hb.hol z.2).comp (.snd .id) (fun _ hz => hz.snd) }
  exact (h.reel.replace (fun _ => hk) hb' (fun _ => hd)).lens 0

theorem Lens.add (h : Lens w r k H)
    (ha : ∀ z ∈ fullBand, Hol H' (disc w z)) (hb : LiftsOn H' fullBand)
    (hp : ∀ z ∈ fullBand, Price r (H' z)) (hd : Dil 2 H') :
    Lens w r k (H + H') :=
  (h.reel.add (H' := fun _ => H')
    (fun _ hz => (ha _ hz).comp (.snd .id) (fun _ hz => hz.snd))
    (hb.comp (.snd .id) (fun _ hz => hz)) (fun _ => hp) (fun _ => hd)).lens 0

theorem Tint.mono (hc : Tint w c) (hw : w ≤ w') : Tint w' c where
  price := hc.price
  lifts := hc.lifts
  hol z := (hc.hol z).mono (disc_anti hw)

theorem Tint.mul (hc : Tint w c) {d : KV 4 → K} (hd : Tint w d) :
    Tint w (c * d) where
  price x := by simpa using (hc.price x).mul (hd.price x)
  lifts := hc.lifts.mul hd.lifts
  hol x := (hc.hol x).mul (hd.hol x)

/-! ## Readings -/

variable [Silo.Warden.LowTheory] [Silo.Foyer.FrameTheory] [ShellTheory]

theorem Reel.joint {k : K → BedFn K} {H : K → FullFn K} (h : Reel w r k H) :
    Joint (10*w) (fun v => read (k v) (H v)) :=
  h.toFilm.joint fun v => (h.dil v).central

namespace Lens

theorem joint (h : Lens w r k H) : Joint (10*w) (fun _ => read k H) :=
  h.reel.joint

theorem conic (h : Lens w r k H) : Conic (read k H) :=
  h.joint.conic 0

theorem compare_base (h : Lens w r k H) (h' : Lens w' r' k' H') (hz : z ∈ band)
    (hk : High 0 (k' z.1 - k z.1))
    {p : ℝ} (hp : ∀ ξ, ExactPrice 0 ξ → Price p (H' (z.1, ξ) - H (z.1, ξ))) :
    Price p (read k' H' z - read k H z) := by
  apply h.toFrame.compare h'.toFrame hz hk
  have e : Price p (H' _ - H (Plate.shell (Prize.read k H) z)) := hp _ (h.band_read hz)
  rw [h.zero hz, sub_zero] at e
  exact e

theorem compare (h : Lens w r k H) (h' : Lens w' r' k H') (hz : z ∈ band)
    {p : ℝ} (hp : ∀ ξ, ExactPrice 0 ξ → Price p (H (z.1, ξ) - H' (z.1, ξ))) :
    Price p (read k H z - read k H' z) :=
  h'.compare_base h hz (by rw [sub_self]; exact High.zero) hp

theorem eq_read (h : Lens w r k H) (h' : Lens w' r' k' H) (hz : z ∈ band)
    (hk : High 0 (k z.1 - k' z.1)) :
    read k H z = read k' H z :=
  eq_of_price fun _ => h'.compare_base h hz hk fun _ _ => by rw [sub_self]; exact Price.zero

/-- Transfer a shell-error price at a common negative energy to a graph
comparison, at possibly different points but against the same metric. -/
theorem from_error (h : Lens w r k H) (h' : Lens w' r' k H') {z' : Pt K}
    (hz : z ∈ band) (hz' : z' ∈ band) (hN : N k z = N k z') {p : ℝ}
    (hp : Price p (H' (hang z' (-read k H z)))) :
    Price p (read k H z - read k H' z') := by
  apply Price.sub_symm
  rw [← neg_add_eq_sub]
  refine (h'.price_iff hz' ?_).mpr hp
  rw [← hN, neg_add_eq_sub]
  exact (h.high_read hz).sub_symm

theorem from_error_scaled (h : Lens w r k H) (h' : Lens w' r' k H') {z' : Pt K}
    (hz : z ∈ band) (hz' : z' ∈ band) (hN : N k z = N k z') {p : ℝ}
    {s : K} (hs : ExactPrice 0 s) (hs' : 0 < s)
    (hp : Price p (H' (hang (zoom s z') (-read k H (zoom s z))))) :
    Price p (read k H z - read k H' z') := by
  have hn : Conic (N k) := h.reel.toFilm.joint_N.conic 0
  have e := (mem_band.mp hz).ne_zero
  have e' := (mem_band.mp hz').ne_zero
  have eN : N k (zoom s z) = N k (zoom s z') := by
    rw [hn e hs', hn e' hs', hN]
  have f := h.from_error h' (zoom_mem_band hz hs) (zoom_mem_band hz' hs) eN hp
  rw [h.conic e hs', h'.conic e' hs', ← mul_sub] at f
  have g := hs.inv.price.mul f
  rwa [neg_zero, zero_add, inv_mul_cancel_left₀ hs.ne_zero] at g

end Lens

/-! ## Aperture recovery as an energy comparison -/

open E.Ark T.Glide

def atPoint (H : FullFn K) (x : KV 4) : Square :=
  fun p => H (x, p)

variable [Request] [Design] [Forecast] [ArcTheory] [RootTheorem]
  {s : Slip} {b b' : Ann K} {u u' : KV 4}

/-- Velocity test along the named meridian. -/
def crossing (b : Ann K) (u : KV 4) (e : K) (p : KV 3) : K :=
  ((Geo.mer b u false)ᵀ *ᵥ ktx (-e) p) 0

/-- Transfer from aperture jets to energy graph comparison.
Typically used at the same phase point, or between points
related by axial rotation.

Normalize on the physical graph. This uses energy homogeneity,
not any assumption of exact covariance of the input Hamiltonian
under this rescaling. -/
theorem Lens.compare_note (h : Lens w r k H) (h' : Lens w' r' k H')
    {z' : Pt K} (hz : z ∈ band) (hz' : z' ∈ band) (hN : N k z = N k z')
    (hu : Setting b u) (hu' : Setting b' u')
    (hf : Tilt s b u (atPoint H z.1))
    (hg : Tilt s b' u' (atPoint H' z'.1))
    (hM : ∀ t, (Geo.mer b u false)ᵀ *ᵥ ktx t z.2 =
      (Geo.mer b' u' false)ᵀ *ᵥ ktx t z'.2)
    (hn : crossing b u (Prize.read k H z) z.2 < 0 ∧
      ExactPrice 0 (crossing b u (Prize.read k H z) z.2))
    {q : ℝ} (hq : q ≤ crest s)
    (hd : Price q (note s b u (atPoint H z.1) - note s b' u' (atPoint H' z'.1))) :
    Price (q - 2 * pitchCost s) (Prize.read k H z - Prize.read k H' z') := by
  let n := crossing b u (Prize.read k H z) z.2
  let a := -n⁻¹
  have pa : ExactPrice 0 a := by simpa only [neg_zero] using hn.2.inv.neg
  have ha : 0 < a := neg_pos.mpr (inv_neg''.mpr hn.1)
  apply h.from_error_scaled h' hz hz' hN pa ha
  let P (v : Pt K) := ktx (-Prize.read k H (zoom a z)) (zoom a v).2
  have zz := zoom_mem_band hz pa
  have e (v) : P v = a • ktx (-Prize.read k H z) v.2 := by
    unfold P
    rw [h.conic (mem_band.mp hz).ne_zero ha, ← mul_neg, ← ktx_smul]
    rfl
  have pp : Price 0 (P z) := (show ExactPrice 0 (P z) from h.band_read zz).price
  have pn : ((Geo.mer b u false)ᵀ *ᵥ P z) 0 = -1 := by
    rw [e, Matrix.mulVec_smul]
    change -n⁻¹ * n = _
    rw [neg_mul, inv_mul_cancel₀ (show n ≠ 0 from hn.1.ne)]
  have p0 : atPoint H z.1 (P z) = 0 := by
    change ((H (Plate.shell _ (zoom a z))) : KC) = 0
    rw [h.zero zz, KC.ofK_zero]
  have pc := hf.compare hg hu hu' hq hd (p' := P z') pp pn p0 (by
    rw [e, e, Matrix.mulVec_smul, Matrix.mulVec_smul, hM])
  have pc' := pc.re
  rw [atPoint, KC.ofK_re] at pc'
  exact pc'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Join
