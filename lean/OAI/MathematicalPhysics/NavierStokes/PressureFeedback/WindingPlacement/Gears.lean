module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Stamp
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Alignment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Straight

/-!
# Gate positions

Stamps at the Cadence gates, and more generally after any number
of bare steps of Day or (after splitting) of Encore. Bare means the
repeated-zero-angle gearing; between two gates it's the pass
*endpoint*, not the whole dance through the pass.

First half: the root address has a stamp, and each kind of wind
gives a press. Thus for example we can postcompose a stamp
through a regular room feed by `Stamp.fold`. Split/spine used
only once.

Second half: compare this geometry in the lifted coordinates to
the actual physical gate maps; also manage the two rooms within
one larger ring. The positions are as in `Pure`. Day gate: from
the root by bare Day steps. Split: from root by `toSplit` bare
Day steps, then split. Encore gate: from there by bare Encore
steps, using that the spine gives a press even for the whole
disk *including* the bridges. The angle set at split is unchanged
at Encore gates. And after being put in a room, you remain there
at all further gates.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

section

open Filter
variable {Ω : Set AsymptoticVector3} {d : ℝ} {r : 𝓡} {u : AsymptoticVector3 → AsymptoticVector3}
variable {f k a : 𝓡} {θ : 𝓡 → 𝓡} {p q : AsymptoticVector3}
variable {x y : AsymptoticVector3}

/-! ## Examples and elementary facts -/

abbrev smallStrip : Set AsymptoticVector3 := strip 0.4

theorem small_strip : smallStrip ⊆ strip 1 := strip_mono (by norm_num)

theorem small_rim : smallStrip ⊆ rim := small_strip.trans strip_subset_rim

/-! ## Root address -/

section
variable [Params] [Address] [Hall] [AddressOK]

theorem root_leaf : Shadows disk 1 Address.q 1 Leaf.upright := by
  intro p q τ hp hq e hτ
  rw [one_mul] at e
  have op : IsOpen Address.axial := Metric.isOpen_iff.mpr fun _ hx =>
    ⟨1, one_pos, fun _ hy => AddressOK.axial_margin hx (mem_ball_iff_norm.mp hy)⟩
  have d : ‖b (p 2) - b (q 2)‖ ≤ ‖p 2 - q 2‖ := by
    rw [← mul_one ‖p 2 - q 2‖]
    have seg : ∀ t ∈ Icc (0 : 𝓡) 1, q 2 + t • (p 2 - q 2) ∈ Address.axial := by
      intro t ht
      apply AddressOK.axial_margin (AddressOK.axis hq)
      rw [add_sub_cancel_left, norm_smul, ← e]
      exact (mul_le_of_le_one_left (norm_nonneg _) (col_unit_le ht)).trans_lt hτ
    simpa only [div_one] using AddressOK.b_reg.lip_of_cjet op seg one_pos fun _ => AddressOK.b_jet
  change ‖Address.q p - shift τ (Address.q q)‖ ≤ _
  rw [inv_one, one_mul, norm_asymptoticVector3, map_sub, hor_shift, Pi.sub_apply, shift_z,
    Address.q, Address.q, hor_mk3, hor_mk3, mk3_two, mk3_two,
    ← sub_sub _ _ τ, add_sub_add_right_eq_sub, e, sub_self,
    add_sub_add_comm, ← smul_sub]
  refine max_le (um_add ?_ (d.trans (norm_le_pi_norm (p - q) 2))) ?_
  · rw [norm_smul, AddressOK.a_norm, one_mul, ← map_sub]
    exact norm_hor_le _
  · rw [norm_zero]; exact norm_nonneg _

theorem root_stamp (h : ‖Hall.r‖ = 1) :
    Stamp disk 1 Hall.r Address.q f0 1 Address.a (fun _ => 0) where
  narrow := AddressOK.narrow
  op := AddressOK.region.isOpen
  depth := le_rfl
  unit := h
  gear := by rw [norm_one, one_pow]
  width := by rw [AddressOK.a_norm, inv_one]
  positive := AddressOK.a_pos
  jac := by rw [mul_one, AddressOK.jac]
  image _ hp := small_rim (AddressOK.image hp)
  reg := AddressOK.q_reg
  axial _ := (one_mul _).symm
  horizontal _ _ e := by
    rw [Address.q, Address.q, hor_mk3, hor_mk3, e, add_sub_add_right_eq_sub, O2.rotate2,
      O2.proper_zero, O2.one_act2, smul_sub]
  angle _ := JetBound.zero zero_le_one
  scan_jet {p} hp := by
    rw [scanDirs, vertical, one_pow, inv_one]
    apply CJetOffset.of_hor
    · have j : JetBound {x | ‖x‖ ≤ 1} b (p 2) 1 :=
        (AddressOK.b_jet (AddressOK.axis hp)).mono_set fun _ => mem_closedBall_zero_iff.mpr
      simp only [Function.comp_def, Address.q, scan, hor_mk3, mk3_two]
      exact j.toOffset.const_add _
    · exact (varJet (p 2)).add_const f0
  inj := AddressOK.inj
  leaf := ⟨Leaf.upright, fun _ _ _ _ _ => rfl, root_leaf⟩

end

/-! ## Press: regular room winding -/

section
variable {S : Single} {n : Hyper ℕ} {l : Hyper (List Ang)}

/-- Through n steps: multiply depth (and hence horizontal
shrinking relative to the labels) by this. -/
def ratio (S : Single) (n : Hyper ℕ) := Real.sqrt ‖S.len n‖

theorem ratio_ge (h : S.fits n) : 1 ≤ ratio S n :=
  Real.one_le_sqrt.mpr (S.norm_len_ge h)

theorem fold_press (law : S.Law) (hl : S.fits l.length) :
    Press d smallStrip (S.fold l) (S.len l.length) (S.wid l.length)
      (S.size l.length) (fun _ => 0) where
  fast := S.norm_len_ge hl
  pos := S.wid_pos hl
  unit := S.norm_size hl
  jac := S.det_pow hl
  reg := (law.good hl).reg
  axial _ := rfl
  jet hx := fold_entry_jet (law.good hl) (small_rim hx)
  angle _ := JetBound.zero zero_le_one
  horizontal _ e _ := by
    rw [Fold.hor_apply, Fold.hor_apply, e, add_sub_add_right_eq_sub,
      Single.fold_h, O2.rotate2, O2.proper_zero, O2.one_act2, smul_sub]
  inj hx hy := (law.same hl (small_strip hx) (small_strip hy)).mp
  push L hL := by
    obtain ⟨R, hR, t⟩ := (Lower.linear S hl).toStraight.push (S.norm_len_ge hl)
      (law.toFilled.push hl) L (fun _ => hL)
    exact ⟨R, hR, fun x hx τ hτ => t τ hτ x (Lower.snug_core hx)⟩

theorem fold_image (law : S.Law) (hl : S.fits l.length) :
    MapsTo (S.fold l) smallStrip smallStrip :=
  law.fold_strip hl le_rfl (by norm_num)

theorem Stamp.fold (s : Stamp Ω d r u f k a θ) (hu : MapsTo u Ω smallStrip)
    (law : S.Law) (hl : S.fits l.length) :
    Stamp Ω (d * ratio S l.length) (r * S.size l.length)
      (S.fold l ∘ u) f (S.len l.length * k) (S.wid l.length * a) θ := by
  have t := (fold_press law hl).stamp s hu
    (fun _ hp => small_rim (fold_image law hl (hu hp)))
  simpa only [ratio, zero_add] using t

end

/-! ## Press: split -/

theorem small_large : smallStrip ⊆ strip 1.2 := strip_mono (by norm_num)

variable {w : Ward} {S : Split} {c : Cast}

theorem split_press (h : S.Law w c) :
    Press d smallStrip (S.place c) c.degree S.shrink S.scale S.angle where
  fast := c.norm_degree.ge
  pos := h.shrink_pos
  unit := h.scale_norm
  jac := h.det
  angle := h.angle_jet
  reg := h.toBase.regular_place
  axial _ := rfl
  horizontal _ e _ := by
    rw [Split.place, Split.place, hor_mk3, hor_mk3, e, add_sub_add_right_eq_sub,
      ← smul_sub, map_sub]
  push L hL := let ⟨R, hR, t⟩ := h.push L hL; ⟨R, hR, fun _ hx _ hτ => t _ hτ _ (small_strip hx)⟩
  inj hx hy := h.toBase.reflects_place (small_large hx) (small_large hy)
  jet hx := h.toBase.place_entry_jet (small_rim hx)

/-! ## Press: the connected winding -/

variable {t : Twin} {n : Hyper ℕ}

/-- The winding on connections is locally affine horizontally. -/
theorem spine_affine (h : w.Law t) (hn : t.s.fits n)
    (hx : x ∈ w.heart) (e : x 2 = y 2) (g : ‖y - x‖ < 1) :
    w.spine n y - w.spine n x = t.s.wid n • (y - x) := by
  have e0 : x ∈ (Taper.enclosure h.toBase).scope :=
    (Taper.enclosure h.toBase).of_warm (by change 1 / 10 < w.warm x; rw [hx.1]; norm_num)
  have t := Taper.track h.toBase hn
  simpa only [t.width_eq e0] using t.truss.local_horizontal e0 g e.symm

theorem spine_press (h : w.Law t) (hn : t.s.fits n) (hd : 1 < d) :
    Press d w.heart (w.spine n) (t.s.len n) (t.s.wid n) (t.s.size n) (fun _ => 0) where
  fast := t.s.norm_len_ge hn
  pos := t.s.wid_pos hn
  unit := t.s.norm_size hn
  jac := t.s.det_pow hn
  reg := (h.spine hn).reg
  axial := (h.spine hn).longitude
  angle _ := JetBound.zero zero_le_one
  horizontal hx e g := by
    have e' := spine_affine h hn hx e (by
      rw [norm_sub_rev]
      exact g.trans_lt (inv_lt_one_of_one_lt₀ hd))
    rw [O2.rotate2, O2.proper_zero, O2.one_act2,
      ← map_sub, ← neg_sub, e', map_neg, map_smul, map_sub, ← smul_neg, neg_sub]
  inj hx hy := h.toBase.reflects_spine hn (w.heart_subset hx) (w.heart_subset hy)
  push L hL := by
    obtain ⟨R, hR, g⟩ := h.push hn L hL
    exact ⟨R, hR, fun _ hx _ hτ => g _ hτ _ (by rw [hx.1]; norm_num)⟩
  jet _ := entry_jet (h.spine hn).longitude ((h.spine hn).jet _)

end

/-! ## Bare steps and gates -/

variable {D : LaunchDepth.Deck} {n m : Hyper ℕ} {r : 𝓡} {p x y : AsymptoticVector3} {W ε : ℝ}

theorem unit_ne (h : ‖r‖ = 1) : r ≠ 0 := norm_pos_iff.mp (one_pos.trans_eq h.symm)

/-- Ambient map for n bare steps with initial scale r. -/
def gear (D : LaunchDepth.Deck) (r : 𝓡) (n : Hyper ℕ) := D.anchor r 0 (zeros n)

theorem gear_zero (d : D.Law W ε) (hr : ‖r‖ = 1) : gear D r 0 = id := by
  rw [gear, zeros_zero, Deck.anchor_nil' d hr]

theorem gear_add (d : D.Law W ε) (hr : ‖r‖ = 1) (hn : D.s.fits n) (hm : D.s.fits m) :
    gear D r (n + m) = gear D (r * D.s.size n) m ∘ gear D r n := by
  unfold gear
  rw [zeros_add, d.anchor_append (unit_ne hr) hn.zeros hm.zeros
    (off_zero hn), zeros_length]

theorem anchor_eq (D : LaunchDepth.Deck) (r l x) :
    D.anchor r 0 l x = r • D.twin.ambient l (r⁻¹ • x) := by
  rw [Deck.anchor, rehearse, neg_zero, neg_zero,
    O2.rotate, O2.proper_zero, O2.one_act, O2.one_act]

theorem gear_eq (hr : ‖r‖ = 1) (x) :
    gear D r n (r • x) = r • D.twin.ambient (zeros n) x := by
  rw [gear, anchor_eq, inv_smul_smul₀ (unit_ne hr)]

/-! ## Rooms -/

variable {b c : Bool}

theorem desk_2 (b) : desk b 2 = 0 := by cases b <;> rfl

theorem desk_rim (hx : x ∈ strip 1) (b) : x + desk b ∈ rim := by
  have h : |desk b 0| ≤ 4 := by cases b <;> norm_num [desk]
  exact ⟨(abs_add_le _ _).trans ((add_le_add hx.1 h).trans (by norm_num)),
    by rw [Pi.add_apply, show desk b 1 = 0 by cases b <;> rfl, add_zero]
       exact hx.2.trans (by norm_num)⟩

theorem desk_ring (hx : x ∈ strip 1) (b) : ring (x + desk b) = room b x := by
  cases b
  · rw [show desk false = 0 from rfl, add_zero]; rfl
  change _ = shift 4 (ring x)
  ext i
  fin_cases i
  · simp [shift, ring, desk]
  · simp [shift, ring, desk]
  · change ring _ 2 = shift _ _ 2
    rw [ring_z (desk_rim hx true), shift_z, ring_z (strip_subset_rim hx)]
    rfl

theorem ring_room (hx : x - desk b ∈ smallStrip) : ring x = room b (x - desk b) := by
  rw [← desk_ring (small_strip hx), sub_add_cancel]

theorem spine_room {t : Twin} {w : Ward} {r}
    (tw : t.Law r) (k : w.Law t) (hn : t.s.fits n)
    (hz : x ∈ w.zone) (hx : x - desk b ∈ smallStrip) :
    w.spine n x - desk b ∈ smallStrip := by
  have hi := fold_image tw.law hn.zeros hx
  suffices e : w.spine n x = t.s.fold (zeros n) (x - desk b) + desk b by
    rwa [e, add_sub_cancel_right]
  refine Same.eq ((ring_eq (k.rim ((k.spine hn).image hz))
    (desk_rim (small_strip hi) _)).mp ?_) ?_
  · apply smul_right_injective _ (t.s.size_pos hn).ne'
    beta_reduce
    rw [← (k.spine hn).placed x hz, ring_room hx,
      tw.room hn.zeros b _ (small_strip hx), off_zero hn, shift_zero,
      desk_ring (small_strip hi), zeros_length]
  · rw [(k.spine hn).longitude, Pi.add_apply, desk_2, add_zero,
      Fold.apply_z, Single.fold_f, Pi.sub_apply, desk_2, sub_zero, zeros_length]

variable [w : Params] [Address] [Day] [Hall] [Act] [Encore] [LaunchDepth.Cabinet]

/-- Shared hypotheses. -/
class Built : Prop where
  sep : Separated w
  addr : AddressOK
  grid : GridOK
  routes : Routes
  encore : EncoreOK
  ward : Cabinet.kit.w.Law Encore.deck.twin
  split : Cabinet.kit.s.Law Cabinet.kit.w casting
  ratio_eq : Encore.ratio = Cabinet.kit.s.scale

namespace Built
attribute [scoped instance] sep addr grid routes encore
end Built

/-! ## Day steps -/

abbrev dayD := ratio Day.deck.s
def dayU (n) := Day.deck.s.fold (zeros n) ∘ q
def dayR (n) := Hall.r * Day.deck.s.size n
def dayX (n) := pose (dayR n) (dayU n)

open scoped Built
variable [s : Built] {i : ℕ}
include s

theorem dayLaw : Day.deck.Law aperture scoreErr := GridOK.timed₁.setup.frame.deck
theorem daySingle : Day.deck.s.Law := GridOK.timed₁.setup.frame.single
theorem dayUnit : ‖Hall.r‖ = 1 := GridOK.timed₁.setup.norm_r

theorem dayImage (hn : Day.deck.s.fits n) : MapsTo (dayU n) disk smallStrip :=
  (fold_image daySingle hn.zeros).comp AddressOK.image

theorem dayStamp (hn : Day.deck.s.fits n) :
    Stamp disk (dayD n) (dayR n) (dayU n) f0 (Day.deck.s.len n)
      (Day.deck.s.wid n * a) (fun _ => 0) := by
  simpa only [zeros_length, one_mul, mul_one] using!
    (root_stamp dayUnit).fold AddressOK.image daySingle hn.zeros

theorem dayGear (hn : Day.deck.s.fits n) (hp : p ∈ disk) :
    gear Day.deck Hall.r n (Hall.r • ring (q p)) = dayX n p := by
  obtain ⟨_, tw⟩ := dayLaw.twin
  rw [gear_eq dayUnit]
  rw [← show room false = ring from rfl, tw.room hn.zeros false _
    (small_strip (AddressOK.image hp)), off_zero hn, shift_zero, zeros_length, smul_smul]
  rfl

theorem fits₁ (i) : Day.deck.s.fits (length₁ i) := GridOK.timed₁.laws.fits_steps _

theorem depth₁ (i) : dayD (length₁ i) = R₁ i :=
  congrArg Real.sqrt (GridOK.timed₁.laws.norm_len _)

theorem stamp₁ (i) :
    Stamp disk (R₁ i) (t1.base i) (U₁ i) f0 (k₁ i) (a₁ i) (fun _ => 0) :=
  depth₁ i ▸ dayStamp (fits₁ i)

theorem image₁ (i) : MapsTo (U₁ i) disk smallStrip := dayImage (fits₁ i)

omit s [Act] [Encore] [LaunchDepth.Cabinet] in
theorem U₁_root (p) : U₁ t1.m p = q p := by
  rw [U₁, length₁, show t1.m = Day.passes from rfl, Nat.sub_self,
    Excursion.Loom.steps_zero, zeros_zero, Single.fold_nil]

theorem U₁_succ (hi : i < t1.m) (p) :
    U₁ i p = t1.theater.pass.E (U₁ (i + 1) p) := by
  have h : length₁ i = length₁ (i + 1) + Day.loom.steps 1 := by
    rw [length₁, length₁, ← Excursion.Loom.steps_add]
    change i < Day.passes at hi
    congr 1
    omega
  have m : Day.deck.s.fits (Day.loom.steps 1) := GridOK.timed₁.laws.fits_steps 1
  rw [U₁, h, zeros_add, Single.fold_append _ (fits₁ _).zeros m.zeros]; rfl

theorem root₁ (p) : gate₁ t1.m p = Hall.r • ring (q p) := by
  rw [gate₁, GridOK.timed₁.laws.base_m, U₁_root]; rfl

theorem anchor₁ (i) : EqOn (t1.anchor i ∘ gate₁ t1.m) (gate₁ i) disk := by
  intro p hp
  rw [Function.comp_apply, root₁]
  exact dayGear (fits₁ i) hp

/-! ## Split -/

theorem beforeDepth : dayD toSplit = splitDepth := by
  change Real.sqrt ‖kappa‖ = _
  rw [GridOK.norm_kappa, ← Real.exp_half]
  unfold splitDepth
  rw [show Cadence.delta / 2 = 0.5 * Cadence.delta by ring]

theorem beforeStamp :
    Stamp disk splitDepth beforeSplit beforeU f0 kappa (Day.deck.s.wid toSplit * a)
      (fun _ => 0) :=
  beforeDepth ▸ dayStamp GridOK.fits_split

theorem beforeImage : MapsTo beforeU disk smallStrip := dayImage GridOK.fits_split

theorem beforeLarge : MapsTo beforeU disk (strip 1.2) := fun _ hp =>
  small_large (beforeImage hp)

theorem beforePhase (hp : p ∈ disk) : beforeU p 2 = phase (p 2) := beforeStamp.axial hp

theorem splitHeart : MapsTo splitU disk Cabinet.kit.w.heart :=
  Built.split.heart.comp beforeLarge

theorem splitZone : MapsTo splitU disk Cabinet.kit.w.zone := fun _ hp =>
  Cabinet.kit.w.heart_subset (splitHeart hp)

theorem splitPos : 0 < splitK := mul_pos (by norm_num) (Day.deck.s.len_pos GridOK.fits_split)

theorem splitStamp : Stamp disk splitDepth afterSplit splitU f0 splitK splitA theta := by
  have p := (split_press Built.split).stamp beforeStamp beforeImage
    (fun _ hp => Built.ward.rim (splitZone hp))
  rw [casting.norm_degree, Real.sqrt_one, mul_one, Fans.degree_cast] at p
  simp only [add_zero] at p
  rw [afterSplit, Built.ratio_eq, splitA, mul_assoc]
  exact p

theorem splitDet (hp : p ∈ disk) : afterSplit ^ 3 * (jacobianWithin univ splitU p).det = 1 := by
  rw [splitStamp.det hp, splitStamp.jac]

theorem thetaReg : Regular theta :=
  Built.split.angle_regular.after ((RegularOn.const _).mul (RegularOn.id.add (RegularOn.const _)))

theorem thetaJet (z) : JetBound {x | ‖x‖ ≤ ‖kappa‖⁻¹} theta z 1 := by
  rw [beforeStamp.gear]; exact splitStamp.angle z

theorem thetaLeft {j z} (h : phase z ∈ halo j) : theta z = fixed (beta j) :=
  Built.split.angle_eq _ _ (Fans.guard_slot h)

theorem splitToRight (hp : p ∈ disk) (h : ∀ j, phase (p 2) ∉ halo j) :
    splitU p - desk true ∈ smallStrip := by
  refine Built.split.right _ (beforeLarge hp) ?_
  rw [beforePhase hp]
  exact fun i g => h i (Fans.halo_of_slot g)

theorem splitRooms (b) (hp : p ∈ disk ∩ lanes b) :
    splitU p - desk b ∈ smallStrip := by
  cases b
  · obtain ⟨i, g⟩ := mem_iUnion.mp hp.2
    rw [show desk false = 0 from rfl, sub_zero]
    exact Built.split.left _ (beforeLarge hp.1) i (by rw [beforePhase hp.1]; exact Fans.left_slot g)
  · exact splitToRight hp.1 fun j h => disjoint_left.mp (Fans.halo_right j) h hp.2

/-! ## Encore steps -/

def splitX := pose afterSplit splitU
def encoreD (n) := splitDepth * ratio Encore.deck.s n
def encoreR (n) := afterSplit * Encore.deck.s.size n
def encoreU (n) := Cabinet.kit.w.spine n ∘ splitU
def encoreX (n) := gear Encore.deck afterSplit n ∘ splitX

theorem encoreZero : encoreX 0 = splitX := by
  rw [encoreX, gear_zero EncoreOK.deck GridOK.norm_after, Function.id_comp]

theorem encoreStep (hn : Encore.deck.s.fits n) (hm : Encore.deck.s.fits m) (p) :
    gear Encore.deck (encoreR n) m (encoreX n p) = encoreX (n + m) p := by
  rw [encoreX, encoreX, gear_add EncoreOK.deck GridOK.norm_after hn hm]; rfl

theorem encoreZone (hn : Encore.deck.s.fits n) :
    MapsTo (encoreU n) disk Cabinet.kit.w.zone :=
  (Built.ward.spine hn).image.comp splitZone

theorem encoreStamp (hn : Encore.deck.s.fits n) :
    Stamp disk (encoreD n) (encoreR n) (encoreU n) f0
      (Encore.deck.s.len n * splitK) (Encore.deck.s.wid n * splitA) theta := by
  simpa only [zero_add] using!
    (spine_press Built.ward hn (show 1 < splitDepth by tfast)).stamp splitStamp splitHeart
      (fun _ hp => Built.ward.rim (encoreZone hn hp))

theorem encoreEq (hn : Encore.deck.s.fits n) :
    EqOn (encoreX n) (pose (encoreR n) (encoreU n)) disk := by
  intro p hp
  rw [encoreX, Function.comp_apply, splitX, pose, gear_eq GridOK.norm_after,
    (Built.ward.spine hn).placed _ (splitZone hp), smul_smul]; rfl

theorem encoreRoom (hn : Encore.deck.s.fits n) (hp : p ∈ disk)
    (g : splitU p - desk b ∈ smallStrip) : encoreU n p - desk b ∈ smallStrip :=
  let ⟨_, tw⟩ := EncoreOK.deck.twin
  spine_room tw Built.ward hn (splitZone hp) g

theorem encoreRooms (hn : Encore.deck.s.fits n) (b) (hp : p ∈ disk ∩ lanes b) :
    encoreU n p - desk b ∈ smallStrip :=
  encoreRoom hn hp.1 (splitRooms _ hp)

private theorem fitsAct (i) : Encore.deck.s.fits (Act.loom.steps i) :=
  GridOK.timed₂.laws.fits_steps i

theorem fits₂ (i) : Encore.deck.s.fits (length₂ i) :=
  GridOK.fits_extra'.add (fitsAct _)

theorem depthExtra : encoreD Act.extra' = Real.exp rNeck := by
  rw [encoreD, ratio, GridOK.len_extra', ← Real.exp_half, splitDepth, ← Real.exp_add]
  congr 1; unfold rNeck; ring

theorem depth₂ (i) : encoreD (length₂ i) = R₂ i := by
  rw [encoreD, length₂, ratio, Encore.deck.s.len_add GridOK.fits_extra' (fitsAct _), norm_mul,
    Real.sqrt_mul (norm_nonneg _), ← mul_assoc, R₂, ← depthExtra]
  congr 1
  exact congrArg Real.sqrt (GridOK.timed₂.laws.norm_len _)

theorem radius₂ (i) : encoreR (length₂ i) = t2.base i := by
  rw [encoreR, length₂, Encore.deck.s.size_add GridOK.fits_extra' (fitsAct _), ← mul_assoc]
  rfl

theorem stamp₂ (i) :
    Stamp disk (R₂ i) (t2.base i) (U₂ i) f0 (k₂ i) (a₂ i) theta := by
  rw [← depth₂, ← radius₂, k₂, mul_assoc, a₂, mul_assoc _ _ (Day.deck.s.wid toSplit), mul_assoc]
  exact encoreStamp (fits₂ i)

theorem eq₂ (i) : EqOn (gate₂ i) (encoreX (length₂ i)) disk := by
  have e := (encoreEq (fits₂ i)).symm
  rw [radius₂] at e
  exact e

omit s [Address] [LaunchDepth.Cabinet] in
theorem lengthPark : length₂ t2.m = Act.extra' := by
  rw [length₂, show t2.m = Act.loom.passes from rfl,
    Nat.sub_self, Excursion.Loom.steps_zero, add_zero]

theorem park : EqOn (gate₂ t2.m) (encoreX Act.extra') disk := by
  rw [← lengthPark]; exact eq₂ _

theorem anchor₂ (i) : EqOn (t2.anchor i ∘ gate₂ t2.m) (gate₂ i) disk := by
  intro p hp
  rw [Function.comp_apply, park hp, eq₂ i hp]
  exact encoreStep GridOK.fits_extra' (fitsAct _) p

theorem rooms₂ (i b) (hp : p ∈ disk ∩ lanes b) : U₂ i p - desk b ∈ smallStrip :=
  encoreRooms (fits₂ i) _ hp

theorem right₂ (i) (hp : p ∈ disk) (h : ∀ j, phase (p 2) ∉ halo j) :
    U₂ i p - desk true ∈ smallStrip :=
  encoreRoom (fits₂ i) hp (splitToRight hp h)

end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
