module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor.BHardTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BHardMass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisButtonTheory

/-!
# Hardware

Correctness of the raw response recipes in Pixel. We focus here on
coefficients (belonging to abstract spot algebras), lifts (necessary
for Fourier reconstruction and for integration, even outside
footprints), and the matching of colors on footprints (where the
operations can be further calibrated).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

/-!
## Coefficients in the spot algebra

The variable coefficients of inverse symbols can pose
some challenges when not working on the base space.
Here the two nontrivial divisions go through a Neumann property
abstractly, using rank-one divisor preparation for the virtual case.
-/

section

open ZoomCalc Filter
open scoped Matrix

open SW.Rosen Filigree DSL Axis

variable [Zoom] {s : Staff} {X : Type}
variable {P : Filigree X}
variable {ι κ j : Type}

section Alloy

def Stem (P : Filigree X) (v : X → ι → K) : Prop := ∀ i, P.Ore (fun x => v x i)
def Foil (P : Filigree X) (d : X → Matrix ι κ K) : Prop := ∀ i, Stem P (fun x => d x i)

variable {v w : X → ι → K} {d : X → Matrix ι κ K}

theorem Stem.const (v : ι → K) : Stem P (fun _ => v) := fun _ => .const _
theorem Foil.const (d : Matrix ι κ K) : Foil P (fun _ => d) := fun _ => .const _
theorem Stem.cast (h : Stem P v) : P.Wire (fun x => KC.cvec (v x)) := h
theorem Foil.cast (h : Foil P d) : P.Plate (fun x => KC.cmat (d x)) := h

theorem Stem.smul {f : X → K} (hf : P.Ore f) (hv : Stem P v) :
    Stem P (fun x => f x • v x) :=
  fun i => hf.mul (hv i)

theorem Stem.dot [Fintype ι] (hv : Stem P v) (hw : Stem P w) :
    P.Ore (fun x => v x ⬝ᵥ w x) := by
  unfold dotProduct
  exact Ore.sum fun i _ => (hv i).mul (hw i)

theorem Foil.transpose (h : Foil P d) : Foil P (fun x => (d x)ᵀ) := fun r i => h i r

theorem Foil.mul [Fintype κ] {d' : X → Matrix κ j K} (h : Foil P d) (h' : Foil P d') :
    Foil P (fun x => d x * d' x) :=
  fun i r => (h i).dot (h'.transpose r)

theorem Foil.mulVec [Fintype κ] {u : X → κ → K} (h : Foil P d) (hu : Stem P u) :
    Stem P (fun x => d x *ᵥ u x) :=
  fun i => (h i).dot hu

theorem Foil.pair [Fintype ι] {r t : X → Matrix ι ι K} (h : Foil P r) (h' : Foil P t) :
    P.Ore (fun x => EE.pair (r x) (t x)) := by
  unfold EE.pair
  exact Ore.sum fun i _ => (h i).dot (h' i)

theorem stem_vec {a c : X → K} {b : X → Vec2 K}
    (ha : P.Ore a) (hb : Stem P b) (hc : P.Ore c) :
    Stem P (fun x => vec (a x) (b x) (c x)) := by
  intro i
  fin_cases i
  · exact ha
  · exact hb 0
  · exact hb 1
  · exact hc

theorem Foil.metric {g : X → Mat K} (h : Foil P g) :
    Foil P (fun x => metric (g x)) := by
  intro i
  fin_cases i
  · exact Stem.const _
  · exact stem_vec (.const _) (h 0) (.const _)
  · exact stem_vec (.const _) (h 1) (.const _)
  · exact Stem.const _

end Alloy

section

structure OreSheet (P : Filigree X) (d : X → Sheet) : Prop where
  F : Foil P (fun x => (d x).F)
  iF : Foil P (fun x => (d x).iF)
  Γ : Foil P (fun x => (d x).Γ)
  G : Foil P (fun x => (d x).G)
  pol : Foil P (fun x => (d x).pol)
  amp : P.Ore (fun x => (d x).amp)
  area : P.Ore (fun x => (d x).area)
  ivol : P.Ore (fun x => (d x).ivol)

structure OreMoment (P : Filigree X) (m : X → Moment) : Prop where
  a : P.Ore (fun x => (m x).a)
  T : Stem P (fun x => (m x).T)
  L : Foil P (fun x => (m x).L)

theorem OreMoment.const (m : Moment) : OreMoment P (fun _ => m) :=
  ⟨.const _, .const _, .const _⟩

theorem OreMoment.moments (t) {w : X → Weights K} (hw : Stem P w) (h) :
    OreMoment P (fun x => moments t (w x) h) := by
  have hc : Stem P (fun x => counts (w x) h.canon) := fun i => .mul (.const _) (hw i)
  simp only [Armor.moments]
  constructor
  · simp only [momentA]
    exact Ore.sum fun i _ => hc i
  · intro i
    simp only [momentT]
    exact Ore.sum fun r _ => (hc r).mul (.const _)
  · intro i j
    simp only [momentL, Matrix.of_apply]
    exact Ore.sum fun r _ => (hc r).mul (.const _)

variable {d : X → Sheet} {m : X → Moment}

theorem OreSheet.h (D : OreSheet P d) (vel) (l) :
    Foil P (fun x => (d x).h vel l) := by
  have h (i) : Stem P (fun x => co (d x).Γ (d x).pol vel i) :=
    stem_vec (.const _) (D.Γ.mulVec (D.pol.transpose i))
      ((D.pol.transpose i).dot (.const _))
  intro a b
  unfold Sheet.h SW.pols
  split
  · exact ((h 0 a).mul (h 0 b)).sub ((h 1 a).mul (h 1 b))
  · exact ((h 0 a).mul (h 1 b)).add ((h 1 a).mul (h 0 b))

theorem OreSheet.press (D : OreSheet P d) (M : OreMoment P m) :
    Stem P (fun x => (d x).p (m x)) :=
  stem_vec M.a M.T (.mul (.const _) (D.G.pair M.L))

theorem OreSheet.sq (D : OreSheet P d) (M : OreMoment P m) :
    P.Ore (fun x => (m x).sq (d x).G) :=
  (D.press M).dot (D.G.metric.mulVec (D.press M))

theorem OreSheet.enamel (D : OreSheet P d) (M : OreMoment P m)
    {δ : K}
    (il : P.Ore (fun x => clipInv δ (m x).a))
    (iq : P.Ore (fun x => clipInv δ ((m x).sq (d x).G)))
    (β ν vel sh lit) :
    P.Enamel lit (fun x => (d x).pixel δ β ν vel (m x) sh) where
  jac := (D.F.mul (.const _)).cast
  ijac := (Foil.mul (.const _) D.iF).cast
  scale := .const _
  iscale := .const _
  m := D.Γ.metric.cast
  p := (D.press M).cast
  v := Stem.cast (v := fun x => (d x).v δ (m x) sh) (by
    unfold Sheet.v
    split
    · exact Stem.smul iq (D.G.metric.mulVec (D.press M))
    · exact stem_vec il (.const _) (.const _))
  factor := (Ore.mul (.const _) D.ivol).cast
  n2 := .const _
  iq _ := iq.cast
  u _ := D.G.metric.cast
  h _ i := (D.h _ _).cast
  amp _ := D.amp.cast
  iamp _ := D.area.cast
  b _ := Ore.cast (x := fun x => Sheet.b δ (m x) sh) (by
    unfold Sheet.b
    split
    · exact .const _
    · exact il.neg)
  n1 _ := .const _

end

section

def Flavor.lane : Flavor s → Option s.Lane
  | .hard i _ => some i
  | .mask _ => none

variable {p : X → Snap s K} {m : Mill s K} {q : X → Spot} {e : Bool}

theorem stem_weights (h : ∀ x, (p x).mill = m) {i}
    (mix : Foil P (fun x => (p x).mix e i (q x))) :
    Stem P (fun x => (p x).weights e i (q x)) := by
  intro j'
  simp only [Snap.weights, h, div_eq_mul_inv]
  exact .add (.const _) (.mul (Foil.pair (.const _) mix) (.const _))

theorem ore_model (h : ∀ x, (p x).mill = m) (f : Flavor s)
    (w : ∀ i, f.lane = some i → Stem P (fun x => (p x).weights e i (q x))) :
    OreMoment P (fun x => f.model (p x) e (q x)) := by
  simp only [Flavor.model, h]
  split
  · cases f with
    | mask => exact OreMoment.const _
    | hard i l =>
      simp only [Flavor.adjusted, h]
      exact OreMoment.moments _ (w i rfl) l
  · exact OreMoment.const _

end

theorem gilt_face {p : Snap s K} {e i q} (h : p.GiltFace e i q) : p.face e q := by
  cases i
  · exact h
  · exact h.1

namespace Jewelry

variable {α : Type} {k : Key} {p : α → Snap s K} {m : Mill s K} {e : Bool}
variable (hp : ∀ a, (p a).Ready k) (hm : ∀ a, (p a).mill = m)

section
variable {f : Flavor s} (ha : f.allowed k) (R : Gilt p e f.lane)

local notation "Sp" => α × Spot
local notation "D" => fun x : α × Spot => sheet (p (Prod.fst x)) 0 e (Prod.snd x)
local notation "M" => fun x : α × Spot => f.model (p (Prod.fst x)) e (Prod.snd x)

theorem ideal_sheet : OreSheet R.toFiligree D where
  F := R.frame
  iF := by simp only [sheet, clipMat_zero_floor]; exact R.frame_inv
  Γ := R.screen
  G := by simp only [sheet, clipMat_zero_floor]; exact R.screen_inv
  pol := R.pol
  amp := by simp only [sheet, clipInv_zero_floor]; exact R.area_inv
  area := R.area
  ivol := by simp only [sheet, clipInv_zero_floor]; exact R.vol_inv

include hm

theorem ideal_model : OreMoment R.toFiligree M :=
  ore_model (fun x : Sp => hm x.1) f fun _ hi =>
    stem_weights (fun x : Sp => hm x.1) fun i j => R.mix i j hi

variable [SpotTheory]
include hp ha

theorem ideal_il : R.Ore (fun x => clipInv 0 (M x).a) := by
  simp only [clipInv_zero_floor]
  apply R.approx_inv_ore (ideal_model hm R).a (.const (f.conserved m).a⁻¹) (k.pos 40)
  intro x hx
  rw [← hm x.1]
  obtain ⟨_, h⟩ := (hp x.1).built
  have hd : Price (k.w 200000 - k.w 1900)
      ((M x).a - (f.conserved (p x.1).mill).a) :=
    ((h.funded (gilt_face hx)).conserve f).a
  have hq := (Flavor.long h.fine ha).low
  have hp := (hd.mul hq.inv).neg
  rw [sub_mul, mul_inv_cancel₀ hq.ne_zero, neg_sub] at hp
  exact hp.mono (by penfee [(f.depth_mem (k := k) (p x.1).mill).2])

theorem ideal_iq : R.Ore (fun x => clipInv 0 ((M x).sq (D x).G)) := by
  simp only [clipInv_zero_floor]
  by_cases hv : f.secular
  · simp only [Flavor.null hv]
    exact .const _
  cases isEmpty_or_nonempty α with
  | inl he =>
    exact R.agree_ore (.const 0) fun x => isEmptyElim x.1
  | inr ha' =>
    obtain ⟨a⟩ := ha'
    have hf : m.Fine k := by
      obtain ⟨_, h⟩ := (hp a).built
      rw [← hm a]
      exact h.fine
    obtain ⟨d, y, h⟩ := Flavor.line hf ha hv
    apply R.approx_inv_ore ((ideal_sheet R).sq (ideal_model hm R))
      (.neg (.mul (.const d⁻¹) (R.quad y))) (k.pos 40)
    intro x hx
    simp only [sheet, clipMat_zero_floor, Flavor.model, ite_eq_right hv, hm, Moment.sq_eq]
    rw [neg_mul_neg, ← mul_assoc]
    obtain ⟨_, hb⟩ := (hp x.1).built
    have H := Screen.of_posed (hb.spotAPI.face (gilt_face hx)).posed
      (hb.valid.η_le.trans (hb.aligned.entry.trans (k.mono (by decide))))
    exact (h.test H.inv (H.quad y h.first)).2

theorem enamel : R.Enamel f.secular (fun x => f.pixel (p x.1) 0 e x.2) := by
  simp only [Flavor.pixel, hm]
  exact (ideal_sheet R).enamel (ideal_model hm R) (ideal_il hp hm ha R)
    (ideal_iq hp hm ha R) ..

end

variable [SpotTheory]
include hp hm

theorem build : Jewelry p m where
  mill := hm
  hard {_ i h} hz ht R := enamel hp hm (f := .hard i h) ⟨hz, ht⟩ R
  mask R := enamel hp hm (f := .mask 1) Alive.one R

end Jewelry

end

/-!
## Raw hardware liftability

-/

section
open scoped ZoomCalc.ZMove

open ZoomCalc Filter
open scoped Matrix

variable [Zoom]

open DSL Axis Filigree

variable {s : Staff} {X R : Type} [Reps X R] {S : Set X}

def metal (S : Set X) : Filigree X where
  Gold f := LiftsOn f S
  const := LiftsOn.const
  add := LiftsOn.add
  mul := LiftsOn.mul

namespace Metal
open scoped ZoomCalc.ZMove.Side

variable {i j : Type}

theorem ore {f : X → K} (h : LiftsOn f S) : (metal S).Ore f := h.ofK

theorem melt {f : X → K} (h : (metal S).Ore f) : LiftsOn f S :=
  by simpa using LiftsOn.re (f := fun x => KC.ofK (f x)) h

theorem stem {v : X → i → K} (h : LiftsOn v S) : Stem (metal S) v :=
  fun _ => ore (by zmove [h])

theorem foil {d : X → Matrix i j K} (h : LiftsOn d S) : Foil (metal S) d :=
  fun _ _ => ore (by zmove [h])

theorem lifts_clipInv {δ} (hd : δ ≠ 0) {f : X → K} (h : LiftsOn f S) :
    LiftsOn (fun x => clipInv δ (f x)) S := by
  unfold clipInv
  apply h.div (by zmove [h])
  exact fun _ _ => ((sq_pos_of_ne_zero hd).trans_le (le_max_right _ _)).ne'

@[scoped zmove]
theorem lifts_det [Fintype i] [DecidableEq i] {d : X → Matrix i i K} (h : LiftsOn d S) :
    LiftsOn (fun x => (d x).det) S := by
  simp only [Matrix.det_apply']
  zmove [h]
  intro _ _
  apply melt
  exact Ore.prod fun _ _ => ore (by zmove [h])

@[scoped zmove]
theorem lifts_adjugate [Fintype i] [DecidableEq i] {d : X → Matrix i i K} (h : LiftsOn d S) :
    LiftsOn (fun x => (d x).adjugate) S := by
  refine LiftsOn.matrix fun a b => ?_
  simp only [Matrix.adjugate_apply]
  refine lifts_det (LiftsOn.matrix fun c e => ?_)
  simp only [Matrix.updateRow_apply]
  split <;> zmove [h]

theorem lifts_clipMat [Fintype i] [DecidableEq i]
    {δ} (hd : δ ≠ 0) {d : X → Matrix i i K} (h : LiftsOn d S) :
    LiftsOn (fun x => clipMat δ (d x)) S := by
  unfold clipMat
  apply LiftsOn.smul
  · exact lifts_clipInv hd (by zmove [h])
  · zmove [h]

section

variable {k : Key} {r : Stave.Gear} {p : Snap s K} (hp : p.SpotAPI k r)
include hp

theorem raw_sheet {q} (hq : LiftsOn q S) (e) :
    OreSheet (metal S) (fun x => sheet p p.mill.clip e (q x)) := by
  have hd := hp.badged.clip.low.ne_zero
  have hw : (p.wing e).Rich r p.nom := hp.rich.pen e
  have hqa : LiftsOn (fun x => ((q x).z, (q x).a)) S :=
    hq.fst.pair hq.snd.fst
  have F : LiftsOn (fun x => (p.wing e).frame p.mill.clip (q x).z (q x).a) S := by
    unfold Wing.frame
    have ha := lifts_clipMat hd (hw.smooth.adapt.lifts.comp hqa (by zside))
    have hj := hw.smooth.jac.lifts.comp hqa (by zside)
    simp only [Function.uncurry] at ha hj
    zmove [hj, ha]
  have g : LiftsOn (fun x => p.nom ((p.wing e).hit (q x).z (q x).a)) S :=
    hw.metric_reg.lifts.comp (hw.smooth.hit.lifts.comp hqa (by zside)) (by zside)
  have screen : LiftsOn
      (fun x => (p.wing e).screen p.nom p.mill.clip (q x).z (q x).a) S := by
    refine LiftsOn.matrix fun i j => ?_
    simp only [Wing.screen, Wing.metric, Matrix.submatrix_apply]
    zmove [F, g]
  have area : LiftsOn (fun x => (p.wing e).area p.nom p.mill.clip (q x).z (q x).a) S :=
    (lifts_det screen).sqrt.sqrt
  exact
    { F := foil F
      iF := foil (lifts_clipMat hd F)
      Γ := foil screen
      G := foil (lifts_clipMat hd screen)
      pol := foil (hw.smooth.pol.lifts.comp hqa (by zside))
      amp := ore (lifts_clipInv hd area)
      area := ore area
      ivol := ore (lifts_clipInv hd (lifts_det g).neg.sqrt) }

theorem raw_enamel {q} (hq : LiftsOn q S) (e) (f : Flavor s) :
    (metal S).Enamel f.secular (fun x => f.pixel p p.mill.clip e (q x)) := by
  have d := raw_sheet hp hq e
  have m : OreMoment (metal S) (fun x => f.model p e (q x)) :=
    ore_model (fun _ => rfl) f (fun i _ => stem ((hp.lifts.weights e i).comp hq (by zside)))
  have hd := hp.badged.clip.low.ne_zero
  exact d.enamel m (ore (lifts_clipInv hd (melt m.a)))
    (ore (lifts_clipInv hd (melt (d.sq m)))) ..

end

section
omit [Reps X R]
variable {P : Filigree X} {p : X → Pulse KC} {r u : X → KC}

theorem emboss_tone (h : P.Emboss p) (hr : P.Gold r) (hu : P.Gold u) :
    P.Emboss (fun x => (p x).tone (r x) (u x)) where
  point := h.point
  send o _ hf := .smul hu (h.send o hf)
  emit ht := .smul hr (h.emit ht)

theorem emboss_oscillate {pix : X → Pixel KC} {l}
    (h : P.Enamel l.Vertex pix) (hr : P.Gold r) (hi : P.Gold fun x => (r x)⁻¹) :
    P.Emboss (fun x => oscillate (pix x) l (r x)) := by
  unfold oscillate
  split
  · exact emboss_tone (h.along ‹_›) hr hi
  · exact h.virtual ‹_›

theorem emboss_gate (h : P.Emboss p) (hr : P.Gold r) :
    P.Emboss (fun x => (p x).gate (r x)) where
  point o _ hf := .smul hr (h.point o hf)
  send o _ hf := .smul hr (h.send o hf)
  emit ht := .smul hr (h.emit ht)

theorem emboss_shift (h : P.Emboss p) (hr : P.Gold r) :
    P.Emboss (fun x => (p x).shift (r x)) where
  point o _ hf := by
    simp only [Bell.head_shift, Pi.smul_apply]
    exact .smul (hr.pow _) (h.point o hf)
  send o _ hf := by
    simp only [Bell.send_shift, Pi.smul_apply]
    exact .smul (hr.pow _) (h.send o hf)
  emit := h.emit

theorem emboss_pile [Fintype i] {q : X → i → Pulse KC}
    (h : ∀ k, P.Emboss (fun x => q x k)) :
    P.Emboss (fun x => Pulse.pile (q x)) where
  point o _ hf := by
    simp only [Pulse.pile, Finset.sum_apply]
    exact Plate.sum (fun k _ => (h k).point o hf)
  send o _ hf := by
    intro j
    simp only [Pulse.pile, Finset.sum_apply]
    exact Gold.sum fun k _ => (h k).send o hf j
  emit ht := by
    simp only [Pulse.pile, Finset.sum_apply]
    exact Plate.sum (fun k _ => (h k).emit ht)

end

theorem lifts_select {κ} (hk : LiftsOn κ S) (h) :
    LiftsOn (fun x => select (κ x) h) S := by
  unfold select
  exact melt (Ore.prod fun _ _ => ore (by zmove [hk]))

section
variable {k : Key} {r : Stave.Gear} {p : Snap s K} (hp : p.SpotAPI k r)

theorem timed_eq (cm e z a) :
    timed p cm e z a = (z, a, cm - p.clkM e (z, a, 0)) := by
  simp [timed, Snap.clkM, Spot.t, Spot.z, Spot.l, Spot.a]

include hp

theorem hard_emboss {κ} (hk : LiftsOn κ S) {z a} (hz : LiftsOn z S) (ha : LiftsOn a S)
    (e ct cm) :
    (metal S).Emboss (fun x => (hButton p ct cm (κ x)).pulse e (z x) (a x)) := by
  have hq : LiftsOn (fun x => timed p cm e (z x) (a x)) S := by
    simp only [timed_eq]
    exact hz.pair (ha.pair ((LiftsOn.const _).sub
      ((hp.lifts.clkM e).comp (hz.pair (ha.pair (.const _))) (by zside))))
  simp only [hButton, listen]
  apply emboss_pile
  intro j
  have hr := (hp.lifts.rep e j.lane j.label).comp hq (by zside)
  exact emboss_gate
    (emboss_oscillate (raw_enamel hp hq e (.hard j.lane j.label)) hr (hr.inv fun _ _ => KC.phase_ne_zero _))
    (ore ((lifts_select hk _).mul ((hp.lifts.taper e _).comp hq (by zside)))).cast

omit hp in
theorem gap {a : K} (h : IntK a) (hz : a ≠ 0) : 1 ≤ |a| := by
  have hp := abs_pos.mpr hz
  rcases hz.lt_or_gt with hn | hn
  · rw [abs_of_neg hn] at *
    simpa using IntK.zero.add_one_le h.neg hp
  · rw [abs_of_pos hn] at *
    simpa using IntK.zero.add_one_le h hp

omit hp in
theorem lattice_inv {κ : X → Clock (Fin 1)}
    (hk : LiftsOn κ S) (hi : ∀ x ∈ S, CartInt (κ x)) :
    LiftsOn (fun x => (κ x 0 : KC)⁻¹) S := by
  have hv : LiftsOn (fun x => κ x 0) S := by zmove [hk]
  refine (lifts_clipInv one_ne_zero hv).ofK.congr fun x hx => ?_
  by_cases h : κ x 0 = 0
  · simp [h, clipInv]
  · have hx' : IntK (κ x 0) := cartInt_k.mp (cartInt_pi.mp (hi x hx) 0)
    dsimp only
    rw [clipInv_of_le (by simpa using gap hx' h), KC.ofK_inv]

theorem mask_emboss {κ} (hk : LiftsOn κ S) (hi : ∀ x ∈ S, CartInt (κ x))
    {z a} (hz : LiftsOn z S) (ha : LiftsOn a S) (e ct) :
    (metal S).Emboss (fun x => (mButton p ct (κ x)).pulse e (z x) (a x)) :=
  emboss_shift ((raw_enamel hp (hz.pair (ha.pair (.const 0))) e (.mask 1)).along trivial)
    (lattice_inv hk hi)

end

section

theorem wire {v : X → i → KC} (h : LiftsOn v S) : (metal S).Wire v :=
  fun j => (show LiftsOn (fun x => v x j) S from by zmove [h])

theorem plate {v : X → Matrix i j KC} (h : LiftsOn v S) : (metal S).Plate v :=
  fun a b => (show LiftsOn (fun x => v x a b) S from by zmove [h])

theorem pulse_lifts {b : X → Button}
    (h : ∀ {Y R' : Type} [Reps Y R'] (e),
      (metal (Prod.fst ⁻¹' S)).Emboss
        (fun x : X × K × Coord K × Y => (b x.1).pulse e x.2.1 x.2.2.1)) :
    Button.PulseLiftsOn S b where
  point e o := LiftsOn.matrix ((h e).point o (plate (by zmove)))
  send e o := LiftsOn.pi ((h e).send o (plate (by zmove)))
  emit e := LiftsOn.matrix ((h e).emit (wire (by zmove)))

end

section

variable [ButtonTheory] {k : Key} {r : Stave.Gear} {p : Snap s K}
variable (hp : p.SpotAPI k r)
include hp

theorem h_ready (ct cm) : Button.Ready (Clock.lattice (Fin 23)) (hButton p ct cm) where
  tonic := hp.rich.tonic_fixed (fun _ _ => rfl)
  clk := .const ct
  pulse := pulse_lifts fun e => hard_emboss hp (by zmove) (by zmove) (by zmove) e ct cm

theorem m_ready (ct) : Button.Ready (Clock.lattice (Fin 1)) (mButton p ct) where
  tonic := hp.rich.tonic_fixed (fun _ _ => rfl)
  clk := .const ct
  pulse := pulse_lifts fun e => mask_emboss hp (by zmove) (fun _ hx => hx)
    (by zmove) (by zmove) e ct

theorem h_works (hs : p.stave.Split r) (ct cm) : Button.Works (hButton p ct cm) :=
  (h_ready hp ct cm).works fun _ _ => ⟨hButton_linear _ _ _ _, _, _, hp.rich, hs⟩

theorem m_works (hs : p.stave.Split r) (ct) : Button.Works (mButton p ct) :=
  (m_ready hp ct).works fun _ _ => ⟨mButton_linear _ _ _, _, _, hp.rich, hs⟩

end

/-! ### Joint lifts of the lamps -/

variable {ρ : Type} [Finite ρ] {k : Key} {r : Stave.Gear} {m : Mill s K}
variable {p : (ρ → K) → Snap s K} {mast} (hp : Prepared k r m p mast)
variable {v : X → ρ → K} {ct cm : X → K} {pos : X → K4}
include hp

theorem pickup_lifts [Stave.ShadeTheory] [ButtonTheory]
    (hv : LiftsOn v S) (ht : LiftsOn ct S) (hx : LiftsOn pos S)
    {d : X → Bool → K → Coord K → KC}
    (hd : ∀ e, LiftsOn (fun y : X × K × Coord K => d y.1 e y.2.1 y.2.2) (Prod.fst ⁻¹' S)) :
    LiftsOn (fun x => pickup (p (v x)).stave (ct x) (d x) (pos x)) S := by
  let u := fun x e z a => KC.ofK ((p (v x)).stave.gate e z a) • d x e z a
  have hs : Stave.Tonic S (fun x => (p (v x)).stave) :=
    hp.good.stave.tonic_family hv (fun _ _ => rfl)
  have hu (e) : LiftsOn (fun y : X × K × Coord K => u y.1 e y.2.1 y.2.2) (Prod.fst ⁻¹' S) := by
    let g := fun y : X × K × Coord K => (y.2.1, v y.1, y.2.2)
    have hg : LiftsOn g (Prod.fst ⁻¹' S) := by
      unfold g
      zmove [hv]
      exact fun _ h => h
    have h := ((hp.good.stave.gate_joint e).lifts.comp hg (by zside)).ofK.smul (hd e)
    exact h
  have h := (hs.lifts_sound ht (u := u) hu).comp (LiftsOn.id.pair hx) (fun _ hx => hx)
  exact h

theorem listenLamp_lifts [SpotTheory]
    (hv : LiftsOn v S) (hm : LiftsOn cm S) {κ} (hk : LiftsOn κ S)
    {z a} (hz : LiftsOn z S) (ha : LiftsOn a S) (e) :
    LiftsOn (fun x =>
      listenLamp (p (v x)).mill.tests (p (v x)) (κ x) e
        (timed (p (v x)) (cm x) e (z x) (a x))) S := by
  have H := hp.spotFamily.lifts
  have hq : LiftsOn (fun x => timed (p (v x)) (cm x) e (z x) (a x)) S := by
    simp only [timed_eq]
    have hf := (H.clkM e).comp (hv.pair (hz.pair (ha.pair (.const 0)))) (by zside)
    exact hz.pair (ha.pair (hm.sub hf))
  simp only [hp.mill]
  simp only [listenLamp, gate, hp.mill]
  refine LiftsOn.sum (fun i _ => ?_)
  have hf := (H.taper e i.lane).comp (hv.pair hq) (by zside)
  exact ((lifts_select hk i.label).mul hf).ofK.mul (.const _)

variable [Stave.ShadeTheory] [ButtonTheory]

theorem hard_lamp_lifts [SpotTheory]
    (hv : LiftsOn v S) (ht : LiftsOn ct S) (hm : LiftsOn cm S)
    {κ} (hk : LiftsOn κ S) (hx : LiftsOn pos S) (o) :
    LiftsOn (fun x => hLight (p (v x)) (ct x) (cm x) o (κ x) (pos x)) S := by
  unfold hLight
  apply pickup_lifts hp hv ht hx
  intro e
  split
  · have hf : LiftsOn (Prod.fst : X × K × Coord K → X) (Prod.fst ⁻¹' S) := by zmove
    exact listenLamp_lifts hp
      (hv.comp hf (fun _ h => h)) (hm.comp hf (fun _ h => h)) (hk.comp hf (fun _ h => h))
      (by zmove) (by zmove) e
  · exact .const _

theorem mask_lamp_lifts (hv : LiftsOn v S) (ht : LiftsOn ct S)
    {κ} (hk : LiftsOn κ S) (hi : ∀ x ∈ S, CartInt (κ x)) (hx : LiftsOn pos S) (o) :
    LiftsOn (fun x => mLight (p (v x)) (ct x) o (κ x) (pos x)) S := by
  unfold mLight
  apply pickup_lifts hp hv ht hx
  intro e
  split
  · simp only [hp.mill, div_eq_mul_inv]
    have hf : LiftsOn (Prod.fst : X × K × Coord K → X) (Prod.fst ⁻¹' S) := by zmove
    exact (LiftsOn.const _).mul ((lattice_inv hk hi).comp hf (fun _ h => h))
  · exact .const _

theorem lantern [SpotTheory] : Lantern p where
  h_lifts e := by
    unfold Clock.LiftsSeq Function.uncurry
    apply hard_lamp_lifts hp <;> zmove
  m_lifts e := by
    unfold Clock.LiftsSeq Function.uncurry
    apply mask_lamp_lifts hp
    · zmove
    · zmove
    · zmove
    · exact fun _ h => h
    · zmove

end Metal

/-- The hardware is liftable and the button machines thus play.
For a snapshot of quality we include these facts among
the available assumptions. -/
structure Arsenal (k : Key) (r : Stave.Gear) (p : Snap s K) : Prop where
  built : p.Built k r
  api : p.SpotAPI k r
  h_works (ct cm) : Button.Works (hButton p ct cm)
  m_works (ct) : Button.Works (mButton p ct)
  h_lamp (ct cm e) : Clock.LiftsSeq (hLight p ct cm e)
  m_lamp (ct e) : Clock.LiftsSeq (mLight p ct e)

variable {k : Key} {r : Stave.Gear} {p : Snap s K}

theorem arsenal [SpotTheory] [Stave.ShadeTheory] [ButtonTheory]
    (hp : p.Built k r) : Arsenal k r p where
  built := hp
  api := hp.spotAPI
  h_works := Metal.h_works hp.spotAPI (fun _ => hp.mast)
  m_works := Metal.m_works hp.spotAPI (fun _ => hp.mast)
  h_lamp ct cm e := by
    obtain ⟨_, _, _, _, _, v, hp, rfl⟩ := hp
    unfold Clock.LiftsSeq Function.uncurry
    apply Metal.hard_lamp_lifts hp (.const v) (.const ct) (.const cm) <;> zmove
  m_lamp ct e := by
    obtain ⟨_, _, _, _, _, v, hp, rfl⟩ := hp
    unfold Clock.LiftsSeq Function.uncurry
    apply Metal.mask_lamp_lifts hp (.const v) (.const ct)
    · zmove
    · exact fun _ h => h
    · zmove

end

/-!
## Hardware meets specifications

Here we compute what happens on a footprint. We pay attention
to deck transformations: this is essential to ensure the pickup
of the right value at a point.

For seeds, the value prescribed via a spot (launch, time, wing,
offset) is to be read in any of its deck-translated spots. For the
hardware picking up the seed, we also ensure zero off the footprint.
For responses and optical coefficients we only need correct
pickup on the footprint; the structure of extended gates is part
of the mechanism for the support theorem in `Button.Law`.

-/

open Axis DSL SlotAperture ZoomCalc
open scoped Matrix

variable [Zoom]

variable {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}
variable {ct cm : K} {e : Bool} {i : s.Lane} {q q' : Spot} {x : K4}

namespace Arsenal

variable (H : Arsenal k r p)
include H

theorem rich : p.stave.Rich r p.nom := H.api.rich

theorem pen (e) : (p.wing e).Rich r p.nom := H.rich.pen e

theorem split : p.stave.Split r := fun _ => H.built.mast

/-! ### Deck -/

theorem scalar_deck (d : p.SpotDeck e q q') (i h ch) :
    p.baseScalar e i h ch q = p.baseScalar e i h ch q' := by
  have t := (H.pen e).twins d.mate
  have hg : p.stave.glow e q.z q.l = p.stave.glow e q'.z q'.l := by
    have hs : (p.stave.wing e).shine q.l = (p.stave.wing e).shine q'.l := t.shine
    rw [Stave.glow, Stave.glow, hs, p.stave.offset_int d.z]
  rw [Snap.baseScalar, Snap.baseScalar, (d.lane i).rep, (d.lane i).glow,
    hg, Wing.fringe, Wing.fringe, t.canvas]

theorem sheet_deck (d : p.SpotDeck e q q') (δ) :
    sheet p δ e q = sheet p δ e q' := by
  have hw := H.pen e
  have t := hw.twins d.mate
  have hpol : (p.wing e).pol q.z q.a = (p.wing e).pol q'.z q'.a := by
    rw [t.pol]
    rw [← hw.periods.pol q'.z (q.z - q'.z) (cartInt_k.mpr d.z), add_sub_cancel]
  have hs : (p.wing e).screen p.nom δ q.z q.a = (p.wing e).screen p.nom δ q'.z q'.a := by
    simp only [Wing.screen, Wing.metric, t.frame δ d.z, t.hit d.z]
  simp only [sheet, hpol, Wing.area, hs, d.hit, t.frame δ d.z]

theorem pixel_deck (d : p.SpotDeck e q q') (δ) (f : Flavor s) :
    f.pixel p δ e q = f.pixel p δ e q' := by
  have hadj : f.adjusted p e q = f.adjusted p e q' := by
    cases f with
    | mask => rfl
    | hard i _ => rw [Flavor.adjusted, Flavor.adjusted, (d.lane i).weights]
  rw [Flavor.pixel, Flavor.pixel, H.sheet_deck d, Flavor.model, Flavor.model, hadj]

end Arsenal

structure Pin (p : Snap s K) (ct cm : K) (e : Bool) (x : K4) (q : Spot) : Prop where
  fit : p.fit e x ct cm q
  face : p.face e q

theorem Pin.through (h : Pin p ct cm e x q) : p.stave.Through ct e q.z q.a :=
  ⟨h.face, h.fit.2.1⟩

theorem timed_fit {z a} (hh : x = (p.wing e).hit z a) (ht : p.stave.Leaf ct e z a.1) :
    p.fit e x ct cm (timed p cm e z a) :=
  ⟨hh, ht, by simp [Snap.clkM, timed, Spot.z, Spot.a, Spot.l, Spot.t]⟩

theorem timed_pin {z a} (hh : x = (p.wing e).hit z a) (ht : p.stave.Through ct e z a) :
    Pin p ct cm e x (timed p cm e z a) :=
  ⟨timed_fit hh ht.leaf, ht.face⟩

namespace Arsenal

variable (H : Arsenal k r p)
include H

theorem pin_deck (hq : Pin p ct cm e x q) (hq' : Pin p ct cm e x q') :
    p.SpotDeck e q q' :=
  H.api.compare hq.fit (H.api.face hq.face).lit hq'.fit (H.api.face hq'.face).lit

theorem live_pin (hq : Pin p ct cm e x q) (i) :
    p.live e i q ↔ p.hardFoot e i x ct cm :=
  H.api.live_iff (H.api.face hq.face).lit hq.fit i

theorem badge_taper (hl : p.live e i q) : (p.badge e i q).taper = 1 :=
  (H.api.badge e i q).taper_one hl.2

theorem spot_lane (hl : p.live e i q) {j} (ht : (p.badge e j q).taper ≠ 0) : i = j :=
  ((H.api.badge e i q).on (by rw [H.badge_taper hl]; exact one_ne_zero)).unique ht

theorem lane_unique [Stave.ShadeTheory] {e' j}
    (h : p.hardFoot e i x ct cm) (h' : p.hardFoot e' j x ct cm) :
    e = e' ∧ i = j := by
  obtain ⟨q, hq, hl⟩ := h
  have he : e = e' := by
    obtain ⟨q', hq', hl'⟩ := h'
    exact H.rich.through_same H.split (Pin.through ⟨hq, hl.1⟩)
      (Pin.through ⟨hq', hl'.1⟩) (hq.1.symm.trans hq'.1)
  subst e'
  exact ⟨rfl, H.spot_lane hl (by
    rw [H.badge_taper ((H.live_pin ⟨hq,hl.1⟩ j).mpr h')]; exact one_ne_zero)⟩

section
variable [Stave.ShadeTheory]

theorem h_sat (ct cm e i) : p.stave.Saturated ct (hCut p cm e i) := by
  intro e' z a ht hb
  obtain ⟨q, hq, hl⟩ := h_box.mp hb
  obtain rfl := H.rich.through_same H.split ht (Pin.through ⟨hq, hl.1⟩) hq.1
  have h := timed_pin (p := p) (cm := cm) rfl ht
  exact (h_allows h.fit ((H.live_pin h i).mpr (h_box.mp hb))).2

theorem m_sat (ct e) : p.stave.Saturated ct (mCut e) :=
  H.rich.saturated_of_deck H.split fun _ _ _ h _ _ _ _ => h.2

end

/-! ### Clipping has no effect -/

theorem b_small : r.b ≤ k.w 0 := H.api.badged.b

theorem eta_small : r.η ≤ k.w 0 := H.built.valid.η_le.trans H.b_small

theorem posed (hq : p.face e q) : (p.wing e).Posed r p.nom q.z q.a :=
  (H.api.face hq).posed

theorem screen (hq : p.face e q) : Screen k ((sheet p 0 e q).Γ) :=
  Screen.of_posed (H.posed hq) (H.eta_small.trans (k.mono (by decide)))

theorem clip_high : High (k.w 500000) p.mill.clip :=
  H.api.badged.clip.price.high (by penfee [])

theorem volume_low (x) : Low (r.b / 2) (Stave.volume (p.nom x)) :=
  (H.rich.nominal.det_low x).neg.sqrt (neg_nonneg.mpr (H.rich.nominal.det_neg x).le)

theorem unclip {t : K} {a : ℝ} (ht : Low a t) (ha : a ≤ k.w 500000) :
    clipInv p.mill.clip t = t⁻¹ :=
  clipInv_of_le (H.clip_high.abs_lt (ht.mono ha)).le

theorem unclip_mat {n : Type} [Fintype n] [DecidableEq n]
    {t : Matrix n n K} {a : ℝ} (ht : Low a t.det) (ha : a ≤ k.w 500000) :
    clipMat p.mill.clip t = t⁻¹ :=
  clipMat_of_le (H.clip_high.abs_lt (ht.mono ha)).le

theorem sheet_clip (hq : p.face e q) :
    sheet p p.mill.clip e q = sheet p 0 e q := by
  have T := H.posed hq
  have hf := T.frame_clip (H.clip_high.mono (by penfee [H.b_small]))
  have hs : (p.wing e).screen p.nom p.mill.clip q.z q.a =
      (p.wing e).screen p.nom 0 q.z q.a := by simp only [Wing.screen, Wing.metric, hf]
  have ha : (p.wing e).area p.nom p.mill.clip q.z q.a =
      (p.wing e).area p.nom 0 q.z q.a := by rw [Wing.area, hs]; rfl
  simp only [sheet, hf, hs, ha, clipInv_zero_floor, clipMat_zero_floor,
    H.unclip_mat T.frame_low (by penfee [H.b_small]),
    H.unclip_mat T.det_screen_low (by penfee [H.eta_small]),
    H.unclip T.area_low (by penfee [H.eta_small]),
    H.unclip (H.volume_low _) (by penfee [H.b_small])]

theorem pixel_clip [SpotTheory] {f : Flavor s} (ha : f.allowed k) (hq : p.face e q) :
    f.pixel p p.mill.clip e q = f.pixel p 0 e q := by
  have T := H.built.funded hq
  let m := f.model p e q
  let d := sheet p 0 e q
  have hl : clipInv p.mill.clip m.a = clipInv 0 m.a :=
    (H.unclip (T.long ha).low
      ((f.depth_mem p.mill).2.trans (by penfee []))).trans (clipInv_zero_floor _).symm
  have hi : d.iq p.mill.clip m = d.iq 0 m := by
    change clipInv _ (m.sq d.G) = clipInv 0 (m.sq d.G)
    rw [clipInv_zero_floor]
    by_cases hv : f.secular
    · have hn : m.sq d.G = 0 := Flavor.null hv _
      simp [hn, clipInv]
    · rw [show d.G = d.Γ⁻¹ from clipMat_zero_floor _]
      exact H.unclip (T.virtual ha (H.screen hq) hv) (by penfee [])
  unfold d m at hl hi
  simp only [Flavor.pixel, H.sheet_clip hq, Sheet.pixel, hi, Sheet.v, Sheet.b, hl]

end Arsenal

theorem select_one (h : Label) : select h.band h = 1 := by simp [select]

theorem select_zero {h h' : Label} (hn : h ≠ h') : select h.band h' = 0 := by
  have hb := (Label.band_injective.ne hn)
  obtain ⟨j, hj⟩ : ∃ j, h.band j ≠ h'.band j := by
    by_contra! he
    exact hb (funext he)
  have hi (l : Label) := cartInt_k.mp (cartInt_pi.mp l.whole_band j)
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact max_eq_left (sub_nonpos.mpr (Metal.gap ((hi h).sub (hi h')) (sub_ne_zero.mpr hj)))

omit [Zoom] in
theorem Keys.ext {tests} {a b : Keys s tests}
    (hi : a.lane = b.lane) (hl : a.label = b.label) : a = b :=
  Subtype.ext (Prod.ext hi hl)

namespace Arsenal

variable (H : Arsenal k r p)
include H

section
variable {a : Keys s p.mill.tests} (hl : p.live e a.lane q)
include hl

theorem gate_one : gate p a.label.band e q a.lane a.label = 1 := by
  rw [gate, H.badge_taper hl, select_one, one_mul]

theorem gate_zero {b : Keys s p.mill.tests} (hb : b ≠ a) :
    gate p a.label.band e q b.lane b.label = 0 := by
  by_cases he : a.label = b.label
  · have ht : (p.badge e b.lane q).taper = 0 := by
      by_contra ht
      exact hb (Keys.ext (H.spot_lane hl ht).symm he.symm)
    rw [gate, ht, mul_zero]
  · rw [gate, select_zero he, zero_mul]

theorem listen_key [SpotTheory] :
    listen p.mill.tests p a.label.band e q =
      oscillate (hPixel p e a.lane a.label q) a.label (p.rep e a.lane a.label q) := by
  have ha : (Flavor.hard a.lane a.label).allowed k := ⟨a.property.1.1, a.property.2⟩
  simp only [listen]
  rw [Pulse.pile_eq_single _ a]
  · rw [H.gate_one hl, KC.ofK_one, Pulse.gate_one, H.pixel_clip ha hl.1]
    rfl
  · intro b hb
    rw [H.gate_zero hl hb, KC.ofK_zero, Pulse.gate_zero]

theorem lamp_key :
    listenLamp p.mill.tests p a.label.band e q =
      hLamp p.mill a.lane a.label := by
  rw [listenLamp, Finset.sum_eq_single a]
  · rw [H.gate_one hl, KC.ofK_one, one_mul]
  · intro b _ hb
    rw [H.gate_zero hl hb, KC.ofK_zero, zero_mul]
  · simp

end

/-! ### The buttons light up -/

theorem timed_live {z a} (hh : x = (p.wing e).hit z a)
    (ht : p.stave.Through ct e z a) (hf : p.hardFoot e i x ct cm) :
    p.live e i (timed p cm e z a) :=
  (H.live_pin (timed_pin hh ht) i).mpr hf

theorem hard_pulse [SpotTheory] {h} (ha : Active p.mill.tests h) (ht : s.Takes i h)
    (hf : p.fit e x ct cm q) (hl : p.live e i q) :
    (hButton p ct cm h.band).pulse e q.z q.a =
      oscillate (hPixel p e i h q) h (p.rep e i h q) := by
  have hp : Pin p ct cm e x q := ⟨hf, hl.1⟩
  have d := H.pin_deck hp (timed_pin hf.1 hp.through)
  rw [hPixel, H.pixel_deck d, (d.lane i).rep]
  exact H.listen_key (a := ⟨(i,h), ha, ht⟩) ((d.lane i).live.mp hl)

theorem hard_on [SpotTheory] [Stave.ShadeTheory] (ct cm e)
    {h} (ha : Active p.mill.tests h) (ht : s.Takes i h) :
    (hButton p ct cm h.band).On (hCut p cm e i) where
  saturated := H.h_sat ct cm e i
  deck e' z a hz z' a' hz' he := by
    simp only [hButton] at hz hz'
    change (p.wing e').hit z a = (p.wing e').hit z' a' at he
    obtain ⟨rfl, t, hq, hl⟩ := of_h_allows hz
    obtain ⟨_, t', hq', hl'⟩ := of_h_allows hz'
    rw [← he] at hq'
    have d := H.pin_deck (Pin.mk hq hl.1) (Pin.mk hq' hl'.1)
    refine (H.hard_pulse ha ht hq hl).trans (Eq.trans ?_ (H.hard_pulse ha ht hq' hl').symm)
    rw [(d.lane i).rep, hPixel, H.pixel_deck d]
    rfl

theorem mask_pulse [SpotTheory] (ct κ) (hf : p.face e q) :
    (mButton p ct κ).pulse e q.z q.a = (mPixel p e q).along.shift (κ 0 : KC)⁻¹ := by
  have ha : ((Flavor.mask 1) : Flavor s).allowed k := Alive.one
  have hf' : p.face e (q.z, q.a, 0) := hf
  have he : mPixel p e (q.z, q.a, 0) = mPixel p e q := mPixel_congr _ _ _ _ _ q.t
  rw [← he]
  simp only [mButton, H.pixel_clip ha hf', mPixel]

theorem mask_on [Stave.ShadeTheory] (ct e κ) : (mButton p ct κ).On (mCut e) where
  saturated := H.m_sat ct e
  deck e' z a hz z' a' hz' he := by
    simp only [mButton] at hz hz' he ⊢
    obtain ⟨hm, hi⟩ := H.rich.through_mates hz.1 hz'.1 he
    have d : p.SpotDeck e' (z,a,0) (z',a',0) := H.api.deck hm hi (IntK.zero.sub IntK.zero)
    rw [H.pixel_deck d]

variable [Stave.ShadeTheory]

section
variable {B : Type} [AddCommMonoid B] [Module KC B] {d : Bool → K → Coord K → B}

theorem pickup_zero (hd : ∀ e z a, p.stave.Leaf ct e z a.1 →
    x = (p.wing e).hit z a → d e z a = 0) :
    pickup p.stave ct d x = 0 := by
  refine H.rich.sound_zero ?_
  intro e z a ht _ he
  rw [hd e z a ht he.symm, smul_zero]

theorem pickup_pin {b : B} (hp : Pin p ct cm e x q)
    (hd : ∀ z a, Pin p ct cm e x (timed p cm e z a) → d e z a = b) :
    pickup p.stave ct d x = b := by
  rw [hp.fit.1]
  refine H.rich.sound_gate H.split (u := d) hp.through ?_
  intro z a ht he
  exact hd z a (timed_pin (hp.fit.1.trans he.symm) ht)

end

theorem hard_light {h} (ha : Active p.mill.tests h) (ht : s.Takes i h)
    (hf : p.fit e x ct cm q) (hl : p.live e i q) (o) :
    hLight p ct cm o h.band x = if o = e then hLamp p.mill i h else 0 := by
  unfold hLight
  apply H.pickup_pin ⟨hf, hl.1⟩
  intro z a hp
  split
  · exact H.lamp_key (a := ⟨(i,h), ha, ht⟩) ((H.live_pin hp i).mpr ⟨q, hf, hl⟩)
  · rfl

theorem mask_light (κ) (ht : IntK (ct - p.clkT e q)) (hf : p.face e q) (o) :
    mLight p ct o κ (p.hit e q) = if o = e then mLamp p.mill / (κ 0 : KC) else 0 := by
  have hp : Pin p ct (p.clkM e q) e (p.hit e q) q :=
    ⟨⟨rfl, ht, by simp⟩, hf⟩
  unfold mLight
  apply H.pickup_pin hp
  intros; rfl

theorem hard_dc (ct cm o) : hLight p ct cm o 0 = 0 := by
  funext x
  apply H.pickup_zero
  intro e z a _ _
  split
  · unfold listenLamp
    refine Finset.sum_eq_zero fun i _ => ?_
    have hs : select 0 i.label = 0 := Label.band_zero ▸ select_zero (Ne.symm i.property.1.1)
    rw [gate, hs, zero_mul, KC.ofK_zero, zero_mul]
  · rfl

theorem mask_dc (ct o) : mLight p ct o 0 = 0 := by
  funext x
  apply H.pickup_zero
  simp

theorem plating [SpotTheory] : Plating k p where
  h_law ct cm _ h := (H.h_works ct cm).law _ h
  m_law ct _ h := (H.m_works ct).law _ h
  h_on ct cm e _ := H.hard_on ct cm e
  m_on ct e {_} _ := H.mask_on ct e _
  h_pulse := H.hard_pulse
  m_pulse _ _ hf := H.mask_pulse _ _ hf
  h_light := H.hard_light
  m_light _ ht hf := H.mask_light _ ht hf

end Arsenal

/-! ### Writing -/

open PoseChart

theorem boost_price {β : K} {t : ℝ} (hb : Price t β) (ht : t ≤ 0) :
    Price (2 * t) (boost β) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [boost, Matrix.diagonal_apply]
  split
  · fin_cases i
    · simpa [PoseChart.weights] using hb.pow 2
    · exact hb.mono (by linarith only [ht])
    · exact hb.mono (by linarith only [ht])
    · exact Price.one.mono (by linarith only [ht])
  · exact Price.zero

theorem ticket_fit (hf : p.hardFoot e i x ct cm) :
    p.fit e x ct cm (ticket p e i x ct cm) ∧ p.live e i (ticket p e i x ct cm) :=
  Classical.epsilon_spec hf

theorem blank_out (ch) {n : Nib s}
    (hf : ¬p.hardFoot n.wing n.lane x ct cm) :
    page p ct cm ch x n = blank := by
  simp only [page, ite_eq_right hf, ite_self]

namespace Arsenal
variable (H : Arsenal k r p)
include H

theorem thread_price (hq : p.face e q) (f : Flavor s) (j) :
    Price (-k.w 500000) (thread (f.pixel p 0 e q) j) := by
  have b := Flavor.mass H.built.fine f
  have bh : 0 ≤ f.height k := (k.pos _).le.trans f.deep
  have bd := boost_price b.inv.price (neg_nonpos.mpr bh)
  have F := H.posed hq
  have hd := H.screen hq
  have hv := (Flavor.vel_price H.built.fine f).mono (neg_nonpos.mpr (k.pos 5).le)
  let x := f.pixel p 0 e q
  have ij : Price _ x.ijac :=
    show Price _ (KC.cmat (_ * clipMat 0 _)) from
      (bd.matMul (by rw [clipMat_zero_floor]; exact F.frame_inv)).cmat
  have hh : Price _ (x.h j) :=
    ((price_pols (price_co hd.price F.pol_price hv)).apply j).cmat
  have ah : Price (-r.η) x.amp :=
    show Price _ (KC.ofK (clipInv 0 _)) from
      Price.ofK (by rw [clipInv_zero_floor]; exact F.area_low.inv)
  have ijT : Price _ x.ijacᵀ := price_matrix_iff.mpr fun i j => ij.entry j i
  exact (((b.price.pow 2).ofK).smul ((ijT.matMul (ah.smul hh)).matMul ij)).mono
    (by penfee [H.b_small, H.eta_small, f.high (k := k)])

theorem scalar_price (e i h ch q) : Price 0 (p.baseScalar e i h ch q) := by
  have bg := price_of_mem (H.api.badge e i q).glow
  have fg := (p.wing e).price_fringe q.a
  have gg := p.stave.price_glow e q.z q.l
  have rh : Price 0 (p.rep e i h q) := Price.phase _
  unfold Snap.baseScalar
  simpa only [zero_add] using
    ((Price.wave (h.band ⬝ᵥ ch)).mul rh).mul (((fg.mul gg).mul bg).ofK)

theorem page_price (ct cm ch x n) :
    Price (-k.w 500000) (page p ct cm ch x n).base ∧
      Price 0 (page p ct cm ch x n).flare := by
  unfold page
  split
  · split
    · rename_i hf
      constructor
      · exact ((H.scalar_price ..).smul
          (H.thread_price (ticket_fit hf).2.1 (.hard n.lane n.label) _)).mono
          (zero_add _).ge
      · exact price_of_mem (H.api.badge ..).flare
    · exact ⟨Price.zero, Price.zero⟩
  · exact ⟨Price.zero, Price.zero⟩

variable {n : Nib s}

theorem page_read (hn : n.Active) (hf : p.fit n.wing x ct cm q)
    (hl : p.live n.wing n.lane q) (ch) :
    (page p ct cm ch x n).Matches (p.record n.wing n.lane q) ∧
    (page p ct cm ch x n).base =
      p.baseScalar n.wing n.lane n.label ch q • ribbon p n q := by
  have h : p.hardFoot n.wing n.lane x ct cm := ⟨q,hf,hl⟩
  obtain ⟨ht,ht'⟩ := ticket_fit h
  have d := H.pin_deck ⟨ht, ht'.1⟩ ⟨hf, hl.1⟩
  rw [page, ite_eq_left hn, ite_eq_left h]
  constructor
  · obtain ⟨a,b,c,g,f⟩ := (d.lane n.lane).record
    exact ⟨a,b,c,g,f⟩
  · simp only [mark, H.scalar_deck d, ribbon, weave, H.pixel_deck d]

theorem write_at [SpotTheory] (hn : n.Active) (hf : p.fit n.wing x ct cm q)
    (hl : p.live n.wing n.lane q)
    {f : Fog s} {u} (hp : p.Periodic f.trial) (hu : p.Periodic u) (ch d j) :
    write p ct cm f d u n j (ch,x) =
      (mark p p.mill.clip ch n q).write f n d u j := by
  obtain ⟨⟨a,b,c,g,e⟩, h⟩ := H.page_read hn hf hl ch
  exact Glyph.Matches.write_eq ⟨a,b,c,g,e⟩ hp hu (by
    rw [h]
    simp only [mark, ribbon, weave,
      H.pixel_clip (f := .hard _ _) ⟨nib_ne n, nib_takes hn⟩ hl.1])

theorem mark_dark (hl : ¬ p.live n.wing n.lane q) (δ ch f d u j) :
    (mark p δ ch n q).write f n d u j = 0 := by
  have h : (p.wing n.wing).fringe q.a * p.stave.glow n.wing q.z q.l *
      (p.badge n.wing n.lane q).glow = 0 := by
    by_contra he
    obtain ⟨hfg, hb⟩ := mul_ne_zero_iff.mp he
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hfg
    exact hl ⟨(Stave.open_of_glow hg).fringe hf, (H.api.badge ..).glow_ok hb⟩
  simp [Glyph.write, mark, Snap.baseScalar, h]

theorem write_eq [SpotTheory] [Stave.ShadeTheory] (ct cm ch)
    (hn : n.Active) {f : Fog s} {u} (hp : p.Periodic f.trial) (hu : p.Periodic u) (d j x) :
    write p ct cm f d u n j (ch,x) = pickupWrite p ct cm ch n f d u j x := by
  symm
  unfold pickupWrite
  by_cases h : p.hardFoot n.wing n.lane x ct cm
  · obtain ⟨q,hf,hl⟩ := h
    apply H.pickup_pin ⟨hf,hl.1⟩
    intro z a ht
    rw [ite_eq_left rfl]
    exact (H.write_at hn ht.fit ((H.live_pin ht _).mpr ⟨q,hf,hl⟩) hp hu ..).symm
  · rw [show write p ct cm f d u n j (ch,x) = 0 by
      rw [write, blank_out ch h]; simp [Glyph.write, blank]]
    apply H.pickup_zero
    intro e z a ht he
    split
    · subst e; exact H.mark_dark (fun hl => h ⟨_, timed_fit he ht, hl⟩) ..
    · rfl

theorem loom [SpotTheory] [Stave.ShadeTheory] : Loom k p where
  base ct cm ch x n _ := (H.page_price ct cm ch x n).1
  flare ct cm ch x n _ := (H.page_price ct cm ch x n).2
  record ch hn hf hl := (H.page_read hn hf hl ch).1
  inscription ch hn hf hl := (H.page_read hn hf hl ch).2
  pickup ct cm ch _ _ _ hn hp hu := H.write_eq ct cm ch hn hp hu

end Arsenal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Armor
