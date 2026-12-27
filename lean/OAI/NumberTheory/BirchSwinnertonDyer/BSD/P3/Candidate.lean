module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Light
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Tick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Promise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Atom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Chime
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Along
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Bank

/-!
Absolute calibration on calculated rewrite slots: support, shift and agreement.
-/

@[expose] public noncomputable section

/-! ## Unary support -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Refinement

open Timepiece.Escapement Prism _root_.CategoryTheory CategoryTheory Limits P2 SharedCat FM Common.Hodge MeasureTheory
  BSDSpec.Timepiece.Comb Cast Category

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
local notation "A" => M.drama n
lemma beam_admits {K : Type} (charts : K → Fob p) (x : Axis z) (u : Wet R p) (a) (k j) :
    ((A).grid charts).Admits {x} ((M.beam n x u a).entry k j) := by
  intro s hs
  obtain ⟨y,hy,ne⟩ := hs.exists_notMem_finite (Set.finite_singleton x)
  refine ⟨{y}, by simpa using hy, ?_⟩
  rw [hull,Subring.mem_sInf]
  intro T h
  apply h.1
  change _ ∈ (A).support _
  erw [@Finset.coe_union _ (fun a b => Classical.propDecidable (a=b)), Finset.coe_singleton, Finset.coe_singleton, Set.singleton_union]
  exact M.beam_support n (fun e => ne e.symm) u a k j

lemma depth_iff {K : Type} (charts : K → Fob p) (i : ((A).grid charts).Chart) (x t) :
    (((A).grid charts).line i).geo.Depth x t ↔
      Deep ((A).production (blockAt i.1) (fun _ => (charts i.2).wet R)) x (t / (charts i.2).kappa R) := by
  rw [Geometry.depth_iff, ← Grid.highLine_eq, Grid.highLine, Deep]
  constructor
  · intro h k
    exact (LM.act_diagonal ..).symm.trans (congrArg (fun v => v k) h)
  · intro h; ext k; exact (LM.act_diagonal ..).trans (h k)

end BSD.P3.Refinement

/-! ## Two-axis compatibility -/

namespace BSD.P3.Timepiece.Escapement.Ramp.Carrier

open BSD.P3.Radial BSDSpec.Timepiece.Comb Filter BSD.SharedCat FM _root_.CategoryTheory CategoryTheory

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C] {W : C}
  {G : Grid (End W)} {P : G.Pair} {V : WSys C} (c : Carrier P V)

lemma crop_finsum (R : Quad) (u) : c.crop R u = ∑ᶠ m, ap (c.send R m) (u m) := by
  rw [crop_def, finsum_eq_sum_of_support_subset]
  intro m hm
  by_contra n
  apply hm
  change ap (c.send R m) _ = _
  rw [← c.crop_single,c.crop_def]
  refine Finset.sum_eq_zero (fun j hj => ?_)
  rw [Series.single_apply, ite_eq_right (fun (e : j = m) => n (e ▸ hj)),map_zero]

variable {I : V.Ink} {r : ℝ} (hi : c.Regular I r) {u : Series Bool W}
include hi

lemma kernel_every :
    u ∈ c.kernel I ↔ ∀ᶠ R in Quad.huge, c.crop R u ∈ I R := by
  constructor
  · intro h
    filter_upwards [eventually_ortho P u] with R hR
    exact (c.kernel_iff hi).mp h R hR
  · intro h
    rw [c.mem_kernel_iff hi false 0]
    exact c.write_zero_of hi false 0 fun t => ((Quad.eventually_tria t).and
      ((eventually_ortho P u).and h)).exists

lemma write_commute (M : LM Bool (End W)) (j b)
    (lev : P.geo.Level M (ax j)) (keep : ∀ x ∈ c.kernel I, M.act x ∈ c.kernel I) :
    Commute M (c.write I r j b) := by
  apply LM.act_ext
  intro x
  rw [LM.act_mul,LM.act_mul]
  symm
  refine c.write_eq hi ?_ ?_
  · have v := c.write_band hi j b x
    simpa only [InStrip, ax_apply] using lev.slab (by simpa only [InStrip, ax_apply] using v)
  · rw [← map_sub]
    exact keep _ (c.write_sub hi j b x)

-- As in `Twist.arm_level`.
lemma write_side (M : LM Unit (End W)) {i j : Bool} (ne : i ≠ j) (b)
    (sup : ∀ k j, G.Admits {P.axis i} (M.entry k j))
    (keep : ∀ x ∈ c.kernel I, (onAxes (side i) M).act x ∈ c.kernel I) :
    Commute (onAxes (side i) M) (c.write I r j b) := by
  have hd : Disjoint ({P.axis i} : Finset G.Axis) {P.axis j} := by simpa
  refine c.write_commute hi _ _ _ (P.level_onAxes_of_commute _
    (by rintro ⟨_, h⟩; exact ne h) ?_) keep
  exact fun _ _ _ _ => Grid.bank_commute hd (sup _ _) (G.reg_le_bank _ (P.track_mem ..))

end BSD.P3.Timepiece.Escapement.Ramp.Carrier

namespace BSD.P3.Refinement

open Timepiece.Escapement Prism _root_.CategoryTheory CategoryTheory Limits P2 SharedCat FM Common.Hodge MeasureTheory
  BSDSpec.Timepiece.Comb Cast Category

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p) (n : ℕ)
local notation "S" => SimpleFunc (Phase p) (WInt p n)
local notation "A" => M.drama n
local notation "E" => End (W R p n)

open Filter Ramp

variable {K : Type} (charts : K → Fob p) (e : Bool ↪ Axis z) (k : Bool → K)

local notation "cv" => (Drama.carrier A charts e k)
local notation "F" => (charts ∘ k)
local notation "B" => (AxBlock.of e)
local notation "st" => (Drama.stage A e F)

lemma beam_crop (i) (a) (x) :
    ∀ᶠ Q in Quad.huge, (cv).crop Q ((onAxes (side i) (M.beam n (e i) ((F i).wet R) a)).act x) =
      ap (M.ψSimple n B (pairState_live R F Q i) a).coeHom ((cv).crop Q x) := by
  obtain ⟨v,h⟩ := x.orthant
  filter_upwards [Quad.eventually_lo_le (fun i => (v i : ℝ) * (F i).kappa R)] with Q lo
  have low : Low (panel R F Q) v := fun j => (div_le_iff₀ ((F j).kappa_pos R)).mpr (lo j)
  rw [(cv).crop_finsum,(cv).crop_finsum]
  have p := M.rays_crop n B (paints R F) i a h low
  rw [M.rays_axis] at p
  exact p

lemma beam_kernel {I : (st).Ink} {m : ℕ → Prof p} {w r}
    (he : ∀ Q, I Q = (A).ice B false true (F false) (F true) m (pairState R F Q))
    (hm : Tight m w) (hi : (cv).Regular I r)
    (i) (a) (x) (hx : x ∈ (cv).kernel I) :
    (onAxes (side i) (M.beam n (e i) ((F i).wet R) a)).act x ∈ (cv).kernel I := by
  rw [(cv).kernel_every hi] at *
  filter_upwards [hx, M.beam_crop n charts e k i a x] with Q h g
  rw [he] at h ⊢
  have s := M.ψSimple_ice B (by decide : false ≠ true) n (k:=i) a (pairState_live R F Q)
    _ _ (pairState_depth ..) (pairState_depth ..) hm
  exact FM.mem_of_le s ((mem_push ..).mpr ⟨_, h, g.symm⟩)

lemma beam_horizontal {I : (st).Ink} {r} (hi : (cv).Regular I r) (a b : S)
    (cross : ∀ Q, imageSubobject
        (M.ψSimple n B (pairState_live R F Q true) b -
          M.ψSimple n B (pairState_live R F Q false) a : End _) ≤ I Q)
    (j t) :
    (cv).write I r j t *
        onAxes (side false) (M.beam n (e false) ((F false).wet R) a) =
      (cv).write I r j t *
        onAxes (side true) (M.beam n (e true) ((F true).wet R) b) := by
  apply LM.act_ext
  intro x
  rw [LM.act_mul, LM.act_mul, eq_comm, ← sub_eq_zero, ← map_sub,
    ← (cv).mem_kernel_iff hi, (cv).kernel_every hi]
  filter_upwards [M.beam_crop n charts e k false a x,
    M.beam_crop n charts e k true b x] with Q f g
  rw [map_sub, f, g]
  exact FM.mem_of_le (cross Q) ((mem_imageSubobject ..).mpr ⟨_,FM.ap_sub ..⟩)

end BSD.P3.Refinement

/-! ## The measured candidate -/

namespace BSD.P3.Refinement

open Timepiece Timepiece.Escapement Prism _root_.CategoryTheory CategoryTheory Limits P2 SharedCat FM Common.Hodge MeasureTheory
  BSDSpec.Timepiece.Comb Ramp Hub Cyc

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)

section
variable (n : ℕ) {K : Type} (charts : K → Fob p) (e : Bool ↪ Axis z) (k : Bool → K)
local notation "A" => M.drama n

lemma beam_slot {m w} (hm : Tight m w) {i j : Bool} (ne : i ≠ j) (a) (t) :
    Commute (onAxes (side i) (M.beam n (e i) ((charts (k i)).wet R) a))
      (((A).slot charts e k m w hm).write j t) :=
  ((A).carrier charts e k).write_side ((A).ink_regular charts e k hm) _ ne t
    (M.beam_admits n charts _ _ _)
    (M.beam_kernel n charts e k (fun _ => rfl) hm ((A).ink_regular charts e k hm) i a)

end

local notation "fobs" => Carousel.fob (Carousel.classic p)
local notation "G" => Drama.grid (M.drama 1) fobs
local notation "T" => Drama.tick (M.drama 1) (Carousel.classic p)

def pitch (i : (G).Chart) : TiltInt p →+* LM Unit (End (W R p 1)) :=
  M.beamOne i.1 i.2

lemma pitch_turn (i : (G).Chart) (g : WeilGroup p) (a : TiltInt p) :
    M.pitch ((T).turn i g) a = M.pitch i (g.hatTilt a) :=
  M.beamOne_turn i.1 i.2 g a

theorem promising : (T).Promising M.pitch where
  support i a := M.beam_admits 1 fobs i.1 _ _
  preserve P m g a u := by
    rw [pitch_turn]
    exact M.beam_slot 1 fobs P.axis P.kind (Glaze.tight m)
      (by decide : false ≠ true) _ u
  strong i a b ha x t := by
    rw [M.depth_iff, M.depth_iff, pitch, ← M.beamW_teich]
    exact M.beamW_sharp 1 i.1 i.2 ha x t
  chart := M.pitch_turn
  horizontal P H a ha := by
    obtain ⟨C,rfl,-⟩ := exists_chartLevel H
    let L : (enamel p).Level := chartLevel C
    let m : Glaze p := Fur.coupon L ((enamel p).h L)
    have eq : spin C 1 0 = m.pack := by
      rw [spin_one]
      apply congrArg snow
      ext j
      rw [BSpot_apply,zpow_zero,mul_one]
      exact (Fur.coupon_prim L j).symm
    refine M.beam_horizontal 1 fobs P.axis P.kind
      ((M.drama 1).ink_regular fobs P.axis P.kind m.tight)
      (payloadOne (P.kind false) a) (payloadOne (P.kind true) a) (fun Q => ?_) false 0
    have h := M.layer_le_ice (AxBlock.of P.axis) (by decide : false ≠ true)
      (P.kind false) (P.kind true) C 1 0 (pairState_live R (fobs ∘ P.kind) Q)
      ((stage_chartLevel C a).mp ha)
    rw [eq,zpow_zero, Subgroup.coe_one,map_one,one_smul] at h
    exact h

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
