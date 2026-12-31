module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorRack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorFeedback
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Ultra.InstalledAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

/-!
# Forward operator, lift and rough restoration

Using the three-piece decomposition of L and the band estimate
(Interior.Feedback), here we

1. assemble `Forward`;
2. prove `SmallLift`: lift a small-cap reply from wedge to full,
   with the feedback terms in place;
3. prove rough restoration:
   how much does it cost to put back the feedback on a wave solution?

All three jobs at once; we assume `Rack` (for rough jobs, no condition).
The result is `Front`. See Interior.NominalEnd for further properties
specific to the nominal job (its own restoration mechanism, shifts,
anchor) and installing its Rack.

Main interfaces: Interior.Theory (for
inversion in Interior.Solve), Interior.Bridge (for the parametrices).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open scoped Price Tactic.Generic

open Ep Window

/-! ## Forward properties -/

section
variable [Epoch] {j : Job}

namespace Cabin
variable [Ladder] [Ground] (k : Cabin)
include k
variable {γ : ℋ ℝ} {u v : ℋ j.St}

omit [Ladder] in
lemma additive (r : Rack j) (wt : Weight γ)
    (hu : (zone γ).Cap j.top u) (hv : (zone γ).Cap j.top v) :
    (zone γ).Null (j.L (u+v) - (j.L u + j.L v)) := by
  have p := hu.restrict wedge20S
  have q := hv.restrict wedge20S
  have a := Cabin.core_add hu.h hv.h
  have b := k.share_add p.h q.h
  have c := r.add wt p q
  apply (k.zone_split (hu.add hv)).trans
  refine (((a.add c).sub (k.zone_split hu)).sub (k.zone_split hv)).congr ?_
  evt [b] with b
  rw [b]
  abel

lemma past (r : Rack j) (wt : Weight γ) (hu : (zone γ).Cap j.top u)
    {t : ℋ ℝ} (hz : (zoneT γ t).Null u) : (zoneT γ t).Null (j.L u) :=
  ((k.zone_split hu).through t).of_sub <|
    ((k.core_null (Z55 (w := .past t)) hz).add
      (k.share_null wt (w := .past t) (hz.restrict WZ))).add
      (r.past wt (hu.restrict wedge20S)
        (hz.restrict ((sub_listens.trans wedge20S).through t)))

/-- On a prefix without global control we may not know how to compare shots.
But rough jobs have packet term zero; we can argue entirely on the prefix. -/
lemma agree (wt : Weight γ) (r : j.rough) {t : ℋ ℝ}
    (hu : (zoneT γ t).Cap j.top u) (he : (zoneT γ t).Null (u-v)) :
    (zoneT γ t).Null (j.L u - j.L v) := by
  have B := Z55 (w := .past t) (γ := γ)
  have hv := hu.of_null he
  have a : ((Window.past t).Z γ).Null (j.core u - j.core v) := by
    simpa only [one_smul] using
      k.core_scale B (v := v) (fun y hy => hv.h.uc _ hy 2 le_top)
        (r := 1) (u := u) (by simp only [one_smul]; exact he)
  have b := k.share_congr wt (k.prefixReads (hu.restrict WZ).h)
    (k.prefixReads (hv.restrict WZ).h) (he.restrict WZ)
  refine (((k.split B hu.h).sub (k.split B hv.h)).add (a.add b)).congr ?_
  evt []
  rw [Job.packet_rough r, Job.packet_rough r]
  abel

lemma sharp_piece (r : Rack j) (wt : Weight γ) (h : (zone γ).Cap j.top u) :
    (zone γ).Cap (2*p) (j.L u - j.core u) := by
  obtain ⟨_, hw⟩ := (h.restrict wedge20S).band j.order
  have a := (k.share_band wt (w := .all) hw).cap.add
    (r.band wt hw).1.cap
  refine a.of_null ((k.zone_split h).symm.congr ?_)
  evt []
  abel

end Cabin

/-! ## Modulation via halo estimates

On the halo of t (finite times relative to t), modulation is as good as
scaling by m(t). The core respects this by locality and linearity;
so does the share piece, having only bounded lookback. Thus for both,
modulating input matches modulating output, halo by halo. The comparison
proofs for two different rates are in `core_scale`, `share_scale` in
Interior.Feedback, avoiding global bounds on m(t) itself.

The packet terms, which can involve *longer* lookbacks, aren't part
of this argument: we use their own modulation results.
-/

namespace Window

variable {t : ℋ ℝ} {γ γ' : ℋ ℝ} {m : ℋ (ℝ → ℝ)}

lemma null_halo {u : ℋ j.St} (h : ∀ t : ℋ ℝ, ((halo t).Z γ).Null u) :
    (zone γ).Null u := by
  have center (s : ℋ ℝ) : (halo s).has s := ⟨0, Ev.all (by simp)⟩
  exact {
    h n c x hx := (h (x 0)).h n c x ⟨hx, center _⟩
    F c i hi := (h (mark i)).F c i ⟨hi, center _⟩
    M c i hi := (h (scaleStamp i)).M c i ⟨hi, center _⟩ }

omit [Epoch] in
lemma log_near {s t : ℋ ℝ} (h : (halo t).has s) :
    Ev (|s - t| ≤ 1 * Real.log K.val) := by
  obtain ⟨r, e⟩ := h
  evt [e, K.large (Real.exp r)] with e l
  rw [one_mul]
  exact e.trans ((Real.le_log_iff_exp_le K.pos).mpr l)

lemma halo_eq {x : ℝ} {u : ℋ j.St} (p : Modulator (γ'-γ) m)
    (h : (zone γ).Cap x u) :
    ((halo t).Z γ').Null (modState m u - m t • u) := by
  have n := p.near t 1
  have cell (a) : Table.Cell ((halo t).Z (γ'-γ)) a (m - fun _ => m t) := by
    constructor
    · exact n.band.restrict (fun _ hy => ⟨⟨trivial, log_near hy.2⟩, .refl⟩)
    · intro i hi
      exact n.bd a (X.cons (mark i) 0) ⟨trivial, log_near hi.2⟩
    · intro i hi
      obtain ⟨r, e⟩ := hi.2
      refine n.bd a (X.cons (mark i) 0) ⟨trivial, log_near ⟨r+Δ, ?_⟩⟩
      evt [e] with e
      change |mark i - t| ≤ _
      price only [e, (stamp i).1, (stamp i).2]
  have h' := h.restrict (Z_sub (w := halo t))
  apply (Table.null_of_cell cell h').congr
  exact Ev.all (Table.sub_mod ..)

end Window

lemma Cabin.modulate [Ladder] [Ground] (k : Cabin) (r : Rack j)
    {γ γ' : ℋ ℝ} (wt : Weight γ) (wt' : Weight γ')
    {m : ℋ (ℝ → ℝ)} (p : Modulator (γ'-γ) m)
    {u : ℋ j.St} (h : (zone γ).Cap j.top u) :
    (zone γ').Null (j.L (modState m u) - modState m (j.L u)) := by
  have hv : (zone γ').Cap j.top (modState m u) := Table.cap p h
  obtain ⟨_, b⟩ := h.band j.order
  have lo : 2*Ep.p ≤ j.top := by price only [j.two_le_top]
  have l : (zone γ).Cap j.top (j.core u) :=
    (k.core_band (Z55 (w := .all)) lo b).cap
  have e : (zone γ).Cap (2*Ep.p) (j.share u) :=
    (k.share_band wt (w := .all) (b.restrict wedge20S)).cap
  have a : (zone γ').Null (j.core (modState m u) - modState m (j.core u)) := by
    apply null_halo
    intro t
    have reg (y : ℋ (X 4)) (hy : ((halo t).Z γ').bulk.has y) : Ev (CAt 2 u.h y) :=
      h.h.uc _ hy.1 2 le_top
    exact (k.core_scale Z55 reg (halo_eq p h)).trans (halo_eq p l).symm
  have s : (zone γ').Null (j.share (modState m u) - modState m (j.share u)) := by
    apply null_halo
    intro t
    exact (k.share_scale wt'
      (k.global (hv.restrict wedge20S).h)
      (k.global (h.restrict wedge20S).h)
      ((halo_eq p h).restrict WZ)).trans (halo_eq p e).symm
  have c := r.modulate wt wt' p (h.restrict wedge20S)
  have d : (zone γ').Null (modState m (j.L u - (j.core u + j.share u + j.packet u))) :=
    Table.null p (k.zone_split h)
  refine (((k.zone_split hv).sub d).add ((a.add s).add c)).congr ?_
  evt []
  rw [Table.mod_sub, Table.mod_add, Table.mod_add]
  abel

end

/-! ## Cavity lift and rough refund -/

namespace Cabin

variable [Epoch] {j : Job} [Ground] [Ladder] (k : Cabin)
include k

variable {γ : ℋ ℝ}

/-- Lift of a small-cap reply u (with debt) on the wedge.

Move share u and packet u into the input on the full cylinder.
This works because

* wedge control of u suffices for full control of those terms;
* they are undisturbed in powers by lifting u;
* their *acceleration* costs little.

Do the cavity lift with debt for the local wave (found in core).
Put back feedback; the streams (and so stream error) need no lift. -/
lemma lift (r : Rack j) (wt : Weight γ) (lift : Lifts j γ) : SmallLift j γ := by
  intro a x c e lo hi le f u hf sf debt
  have top : x ≤ j.top := hi.trans j.eps_le_top
  have wide := debt.band.widen top

  -- Remove nonlocal terms, prescribed on all of full already.
  let g : ℋ j.St := f - (j.share u + j.packet u)
  have ew : (wedS 20 γ).Band j.order x e (g - j.core u) := by
    have n := k.split (W55 (w := .all)) wide.h.cap
    apply (debt.err.add n.band).congr
    evt []
    unfold g
    abel
  have b := k.share_band wt (w := .all) wide
  have p := (r.band wt wide).2
  have hc : c ≤ c + 2*fine := by price
  have hw : 2*Ep.p ≤ x := by price only [lo]
  have bg : (full 20 γ).Band j.order x (c+2*fine) g.h :=
    (hf.h.grow hc).sub ((b.h.add p).widen hw)
  have sg : a.Ok γ g :=
    fun h => (sf h).sub <|
      (k.share_null wt (w := .past _) (debt.start h)).add <|
        r.past wt wide.cap ((debt.start h).restrict (sub_listens.through _))

  -- Lift.
  obtain ⟨y, by', sy, ny, ey⟩ := lift_tail lift wt lo (by price only [hi]) (le.trans hc)
    (debt.band.h.grow hc) bg ew.h (fun h => (debt.start h).h)
    (fun h => (k.coeff j).op_null (W55 (w := .past _)) (debt.start h).h) sg.h
  let v : ℋ j.St := plug u y
  have nv : (wedS 20 γ).Null (v-u) :=
    ⟨ny, View.Tiny.zero.congr (Ev.all (sub_self _).symm),
      View.Tiny.zero.congr (Ev.all (sub_self _).symm)⟩
  have bv : (zone γ).Band j.order (x+Ep.p/100) (c+5*fine) v := by
    have c' := debt.band.grow (show c ≤ c+5*fine by price)
    have fee := Tariff.fine_lift (show x ≤ eps0 + χ by price only [hi])
    exact ⟨by'.grow (by price only [fee]), c'.F, c'.M⟩
  have bvw := wide.cap.of_null nv.symm
  have ev : (zone γ).Band j.order (x+Ep.p/100) e (g - j.core v) := by
    -- Streams unchanged; spelling this out avoids costly defeq on local waves.
    have f : (streamV γ).Bd e (g.F - 0) := ew.F
    have m : (streamV γ).Bd e (g.M - 0) := ew.M
    exact ⟨ey.widen (by price), f, m⟩

  -- Restore.
  refine ⟨v, nv, bv, ev.of_null ?_, fun h => ⟨sy h, (debt.start h).F, (debt.start h).M⟩⟩
  have ps := r.congr wt bvw wide.cap (nv.restrict sub_listens)
  have ss := k.share_congr wt (w := .all)
    (k.global bvw.h) (k.global wide.cap.h) nv
  apply ((k.zone_split bv.cap).add (ss.add ps)).congr
  evt []
  unfold g
  abel

/-- Rough restoration: taking scale input zero, we have just a slow correction
(good coefficients on its support) with delay gain. Putting back the actual
scale feed costs little by `feed_toll` (small scale functional).
So the restoration is slow plus small debt. -/
lemma refund (wt : Weight γ) (rough : j.rough) : RoughRefund j γ := by
  intro a c u hu su
  have hw := hu.restrict wedge20S
  have b := k.feed_zero wt (Window.refl (w := .all))
    (hw.h.low.lower (order_range j).1)
  let g : ℋ j.Field := -j.feed u.h 0
  have l : a.Late (full 20 γ) g := by
    intro p
    obtain ⟨q, pos, big, e⟩ := lag a.time
    refine ⟨q, pos, big, ?_⟩
    have z := (su p).restrict (WZ (w := .past _))
    exact ((View.null_iff_band j.order slowCut).mpr fun c =>
      (k.feed_zero wt e (z.h 2 (c-3*fine))).grow (by price)).neg
  refine ⟨g, b.neg.grow (by price), l, ?_, ?_⟩
  · have f := (k.feed_toll wt hw.h.cap hw.h.bd).neg.widen
      (show 2*p ≤ eps0 by price)
    refine ((SView.Band.field f).sub (k.zone_split hu.cap).band).congr ?_
    evt []
    rw [Job.packet_rough rough, add_zero]
    change _ - (_ - (j.core u + j.share u)) = _
    rw [sub_sub_eq_add_sub]
    apply congrArg (· - j.L u)
    rw [Job.share, ite_eq_left rough, Job.core]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change -(_ - _) + (j.op u.h + _) = j.op u.h - -j.feed u.h 0
      abel
    · change 0 + (0 + u.F) = u.F
      simp
    · change 0 + (0 + u.M) = u.M
      simp
  · intro p
    have h := (k.coeff j).op_null (Z55 (w := .past _)) (su p).h
    have z : (zoneT γ a.time).Null (plug u (j.op u.h - g)) :=
      ⟨h.sub (l.onTime p), (su p).F, (su p).M⟩
    exact z.sub (k.past (Rack.rough rough) wt hu.cap (su p))

end Cabin

/-! ## Packaging -/

/-- Cap sharpening by the high-frequency theory.
Indeed it suffices for L u just to have the sharp cap:
then so does core u since the other terms already have lower cap. -/
private lemma sharpen [Epoch] [Ladder] {j : Job} (p : Ultra.Preserves eps0 j.op)
    {d : SView} (z : Ultra.Prefix d.bulk) {x : ℝ} (lo : eps0 ≤ x) {u : ℋ j.St}
    (hu : d.Cap j.top u) (hl : d.Cap x (j.L u)) (h : d.Cap (2*Ep.p) (j.L u - j.core u)) :
    d.Cap x u := by
  have c := hl.sub (h.mono (by price only [lo] : 2*Ep.p ≤ x))
  simp only [sub_sub_cancel] at c
  obtain ⟨a, b⟩ := p z lo hu.h c.h
  obtain ⟨k, h⟩ := hu
  exact ⟨max a k, b.grow (le_max_left ..), (h.grow (le_max_right ..)).F,
    (h.grow (le_max_right ..)).M⟩

/-- Forward facts needed in both parametrices and inversion. -/
public structure Front [Epoch] (j : Job) (γ : ℋ ℝ) : Prop extends Forward j γ where
  coeff : CoeffBand j
  small : SmallLift j γ
  refund : j.rough → RoughRefund j γ

public theorem front : Usually (∀ j, Rack j → ∀ γ, Weight γ → Lifts j γ → Front j γ) := by
  generic e =>
    have : Ground := ⟨demand% Ep.wedges⟩
    have := demand% ladder
    have k := demand% cabin
    intro j r γ w l
    have p : Ultra.Preserves eps0 j.op := (demand% Ultra.preserves) j.shape
    have z := Ultra.prefix_work.growth w.nonneg
    exact {
      band := fun lo => k.band r w (by price only [lo])
      add := k.additive r w
      modulate := fun w' p h => k.modulate r w w' p h
      past := fun h e => k.past r w h e
      sharp := fun lo hu hl => sharpen p z lo hu hl (k.sharp_piece r w hu)
      sharp_past := fun lo hu hl =>
        sharpen p (z.through _) lo (hu.through _) hl ((k.sharp_piece r w hu).through _)
      agree := fun b => k.agree w b
      coeff := k.coeff j
      small := k.lift r w l
      refund := k.refund w }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
