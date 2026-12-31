module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysLoadStock

/-!
# Width calculus in a junction wake

Closure tools for `Chamber.Rind`: the rules for `Armor` will proceed
atom by atom through such tools (ADS jbelt, dstations).

* `Stamp`: width test on a stripped profile in an observer box.
* Passage from a boarding-pass term (ledger of the inherited wind)
  to width tests (`rind_becalm`, `legacy_rind`), and from width
  tests to exit widths (`rind_line`).
* A little API for stable tests (`Test`) shows that single-channel
  width tests can be run through linear hulls. In particular,
  `test_rind` and `plank_stable`. The point here is to strip
  the carrier in the test itself.
* Changes on tape: split the test on inherited channel and pure
  difference (`armor_shoot`, `copper_shoot`).
* Angular support aperture ticket (`sash`), for changes that stay
  localized to a window along a hard glider.

Throughout, no specific bounds on the profile need to be input to
the width or sector tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

-- Throughout this internal implementation, work with a common set
-- of hypotheses or theories even when a lemma uses just a few.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc D
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

/-- A test of width and activity in an observer's box. This will
be applied at chart points to profiles read out in that chart
and stripped of their carrier (`bast`). -/
structure Stamp (s : Stage) (l : ℝ) (q : K4) (r : ℝ) (P : Prop) (f : SkyField) : Prop where
  active (a) : f (a,q) ≠ 0 → P
  thin : Thin s l (fun a => f (a,q))
  hol (a) : Hol f (gateBox s r a q)

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}
variable {b : Book} {v : Speed b} {l : ℝ} {m n : Ink b.Wave}
variable (A : c.Stock s d G v l)
variable {q y : K4} {r : ℝ} {f g : SkyField}

theorem rind_self : q ∈ rindBox s r q := fun _ => mem_disc_self

theorem rind_anti {r' : ℝ} (h : r ≤ r') : rindBox s r' q ⊆ rindBox s r q := by
  apply box_anti
  intro i
  fin_cases i
  · exact le_refl s.rindTurn
  · exact le_refl s.rindTurn
  · exact h
  · exact le_refl s.bandN

namespace Stamp
variable {P P' : Prop} (hf : Stamp s l q r P f)
include hf

theorem congr (e : ∀ a x, x ∈ rindBox s r q → f (a,x) = g (a,x)) :
    Stamp s l q r P g where
  active a := by rw [← e a q rind_self]; exact hf.active _
  thin := thin_congr hf.thin (fun a => e _ _ rind_self)
  hol a := (hf.hol a).congr (fun _ hz => e _ _ hz.2)

theorem weaken (h : P → P') : Stamp s l q r P' f :=
  ⟨fun a hn => h (hf.active a hn), hf.thin,hf.hol⟩

theorem mono {r' : ℝ} (h : r ≤ r') : Stamp s l q r' P f :=
  ⟨hf.active,hf.thin,fun a => (hf.hol a).mono (Set.prod_mono Set.Subset.rfl (rind_anti h))⟩

/-- Transport across a map of observer boxes; spectator coordinates
stay as they are. -/
theorem comp {r' : ℝ} {w : K4 → K4}
    (hw : Hol w (rindBox s r' y)) (e : w y = q)
    (hm : Set.MapsTo w (rindBox s r' y) (rindBox s r q)) :
    Stamp s l y r' P (fun z => f (z.1,w z.2)) := by
  subst q
  exact ⟨hf.active,hf.thin,
    fun a => (hf.hol a).comp (.pair (.fst .id) (hw.comp (.snd .id) (fun _ hz => hz.2)))
      (fun _ hz => ⟨hz.1,hm hz.2⟩)⟩

end Stamp

namespace Stock
variable [FaintTheory] {P P' P'' : Prop}
include A

theorem stamp_const (h : P) (z : KC) :
    Stamp s l q r P (fun _ => z) :=
  ⟨fun _ _ => h,A.thin_const _,fun _ => .const _⟩

theorem stamp_zero : Stamp s l q r P (fun _ => 0) :=
  ⟨fun _ h => (h rfl).elim,A.thin_const _,fun _ => .const _⟩

theorem stamp_vanish (h : ∀ a x, x ∈ rindBox s r q → f (a,x) = 0) :
    Stamp s l q r P f :=
  A.stamp_zero.congr (fun a x hx => (h a x hx).symm)

theorem stamp_add (hf : Stamp s l q r P f) (hg : Stamp s l q r P g) :
    Stamp s l q r P (fun z => f z + g z) := by
  refine ⟨fun a h => ?_,A.thin_add hf.thin hg.thin,fun a => (hf.hol a).add (hg.hol a)⟩
  by_cases e : f (a,q) = 0
  · rw [e,zero_add] at h
    exact hg.active a h
  · exact hf.active a e

theorem stamp_mul (hf : Stamp s l q r P f) (hg : Stamp s l q r P' g)
    (ok : P → P' → P'') :
    Stamp s l q r P'' (fun z => f z * g z) :=
  ⟨fun a h => ok (hf.active a (left_ne_zero_of_mul h)) (hg.active a (right_ne_zero_of_mul h)),
    A.thin_mul hf.thin hg.thin,fun a => (hf.hol a).mul (hg.hol a)⟩

theorem stamp_star (hf : Stamp s l q r P f) :
    Stamp s l q r P (fun z => conj (f z)) :=
  ⟨fun a h => hf.active a (by simpa using h), A.thin_star hf.thin,fun a => hol_star (hf.hol a)⟩

theorem stamp_scale {u : K4 → KC} (hu : Hol u (rindBox s r q))
    (hf : Stamp s l q r P f) :
    Stamp s l q r P (fun z => u z.2 * f z) :=
  A.stamp_mul
    (show Stamp _ _ _ _ True (fun z => u z.2) from
      ⟨fun _ _ => trivial, A.thin_const (u q), fun _ =>
        hu.comp (.snd .id) (fun _ hz => hz.2)⟩) hf (fun _ h => h)

end Stock

/-! ## Rind via stamps -/

abbrev Lip (c : Chamber) (s : Stage) (b : Book) (r : ℝ) (q : K4) :=
  c.Brink s (b.sites s) r q

abbrev Press (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (l : ℝ) (m : Ink b.Wave)
    (q : K4) (r : ℝ) (f : SkyField) :=
  Stamp s l q r (c.LiveAt s b m (q 2)) (c.bast s v m f)

theorem Rind.stamp (hf : c.Rind s v l m f) (h : c.Lip s b r q) :
    c.Press s v l m q r f :=
  ⟨fun _ hn => hf.active h.wake (right_ne_zero_of_mul hn),
    hf.beats h.wake,fun a => hf.hol a h.wake h.husk⟩

namespace Stock
variable [BarkTheory]
include A

theorem rind (h : ∀ q r, c.Lip s b r q → c.Press s v l m q r f) :
    c.Rind s v l m f where
  active w hn := (h _ _ ⟨w,A.full_husk w⟩).active _ (mul_ne_zero (KC.phase_ne_zero _) hn)
  beats w := (h _ _ ⟨w,A.full_husk w⟩).thin
  hol a _ _ w hs := (h _ _ ⟨w,hs⟩).hol a

theorem rind_cap (h : ∀ q r, c.Lip s b r q → r ≤ rimCap s → c.Press s v l m q r f) :
    c.Rind s v l m f :=
  A.rind fun _ _ w => (h _ _ (w.cap A.toQuay) (min_le_right ..)).mono (min_le_left ..)

theorem rind_congr (hf : c.Rind s v l m f)
    (e : ∀ a q, c.Wake s (c.ann.x (q 2)) → f (a,c.ann.chart q) = g (a,c.ann.chart q)) :
    c.Rind s v l m g := by
  refine A.rind fun _ _ w => (hf.stamp w).congr fun a z hz => ?_
  rw [bast,bast,e a z (w.move A.toQuay hz).wake]

variable [FaintTheory]

theorem press_empty (h : ∀ a x, x ∈ rindBox s r q → f (a,c.ann.chart x) = 0) :
    c.Press s v l m q r f :=
  A.stamp_vanish (fun a x hx => by rw [bast,h a x hx,mul_zero])

theorem rind_zero : c.Rind s v l m 0 :=
  A.rind fun _ _ _ => A.press_empty (fun _ _ _ => rfl)

theorem rind_add (hf : c.Rind s v l m f) (hg : c.Rind s v l m g) :
    c.Rind s v l m (f+g) :=
  A.rind fun _ _ w => (A.stamp_add (hf.stamp w) (hg.stamp w)).congr
    (fun _ _ _ => (mul_add ..).symm)

end Stock

/-! ## Blank index and stars -/

def reading (c : Chamber) (f : SkyField) (z : Sky × K4) :=
  f (z.1, c.ann.chart z.2)

theorem bast_nil (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (f) :
    c.bast s v 0 f = c.reading f := by
  funext z
  simp only [bast,foil_nil,neg_zero,KC.phase_zero,one_mul,reading]

theorem bast_star (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave)
    (f : SkyField) :
    c.bast s v m.flip (fun z => conj (f z)) = fun z => conj (c.bast s v m f z) := by
  funext z
  simp only [bast,foil_flip,map_mul,KC.conj_phase]

namespace Stock
variable [BookTheory] [FaintTheory] [BarkTheory]
include A

theorem rind_nil
    (h : ∀ q r, c.Lip s b r q → Stamp s l q r True (c.reading f)) :
    c.Rind s v l 0 f := by
  refine A.rind fun _ _ w => ?_
  rw [Press,bast_nil]
  exact (h _ _ w).weaken fun _ => A.ready_nil

theorem rind_star (hf : c.Rind s v l m f) :
    c.Rind s v l m.flip (fun z => conj (f z)) := by
  refine A.rind fun _ _ w => ?_
  rw [Press,bast_star]
  exact (A.stamp_star (hf.stamp w)).weaken A.ready_flip

end Stock

/-! ## Products -/

theorem bast_mul (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (m n : Ink b.Wave)
    (f g : SkyField) :
    c.bast s v (m+n) (f*g) = fun z =>
      KC.phase (kink s b m n * s.bough (z.2 3)) * (c.bast s v m f z * c.bast s v n g z) := by
  funext z
  dsimp only [bast, Pi.mul_apply]
  rw [mul_mul_mul_comm (KC.phase _) _ (KC.phase _), ← KC.phase_add,
    ← mul_assoc _ (KC.phase _), ← KC.phase_add]
  rw [← foil_mul c s v m n z.1 z.2, ← neg_add, sub_add_eq_add_sub, add_neg_cancel, zero_sub]

section
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]

namespace Stock
include A

theorem rind_mul (hc : (m+n).card ≤ s.shelves)
    (hf : c.Rind s v l m f) (hg : c.Rind s v l n g) :
    c.Rind s v l (m+n) (f*g) := by
  by_cases hp : Price (-s.bandN) (kink s b m n)
  · refine A.rind fun q _ w => ?_
    rw [Press,bast_mul]
    exact A.stamp_scale
      ((A.kink_phase hp (q 3)).comp (.apply .id 3) (fun _ hz => hz 3))
      (A.stamp_mul (hf.stamp w) (hg.stamp w) (fun x y => (A.ready_mul hc x y).1))
  · refine A.rind_congr A.rind_zero (fun a q w => Eq.symm (of_not_not (fun hn => ?_)))
    exact hp (A.ready_mul hc (hf.active w (left_ne_zero_of_mul hn))
      (hg.active w (right_ne_zero_of_mul hn))).2

/-! ## Cartesian shifts -/

theorem rind_shift (hc : m.card ≤ s.armCap) (hf : c.Rind s v l m f)
    {t : K4} (ht : High (s.fy 20) t) :
    c.Rind s v l m (fun z => f (z.1,z.2 + t)) := by
  refine A.rind_cap fun q r w cap => ?_
  have hq := w.mem_Q A.toQuay
  have qt := close_box cap (A.tugged hq ht).2
  have w' := w.move A.toQuay qt
  have mem {z} (hz : z ∈ rindBox s r q) : z ∈ c.Q s :=
    (w.move A.toQuay hz).mem_Q A.toQuay
  have hm : Set.MapsTo (c.tug t) (rindBox s r q) (rindBox s r (c.tug t q)) := by
    intro z hz
    rw [rindBox,box_eq qt,← box_eq hz]
    exact close_box cap (A.tugged (mem hz) ht).2
  by_cases hs : b.Sector s m
  case neg =>
    refine A.press_empty fun a z hz => ?_
    rw [← (A.tugged (mem hz) ht).1]
    exact of_not_not fun hn => hs (hf.active (w'.move A.toQuay (hm hz)).wake hn).1
  have delta : Stamp s l q r True (fun z =>
      KC.phase (c.foil s v m z.1 (c.tug t z.2) - c.foil s v m z.1 z.2)) :=
    ⟨fun _ _ => trivial,
     A.thin_delta hq (w'.mem_Q A.toQuay)
       (((mem_disc.mp (A.tugged hq ht).2).apply 0).price.mono (by xpay s.weight_pos [])) m,
     fun _ => ((A.bud hs hc).tug_phase hq ht).mono w.veranda⟩
  have pull := (hf.stamp w').comp ((A.tug_hol hq ht).mono w.coarse) rfl hm
  refine (A.stamp_mul delta pull (fun _ => (A.live_move hc w qt).mpr)).congr
    (fun a z hz => ?_)
  dsimp only [bast]
  rw [← mul_assoc,← KC.phase_add,sub_add_eq_add_sub,add_neg_cancel,zero_sub,
    (A.tugged (mem hz) ht).1]

end Stock

/-! ## Undoing the carrier

Ordinary widths when the carrier allows, and exact axial frequency. -/

theorem unbast (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (m : Ink b.Wave)
    (f : SkyField) (a q) :
    f (a,c.ann.chart q) =
      KC.phase (c.foil s v m a q) * c.bast s v m f (a,q) := by
  dsimp only [bast]
  rw [← mul_assoc, ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul]

theorem Rind.spin (h : c.Rind s v l m f)
    (w : c.Wake s (c.ann.x (q 2))) (a : Sky) {z : Sky} (hz : z 0 = 0) :
    f (a+z,c.ann.chart q) =
      KC.phase ((b.charge m.word).2 * z 1) * f (a,c.ann.chart q) := by
  have e : c.bast s v m f (a+z,q) = c.bast s v m f (a,q) :=
    thin_at (f := fun a => c.bast s v m f (a,q)) (h.beats w)
      (by rw [Pi.add_apply,hz,add_zero])
  rw [unbast c s v m f (a+z),unbast c s v m f a,e,← mul_assoc,← KC.phase_add]
  simp only [foil_eq,Pi.add_apply,hz,add_zero,mul_add]
  rw [← add_assoc _ _ (_ * z 1),add_right_comm _ (_ * z 1),add_comm (_ * z 1)]

namespace Stock
include A
variable {a : Sky}

theorem rind_hol (hc : m.card ≤ s.armCap) (hf : c.Rind s v l m f)
    (w : c.Lip s b r q) {V : Set (Sky × K4)} (hv : V ⊆ gateBox s r a q)
    (ph : c.LiveAt s b m (q 2) → Hol (fun z => KC.phase (c.foil s v m z.1 z.2)) V) :
    Hol (c.reading f) V := by
  by_cases ha : c.LiveAt s b m (q 2)
  · exact ((ph ha).mul (((hf.stamp w).hol a).mono hv)).congr
      (fun _ _ => (unbast c s v m f ..).symm)
  · refine (Hol.const 0).congr (fun z hz => Eq.symm (of_not_not (fun hn => ?_)))
    exact ha ((A.live_move hc w (hv hz).2).mpr
      (hf.active (w.move A.toQuay (hv hz).2).wake hn))

/-- A rough width at a wake point, from the Cartesian side. -/
theorem rind_rough (hc : m.card ≤ s.armCap) (hf : c.Rind s v l m f)
    {X : K4} (w : c.Wake s (c.ann.level X)) :
    Hol f (disc (s.fy 20) (a,X)) := by
  obtain ⟨q,hq,rfl⟩ := A.chart_onto (A.range_sleeve (A.wake_range w))
  rw [T.Glide.Ann.level,A.proper.regular.pitch_chart (A.kit.Q_band hq)] at w
  have hm : c.Lip s b (rimCap s) q := ⟨w,A.full_husk w⟩
  have g : Hol (c.reading f) (disc (s.fy 20) a ×ˢ disc (s.fy 19) q) :=
    A.rind_hol hc hf hm (a := a)
      (Set.prod_mono (disc_anti (by xpay s.weight_pos [])) (close_box le_rfl))
      (fun ha => ((A.bud ha.1 hc).foil_rough_phase hq).mono
        (Set.prod_mono (disc_anti (by xpay s.weight_pos []))
          (disc_anti (by xpay s.weight_pos []))))
  rw [disc_prod]
  refine (g.comp (.pair (.fst .id)
    ((A.perch_hol hq).comp (.snd .id)
      (fun _ hz => disc_anti (by xpay s.weight_pos []) hz.2)))
    (fun _ hz => ⟨hz.1,(A.perched hq hz.2).2⟩)).congr ?_
  intro z hz
  simp only [reading,(A.perched hq hz.2).1]

/-- Test passed on the exit zone. -/
theorem rind_line (hc : m.card ≤ s.armCap) (hf : c.Rind s v l m f) :
    (c.egress s).Line c.ann c.dial.a f := by
  intro q hq
  have soft (ha : c.LiveAt s b m (q 2)) : (b.charge m.word).2 = 0 := by
    by_contra hh
    exact (remote (Z := b.sites s) (A.leave_remote hq.2)).1
      ((A.bud ha.1 hc).near hh ha.2)
  refine ⟨fun a z hz => ?_,fun X hx a => ?_⟩
  · rw [hf.spin (A.leave hq) a hz.1]
    by_cases e : f (a,c.ann.chart q) = 0
    · rw [e,mul_zero]
    · rw [soft (hf.active (A.leave hq) e),zero_mul,KC.phase_zero,one_mul]
  · have w := A.leave_brink (Z := b.sites s) hq hx
    exact A.rind_hol hc hf w Quay.leave_box (fun ha =>
      ((A.bud ha.1 hc).foil_soft_phase (soft ha) (w.mem_Q A.toQuay)).mono
        (Quay.leave_box.trans w.veranda))

end Stock
end

/-! ## Input with boarding widths -/

/-- Read an inherited field with spectator frozen. -/
def becalm (f : SkyField) : SkyField := fun z => f (still z.1,z.2)

theorem hol_still (V : Set Sky) : Hol still V := by
  refine hol_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact .apply .id 0
  · exact .apply .id 1
  · exact .const 0

theorem still_disc {a : Sky} {r : ℝ} :
    Set.MapsTo still (disc r a) (disc r (still a)) := by
  intro z hz
  refine mem_disc.mpr (high_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact (mem_disc.mp hz).apply 0
  · exact (mem_disc.mp hz).apply 1
  · change High _ ((0:K) - 0)
    simp

theorem lifts_still : Lifts still := by
  refine .pi fun i => ?_
  fin_cases i
  · exact .apply .id 0
  · exact .apply .id 1
  · exact .const 0

private def spinPair (t z : K) : Sky := ![t,0,z]

private theorem spin_pair_disc {r : ℝ} {t t' z z' : K}
    (ht : t' ∈ disc r t) (hz : z' ∈ disc r z) :
    spinPair t' z' ∈ disc r (spinPair t z) := by
  refine mem_disc.mpr (high_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact ht
  · change High _ ((0:K) - 0)
    simp
  · exact hz

namespace Stock
variable [BookTheory] [FaintTheory] [BarkTheory]
include A

/-- Freeze a signal which is screw-periodic on the sky. -/
theorem thin_round {f : Sky → KC} (hf : Lifts f)
    (he : ∀ a z, Round s.fast s.slow (z 2) (z 0) → f (a+z) = f a)
    (hw : ∀ a, Hol f (disc (s.fy s.b') a)) :
    Thin s l (fun a => f (still a)) := by
  refine ⟨_,A.ear.round (f := fun t z => f (spinPair t z)) ?_ ?_ ?_ ?_,fun a => ?_⟩
  · change Lifts (fun z : K × K => f (spinPair z.1 z.2))
    exact .post (.pi (by
      intro i
      fin_cases i
      · exact .fst .id
      · exact .const 0
      · exact .snd .id)) hf
  · intro t z a b ht hz
    convert he (spinPair t z) (spinPair a b) ⟨ht,hz⟩ using 2
    funext i
    fin_cases i
    · rfl
    · exact (add_zero 0).symm
    · rfl
  · intro t z
    have u : s.fy s.b' ≤ l - s.fy (s.b'/10) :=
      le_sub_iff_add_le.mpr (le_trans (by xpay s.weight_pos []) A.first)
    have h : Hol (fun x => spinPair x z) (disc (l - s.fy (s.b'/10)) t) := by
      refine hol_pi_iff.mpr fun i => ?_
      fin_cases i
      · exact .id
      · exact .const 0
      · exact .const z
    exact (hw (spinPair t z)).comp h
      (fun _ hx => spin_pair_disc (disc_anti u hx) mem_disc_self)
  · intro t z
    have u : s.fy s.b' ≤ l := le_trans (by xpay s.weight_pos []) A.first
    have h : Hol (spinPair t) (disc l z) := by
      refine hol_pi_iff.mpr fun i => ?_
      fin_cases i
      · exact .const t
      · exact .const 0
      · exact .id
    exact (hw (spinPair t z)).comp h
      (fun _ hx => spin_pair_disc mem_disc_self (disc_anti u hx))
  · let a' := spinPair (a 0) 0
    change f (still a) = f a'
    rw [← add_sub_cancel a' (still a)]
    refine he _ _ ?_
    change Round _ _ (0 - 0) (a 0 - a 0)
    rw [sub_self, sub_self]
    constructor <;> simp

theorem rind_becalm (hf : Lifts f) (h : (c.ingress s).Line c.ann c.dial.a f) :
    c.Rind s v l 0 (becalm f) := by
  refine A.rind_nil (fun q r w => ⟨fun _ _ => trivial, ?_, ?_⟩)
  · obtain ⟨e,u⟩ := h q (Quay.board w.wake)
    refine A.thin_round (f := fun a => f (a,c.ann.chart q))
      (.post (.pair .id (.const _)) hf) e (fun a => ?_)
    have g := (u _ (A.wake_exact w.wake) a).comp
      (.pair (Hol.id (U := disc (s.fy s.b') a)) (.const q))
      (fun _ hz => ⟨hz,fun _ => mem_disc_self⟩)
    exact g
  · intro a
    have hx := A.wake_exact w.wake
    have g := (h q (Quay.board w.wake)).2 _ hx (still a)
    have v : Hol (fun z : Sky × K4 => (still z.1,z.2)) (gateBox s r a q) :=
      .pair ((hol_still _).comp (.fst .id) (fun _ hz => hz.1)) (.snd .id)
    exact g.comp v (fun _ hz => w.board_box hx ⟨still_disc hz.1,hz.2⟩)

end Stock

/-! ## Stability tests

Rather than taking limits directly in the width definition,
classify the predicates known to be stable tests under the
linear-hull theory. This especially helps with terms that can
be tested only after an operation (here: reading an observer's box).
-/

open Hull

variable [HullTheory]
variable {β γ : Type}

section Tests

variable {X R Y S : Type}
variable [Prices X] [Reps X R] [Prices Y] [Reps Y S]

/-- Stable test on good fields. -/
def Test (P : (β → X → KC) → Prop) :=
  Stable (fun f => Good f ∧ P f)

namespace Test

variable {P P' : (β → X → KC) → Prop}

theorem stable (h : Test P) (hg : ∀ f, P f → Good f) : Stable P :=
  Stable.congr h (fun f => and_iff_right_of_imp (hg f))

theorem of_stable (h : Stable P) : Test P :=
  h.congr (fun _ => (and_iff_right_of_imp h.good).symm)

theorem congr (h : Test P) (e : ∀ f, Good f → (P f ↔ P' f)) : Test P' :=
  Stable.congr h (fun f => and_congr_right (e f))

theorem and (h : Test P) (h' : Test P') : Test (fun f => P f ∧ P' f) :=
  (Stable.and h h').congr fun _ =>
    ⟨fun ⟨⟨p,q⟩,_,r⟩ => ⟨p,q,r⟩,fun ⟨p,q,r⟩ => ⟨⟨p,q⟩,p,r⟩⟩

/-- Verify a test on hull atoms. -/
theorem check (h : Test P) {f} (hf : Hull P' f)
    (e : ∀ g, P' g → Good g → P g) : P f :=
  (hf.elim h (fun _ hp hg => ⟨hg,e _ hp hg⟩)).2

variable [AddCommGroup X] [Module K X] [Arcs X] [Cart X]
  [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem good : Test (Good (β:=β) (X:=X)) := of_stable stable_good

theorem true : Test (fun _ : β → X → KC => True) :=
  stable_good.congr fun _ => (and_iff_left trivial).symm

theorem comap {Q : (γ → Y → KC) → Prop} (h : Test Q)
    {T : (β → X → KC) → γ → Y → KC} (t : IsNormal T) :
    Test (fun f => Q (T f)) :=
  (stable_good.comap h t).congr fun _ => and_congr_right
    (fun hf => and_iff_right (t.good hf))

theorem all {ι : Sort*} {P : ι → (β → X → KC) → Prop} (h : ∀ i, Test (P i)) :
    Test (fun f => ∀ i, P i f) :=
  stable_good.forall_of_and h

theorem eqAt (i : β) (x : X) (j : β) (y : X) :
    Test (fun f => f i x = f j y) :=
  stable_eqAt ..

theorem zeroAt (i : β) (x : X) :
    Test (fun f => f i x = 0) :=
  stable_zeroAt ..

theorem zero : Test (fun f : β → X → KC => f = 0) :=
  of_stable stable_eq_zero

theorem active (i : β) (x : X) (B : Prop) :
    Test (fun f => f i x ≠ 0 → B) := by
  by_cases h : B
  · simpa only [h,implies_true] using true
  · exact (zeroAt i x).congr (fun _ _ => by simp [h])

theorem hol (i : β) (V : Set X) :
    Test (fun f => Hol (f i) V) := by
  unfold Hol
  refine all ?_
  intro w
  refine all ?_
  intro hw
  refine all ?_
  intro _
  exact stable_arc i hw

variable [AddCommGroup Y] [Module K Y] [Arcs Y] [Cart Y]
  [AddCommGroup S] [Module ℝ S] [RepsCart Y S]

/-- Test one component. -/
theorem which {P : (X → KC) → Prop}
    (h : Test (fun f => P (f ()))) (i : β) :
    Test (fun f => P (f i)) :=
  h.comap (normal_pull (u := fun _ x => x) (fun _ => i) (fun _ => .id))

/-- Test one component after pulling back. -/
theorem pull {P : (Y → KC) → Prop}
    (h : Test (fun f => P (f ()))) (i : β) {u : Y → X} (hu : Lifts u) :
    Test (fun f => P (fun y => f i (u y))) :=
  h.comap (normal_pull (fun _ => i) (fun _ => hu))

end Test
end Tests

theorem conj_integral {I : Type} (μ : MeasureZ I) (f : I → KC) :
    conj (∫ᶻ i, f i ∂μ) = ∫ᶻ i, conj (f i) ∂μ :=
  map_integralZ μ f
    { toFun := conj, map_add' := map_add _, map_smul' := by
        intro x y
        rw [KC.smul_def,map_mul,KC.conj_ofK,KC.smul_def]
        rfl }

/-- Antilinearity, too, works for transporting stability. -/
theorem stable_conj {X R : Type} [Prices X] [Reps X R] {P : (β → X → KC) → Prop}
    (h : Stable P) :
    Stable (fun f => P (fun i x => conj (f i x))) where
  good hf i := by simpa using (h.good hf i).conj
  zero := by simp only [Pi.zero_apply,map_zero]; exact h.zero
  add hf hg := by
    simp only [Pi.add_apply,map_add]
    exact h.add hf hg
  smul z hf := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact h.smul (conj z) hf
  limNet {I L} _ _ _ hl hF := by
    refine h.limNet (l := L) ?_ hF
    intro i p q
    exact (hl i p q).mono fun _ e x hx => by simpa only [map_sub] using (e x hx).conj
  integral hg hm := by
    simp only [conj_integral]
    exact h.integral (fun i => (hg i).conj) hm

variable [IntegrationTheory]

namespace Test

private theorem pick_normal (s : Stage) (ω : K) (i : β) :
    IsNormal (fun f (_ : Unit) (_ : K) => s.pick (f i) ω) := by
  have t := normal_kernel unitZ (fun _ : Unit => i)
    (u := fun _ (_ : K) x => s.period*x)
    (k := fun _ _ x => KC.phase (-(ω*(s.period*x))))
    (fun _ => .phase (.neg (.mul (.const _) (.mul (.const _) (.snd .id)))))
    (fun _ => .mul (.const _) (.snd .id))
  exact t

private theorem spectra (s : Stage) (l : ℝ) (ω : K) (i : β) :
    Test (fun f => s.pick (f i) ω ≠ 0 → ∃ u, s.Allows l u ∧ ω = s.sound u) :=
  (active () 0 _).comap (pick_normal s ω i)

theorem faint (s : Stage) (l : ℝ) (i : β) :
    Test (fun f => s.Faint l (f i)) := by
  have t : Test (fun f => s.Per (f i)) := by
    unfold Clk.Per
    refine all fun t => all fun k => all fun _ => eqAt ..
  exact (t.and (all fun ω => all fun _ : s.onGrid ω => spectra s l ω i)).congr
    (fun _ hg => ⟨fun ⟨a,b⟩ => ⟨hg i,a,b⟩,fun h => ⟨h.periodic,h.support⟩⟩)

theorem thin (s : Stage) (l : ℝ) (i : β) :
    Test (fun f => Thin s l (f i)) := by
  have u : Lifts (fun x : K => (![x,0,0] : Sky)) := by
    refine .pi fun j => ?_
    fin_cases j
    · exact .id
    · exact .const 0
    · exact .const 0
  have t : Test (fun f => s.Faint l (fun x => f i ![x,0,0])) :=
    pull (P := s.Faint l) (faint s l ()) i u
  exact (t.and (all fun a : Sky => eqAt i a i ![a 0,0,0])).congr
    (fun _ _ => ⟨fun ⟨h,e⟩ => ⟨_,h,e⟩,
      fun h => ⟨thin_faint h,fun _ => thin_at h rfl⟩⟩)

theorem stamp (s : Stage) (l : ℝ) (q : K4) (r : ℝ) (P : Prop) (i : β) :
    Test (fun f => Stamp s l q r P (f i)) := by
  have t := pull (P := Thin s l) (thin s l ()) i (.pair .id (.const q))
  exact ((all fun a => active i (a,q) P).and (t.and
    (all fun a => hol i (gateBox s r a q)))).congr (fun _ _ =>
      ⟨fun ⟨ha,hb,hh⟩ => ⟨ha,hb,hh⟩,fun h => ⟨h.active,h.thin,h.hol⟩⟩)

end Test

namespace Stock

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]

-- To realize stamping as a stable test, only the indicated
-- observer neighborhood matters. Extend the chart pull globally
-- for this test, using an elementary clamp.

private theorem exists_clamp (q : K4) (w : ℝ) :
    ∃ u : K4 → K4, Lifts u ∧ (∀ z, Price w (u z - q)) ∧ (∀ z ∈ disc w q, u z = z) := by
  let u : K4 → K4 := fun z i =>
    max (-mon w) (min (mon w) (z i - q i)) + q i
  refine ⟨u,.pi (fun i => .add
    (.max (.const _) (.min (.const _) (.sub (.apply .id i) (.const _))))
    (.const _)),fun z => ?_,fun z hz => ?_⟩
  · intro i
    refine (Price.mon w).of_abs_le ?_
    simp only [Pi.sub_apply,u,add_sub_cancel_right]
    rw [abs_of_pos (mon_pos w), abs_le]
    exact ⟨le_max_left ..,max_le (neg_le_self (mon_pos w).le) (min_le_left ..)⟩
  · funext i
    have e := ((mem_disc.mp hz).apply i).abs_lt (ExactPrice.mon _).low
    rw [abs_of_pos (mon_pos w), abs_lt,Pi.sub_apply] at e
    dsimp only [u]
    rw [min_eq_right e.2.le,max_eq_right e.1.le,sub_add_cancel]

include A

private theorem test_press (w : c.Lip s b r q) (i : β) (m : Ink b.Wave) :
    Test (fun f => c.Press s v l m q r (f i)) := by
  obtain ⟨u,hu,hw,e⟩ := exists_clamp q s.rindTurn
  have mem (z) : u z ∈ c.Q s :=
    A.kit.disc_Q (w.mem_Q A.toQuay) ((hw z).high (by xpay s.weight_pos []))
  let read : Sky × K4 → Sky × K4 := fun z => (z.1,c.ann.chart (u z.2))
  have hr : Lifts read := .pair (.fst .id)
    (A.proper.regular.chart_reg.lifts.comp (.post (.snd .id) hu)
      (fun _ _ => A.kit.Q_band (mem _)))
  let ph : SkyField := fun z => KC.phase (-c.foil s v m z.1 (u z.2))
  have inner : Lifts (fun z : Sky × K4 => (z.1,u z.2)) :=
    .pair (.fst .id) (.post (.snd .id) hu)
  have raw := ((A.foil_lifts m).comp inner (fun _ _ => ⟨trivial,mem _⟩)).neg.phase
  have hp : Lifts ph := raw
  have t : IsNormal (fun f (_ : Unit) z => ph z * f i (read z)) :=
    (normal_pull (fun _ : Unit => i) (fun _ => hr)).then
      (normal_mul (g := fun _ => ph) (fun _ => hp))
  refine ((Test.stamp s l q r (c.LiveAt s b m (q 2)) ()).comap t).congr ?_
  intro f _
  have d (a z) (hz : z ∈ rindBox s r q) :
      ph (a,z) * f i (read (a,z)) = c.bast s v m (f i) (a,z) := by
    simp only [ph,read,bast,e z (w.coarse hz)]
  exact ⟨fun h => h.congr d,fun h => h.congr fun a z hz => (d a z hz).symm⟩

theorem test_rind (i : β) (m : Ink b.Wave) :
    Test (fun f => c.Rind s v l m (f i)) :=
  (Test.all fun q => Test.all fun r => Test.all fun w : c.Lip s b r q =>
    A.test_press w i m).congr (fun _ _ =>
      ⟨fun h => A.rind h, fun h _ _ => h.stamp⟩)

end Stock

/-! ## Stability of atoms -/

variable {k : ℕ}

theorem Test.legacy (c : Chamber) (k : ℕ) (i : β) :
    Test (fun f => c.Legacy k (f i)) :=
  Test.which (P := c.Legacy k) (Test.of_stable Hull.stable) i

theorem Test.sash (c : Chamber) (s : Stage) {b : Book} (v : Speed b)
    (k : ℕ) (l : ℝ) (σ : K) (i : β) :
    Test (fun f => c.Sash s v k l σ (f i)) :=
  Test.which (P := c.Sash s v k l σ) (Test.of_stable Hull.stable) i

theorem Test.tasselled (c : Chamber) (s : Stage) (σ : K) (i : β) :
    Test (fun f => c.Tasselled s σ (f i)) := by
  unfold Tasselled
  exact Test.all fun _ => Test.all fun _ => Test.active ..

theorem Test.supported (c : Chamber) (s : Stage) (r : ℝ) (i : β) :
    Test (fun f : β → SkyField => ∀ a X, f i (a,X) ≠ 0 → X ∈ c.forest s r) :=
  Test.all fun _ => Test.all fun _ => Test.active ..

theorem normal_channel (j : γ → β) :
    IsNormal (fun f : β → SkyField => fun i => f (j i)) :=
  normal_pull (u := fun _ x => x) j (fun _ => .id)

theorem normal_diff :
    IsNormal (fun f : Bool → SkyField => fun _ : Unit => f true - f false) :=
  (normal_channel (fun _ => true)).sub (normal_channel (fun _ => false))

variable {F : Bool → SkyField}

theorem Plank.sprig (h : c.Plank s v k r l m F) :
    c.Sprig s v r l m (F true - F false) :=
  ⟨h.fresh,fun _ _ hn => of_not_not fun hx => hn (sub_eq_zero.mpr (h.rear _ _ hx))⟩

theorem plank (hg : Good F) (hc : F ≠ 0 → m.card ≤ k) (hb : c.Legacy k (F false))
    (hd : m ≠ 0 → F false = 0)
    (hf : c.Sprig s v r l m (F true - F false)) :
    c.Plank s v k r l m F :=
  ⟨hg,hc,hb,hd,fun _ _ hx => sub_eq_zero.mp
    (of_not_not fun hn => hx (hf.2 _ _ hn)),hf.1⟩

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [RoomTheory]

namespace Stock
include A

theorem test_sprig (r : ℝ) (m : Ink b.Wave) (i : β) :
    Test (fun f => c.Sprig s v r l m (f i)) :=
  (A.test_rind i m).and (Test.supported c s r i)

theorem plank_stable (k : ℕ) (r : ℝ) (m : Ink b.Wave) :
    Stable (c.Plank s v k r l m) := by
  have t : Test (fun F : Bool → SkyField => F ≠ 0 → m.card ≤ k) := by
    by_cases h : m.card ≤ k
    · simpa only [h,implies_true] using Test.true
    · exact Test.zero.congr (fun _ _ => by simp [h])
  have tb : Test (fun F : Bool → SkyField => m ≠ 0 → F false = 0) :=
    Test.all fun _ => ((Test.all fun x => Test.zeroAt false x).congr (fun _ _ => funext_iff.symm))
  have ts := (A.test_sprig r m ()).comap normal_diff
  have t' := t.and ((Test.legacy c k false).and (tb.and ts))
  refine Stable.congr t' fun F => ?_
  exact ⟨fun ⟨g,c,b,z,s⟩ => plank g c b z s,
    fun h => ⟨h.good,h.count,h.base,h.blank,h.sprig⟩⟩

end Stock

/-! ## From boarding, and to exit -/

namespace Stock
variable (T : c.LoaderTicket s)
include A T

theorem legacy_rind (h : c.Legacy k f) (hk : k ≤ s.armCap) :
    c.Rind s v l 0 f := by
  refine (A.test_rind () 0).check (f := fun _ => f) h ?_
  rintro _ ⟨j,hj,g,hg,rfl⟩ _
  have e : (tick j).size ≤ (c.ingress s).stop := (tick_size j).trans_le (hj.trans hk)
  exact A.rind_becalm ((T.voucher.sound.stable e).lifts hg ()) (T.voucher.line e hg)

theorem plank_rind (h : c.Plank s v k r l m F) (hk : k ≤ s.armCap) (t : Bool) :
    c.Rind s v l m (F t) := by
  have hb : c.Rind s v l m (F false) := by
    by_cases hm : m = 0
    · subst m; exact A.legacy_rind T h.base hk
    · rw [h.blank hm]; exact A.rind_zero
  cases t
  · exact hb
  · simpa only [sub_add_cancel] using A.rind_add h.fresh hb

omit T in
theorem chart_exit (q : K4) (h : c.ann.x (q 2) ∈ (c.egress s).zone)
    (X) (hx : ExactPrice X (max (c.ann.x (q 2)) c.dial.a)) :
    Hol c.ann.chart (box ((c.egress s).width X) q) :=
  ((A.leave_brink (Z := ∅) h hx).chart A.toQuay).mono Quay.leave_box_space

theorem armor_line (h : c.Armor s v k r l F) (hk : k ≤ s.armCap) (t : Bool) :
    (c.egress s).Line c.ann c.dial.a (F t) := by
  refine (c.egress s).line_hull A.chart_exit t h ?_
  rintro G ⟨m,hm⟩ _
  by_cases e : G = 0
  · subst G
    exact fun _ _ => ⟨fun _ _ _ => rfl,fun _ _ _ => Hol.const _⟩
  · exact A.rind_line ((hm.count e).trans hk) (A.plank_rind T hm hk t)

end Stock

/-! ## Changes

A pure fresh field can be carried with blank old channel;
an inherited field can be carried unchanged. We record also
a way to argue about armor by splitting these parts.
-/

/-- Fresh channel atom predicate. -/
def Shoot (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (k : ℕ) (r l : ℝ)
    (f : Unit → SkyField) :=
  ∃ m, m.card ≤ k ∧ c.Sprig s v r l m (f ())

theorem mask_normal :
    IsNormal (fun f : Unit → SkyField => fun t : Bool => if t then f () else 0) := by
  have h : Good (fun t : Bool => if t then (1 : SkyField) else 0) := by
    intro t
    cases t
    · exact .const 0
    · exact .const 1
  refine ((normal_channel (fun _ => ())).then (normal_mul h)).congr (fun f _ => ?_)
  funext t
  change ((if _ then _ else _) * f ()) = _
  cases t <;> simp

namespace Stock
include A

theorem plank_change (hc : f ≠ 0 → m.card ≤ k)
    (hf : c.Sprig s v r l m f) (lg : Lifts f) :
    c.Plank s v k r l m (fun t => if t then f else 0) := by
  refine plank ?_ ?_ Hull.zero (fun _ => rfl) ?_
  · intro t
    cases t
    · exact .const 0
    · exact lg
  · exact fun hn => hc (fun e => hn (by funext t; cases t; rfl; exact e))
  · simpa

theorem plank_old (hf : c.Legacy k f) (r : ℝ) :
    c.Plank s v k r l 0 (fun _ => f) where
  good _ := Hull.lifts hf ()
  count _ := by simp
  base := hf
  blank hn := (hn rfl).elim
  rear _ _ _ := rfl
  fresh := by simpa only [sub_self] using A.rind_zero

theorem copper_atom (hc : m.card ≤ k)
    (hf : c.Sprig s v r l m f) (lg : Lifts f) :
    c.Copper s v k r l f :=
  (A.plank_change (fun _ => hc) hf lg).armor

theorem armor_shoot (h : c.Armor s v k r l F) :
    Hull (c.Shoot s v k r l) (fun _ => F true - F false) := by
  refine Hull.map h normal_diff ?_
  rintro G ⟨m,hm⟩ hg
  by_cases e : G = 0
  · subst G
    simp only [Pi.zero_apply,sub_self]
    exact Hull.zero
  exact Hull.mem ⟨m,hm.count e,hm.sprig⟩ (normal_diff.good hg)

theorem copper_shoot :
    c.Copper s v k r l f ↔ Hull (c.Shoot s v k r l) (fun _ => f) := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · simpa using A.armor_shoot h
  · refine Hull.map h mask_normal ?_
    rintro g ⟨_,hc,hf⟩ lg
    exact A.copper_atom hc hf (lg ())

theorem armor_change (h : c.Armor s v k r l F) :
    c.Copper s v k r l (F true - F false) :=
  A.copper_shoot.mpr (A.armor_shoot h)

theorem armor (hb : c.Legacy k (F false))
    (hc : c.Copper s v k r l (F true - F false)) :
    c.Armor s v k r l F := by
  convert Armor.add hc (A.plank_old hb r).armor using 1
  funext t
  cases t <;> simp

theorem copper_stable (k : ℕ) (r : ℝ) :
    Stable (fun f : Unit → SkyField => c.Copper s v k r l (f ())) :=
  Hull.stable.congr fun f => (A.copper_shoot (f := f ())).symm

theorem test_copper (k : ℕ) (r : ℝ) (i : β) :
    Test (fun f => c.Copper s v k r l (f i)) :=
  Test.which (Test.of_stable (A.copper_stable k r)) i

end Stock

/-! ## Angularly supported hard changes -/

variable {σ : K}

/-- Atom supporting an angular aperture ticket. -/
theorem sash_atom (hc : m.card ≤ k) (hq : (b.charge m.word).2 ≠ 0)
    (hf : c.Rind s v l m f) (hg : Lifts f) (ht : c.Tasselled s σ f) :
    c.Sash s v k l σ f :=
  Hull.mem ⟨⟨m,hc,hq,hf⟩,ht⟩ (fun _ => hg)

theorem stable_sash :
    Stable (fun f => c.Sash s v k l σ (f ())) :=
  Hull.stable

theorem Sash.tasselled (hf : c.Sash s v k l σ f) : c.Tasselled s σ f :=
  (Test.tasselled c s σ ()).check hf (fun _ h _ => h.2)

namespace Stock
include A

theorem sash_star (hf : c.Sash s v k l σ f) :
    c.Sash s v k l σ (fun z => conj (f z)) := by
  refine Hull.elim (f := fun _ => f) (P' := fun f => c.Sash s v k l σ
    (fun z => conj (f () z))) hf (stable_conj stable_sash) ?_
  rintro g ⟨⟨m,hc,hq,h⟩,ht⟩ hg
  refine sash_atom (by rwa [Ink.card_flip]) ?_ (A.rind_star h) (hg ()).conj
    (fun a x e => ht _ _ (by simpa using e))
  rw [charge_flip,Prod.snd_neg]
  exact neg_ne_zero.mpr hq

theorem sprig_of_tasselled (hr : 0.34*s.w ≤ r) (hr' : r ≤ 0.4*s.w)
    (hf : c.Rind s v l m f) (ht : c.Tasselled s σ f) :
    c.Sprig s v r l m f :=
  ⟨hf,fun a x e => A.tussock_forest (ht a x e) hr hr'⟩

theorem sash_copper (hf : c.Sash s v k l σ f) (hr : 0.34*s.w ≤ r) (hr' : r ≤ 0.4*s.w) :
    c.Copper s v k r l f := by
  refine Hull.elim (P' := fun f => c.Copper s v k r l (f ())) hf (A.copper_stable k r) ?_
  rintro g ⟨⟨_,hc,_,h⟩,ht⟩ hg
  exact A.copper_atom hc (A.sprig_of_tasselled hr hr' h ht) (hg ())

theorem sash_rough (hf : c.Sash s v k l σ f) (hk : k ≤ s.armCap) :
    UniformZ (s.fy 20) f := by
  refine (Hull.elim hf (Hull.stable_uniform _) ?_) ()
  rintro g ⟨⟨_,hc,_,h⟩,ht⟩ hg ⟨⟩
  refine ⟨hg (), ?_⟩
  rintro ⟨a,x⟩
  by_cases hx : x ∈ c.tussock s σ
  · exact A.rind_rough (hc.trans hk) h (A.tussock hx).2.2
  · rw [disc_prod]
    refine (Hol.const 0).congr fun z hz => Eq.symm (of_not_not fun hn => hx ?_)
    exact A.tussock_disc (ht _ _ hn)
      (mem_disc.mpr (mem_disc.mp hz.2).sub_symm)

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
