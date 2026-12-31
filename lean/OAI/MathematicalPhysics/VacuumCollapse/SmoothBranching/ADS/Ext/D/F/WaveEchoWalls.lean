module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoBoxTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Chirps at the station

The analytic and lifting preliminaries for the rig table; decomposing momenta
over a label's support. Used in ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Filter

/-! ## Currying and deck shifts -/

namespace Chirp

theorem momentum_bridge [ArcTheory] {χ : Chirp} {p : Place} {u}
    (h : HolAt χ.space p.2) (e : tailXY u = p.2) (c : Chance) :
    c.momentum χ p = χ.momentum c u := by
  rcases p with ⟨a, b⟩
  change _ = b at e
  subst b
  exact (χ.momentum_eq c 0 u h).symm

theorem deck_shift [ArcTheory] {χ : Chirp} {p : Place} {y t : K}
    (h : HolAt χ.space p.2)
    (he : ∀ᶠ z in nhdsZ p.2, χ.space (z + (0, y)) = χ.space z + t)
    (c : Chance) : c.momentum χ (p + (0, 0, y)) = c.momentum χ p := by
  have eq v : difZ χ.space (p.2 + (0, y)) v = difZ χ.space p.2 v := by
    trans difZ (fun z => χ.space (z + (0, y))) p.2 v
    · apply difZ_congr_line
      filter_upwards with r; rw [add_right_comm p.2]
    · replace he : (fun z => χ.space (z + (0, y))) =ᶠ[nhdsZ p.2] (fun z => χ.space z + t) := he
      rw [difZ_congr he, h.difZ_add (HolAt.const t), difZ_const, add_zero]
  simp only [Chance.momentum, Prod.snd_add, eq]

theorem harmonic [ArcTheory] {χ ψ : Chirp} {p : Place} {n : K}
    (h : HolAt χ.space p.2) (ht : ψ.tone = n * χ.tone) (hq : ψ.freq = n * χ.freq)
    (ha : ψ.space = fun z => n * χ.space z) (c : Chance) :
    c.momentum ψ p = n • c.momentum χ p := by
  have e v : difZ ψ.space p.2 v = n * difZ χ.space p.2 v := by
    rw [ha]; exact h.difZ_const_smul n v
  unfold Chance.momentum tempo
  rw [ht, hq, e, e, mul_assoc n, mul_assoc n, mul_assoc n, mul_div_assoc n]
  funext i; fin_cases i <;> rfl

end Chirp

namespace Gateway
variable {f : Gateway} {z : Place} {ℓ : f.register.Label} (g : f.Won) (v : f.c.Valid)

private theorem solo_of [ArcTheory] (χ : Chirp) (L : ℤ → f.register.Label)
    {S : Set Place} {A : Set Pair} (ha : WideZ A) (hz : z.2 ∈ A) (hs : Set.MapsTo Prod.snd S A)
    (ht : ∀ n, f.road.tone (L n) = n * χ.tone)
    (hq : ∀ n, f.road.freq (L n) = n * χ.freq)
    (hp : ∀ n q, f.road.space (L n) q = n * χ.space q)
    (h : Hol χ.space A)
    (deck : ∀ y, f.c.DeckY y → ∃ t : K,
      ∀ᶠ q in nhdsZ z.2, χ.space (q + (0, y)) = χ.space q + t) :
    f.Solo χ L z S := by
  have H := h.atZ (ha.near hz)
  have h' n : Hol (f.road.chirp (L n)).space A := by
    change Hol (f.road.space (L n)) _
    rw [funext (hp n)]
    exact (Hol.const _).mul h
  constructor
  · intro n u e
    rw [← Chirp.momentum_bridge H e, ← Int.cast_smul_eq_zsmul K]
    exact Chirp.harmonic H (ht n) (hq n) (funext (hp n)) _
  · exact fun n => Chirp.hol_momentum _ _ (h' n) ha hs
  · intro n y hy
    obtain ⟨t, he⟩ := deck y hy
    refine Chirp.deck_shift (t := (n : K) * t) ((h' n).atZ (ha.near hz)) ?_ _
    filter_upwards [he] with q eq
    change f.road.space _ _ = f.road.space _ _ + _
    rw [hp, hp, eq, mul_add]

abbrev dCell (f : Gateway) (z : Place) := f.road.cellXY .glow z.2
abbrev eCell (f : Gateway) (z : Place) := disc f.c.flagFee z.2
abbrev gCell (f : Gateway) (z : Place) := disc (0.02 * f.c.ω) z.2

namespace Won
variable {l : f.Leaf} {i : f.Carrier}

theorem wide_dCell : WideZ (f.dCell z) := .prod (.disc ..) (.disc ..)

theorem near_dCell : NearZ z.2 (f.dCell z) := wide_dCell.near Road.cell_self

include g

theorem d_space (hd : f.BeamStage l z) :
    Hol (f.arrow l).chirp.space (f.dCell z) :=
  (((g.rays _).here le_rfl hd).stable .glow).space

theorem e_space (he : f.NoteStage i z) :
    Hol (f.front i).space (f.eCell z) :=
  (g.orchestra.valid _).space_hol he

theorem g_space (hg : f.GlowStage z) (j) :
    Hol (f.g j).space (f.gCell z) :=
  g.nails.hol _ _ _ hg

theorem beam_solo [ArcTheory] (hd : f.BeamStage l z) :
    f.Solo (f.arrow l).chirp (.beam l) z (f.road.hood .glow z) := by
  refine solo_of _ _ wide_dCell Road.cell_self (fun _ h => h.2) (f.road.tone_beam l)
    (f.road.freq_beam l) (fun _ _ => f.road.space_beam ..) (g.d_space hd) ?_
  intro y hy
  exact ⟨0, Eventually.of_forall fun q => ((g.rays l).deck hy q).trans (add_zero _).symm⟩

theorem note_solo [ArcTheory] (he : f.NoteStage i z) :
    f.Solo (f.front i).chirp (.note i) z (Set.univ ×ˢ f.eCell z) := by
  refine solo_of _ _ (.disc ..) mem_disc_self (fun _ h => h.2) (f.road.tone_note i)
    (f.road.freq_note i) (fun _ _ => f.road.space_note ..) (g.e_space he) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨0, Eventually.of_forall fun q =>
    ((g.orchestra.valid i).space_deck ht q).trans (add_zero _).symm⟩

omit g in
private theorem near_glow (hg : f.GlowStage z) :
    ∀ᶠ q in nhdsZ z.2, Price (0.01 * f.c.ω) q.1 := by
  filter_upwards [disc_mem_nhdsZ (0.01 * f.c.ω)] with q h
  simpa using (High.fst h).price.add hg

theorem primary_solo [ArcTheory] (hg : f.GlowStage z) (j) :
    f.Solo (f.g j) (.primary j) z (Set.univ ×ˢ f.gCell z) := by
  refine solo_of _ _ (.disc ..) mem_disc_self (fun _ h => h.2) (f.road.tone_primary j)
    (f.road.freq_primary j) (fun _ _ => f.road.space_primary ..) (g.g_space hg j) ?_
  intro y hy
  obtain ⟨t, -, h⟩ := g.nails.deck j y hy
  refine ⟨t, ?_⟩
  filter_upwards [near_glow hg] with q hq
  rw [Prod.mk_add_mk, add_zero]
  exact h _ _ hq

end Won

/-! ## Atomic lookup -/

def dAtom (f : Gateway) (l : f.Leaf) : Chance.Covector :=
  f.c.momentum (f.arrow l).chirp
def eAtom (f : Gateway) (i : f.Carrier) : Chance.Covector :=
  f.c.momentum (f.front i).chirp
def gAtom (f : Gateway) (j : f.Glider) : Chance.Covector :=
  f.c.momentum (f.g j)

theorem momentum_beam (l : f.Leaf) :
    f.road.momentum (.beam l 1) = f.dAtom l :=
  congrArg f.c.momentum (f.road.chirp_beam_one l)

theorem momentum_note (i : f.Carrier) :
    f.road.momentum (.note i 1) = f.eAtom i :=
  congrArg f.c.momentum (f.road.chirp_note_one i)

theorem momentum_primary (j : f.Glider) :
    f.road.momentum (.primary j 1) = f.gAtom j :=
  congrArg f.c.momentum (f.road.chirp_primary_one j)

/-- Label sector sums. -/
def dSum (f : Gateway) (w : Word f.Leaf) : Chance.Covector :=
  fun z => w.dot fun l => f.dAtom l z
def eSum (f : Gateway) (w : Word f.Carrier) : Chance.Covector :=
  fun z => w.dot fun i => f.eAtom i z
def gSum (f : Gateway) (w : Word f.Glider) : Chance.Covector :=
  fun z => w.dot fun j => f.gAtom j z

namespace Won
variable {l : f.Leaf} {i : f.Carrier} [ArcTheory]
include g

theorem dAtom_bridge (hd : f.BeamStage l z) {u} (hu : tailXY u = z.2) :
    f.dAtom l z = (f.arrow l).chirp.momentum f.c u :=
  Chirp.momentum_bridge ((g.d_space hd).atZ near_dCell) hu _

theorem eAtom_bridge (he : f.NoteStage i z) {u} (hu : tailXY u = z.2) :
    f.eAtom i z = (f.front i).chirp.momentum f.c u :=
  Chirp.momentum_bridge ((g.e_space he).atZ (.disc ..)) hu _

theorem gAtom_bridge (hg : f.GlowStage z) {u} (hu : tailXY u = z.2) (j) :
    f.gAtom j z = (f.g j).momentum f.c u :=
  Chirp.momentum_bridge ((g.g_space hg j).atZ (.disc ..)) hu _

theorem d_atom (hd : f.BeamStage l z) (n : ℤ) :
    f.road.momentum (.beam l n) z = n • f.dAtom l z :=
  (g.dAtom_bridge hd (u := mid z) rfl).symm ▸ (g.beam_solo hd).bridge n rfl

theorem e_atom (he : f.NoteStage i z) (n : ℤ) :
    f.road.momentum (.note i n) z = n • f.eAtom i z :=
  (g.eAtom_bridge he (u := mid z) rfl).symm ▸ (g.note_solo he).bridge n rfl

theorem dAtom_hol (hd : f.BeamStage l z) :
    Hol (f.dAtom l) (Set.univ ×ˢ f.dCell z) :=
  Chirp.hol_momentum _ _ (g.d_space hd) wide_dCell (fun _ h => h.2)

theorem eAtom_hol (he : f.NoteStage i z) :
    Hol (f.eAtom i) (Set.univ ×ˢ f.eCell z) :=
  Chirp.hol_momentum _ _ (g.e_space he) (.disc ..) (fun _ h => h.2)

theorem gAtom_hol (hg : f.GlowStage z) (j) :
    Hol (f.gAtom j) (Set.univ ×ˢ f.gCell z) :=
  Chirp.hol_momentum _ _ (g.g_space hg j) (.disc ..) (fun _ h => h.2)

end Won

structure WakeStage (f : Gateway) (ℓ : f.register.Label) (z : Place) : Prop where
  d : ∀ l, ℓ.D l ≠ 0 → f.BeamStage l z
  e : ∀ i, ℓ.E i ≠ 0 → f.NoteStage i z
  glow : f.GlowStage z

namespace RigStage

theorem glow (h : f.RigStage ℓ z) : f.GlowStage z :=
  h.radial.mono (by xpay f.c.y.pos [])

theorem rock (h : f.RigStage ℓ z) : z ∈ f.c.rock :=
  h.radial.mono (by xpay f.c.y.pos [])

theorem wake (h : f.RigStage ℓ z) (g : f.Won) : f.WakeStage ℓ z where
  d _ hl := h.live.tube hl
  e i hi := (g.orchestra.valid i).footprint (h.live.outer hi) h.rock
  glow := h.glow

theorem move (h : f.RigStage ℓ z) (g : f.Won) (v : f.c.Valid) {x}
    (hx : x ∈ f.road.hood .glow z) : f.RigStage ℓ x where
  live := g.live_hood v.room le_rfl hx h.live
  radial := by
    have e := (Road.hood_radial hx).mono
      (le_trans (by xpay f.c.y.pos []) (v.normal_ge ..) : 0.270 * f.c.ω ≤ _)
    simpa using e.add h.radial

end RigStage

section
include v

theorem dCell_disc : f.dCell z ⊆ disc (0.2 * f.c.ω) z.2 := fun _ h =>
  High.pair (High.mono h.1 (le_trans (by xpay f.c.y.pos []) (v.normal_ge ..)))
    (High.mono h.2 (v.angular_ge ..))

theorem dCell_e : f.dCell z ⊆ f.eCell z :=
  (dCell_disc v).trans (disc_anti (by xpay f.c.y.pos []))

theorem dCell_g : f.dCell z ⊆ f.gCell z :=
  (dCell_disc v).trans (disc_anti (by xpay f.c.y.pos []))

theorem disc_dCell (hx : Price (0.270 * f.c.ω) z.2.1) :
    disc f.c.ω z.2 ⊆ f.dCell z :=
  fun _ h => ⟨(High.fst h).mono ((v.normal_le ..).trans (by xpay f.c.y.pos [])),
    (High.snd h).mono ((v.angular_le f.center270 (by rwa [mul_comm])).trans
      (by xpay f.c.y.pos []))⟩

end

namespace Won
include g
include v in
theorem wake_space (h : f.WakeStage ℓ z) :
    Hol (f.road.space ℓ) (f.dCell z) :=
  Road.hol_space _ _ (fun _ hl => g.d_space (h.d _ hl))
    (fun _ hi => (g.e_space (h.e _ hi)).mono (dCell_e v))
    (fun j _ => (g.g_space h.glow j).mono (dCell_g v))

include v in
theorem wake_hol [ArcTheory] (h : f.WakeStage ℓ z) :
    Hol (f.road.momentum ℓ) (Set.univ ×ˢ f.dCell z) :=
  Chirp.hol_momentum (f.road.chirp ℓ) f.c (g.wake_space v h) wide_dCell (fun _ h => h.2)

theorem wake_decompose [ArcTheory] (h : f.WakeStage ℓ z) :
    f.road.momentum ℓ z = f.dSum ℓ.D z + f.eSum ℓ.E z + f.gSum ℓ.G z :=
  f.road.momentum_eq_read _ _
    (fun _ hl => (g.d_space (h.d _ hl)).atZ near_dCell)
    (fun _ hi => (g.e_space (h.e _ hi)).atZ (.disc ..))
    (fun j _ => (g.g_space h.glow j).atZ (.disc ..))

theorem decompose [ArcTheory] (h : f.RigStage ℓ z) :
    f.road.momentum ℓ z = f.dSum ℓ.D z + f.eSum ℓ.E z + f.gSum ℓ.G z :=
  g.wake_decompose (h.wake g)

theorem space_deck_all (ℓ) {y} (hy : f.c.DeckY y) :
    ∃ t, Turn t ∧ ∀ q, Price (0.01 * f.c.ω) q.1 →
      f.road.space ℓ (q + (0,y)) = f.road.space ℓ q + t := by
  have h0 : Turn 0 := by simp [Turn]
  induction ℓ using Register.Label.supported_induction with
  | zero => exact ⟨0, h0, by simp⟩
  | add a b ha hb =>
    obtain ⟨t, ht, et⟩ := ha
    obtain ⟨s, hs, es⟩ := hb
    refine ⟨t + s, by rw [Turn, add_div]; exact IntK.add ht hs, fun q h => ?_⟩
    rw [Road.space_add, Road.space_add, et q h, es q h, add_add_add_comm]
  | neg a ha =>
    obtain ⟨t, ht, et⟩ := ha
    refine ⟨-t, by rw [Turn, neg_div]; exact IntK.neg ht, fun q h => ?_⟩
    rw [Road.space_neg, Road.space_neg, et q h, neg_add]
  | beam l _ =>
    rw [Road.space_beam_one]
    exact ⟨0, h0, fun q _ => ((g.rays l).deck hy q).trans (add_zero _).symm⟩
  | note i _ =>
    rw [Road.space_note_one]
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨0, h0, fun q _ => ((g.orchestra.valid i).space_deck ht q).trans (add_zero _).symm⟩
  | primary j _ =>
    rw [Road.space_primary_one]
    obtain ⟨t, ht, e⟩ := g.nails.deck j y hy
    refine ⟨t, ht, fun q h => ?_⟩
    rw [Prod.mk_add_mk, add_zero]
    exact e _ _ h

include v in
theorem wake_deck [ArcTheory] (h : f.WakeStage ℓ z) {y} (hy : f.c.DeckY y) :
    f.road.momentum ℓ (z + (0, 0, y)) = f.road.momentum ℓ z := by
  obtain ⟨_, -, he⟩ := g.space_deck_all ℓ hy
  exact Chirp.deck_shift (χ := f.road.chirp ℓ) ((g.wake_space v h).atZ near_dCell)
    ((near_glow h.glow).mono he) _

end Won
end Gateway

/-! ## Liftability with moving labels -/

omit [Request] [Design] [Forecast] in
private theorem lift_atom {I R X Y : Type} [Reps I R] [DiscreteZ I] [Reps X Y]
    {s : Set (X × Place)} {W : X × Place → Word I} {F : I → Chance.Covector}
    {a : Set (I × Place)} (w : LiftsOn W s) (h : LiftsOn (Function.uncurry F) a)
    (k : ∀ x ∈ s, ∀ i, W x i ≠ 0 → (i,x.2) ∈ a) :
    LiftsOn (fun x => (W x).dot fun i => F i x.2) s :=
  w.word_dot (h.comp (LiftsOn.id.snd.pair LiftsOn.id.fst.snd)
    fun _ hz => k _ hz.1 _ (Finsupp.mem_support_iff.mp hz.2))

section

variable [TransferTheory] [FilterTheory]

theorem Chirp.lift_momentum (c : Chance) {A R : Type} [Reps A R]
    (χ : A → Chirp) {S : Set (A × Place)} {d : ℝ}
    (hf : Lifts fun i => (χ i).freq) (ht : Lifts fun i => (χ i).tone)
    (hs : Lifts fun z : A × _ => (χ z.1).space z.2)
    (hol : ∀ z ∈ S, Hol (χ z.1).space (disc d z.2.2)) :
    LiftsOn (fun z => c.momentum (χ z.1) z.2) S := by
  have hd u : LiftsOn (fun z => difZ (χ z.1).space z.2.2 u) S :=
    LiftsOn.difZ_family ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post hs)
      hol LiftsOn.id.snd.snd (.const u)
  apply LiftsOn.pi; intro i; fin_cases i
  · exact ((LiftsOn.id.fst.post ht).mul (.const _)).mul (.const _)
  · exact ((LiftsOn.id.fst.post hf).mul (.const _)).div (.const 3) (by intros; norm_num)
  · exact hd _
  · exact hd _

namespace Gateway.Won
variable {f : Gateway} (g : f.Won) (v : f.c.Valid)
include g

include v in
theorem lift_dAtom :
    LiftsOn (Function.uncurry f.dAtom) {z | f.BeamStage z.1 z.2} := by
  refine Chirp.lift_momentum f.c (d := f.c.ω) _ ?_ g.travel.tone g.travel.space ?_
  · exact (LiftsOn.const 0).congr fun l _ => (g.rays l).freq.symm
  · intro z hz
    exact (g.d_space hz).mono (disc_dCell v ((g.rays _).here le_rfl hz).depth)

theorem lift_eAtom :
    LiftsOn (Function.uncurry f.eAtom) {z | f.NoteStage z.1 z.2} :=
  Chirp.lift_momentum f.c (fun i => (f.front i).chirp)
    (S := {z | f.NoteStage z.1 z.2}) g.orchestra.freq g.orchestra.tone g.orchestra.space
    (fun _ h => g.e_space h)

theorem lift_gAtom :
    LiftsOn (Function.uncurry f.gAtom) {z | f.GlowStage z.2} :=
  Chirp.lift_momentum _ _ g.nails.freq g.nails.tone g.nails.space
    (fun _ h => g.g_space h _)

include v

theorem liftMomentumRig [ArcTheory] :
    LiftsOn (Function.uncurry f.road.momentum) {p | f.RigStage p.1 p.2} := by
  let S := {p : f.register.Label × Place | f.RigStage p.1 p.2}
  have L : LiftsOn Prod.fst S := LiftsOn.id.fst
  have hd : LiftsOn (fun p => f.dSum p.1.D p.2) S :=
    lift_atom L.labelD (g.lift_dAtom v) (fun _ h => (RigStage.wake h g).d)
  have he : LiftsOn (fun p => f.eSum p.1.E p.2) S :=
    lift_atom L.labelE g.lift_eAtom (fun _ h => (RigStage.wake h g).e)
  have hg : LiftsOn (fun p => f.gSum p.1.G p.2) S :=
    lift_atom L.labelG g.lift_gAtom (fun _ h _ _ => RigStage.glow h)
  exact ((hd.add he).add hg).congr fun _ h => (g.decompose h).symm

end Gateway.Won
end

/-! ## Summing a sector -/

namespace Rivets

omit [Request] [Design] [Forecast]

variable {A V : Type} [AddCommGroup V] [Module K V] (w : Word A)

theorem sum_smul (f : A → V) (r : K) :
    r • w.dot f = w.dot fun i => r • f i :=
  w.map_dot (AddMonoidHom.mk' _ (smul_add r)) f

theorem sum_smul' (f : A → K) (v : V) :
    w.dot f • v = w.dot fun i => f i • v :=
  w.map_dot (AddMonoidHom.mk' (fun r : K => r • v) (fun a b => add_smul a b v)) f

omit [Zoom] [Module K V] in
theorem sum_sub (f g : A → V) :
    w.dot f - w.dot g = w.dot (fun i => f i - g i) :=
  (w.dot_sub f g).symm

variable [Prices V]

theorem price_sum [PriceGroup V] [PriceSMul K V] {p : ℝ} {f : A → V}
    (h : ∀ i, w i ≠ 0 → Price p (f i)) : Price p (w.dot f) := by
  apply Price.sum
  intro i hi
  simpa only [zero_add, Int.cast_smul_eq_zsmul] using
    (Price.intCast (A := K) (w i)).smul (h i (Finsupp.mem_support_iff.mp hi))

theorem high_sum [PriceGroup V] [PriceSMul K V] {p : ℝ} {f : A → V}
    (h : ∀ i, w i ≠ 0 → High p (f i)) : High p (w.dot f) := by
  apply High.sum
  intro i hi
  simpa only [zero_add, Int.cast_smul_eq_zsmul] using
    (Price.intCast (A := K) (w i)).smul_high (h i (Finsupp.mem_support_iff.mp hi))

theorem hol_sum [Arcs V] [Cart V] {X : Type} [Arcs X] {U : Set X} {f : X → A → V}
    (h : ∀ i, w i ≠ 0 → Hol (fun x => f x i) U) :
    Hol (fun x => w.dot (f x)) U := by
  apply Hol.sum
  intro i hi
  simpa only [Int.cast_smul_eq_zsmul] using
    (Hol.const (w i : K)).smul (h i (Finsupp.mem_support_iff.mp hi))

end Rivets

omit [Request] [Design] [Forecast] in
theorem Glider.Bright.fee {x} (h : Glider.Bright x) : ExactPrice 0 x :=
  ⟨h.1.price, fun e => h.2 e.shadows⟩

namespace Gateway
open scoped DPrice
open Rivets

variable {f : Gateway} {z : Place} {ℓ : f.register.Label}
variable (g : f.Won) (v : f.c.Valid)

namespace RigStage

theorem length (h : f.RigStage ℓ z) (g : f.Won) :
    ℓ.size ≤ f.c.m.v 241.49 := by
  refine (h.live.toAllowed.size g.bound).trans ?_
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  xpay []

theorem local_word (h : f.RigStage ℓ z) (g : f.Won) (v : f.c.Valid) (hne : ℓ.G ≠ 0) :
    ∃ i, Glider.LocalWord f.toKiosk i ℓ.G := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hne
  exact ⟨j.1, fun _ hk => g.good.halo_unique v.room (h.live.halo hk) (h.live.halo hj)⟩

theorem e_leaf (h : f.RigStage ℓ z) (g : f.Won) (hne : ℓ.E ≠ 0) :
    ∃ i n, n ≠ 0 ∧ f.NoteStage i z ∧ ℓ.E = Finsupp.single i n := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  refine ⟨i, _, hi, (h.wake g).e i hi, ?_⟩
  ext j
  obtain rfl|hj := eq_or_ne i j
  · exact (Finsupp.single_eq_same).symm
  · rw [Finsupp.single_eq_of_ne hj.symm]
    exact not_ne_iff.mp fun a => hj (g.orchestra.solo (h.live.outer hi) (h.live.outer a))

end RigStage

/-- Local glider contribution: with spelled-out size and width. -/
structure Glare (f : Gateway) (G : Chance.Covector) : Prop where
  wide {z : Place} : f.GlowStage z → Hol G (Set.univ ×ˢ f.gCell z)
  price {z : Place} : f.GlowStage z → Price (-f.c.gleamFee) (mon f.c.ω • G z)

/-- Exact primary direction to leading order. Used at just the center of a hood. -/
def Glint (f : Gateway) (G : Chance.Covector) (z : Place) : Prop :=
  ∃ q : K, ExactPrice 0 q ∧ Price (0.39 * f.c.ω)
    (mon f.c.ω • G z - q • f.c.apex (mid z))

theorem glare_mira {A i} (h : f.Mira i A) : f.Glare (A ∘ Prod.snd) where
  wide hg := (h.wide _ hg).comp Hol.id.snd (fun _ h => h.2)
  price hg := h.price _ hg

theorem glint_mira {A i} (h : f.Mira i A) (hx : f.c.Halo (f.xSlot i) z.2.1) :
    f.Glint (A ∘ Prod.snd) z :=
  h.focus (u := mid z) hx

namespace Won
variable (geo : Glider.Geometry f) [ArcTheory]
include g geo

theorem glare_sum (w : Word f.Glider) : f.Glare (f.gSum w) where
  wide hg := hol_sum w (fun j _ => g.gAtom_hol hg j)
  price {z} hg := by
    rw [gSum, sum_smul]
    refine price_sum w fun j _ => ?_
    rw [g.gAtom_bridge hg (u := mid z) rfl j]
    exact geo.momentum hg j

include v

theorem glint_sum (h : f.RigStage ℓ z) (hne : ℓ.G ≠ 0) :
    f.Glint (f.gSum ℓ.G) z := by
  obtain ⟨_, local_word⟩ := h.local_word g v hne
  have hl : ℓ.G.len ≤ f.c.m.v 242.1 :=
    ℓ.size_G.trans ((h.length g).trans (by rw [← Nat.cast_le (α := ℝ)]; xpay []))
  refine ⟨_, (geo.clear local_word hl hne).1.fee, ?_⟩
  rw [gSum, sum_smul, sum_smul', sum_sub]
  refine price_sum _ fun j hj => ?_
  rw [g.gAtom_bridge h.glow (u := mid z) rfl]
  exact (geo.focus (h.live.halo hj)).direction.mono (by xpay f.c.y.pos [])

end Won

@[simp] theorem dSum_zero : f.dSum 0 = 0 := by ext; simp [dSum]
@[simp] theorem eSum_zero : f.eSum 0 = 0 := by ext; simp [eSum]
@[simp] theorem gSum_zero : f.gSum 0 = 0 := by ext; simp [gSum]

theorem Glare.raw_price {G} (h : f.Glare G) (hz : f.GlowStage z) :
    Price (-f.c.ω - f.c.gleamFee) (G z) := by
  simpa only [sub_eq_add_neg, inv_smul_smul₀ (mon_pos _).ne'] using
    (ExactPrice.mon f.c.ω).inv.price.smul (h.price hz)

theorem Glint.axis {G} (h : f.Glint G z) (hz : f.GlowStage z)
    (geo : Glider.Geometry f) :
    Low (-f.c.ω + f.c.gleamFee) (G z 1) := by
  obtain ⟨q, hq, e⟩ := h
  have d : Price (0.39 * f.c.ω) (mon f.c.ω * G z 1 - q * f.c.apex (mid z) 1) := e.apply 1
  rw [← inv_mul_cancel_left₀ (mon_pos f.c.ω).ne' (G z 1)]
  dprice (menu := f.c.m) f.c.y.pos [hq, d, (geo.apex (u := mid z) hz).axis]

theorem Usable.gliding_price [ArcTheory] (u : f.Usable) (h : f.RigStage ℓ z)
    (hℓ : ℓ.Gliding) :
    Price (-f.c.ω - f.c.gleamFee) (f.road.momentum ℓ z) ∧
      Low (-f.c.ω + f.c.gleamFee) (f.road.momentum ℓ z 1) := by
  simpa only [u.won.decompose h, hℓ.noD, hℓ.noE, dSum_zero, eSum_zero, Pi.zero_apply,
    add_zero, zero_add] using And.intro ((u.won.glare_sum u.geometry ℓ.G).raw_price h.glow)
      ((u.won.glint_sum u.valid u.geometry h hℓ.hasG).axis h.glow u.geometry)

end Gateway

/-! ## Cauchy estimates on a station -/

namespace Rivets
variable [ArcTheory] {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
variable {z : Place} {F : Place → V} {r p : ℝ}

theorem dp_fee (h : Hol F (Set.univ ×ˢ disc r z.2))
    (hp : ∀ x : Place, x.2 ∈ disc r z.2 → Price p (F x))
    (c : Chance) (i) : Price (p - r) (c.dp i F z) :=
  price_difZ h (fun x hx => hp x hx.2) fun t ht => ⟨trivial, add_mem_disc (by
    have a : Price 0 (c.velocity i).2 := by
      rw [Chance.velocity_eq]
      fin_cases i <;> simp <;> zprice []
    exact (ht.smul_price a).mono (add_zero _).symm.le)⟩

omit [Request] [Design] [Forecast] in
theorem delta_fee (h : Hol F (Set.univ ×ˢ disc r z.2))
    (hp : ∀ x : Place, x.2 ∈ disc r z.2 → Price p (F x))
    {q} (e : r < q) {x : Place} (hd : Price q (x.2 - z.2)) :
    Price (p + (q - r)) (F x - F z) := by
  refine h.price_sub_scaled (fun y hy => hp y hy.2) ⟨trivial, hd.high e⟩
    ⟨trivial, mem_disc_self⟩ ?_
  intro t ht
  refine ⟨trivial, add_mem_disc ?_⟩
  exact ((mem_delta.mp ht).smul_price ((Price.mon _).smul hd)).mono (by linarith only)

end Rivets

namespace Gateway
variable {f : Gateway} {z : Place} {G : Chance.Covector}

theorem glow_move (hz : f.GlowStage z) {x : Place} (hx : x.2 ∈ f.gCell z) :
    f.GlowStage x := by
  have e : Price (0.01 * f.c.ω) (x.2.1 - z.2.1) :=
    (High.fst hx).price.mono (by xpay f.c.y.pos [])
  unfold GlowStage; simpa using e.add hz

theorem Glare.hol (h : f.Glare G) (hz : f.GlowStage z) : HolAt G z :=
  (h.wide hz).atZ (.prod .univ (.disc ..))

variable [ArcTheory]

theorem Glare.dp (h : f.Glare G) (hz : f.GlowStage z) (i) :
    Price (-1.021 * f.c.ω) (f.c.dp i G z) :=
  (Rivets.dp_fee (h.wide hz) (fun _ hx => h.raw_price (glow_move hz hx)) _ _).mono
    (by xpay f.c.y.pos [])

theorem Glare.change (h : f.Glare G) (hz : f.GlowStage z)
    {x : Place} (hx : Price (0.2 * f.c.ω) (x.2 - z.2)) :
    Price (-f.c.ω + 0.17 * f.c.ω) (G x - G z) :=
  (Rivets.delta_fee (h.wide hz) (fun _ hx => h.raw_price (glow_move hz hx))
    (by xpay f.c.y.pos []) hx).mono (by xpay f.c.y.pos [])

end Gateway

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
