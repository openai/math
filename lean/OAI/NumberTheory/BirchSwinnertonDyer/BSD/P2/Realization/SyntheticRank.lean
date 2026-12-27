module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Splice.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Fine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Locality
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pane.TransportMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors

/-!
# Integral slot action: collisions and rank comparison

The local calculation has already been done, on slots after evaluation at
a modulus and projection to one cell. Instantiate this via performed actions.
For ranks, sum over active cells and recover raw rank by testing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open _root_.CategoryTheory CategoryTheory P3 Jets P4 Masks Splice SharedCat Log Filter

variable (R : Realization)

lemma rankA_le_of_bitTest {X Y : Raw R.A} (f : X ⟶ Y) {E : ℝ}
    (h : ∀ (n : ℕ) [NeZero n], rk ((R.bitTest n).map f) ≤ E * bits n) :
    R.rankA.raw f ≤ E := by
  apply le_of_tendsto (R.tendsto_rk_test f (fun i : ℕ => i+2) (tendsto_add_atTop_nat 2))
  refine Eventually.of_forall fun i => ?_
  have := h (i+2)
  rw [R.test_rk, R.bitTest_map, bits, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (testLog_pos _)] at this
  rwa [rk_test, div_le_iff₀ (testLog_pos _), testLog_eq (by omega)]

variable [R.World] (x : ℝ) (n : ℕ) [NeZero n]

/-- Motion on a tested wire. -/
def testCue : R.Operator x →+* Masks.Operator (R.theatre x n) :=
  (Sat.Transfer.map (R.sWire x) (RawOver.forget _ ⋙ R.bitTest n)).action

lemma mirrors {Z : Sector} {a : R.Operator x} {k c}
    (ha : a.Admits k) (hk : Z.Below k c) :
    Mirrors (R.theatre x n) Z (R.testCue x n a) (R.perform x n a) c := by
  obtain ⟨f,rfl⟩ := ha
  refine Mirrors.sat (T := R.theatre x n) hk (f.map (RawOver.forget _ ⋙ R.bitTest n)) ?_
  intro p y
  exact R.perform_emb x n f le_rfl y

variable {v : Place ℚ} {S U : Pane v}
variable {a : LocallyConstant (PlaceOver v) (R.Operator x)}

lemma allows_testCue (ha : S.Allows U a) : S.Allows U (a.map (R.testCue x n)) :=
  ha.transfer _

lemma bitTest_transport (ha : S.Allows U a) :
    (R.bitTest n).map (S.transport U a).raw = S.transport U (a.map (R.testCue x n)) :=
  Pane.map_transport (RawOver.forget _ ⋙ R.bitTest n) (R.binary_sWire x) ha

lemma rankA_transport {p} (ha : S.Allows U a) (move : S.CanMove p U)
    {E : Pole} (hE : 0 ≤ E)
    (thin : ∀ (n : ℕ) [NeZero n], ∀ᶠ F in atTop, ∀ i : Cells U F,
      Thin (R.theatre x n) (sector U i) (R.testCue x n (a (pt U i)))
        (val p i) (dep S i) (val E i)) :
    R.rankA.raw (S.transport U a).raw ≤ E.width / R.b := by
  apply R.rankA_le_of_bitTest
  intro n hn
  rw [R.bitTest_transport x n ha, div_mul_eq_mul_div, mul_div_assoc, ← R.theatre_factor x]
  exact Splice.rk_transport (R.allows_testCue x n ha) move hE (thin n)

variable (s : PencilSlot) (hs : s.P.Fit) {I J : Type} [Fintype I] [Fintype J]
variable {T : Table s.P s.a I} {T' : Table s.P s.a J} {p p' : Pole}

lemma focus_mirrors (U : Pane v) {y : PlaceOver v} {a : R.Operator x} {d}
    (h : a.AtFee y.lab d) :
    ∀ᶠ i in focus U y, Mirrors (R.theatre x n) (sector U i.2)
      (R.testCue x n a) (R.perform x n a) d := by
  obtain ⟨p,h,e⟩ := h
  filter_upwards [(focus_level U y).eventually (eventually_res U p), focus_val U y p]
    with i rp ep
  exact R.mirrors x n h (fun z hz => ((rp i.2 z hz).trans ep).le.trans e)

lemma focus_actual (U : Pane v) {y : PlaceOver v} {d} (vld : T.Valid) (hd : 0 ≤ d)
    (cheap : ∀ A, (R.mask x s T A).AtFee y.lab d) :
    ∀ᶠ i in focus U y,
      Production (R.deckChart x n s hs T (sector U i.2)) d
        (fun A => R.testCue x n (R.mask x s T A)) := by
  obtain ⟨_,h⟩ := vld
  filter_upwards [(focus_level U y).eventually (R.eventually_light x n s hs h.valid v),
    eventually_all.mpr (fun A => R.focus_mirrors x n U (cheap A))]
    with i light m
  refine ⟨⟨hd, h.dep_pos, h.dep_le, ?_, light i.2 (pt U i.2) (mem U i.2)⟩,
    fun A => (m A).costs, fun dis => ?_, ?_, fun A => ?_⟩
  · change ∑ j, T.dep j / (s.a:ℝ) = 1
    rw [← Finset.sum_div, h.total, div_self (Rat.cast_pos.mpr h.pos).ne']
  · rw [← map_add, ← R.mask_union x s hs h.valid dis]
  · rw [R.mask_univ x s hs h.valid, map_one]
  · exact (m A).range _ _ (R.mask_factors x s hs h.valid A n).hit

include hs

lemma mask_atFee_aux {y : AbsPlace} {d} (h : T.FitsAt y d) (A : Set I) :
    (R.mask x s T A).AtFee (.inl y) d := by
  obtain ⟨p,hp,e⟩ := h.patch hs
  exact ⟨_,R.mask_admits x s hs hp A,e.le⟩

lemma focus_production (U : Pane v) {y : PlaceOver v} {d} (h : T.FitsAt y.val d) :
    ∀ᶠ i in focus U y,
      Production (R.deckChart x n s hs T (sector U i.2)) d
        (fun A => R.testCue x n (R.mask x s T A)) := by
  exact R.focus_actual x n s hs U h.1 h.2.1 (R.mask_atFee_aux x s hs h)

lemma eventually_production (h : T.Admissible p) (U : Pane v) :
    ∀ᶠ F in atTop, ∀ i : Cells U F,
      Production (R.deckChart x n s hs T (sector U i)) (val p i)
        (fun A => R.testCue x n (R.mask x s T A)) := by
  apply of_focus
  intro y hy
  filter_upwards [R.focus_production x n s hs U (h.fitsAt y.val),
    focus_val U y p] with i g e
  rw [e]
  exact g

lemma mask_collision_aux (hT : T.Admissible p) (hT' : T'.Admissible p')
    (hmove : S.CanMove (p+p') U)
    (h : ∀ y ∈ U.region, ∃ A B,
      a y = R.mask x s T A * R.mask x s T' B ∧
      ∀ i ∈ A, ∃ j ∉ B, T.Collides y.val.abs i (T'.pt j) (T'.dep j) (S.depth y.lab)) :
    S.Allows U a ∧ S.transport U a = 0 := by
  have ha : S.Allows U a := by
    refine ⟨hmove.sub, fun y hy => ?_⟩
    obtain ⟨A,B,e,_⟩ := h y hy
    rw [e]
    exact ⟨_, (R.mask_admits x s hs hT A).mul (R.mask_admits x s hs hT' B),
      hmove.le_room y hy⟩
  refine ⟨ha, ?_⟩
  apply (RawOver.forget _).map_injective
  rw [Functor.map_zero, ← R.rankA.raw_eq_zero_iff]
  refine le_antisymm ?_ (R.rankA.raw_nonneg _)
  suffices R.rankA.raw (S.transport U a).raw ≤ (0:Pole).width / R.b by
    simpa only [Pole.width_zero, zero_div] using this
  apply R.rankA_transport x ha hmove le_rfl
  intro n hn
  filter_upwards [R.eventually_production x n s hs hT U,
    R.eventually_production x n s hs hT' U,
    R.eventually_hits x n s hs hT.valid hT'.valid v] with F f g hits i
  obtain ⟨A,B,e,col⟩ := h (pt U i) (region_pt U i)
  rw [e, map_mul]
  refine (f i).collision (g i) A B (fun j hj => ?_)
  obtain ⟨k,hk,c⟩ := col j hj
  exact ⟨k,hk,hits i (pt U i) (mem U i) j k _ c⟩

lemma mask_coupled_aux
    (hmove : S.CanMove p U) {E : Pole} (hE : 0 ≤ E)
    (h : ∀ y ∈ U.region,
      ∃ (T : Table s.P s.a I) (T' : Table s.P s.a J), ∃ A B η,
      T.FitsAt y.val (p y.lab) ∧ T'.FitsAt y.val (p y.lab) ∧
      a y = R.mask x s T A - R.mask x s T' B ∧
      T.Coupled T' y.val.abs A B (S.depth y.lab) (p y.lab) η ∧
      η * (S.depth y.lab + p y.lab) ≤ E y.lab) :
    S.Allows U a ∧ R.rankA.raw (S.transport U a).raw ≤ E.width / R.b := by
  have ha : S.Allows U a := by
    refine ⟨hmove.sub, fun y hy => ?_⟩
    obtain ⟨_,_,A,B,_,l,r,e,_⟩ := h y hy
    rw [e]
    exact ((R.mask_atFee_aux x s hs l A).sub (R.mask_atFee_aux x s hs r B)).mono
      (hmove.le_room y hy)
  refine ⟨ha, R.rankA_transport x ha hmove hE ?_⟩
  intro n hn
  apply of_focus
  intro y hy
  obtain ⟨T,T',A,B,η,l,r,e,cpl,le⟩ := h y hy
  filter_upwards [R.focus_production x n s hs U l, R.focus_production x n s hs U r,
    (focus_level U y).eventually (R.eventually_tracks x n s hs l.1 r.1 v),
    (focus_pt U y).eventually (cpl.near hs),
    focus_lc U y a, focus_val U y p, focus_val U y S.depth, focus_val U y E]
    with i f g track cpl' ea ep ed ee
  rw [ea,e,map_sub,ep,dep,ed,ee]
  exact (f.coupled g (S.depth_nonneg _)
    (track i.2 _ (mem U i.2) A B _ _ η cpl')).mono le

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
