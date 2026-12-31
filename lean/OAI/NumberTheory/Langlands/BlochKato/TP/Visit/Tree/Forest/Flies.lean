module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest.Payload
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Owns.OwnAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.FlyAPI

/-!
# Flight laws

Finish specifying compatibility of the two roles (spectator and active axis)
and the long and back estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest

open Gait Studio

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {J : Type} [Fintype J]
  {d : Desk K} {B : Braid D dye} {T : TanShift D.E} {r : Echo.Radar K J}
  {S : Finset (Place ℚ)}

variable (F : Forest d B T r S) {v u : Pin}

open Airlift

/-! The rectangles for the two transfer estimates. -/

theorem sun_vol (v) (h : ℕ) :
    boxVol D.b ((F.roll v).sun F.x h) ≤ max 1 F.V * h := by
  rw [F.sun_trunk, F.spins_trunk.vol D.pos _ (by simp), Purse.span_pay, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right 1 F.V) (by positivity)

theorem seat_eq (v i) (h : ℕ) :
    seat (F.roll v) (F.eye i) F.x h = F.beam i h (F.purse.pay v 1) := by
  obtain ⟨sp,_⟩ := F.spins_beam i (h := h) (by positivity)
  simp only [seat, F.span_width, Purse.pay]
  change F.beam i h v - Finsupp.single F.x (Pole.pin K ((_ - _) • F.purse.q)) = _
  rw [sp.step (v + _), sp.step v, map_add, Finsupp.single_add, ← add_assoc,
    ← neg_sub (span v) 1, neg_smul, map_neg, Finsupp.single_neg, sub_eq_add_neg]

theorem seat_vol (v i) (h : ℕ) :
    boxVol D.b (seat (F.roll v) (F.eye i) F.x h) ≤ max 1 F.V * h := by
  obtain ⟨sp,z⟩ := F.spins_beam i (h := h) (by positivity)
  rw [F.seat_eq, sp.vol D.pos _ (by simp), Purse.span_pay, z, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right 1 F.V) (by positivity)

theorem high_mem (v h z s) :
    z ∈ F.flight.High v h s ↔ F.raw v h z ∈ (F.stock _).ball s.toNNReal :=
  F.cast_ball _ _ _

def marking (v i) (h : ℕ) : F.sol v →ₗ[T.target.R] F.Pack (seat (F.roll v) (F.eye i) F.x h) :=
  F.cut _ _ (spur (F.beam i h v) F.x 1) ∘ₗ
    F.harvest v (F.eye i) h ∘ₗ F.full v

theorem lite_mem (pos : 0 < span v) (i h z s) :
    z ∈ F.flight.Lite i h v s ↔ F.marking v i h z ∈ (F.stock _).ball s.toNNReal := by
  let w := F.beam i h v - Finsupp.single F.x (Pole.pin K Pin.H)
  have ew : spur (F.beam i h v) F.x 1 = w := by simp [spur, crown, w]
  have read : F.flight.read i h v z = F.cast (F.seat_eq v i h) (F.marking v i h z) := by
    change F.cut _ _ w (F.look v i h z) = _
    erw [← F.full_look pos]
    exact F.cast_cut rfl (F.seat_eq v i h) ew _
  rw [Flight.Lite, Set.mem_preimage, read]
  exact F.cast_ball ..

theorem full_grow (pos : 0 < span u) (le : u ≤ v) (z i k j) :
    F.full v (F.grow u v z) (F.eye i) k j = B.rise T _ _ (F.full u z (F.eye i) k j) := by
  rw [F.full_apply (pos.trans_le (span_mono le)), F.full_apply pos, F.grow_val pos le]
  rfl

variable (G : Forest d B T r r.S)

theorem xdark (ow : Owns B T r) (pos : 0 < span v) (z) :
    Airlift.dark _ B T G.x (G.full v z) :=
  ow.own (G.plays pos) G.center (G.inside 0) (G.full_ok z) (G.full_blind pos z 0)

theorem suffix_eq (ow : Owns B T r) (pos : 0 < span u) {j k : ℝ}
    (hj : 0 ≤ j) (hk : 0 ≤ k) (z) :
    G.spareLook (u+j • Pin.H) (k+j) (G.grow u _ z) = G.rise _ _ (G.spareLook u k z) := by
  set v := u + j • Pin.H
  have le : u ≤ v := le_add_of_nonneg_right (smul_nonneg hj Pin.H_nonneg)
  have pos' := pos.trans_le (span_mono le)
  have e : G.rise _ _ (G.raw u k z) = G.raw v (k+j) (G.grow u v z) :=
    funext (ow.dawnRise (G.plays pos) G.center (G.inside 0) (G.full_ok z)
      (G.plays pos') G.center (G.inside 0) (G.full_ok _)
      (G.spare 0).symm (G.suffixDesk u hj) hk
      (G.xdark ow pos _) (G.xdark ow pos' _)
      (fun l b => (G.full_grow pos le z 0 l b).symm))
  unfold spareLook
  rw [LinearMap.comp_apply, LinearMap.comp_apply, G.cast_rise _ (G.sun_trunk v (k+j)), e]

theorem flies (ow : Owns B T r) (fp : Flightpath B T r.S r) : G.flight.Laws where
  pref v k l hv _ le z :=
    (G.spare_cut (zero_lt_one.trans_le hv) (by positivity) (by exact_mod_cast le) z).symm
  suffix w v j k l hw ev hk el z := by
    subst v l
    change G.spareLook _ (↑(k+j)) (G.grow _ _ z) = G.rise _ _ (G.spareLook _ (↑k) z)
    rw [Nat.cast_add]
    exact G.suffix_eq ow (zero_lt_one.trans_le hw) (by positivity) (by positivity) z
  long a ha := by
    obtain ⟨C,hC,long⟩ := fp.long ha (le_max_left 1 G.V)
    refine ⟨C,hC,?_⟩
    intro h hh H hH v hv
    have pos := zero_lt_one.trans_le hv
    apply Point.Force.h_le
    intro z hz
    have cover : shelter _ B T (G.eye 0) a (G.full v z) := by
      intro k hk
      have t : G.harvest v (G.eye 0) k (G.full v z) ∈
          (G.stock _).ball (a * gust k).toNNReal := by
        erw [G.full_look pos]
        exact hz k hk
      exact t
    have cost := long (G.plays pos) G.center (G.inside 0) (G.spare 0).symm
      (by rwa [G.span_width]) (G.one_width v 0) hh hH (G.sun_vol v h) (G.ready pos _) (G.full_ok z)
      (G.xdark ow pos z) (G.full_blind pos z 0) cover
    exact cost.imp fun m hm => (G.high_mem ..).mpr
      (Set.mem_of_eq_of_mem ((G.raw v h).map_smul (T.target.of m) z) hm)
  back i h a ε hh ha he := by
    obtain ⟨C,hC,back⟩ := fp.back ha (le_max_left 1 G.V) he hh
    refine ⟨C,hC,?_⟩
    intro v hv s R hs le
    have pos := zero_lt_one.trans_le hv
    apply Point.Force.h_le
    rintro z ⟨hx, hy⟩
    have cover : shelter _ B T G.x (a*s) (G.full v z) :=
      fun k hk => (G.high_mem ..).mp (hx k hk)
    have cost := back (G.plays pos) G.center (G.inside i) (G.spare i).symm
      (by rwa [G.span_width]) (G.one_width v i) hs le (G.seat_vol v i h)
      (G.ready pos _) (G.full_ok z)
      (G.xdark ow pos z) (G.full_blind pos z i) cover ((G.lite_mem pos ..).mp hy)
    exact cost.imp fun m hm => (G.lite_mem pos ..).mpr
      (Set.mem_of_eq_of_mem ((G.marking v i h).map_smul (T.target.of m) z) hm)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest
