module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XY.Cards
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Organ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Game
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Painting

/-!
# Grids with coded labels

For sufficiently large trials:
Choose a key, i.e. a point on Y killed by the dyadic mesh. Our grid
is all divisions by m, where m is the full modulus (exact power
of 2). In each sector, use period coordinates to label the grid:

* Numerals mod m.
* Centered offset, exact at mesh precision.
* Cleared, this gives integer Betti coordinates of a genuine
  m-torsion point (i.e., representatives for the coordinates mod m).

We also lift any point with sufficiently small coordinates exactly
at mesh precision to such a key sectorwise.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.XY.Post

open Y MW Common P2

set_option autoImplicit false

def level (n : ℕ) : Dyad where
  a := g n
  large := (show 4 ≤ t n by unfold t; omega).trans (t_le_g n)

abbrev Key (n : ℕ) :=
  { y : T Ω // mesh n • y = 0 ∧ (level n).m • y = 0 }

variable {n : ℕ}

def root (n : ℕ) : Key n := ⟨0, by simp⟩

def into : Key n ↪ { x : T Ω // mesh n • x = 0 } :=
  ⟨fun y => ⟨y, y.2.1⟩, fun _ _ e => Subtype.ext (by have := congrArg Subtype.val e; exact this)⟩

scoped instance : Fintype (Key n) :=
  have := finite_fiber _ (mesh_pos n) (0 : T Ω)
  have : Finite (Key n) := Finite.of_injective _ into.injective
  Fintype.ofFinite _

lemma card_key (n : ℕ) : Fintype.card (Key n) ≤ mesh n ^ 2 := by
  have := finite_fiber _ (mesh_pos n) (0 : T Ω)
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective _ into.injective).trans
    (card_fiber _ (mesh_pos n) _).le


abbrev CellIndex (n : ℕ) := Fin ((level n).m ^ 2)

variable (y : Key n)

def grid : Grid (level n) Ω (CellIndex n) :=
  have := finite_fiber _ (level n).m_pos y.val
  let e : CellIndex n ≃ { x : T Ω // (level n).m • x = y.val } :=
    (Finite.equivFinOfCardEq (card_fiber _ (level n).m_pos y.val)).symm
  ⟨y, y.2.2, fun j => e j, Subtype.val_injective.comp e.injective,
    fun j => (e j).2, Nat.card_fin _⟩

open Hol

variable (γ : ArchSector)

/-- Period offset, choosing representatives of norm ≤ 1/2. -/
def offset : Sec Box :=
  ⟨fun γ => (exists_small (liftT γ.emb.toRingHom y.val)).choose, by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(Columns.sectorPts (Y := curve.toGS) y.val).isLocallyConstant.eventually_eq γ]
      with δ e
    exact congrArg (fun x => (exists_small x).choose) e⟩

lemma roll_offset : roll (offset y γ) = liftT γ.emb.toRingHom y.val :=
  (exists_small _).choose_spec.1

lemma small : ‖offset y γ‖ ≤ 1/2 :=
  (exists_small _).choose_spec.2

/-- Its (integral) ticks. -/
def ticks (v : κ) : Sec ℤ :=
  (offset y).map fun x => round ((mesh n : ℝ) * x v)

lemma ticks_eq (v : κ) :
    (ticks y v γ : ℝ) = mesh n * offset y γ v := by
  obtain ⟨z, h⟩ := (roll_eq_zero (mesh n • offset y γ)).mp (by
    rw [map_nsmul, roll_offset, ← map_nsmul, y.property.1, map_zero])
  have := congrFun h v
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  change (round (_:ℝ) : ℝ) = _
  rw [this, round_intCast]

lemma ticks_bound (v : κ) : |(ticks y v γ : ℝ)| ≤ mesh n := by
  rw [ticks_eq, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ mesh n by positivity)]
  have hv := (norm_le_pi_norm (offset y γ) v).trans (small y γ)
  exact mul_le_of_le_one_right (by positivity) (hv.trans (by norm_num))

variable (j : CellIndex n)

lemma cell_exists :
    ∃ c : Cell (level n).m,
      liftT γ.emb.toRingHom ((grid y).p j) = center (offset y γ) c := by
  obtain ⟨f, hf⟩ := ((grid y).map γ.emb.toRingHom).digits (roll_offset y γ).symm
  exact ⟨_, hf j⟩

def cells : Sec (CellIndex n → Cell (level n).m) :=
  LocallyConstant.unflip fun j => ⟨fun γ => (cell_exists y γ j).choose, by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [(offset y).isLocallyConstant.eventually_eq γ,
      (Columns.sectorPts (Y := curve.toGS) ((grid y).p j)).isLocallyConstant.eventually_eq γ]
      with δ a b
    apply center_inj (level n).m_pos (offset y γ)
    change offset y δ = offset y γ at a
    rw [← (cell_exists y γ j).choose_spec, ← a, ← (cell_exists y δ j).choose_spec]
    exact b⟩

lemma image :
    liftT γ.emb.toRingHom ((grid y).p j) = center (offset y γ) (cells y γ j) :=
  (cell_exists y γ j).choose_spec

def label (v : κ) : Sec ℤ :=
  (cells y).map (fun f => (mesh n:ℤ) * (f j v).val) + ticks y v

lemma label_apply (v : κ) :
    label y j v γ = (mesh n:ℤ) * (cells y γ j v).val + ticks y v γ := rfl

lemma roll_label :
    roll (((level n).m:ℝ)⁻¹ • fun v => (label y j v γ : ℝ)) =
      liftT γ.emb.toRingHom (mesh n • (grid y).p j) := by
  rw [map_nsmul, image, center, ← map_nsmul]
  congr 1
  ext v
  simp only [Pi.smul_apply, label_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ticks_eq, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma endpoint_period (m : ℕ) (v : κ → ℤ) :
    curve.mapPts qbarComplex (curve.emptyMotive.endpoint m v) =
      roll ((m:ℝ)⁻¹ • fun i => (v i : ℝ)) := by
  rw [OneMotive.map_endpoint, roll_apply, map_smul period, period_cast, expC_apply]
  congr 1
  apply z.injective
  rw [map_smul, LinearEquiv.apply_symm_apply, Complex.real_smul]
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rfl

lemma anchor_endpoint :
    curve.emptyMotive.endpoint (level n).m (fun v => label y j v 1) =
      mesh n • (grid y).p j := by
  apply OneMotive.HasEndpoints.injective
  rw [endpoint_period]
  exact roll_label y 1 j

lemma transform :
    curve.emptyMotive.Transform γ.gal (level n).m
      (fun v => label y j v 1) (fun v => label y j v γ) := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  apply OneMotive.HasEndpoints.injective
  rw [← Columns.pts_emb, anchor_endpoint, endpoint_period]
  exact roll_label y γ j


private lemma codes_of_transform (p : Nat.Primes) (k : ℕ) (φ : κ → Sec ℤ)
    (h : ∀ γ : ArchSector, curve.emptyMotive.Transform γ.gal (p.val^k)
      (fun v => φ v 1) (fun v => φ v γ)) (v : κ) :
    letter.Codes p k (fun i => φ i 1) v (φ v) := by
  intro γ
  have e := Columns.red_transform (h γ)
  change _ = Matrix.mulVec (letter.stamp p k γ.gal) (fun i => (φ i 1 : ZMod _)) at e
  refine Eq.trans ?_ (congrFun e.symm v)
  unfold Matrix.mulVec dotProduct
  exact Finset.sum_congr rfl fun i _ => zsmul_eq_mul' _ _

lemma coded (v : κ) :
    letter.Codes ⟨2, Nat.prime_two⟩ (g n) (fun i => label y j i 1) v (label y j v) :=
  codes_of_transform ⟨2, Nat.prime_two⟩ (g n) (label y j) (fun γ => transform y γ j) _

lemma offset_eq {v : Box} (h : liftT γ.emb.toRingHom y.val = roll v) (hv : ‖v‖ < 1/2) :
    offset y γ = v := by
  have e : ‖offset y γ - v‖ < 1 :=
    (norm_sub_le ..).trans_lt (by linarith [small y γ])
  obtain ⟨z, hz⟩ := (roll_eq_zero (offset y γ - v)).mp
    (by rw [map_sub, roll_offset, h, sub_self])
  rw [hz] at e
  rw [← sub_eq_zero, hz]
  ext i
  have hi : |(z i : ℝ)| < 1 :=
    (norm_le_pi_norm (fun i => (z i : ℝ)) i).trans_lt e
  have : |z i| < 1 := by exact_mod_cast hi
  rw [abs_lt] at this
  simpa using congrArg ((↑) : ℤ → ℝ) (show z i = 0 by omega)

lemma offset_root (n : ℕ) : offset (root n) γ = 0 :=
  offset_eq _ _ (by simp [root]) (by simp)

lemma seek {v : Box} (hv : ‖v‖ < 1/2)
    (m : mesh n • roll v = 0) (hm : mesh n ∣ (level n).m) :
    ∃ y : Sec (Key n), ∀ γ, offset (y γ) γ = v := by
  have : NeZero (mesh n : Ω) := ⟨by exact_mod_cast (mesh_pos n).ne'⟩
  have hit (γ : ArchSector) :
      ∃ y : Key n, liftT γ.emb.toRingHom y.val = roll v := by
    obtain ⟨x, hx⟩ := (curve.bijective_ntors_map γ.emb.toRingHom
      γ.emb.comp_algebraMap (mesh n)).2 ⟨roll v, ntors.mem_iff.mpr m⟩
    have h := ntors.mem_iff.mp x.property
    refine ⟨⟨x, h, ?_⟩, congrArg Subtype.val hx⟩
    rcases hm with ⟨m', e⟩
    rw [e, mul_comm, mul_smul, h, smul_zero]
  choose y hy using hit
  refine ⟨⟨y, ?_⟩, fun γ => offset_eq _ _ (hy γ) hv⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro γ
  filter_upwards [(Columns.sectorPts (Y := curve.toGS) (y γ).val).isLocallyConstant.eventually_eq γ]
    with δ e
  exact Subtype.ext (liftT_injective _ ((hy δ).trans (e.trans (hy γ)).symm))

end BSD.P4.XY.Post

end

/-!
# Geometry of the masks

All keys work at once. We may also use different keys in different sectors.
Read off the uniform coupling, arch fee and (for near-target families)
marker estimates. Then get the slot rank estimate for bit differences.

Thus digit Pace: low slot rank pays for amplification.
-/

@[expose] public noncomputable section

namespace BSD.P4.XY.Post

open Y MW Hol P2 Masks Filter

variable (s : Suite)

abbrev pipe (n : ℕ) := s.pipe (level n)

abbrev u (n : ℕ) : ℚ := depth (d n)

lemma deep (n : ℕ) : 0 < u n :=
  have := d_pos n
  one_div_pos.mpr (pow_pos (by positivity) _)

@[instance_reducible]
def loft (n : ℕ) : Loft where
  slot := ⟨_, (pipe s n).coded, _, (level n).width_pos (deep n), 0⟩
  fit := (pipe s n).fit
  tag := rfl
  J := Log.Shape.of (CellIndex n)

variable {n : ℕ} (y : Key n)

abbrev table : Table (loft s n).slot.P (loft s n).slot.a (loft s n).J :=
  (pipe s n).table (u n) (grid y)

lemma admissible : (table s y).Admissible (Pole.uniform (s.fare.bill (level n) (u n))) :=
  s.pays _ (grid y) (deep n)

lemma valid : (table s y).Valid :=
  ⟨_, admissible s y⟩

def whole : Spot (loft s n) :=
  (cells y).map fun f => ⟨_, valid s y, fun j v => (f j v).val⟩

def patch {α β : Type*} (x : Sec α) (f : α → Sec β) : Sec β :=
  ⟨fun γ => f (x γ) γ, by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro γ
    filter_upwards [x.isLocallyConstant.eventually_eq γ,
      (f (x γ)).isLocallyConstant.eventually_eq γ] with δ e h
    exact (congrArg (fun k => f k δ) e).trans h⟩

def spot (x : Sec (Key n)) : Spot (loft s n) :=
  patch x (whole s)

lemma patch_const {α β : Type*} (a : α) (f : α → Sec β) :
    patch (LocallyConstant.const _ a) f = f a := rfl

lemma spot_const : spot s (LocallyConstant.const _ y) = whole s y := patch_const y (whole s)

lemma shade (γ v h) :
    ((grid y).map γ.emb.toRingHom).Shade {d | (d v).val.testBit h}
      (offset y γ) ((whole s y γ).shade v h) :=
  fun j => ⟨_, image y γ j, Iff.rfl⟩

lemma digit (γ v h) :
    ((grid y).map γ.emb.toRingHom).Digit v h ((whole s y γ).shade v h) :=
  ⟨_, (small y γ).trans (by norm_num), shade s y γ v h⟩

lemma coupled (x y : Sec (Key n)) (γ v h)
    {j c : ℝ} (hj : 0 ≤ j) (hc : 0 ≤ c) :
    let a := spot s x γ
    let b := spot s y γ
    a.table.Coupled b.table (ArchSector.toPlace γ).val.abs
      (a.shade v h) (b.shade v h) j c (loss s.C (u n) h j c) := by
  exact ⟨ℂ, inferInstance, inferInstance, γ.emb.toRingHom, fun z => (ArchSector.toPlace_abs γ z).symm,
    s.couples (level n) _ (grid (x γ)) (grid (y γ)) (deep n) v h
      (digit s (x γ) γ v h) (digit s (y γ) γ v h) hj hc⟩

lemma marked (h : Tracks (pipe s n) (d n)) (x : ℂ → Sec (Key n))
    (hx : ∀ z : ℂ, ‖z‖ ≤ ((D n)^4)⁻¹ → ∀ γ,
      ‖offset (x z γ) γ - period.symm z‖ ≤ Real.exp (-((d n:ℝ)^25))) :
    Marks (fun z => spot s (x z)) n := by
  intro γ α _ f hf v k
  exact h γ.emb.toRingHom {d | (d v).val.testBit k} f (fun j => grid (x (f j) γ)) _
    (fun j => ⟨_, hx _ (hf j) γ, shade s _ γ v k⟩)

abbrev bill (n : ℕ) := s.fare.bill (level n) (u n)

lemma u_eq (n : ℕ) : (u n : ℝ) = 1 / (d n : ℝ)^5 := by
  simp [u, depth]

open Bead

lemma fits (x : Sec (Key n)) :
    (spot s x).Fits (bill s n infinity) := by
  intro γ
  have := (admissible s (x γ)).fitsAt (ArchSector.toPlace γ).val
  rw [Pole.uniform_inl, (ArchSector.toPlace γ).property] at this
  exact this

def Light (n : ℕ) : Prop := bill s n infinity ≤ ((D n)^3)⁻¹

abbrev ash (n : ℕ) := bill s n infinity

lemma ash_eq (n : ℕ) : ash s n = (u n : ℝ) * s.fare.base infinity := by
  simp [ash, bill, Fare.bill, infinity]

lemma light : ∀ᶠ n in atTop, Light s n := by
  filter_upwards [((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_d)).eventually
      (eventually_ge_atTop (s.fare.base infinity))] with n hn
  change _ ≤ (d n : ℝ)^2 at hn
  change ash s n ≤ _
  rw [ash_eq, u_eq, one_div]
  have hd : (0 : ℝ) < d n := by exact_mod_cast d_pos n
  rw [inv_mul_le_iff₀ (pow_pos hd _), ← div_eq_mul_inv, le_div_iff₀ (pow_pos (Hol.D_pos n) _)]
  change s.fare.base infinity * _ ≤ _
  apply (mul_le_mul_of_nonneg_right hn (pow_nonneg (Hol.D_pos n).le _)).trans
  rw [show 5 = 2+3 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Hol.D_pos n).le (Hol.D_le_N n) _) (by positivity)

variable {s}

lemma Light.fits (h : Light s n) (x : Sec (Key n)) :
    (spot s x).Fits (((D n)^3)⁻¹) :=
  fun γ => (Post.fits s x γ).mono h

lemma Light.le_one (h : Light s n) : ash s n ≤ 1 :=
  h.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_D n)))

lemma ash_nonneg (s : Suite) (n : ℕ) : 0 ≤ ash s n := by
  rw [ash_eq]
  exact mul_nonneg (by exact_mod_cast (deep n).le) (s.fare.nonneg _)

open P5.Lie _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {B : Bead C} (r : B.Rail 1)

def margin (s : Suite) (n j : ℕ) : ℝ :=
  Real.sqrt (1 + (j + 2 * ash s n) / u n)

private lemma diff {L : Loft} (x y : Spot L) (v m γ) :
    airmail (B.flow (x.bit B v m - y.bit B v m)) (ArchSector.toPlace γ) =
      C.R.mask B.axis L.slot (x γ).table ((x γ).shade v m) -
        C.R.mask B.axis L.slot (y γ).table ((y γ).shade v m) := by
  change B.flow _ (ArchSector.toPlace.symm _) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

lemma rank (h : Light s n) (x y : Sec (Key n))
    (v : κ) (m k l j : ℕ) (hl : k+1 ≤ l) :
    C.R.rankA.raw (r.slip k l j
      ((spot s x).bit B v m - (spot s y).bit B v m)) ≤
    s.C * margin s n j * (j + ash s n) * C.R.b⁻¹ / 2^m := by
  let c := ash s n
  have hc : 0 ≤ c := ash_nonneg s n
  let e : Pole := c • Pole.atBase infinity
  have he (y : PlaceOver infinity) : e y.lab = c := by simp [e]
  have hr : c ≤ r.height l - r.height k :=
    h.le_one.trans (by simpa using r.diff hl)
  have hm := can_move (fun y => (he y).le.trans hr) j
  have he' : 0 ≤ (loss s.C (u n) m j c * (j+c)) • Pole.atBase infinity := by
    have := s.pos
    exact smul_nonneg (by unfold loss; positivity) (Pole.atBase_nonneg _)

  refine (C.R.mask_coupled_local B.axis (loft s n).slot
    (I := (loft s n).J) (J := (loft s n).J)
    (a := airmail (B.flow ((spot s x).bit B v m - (spot s y).bit B v m)))
    (loft s n).fit hm he' ?_).2.trans ?_
  · intro z _
    obtain ⟨γ, rfl⟩ := ArchSector.toPlace.surjective z
    simp only [he, pane_depth, Pole.smul_apply]
    refine ⟨_, _, _, _, _, fits s x γ, fits s y γ, ?_,
      coupled s x y γ v m (by positivity) hc, ?_⟩
    · exact diff (spot s x) (spot s y) v m γ
    · simp
  · rw [Pole.width_smul, Pole.width_atBase]
    exact le_of_eq (by unfold loss margin c; ring)

variable {I : Type} {a : I → ℕ} (p : Nat.Primes)

private lemma pace_bit {L : I → Loft} (x : ∀ i, Spot (L i))
    (h : ∀ i, (x i).Fits 1) (v : I → κ) (m : I → ℕ) :
    (r.spine p).Pace (pc ∘ a) 1 (fun i => (x i).bit B (v i) (m i)) := by
  refine (r.pace_mask_local p (A := fun i => (L i).J) (d := 1)
    (fun i => (L i).slot) (fun i => (L i).fit) ?_).mono (.const _ 0)
  intro i γ
  rw [Nat.cast_one]
  exact ⟨_, _, h i γ, rfl⟩

lemma Light.fit (h : Light s n) (x : Sec (Key n)) : (spot s x).Fits 1 :=
  fun γ => (Post.fits s x γ).mono h.le_one

private lemma root_moderate {b t : I → ℝ} (h : Moderate b t) :
    Moderate b (fun i => Real.sqrt (t i)) := by
  apply ((Moderate.const b 1).add h.abs).of_le'
  intro i
  rw [abs_of_nonneg (by positivity), Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [le_abs_self (t i), abs_nonneg (t i)]⟩

lemma pace_digit (h : ∀ i, Light s (a i))
    (x y : ∀ i, Sec (Key (a i))) (v : I → κ) (m : I → ℕ)
    {c : ℕ} (hc : c ≤ 4) :
    (r.spine p).Pace (pc ∘ a) 1
      (fun i => (c^m i) • ((spot s (x i)).bit B (v i) (m i) -
        (spot s (y i)).bit B (v i) (m i))) := by
  have pace (z : ∀ i, Sec (Key (a i))) :=
    pace_bit (a := a) r p (fun i => spot s (z i)) (fun i => (h i).fit _) v m
  refine r.pace_pow p ((pace x).sub (pace y)) ?_ hc
  intro k l hl
  refine ⟨fun z => s.C * margin s (a z.1) z.2 * (z.2 + ash s (a z.1)) * C.R.b⁻¹, ?_,
    fun i j => rank r (h i) _ _ _ _ _ _ _ hl⟩
  have ha : Moderate (paced (pc ∘ a)) (fun z => ash s (a z.1)) :=
    (Moderate.const _ 1).of_le' (fun z =>
      (abs_of_nonneg (ash_nonneg ..)).le.trans (h z.1).le_one)
  have hz : Moderate (paced (pc ∘ a)) (fun z => (z.2 : ℝ)) :=
    (Poly.refl _).of_le' (fun z => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _))
  have hm : Moderate (paced (pc ∘ a)) (fun z => margin s (a z.1) z.2) := by
    simp only [margin, u_eq, div_one, div_div_eq_mul_div]
    have hd : Moderate (paced (pc ∘ a)) (fun z => (d (a z.1) : ℝ)) :=
      (moderate_d.comp (fun z : I × ℕ => a z.1)).mono
        ((Poly.refl _).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _)))
    apply root_moderate
    exact (Moderate.const _ _).add ((Moderate.add hz
      ((Moderate.const _ _).mul ha)).mul (hd.pow 5))
  exact (((Moderate.const _ s.C).mul hm).mul (hz.add ha)).mul (Moderate.const _ _)

lemma pace_num (h : ∀ i, Light s (a i))
    (x y : ∀ i, Sec (Key (a i))) (v : I → κ) :
    (r.spine p).Pace (pc ∘ a) 1 (fun i =>
      (spot s (x i)).num B (a i) (v i) - (spot s (y i)).num B (a i) (v i)) := by
  simp_rw [Spot.num, ← Finset.sum_sub_distrib, ← smul_sub]
  have key {c} := pace_digit r p (fun z : I × ℕ => h z.1)
    (fun z => x z.1) (fun z => y z.1) (fun z => v z.1) Prod.snd (c := c)
  exact (key (by decide)).two_pow_sum (key le_rfl) _

end BSD.P4.XY.Post

end
end OAI.NumberTheory.BirchSwinnertonDyer
