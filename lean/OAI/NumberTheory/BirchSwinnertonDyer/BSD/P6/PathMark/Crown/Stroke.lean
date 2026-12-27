module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Peal

/-!
# Stroke: critical operators on the resolved frame system

The peal of `Peal.lean`, i.e. the base-changed resolution,
has given us the slope bound. In the presence of that bound,
the algebra model will also supply critical operators. We now
use the peal again to build the critical diagram with its operators,
including the component for the cycle padding the corner.

See `cargo`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
open Plate Paint CategoryTheory

variable {F : Type} [Field F] {a b : VI F} {r : ℕ} {m : ℤ}

theorem Operator.bare_app {P Q : Fan F} {s} (f : Op P Q s) (x : P.Val a) :
    Q.bare (f.app x) = Free.lift (fun t => Q.bare (f.row t)) (P.bare x) := by
  induction x using Free.ind with
  | atom i => rw [f.bare_dot, P.bare_dot, Free.lift_dot]
  | zero => simp
  | add _ _ h k => simp [h, k]
  | smul _ _ h => simp [h]

namespace Stroke

variable {S : Carillon F} {L : Lacuna S.A r}
variable {c : Free L.β} {u : Request F r m}
variable (p : L.Signal m c) (R : S.Reply u)

/-! ## The cells in use -/

structure Zone (t : (S.peal L).Cell) : Prop where
  rank : (S.peal L).rk t = r
  latch : p.latch t.2
  bound : (S.peal L).deg t ≤ 2 * m - 1

theorem zone_of {x : (S.peal L).Val a} {d} (hx : ((S.peal L).fiber a).Pure x r d)
    (hx' : Along p.latch x) (hd : d ≤ 2 * m - 1) :
    (S.peal L).On (fun t => Zone p t ∧ (S.peal L).deg t = d) x :=
  fun i hi =>
    ⟨⟨(hx i hi).1, hx' i hi, (hx i hi).2.trans_le hd⟩, (hx i hi).2⟩

theorem zone_diff {t} (ht : Zone p t) : (S.peal L).On (Zone p) ((S.peal L).δ.row t) := by
  refine (zone_of p ((S.pure_diff_row L t).change ht.rank rfl) ?_ ?_).mono (fun _ => And.left)
  · refine L.C.δ_along (S.restrict L _) p.latch_pitch (x := (S.slots L.Θ).one t) ?_
    exact Fan.On.one (P := S.slots L.Θ) (H := fun j => p.latch j.2) (t := t) ht.latch
  · exact (sub_le_self _ (by decide)).trans ht.bound

theorem zone_width {t} (ht : Zone p t) : ((S.peal L).width t).rank ≤ r := by
  have := (S.peal L).le_rk t
  rw [ht.rank] at this
  exact_mod_cast this

theorem zone_slope (h : L.Blocked) {t} (ht : Zone p t) :
    2 * (r : ℤ) ≤ (S.peal L).deg t + 2 * ((S.peal L).width t).rank := by
  rw [← ht.rank]
  change 2 * (S.rk t.1 + L.C.rk t.2) ≤
    S.deg t.1 + L.C.deg t.2 + 2 * (S.width t.1).rank
  rw [S.rk_eq]
  have := S.deg_nonneg t.1
  have := h t.2
  omega

def n (x : p.B.X) := ((r : ℤ) - p.B.low x).toNat

theorem n_add (x : p.B.X) : n p x + p.B.low x = (r : ℤ) := by
  have h := L.rk_le (p.key x)
  rw [p.rk_key] at h
  unfold n
  omega

/-- Critical cells. -/
def crit (x : p.B.X) : (S.peal L).Cell := (S.vertex (n p x), p.key x)

theorem crit_inj : Function.Injective (crit p) :=
  fun _ _ h => p.injective_key (congrArg Prod.snd h)

theorem deg_crit (x : p.B.X) :
    (S.peal L).deg (crit p x) = 2 * p.B.low x := by
  change S.deg (S.vertex _) + L.C.deg (p.key x) = _
  rw [S.deg_vertex, p.deg_key, zero_add]

theorem crit_star :
    crit p p.B.star = (S.peal L).vertex r := by
  rw [crit, p.key_star, show n p p.B.star = r by simp [n, Beat.low]]
  rfl

theorem zone_crit (x : p.B.X) : Zone p (crit p x) where
  rank := by
    change S.rk (S.vertex _) + L.C.rk (p.key x) = _
    rw [S.rk_vertex, p.rk_key, n_add]
  latch := p.latch_key x
  bound := by
    have : p.B.low x < m := by
      unfold Beat.low
      split
      · rw [← p.B.top]; exact p.B.pos _
      · exact p.B.bound x ‹_›
    rw [deg_crit]; omega

theorem zone_exact (h : L.Blocked) {t} (ht : Zone p t)
    (he : (S.peal L).deg t + 2 * ((S.peal L).width t).rank = 2 * (r : ℤ)) :
    ∃ x, crit p x = t := by
  rcases t with ⟨t, i⟩
  have hr : (S.width t).rank + L.C.rk i = (r : ℤ) := by
    rw [← S.rk_eq]; exact ht.rank
  change S.deg t + L.C.deg i + 2 * (S.width t).rank = _ at he
  have := h i
  have := S.deg_nonneg t
  have hb : S.deg t + L.C.deg i ≤ 2 * m - 1 := ht.bound
  have ht0 : S.deg t = 0 := by omega
  obtain ⟨x, rfl⟩ := p.range_key i ht.latch (by omega) (by omega)
  refine ⟨x, ?_⟩
  rw [p.rk_key] at hr
  have := n_add p x
  rw [crit, show n p x = (S.width t).rank by omega, ← S.eq_vertex t ht0]

/-! ## The augmentation lift and the corner -/

def post (L : Lacuna S.A r) : Op u.T.toFan (S.slots L.Θ) where
  app := (slot L.peg).comp R.f.app
  natural f x := by
    change slot L.peg (R.f.app (u.T.pull f x)) =
      (S.slots L.Θ).pull (unshifted.map f) (slot L.peg (R.f.app x))
    rw [R.f.natural₀, Fan.slots_pull]
    exact (slotsMap_slot (S.pull f) L.peg (R.f.app x)).symm

/-- The filling, using a boundary correcting the choice of cycle. -/
def fill (z : S.Val ⟨0⟩) : (S.slots L.Θ).Val ⟨0⟩ :=
  slotsMap (S.strike L ⟨0⟩) p.h + slot L.peg z

theorem diff_fill {z : S.Val ⟨0⟩}
    (hz : S.strike L ⟨0⟩ c + S.δ.app z = R.f.app u.z) :
    (S.diff L).app (fill p z) = (post R L).app u.z := by
  rw [fill, map_add, S.diff_peg]
  change L.C.δ _ _ + _ = slot _ (R.f.app u.z)
  rw [← hz, ← L.C.slotsMap_δ (S.strike_maps L _), p.δ_h, slotsMap_slot, map_add]

theorem latch_peg : p.latch L.peg :=
  p.key_star ▸ p.latch_key p.B.star

/-! ## Critical operators -/

variable (y : p.B.X)

/-- Use restriction first (losing rank), then suspend the labelled
chains to compensate. Naturality is contravariant, acting on VI
arguments by prepending coordinates. -/
def op : Op (S.slots L.Θ) (S.slots L.Θ) (VI.plus (p.B.wt y).toNat) where
  app {a} := (slotsMap (S.σ _).app).comp ((S.restrict L a).effect (p.γ y))
  natural f x := by
    rw [Fan.slots_pull, Fan.slots_pull]
    change slotsMap (S.σ _).app ((S.restrict L _).effect _ (slotsMap (S.pull f) x)) =
      slotsMap (S.pull _) (slotsMap (S.σ _).app ((S.restrict L _).effect _ x))
    rw [← (S.restrict_pull L f).slotsMap_effect]
    exact coord_ext fun i => by
      rw [coord_slotsMap, coord_slotsMap, coord_slotsMap, coord_slotsMap, Operator.natural]

theorem op_peg (x : S.Val a) :
    (op p y).app (slot L.peg x) = 0 := by
  change slotsMap _ ((S.restrict L _).effect _ _) = _
  rw [Action.effect_slot, p.γ_peg, map_zero, map_zero]

theorem σ_diff (L : Lacuna S.A r) (s : ℕ) (x : (S.slots L.Θ).Val a) :
    L.C.δ (S.restrict L _) (slotsMap (S.σ s).app x) =
      slotsMap (S.σ s).app (L.C.δ (S.restrict L _) x) :=
  (L.C.slotsMap_δ ((S.σ_maps s _).restrict L.maps) x).symm

theorem diff_op (x : (S.slots L.Θ).Val a) :
    (S.diff L).app ((op p y).app x) = (op p y).app ((S.diff L).app x) := by
  change L.C.δ _ (slotsMap _ _) = _
  rw [σ_diff]
  exact congrArg (slotsMap (S.σ (p.B.wt y).toNat).app)
    (L.C.δ_effect (S.restrict L a) _ (p.δ_γ y) x)

theorem op_zone {t} (ht : Zone p t) :
    (S.peal L).On (fun j =>
      Zone p j ∧ (S.peal L).deg j = (S.peal L).deg t - 2 * p.B.wt y) ((op p y).row t) := by
  have := p.B.pos y
  let a := S.width t.1
  let x := (S.slots L.Θ).one t
  refine zone_of p
    (x := slotsMap _ ((S.restrict L a).effect (p.γ y) x)) ?_ ?_ ?_
  · have hx : ((S.fiber a).pair L.C.toGrade).Pure x r ((S.peal L).deg t) :=
      Fan.On.one (t := t)
        (H := fun k => (S.peal L).rk k = _ ∧ (S.peal L).deg k = _) ⟨ht.rank, rfl⟩
    have he := (S.restrict L a).effect_pure (s := -p.B.wt y) (e := -(2 * p.B.wt y))
      (p.γ y) (by simpa only [← sub_eq_add_neg] using p.γ_pure y) hx
    exact ((S.σ_maps _ _).slotsMap_pure he).change (by omega) (sub_eq_add_neg ..).symm
  · exact ((S.restrict L _).effect_along _ (p.latch_γ y)
      (Fan.On.one (P := S.slots L.Θ) (t := t) (H := fun k => p.latch k.2) ht.latch)).slotsMap _
  · have := ht.bound; omega

theorem op_coeff (x w : p.B.X) (hx : x ≠ p.B.star)
    (h : p.B.wt x = p.B.wt y + p.B.low w) :
    (S.slots L.Θ).bare ((op p y).row (crit p x)) (crit p w) = p.B.head x y w := by
  have hn : (p.B.wt y).toNat + n p x = n p w := by
    have := n_add p w
    have := p.B.pos y
    have hk := n_add p x
    rw [show p.B.low x = p.B.wt x by simp [Beat.low, hx]] at hk
    omega
  rw [crit, crit, Fan.slots_bare_apply, Operator.row, Fan.slots_one]
  change S.bare (coord _ (slotsMap _ ((S.restrict L _).effect _ _))) _ = _
  erw [coord_slotsMap, Action.effect_slot, Action.coord_ink, p.coeff x y w hx h,
    map_smul, Action.act_u_zero, map_smul, map_smul]
  erw [S.bare_σ (p.B.wt y).toNat (n p x), hn, Finsupp.smul_apply, dot,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The primitive for restriction of the corner.
The term correcting the boundary disappears because restriction
kills the peg. -/
def second : (S.slots L.Θ).Val ((VI.plus (p.B.wt y).toNat).obj ⟨0⟩) :=
  slotsMap (S.σ _).app (slotsMap (S.strike L ⟨0⟩) (p.k y))

theorem diff_second (z : S.Val ⟨0⟩) :
    (S.diff L).app (second p y) = (op p y).app (fill p z) := by
  rw [fill, map_add, op_peg, add_zero]
  change L.C.δ _ (slotsMap _ _) = _
  rw [σ_diff, ← L.C.slotsMap_δ (S.strike_maps L _),
    p.δ_k, (S.strike_maps L _).slotsMap_effect]
  rfl

theorem zone_second : (S.peal L).On
    (fun i => Zone p i ∧ (S.peal L).deg i = 2 * m - 2 * p.B.wt y)
    (second p y) := by
  have := p.B.pos y
  refine zone_of p ?_ (((p.latch_k y).slotsMap _).slotsMap _) (by omega)
  have hx := (S.strike_maps L ⟨0⟩).slotsMap_pure (p.k_pure y)
  exact ((S.σ_maps _ _).slotsMap_pure hx).change
    (by change _ + (0 : ℤ) + _ = _; omega) rfl

theorem coeff_second (hu : m ≤ r) (w : p.B.X)
    (h : m = p.B.wt y + p.B.low w) :
    (S.slots L.Θ).bare (second p y) (crit p w) = -p.B.head p.B.star y w := by
  have hn : (p.B.wt y).toNat + (((r : ℤ) - m).toNat + (⟨0⟩ : VI F).rank) = n p w := by
    have := n_add p w
    have := p.B.pos y
    change _ + (_ + (0 : ℕ)) = _
    omega
  rw [crit, Fan.slots_bare_apply, second, coord_slotsMap, coord_slotsMap,
    p.coeff_k y w h, map_smul, map_smul, map_smul,
    Operator.bare_app, S.bare_strike_u, Free.lift_dot, S.bare_σ, hn,
    Finsupp.smul_apply, dot, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Joint construction of cargo with the very same critical
coefficients. -/
theorem cargo (hb : L.Blocked) (hu : m ≤ r)
    (hc : R.Represents L c) : ∃ C : Cargo u, C.B = p.B := by
  obtain ⟨z, hz, hz'⟩ := hc.class_eq
  exact ⟨{
    B := p.B
    C := (S.peal L).toDraft
    zone := Zone p
    zone_δ _ := zone_diff p
    rank _ := zone_width p
    slope _ := zone_slope p hb
    width _ := Zone.bound
    crit := crit p
    zone_crit := zone_crit p
    deg_crit := deg_crit p
    rank_crit x := by
      change ((S.width (S.vertex (n p x))).rank : ℤ) = _
      rw [S.width_vertex]
      exact (eq_sub_iff_add_eq).mpr (n_add p x)
    injective_crit := crit_inj p
    range_crit _ := zone_exact p hb
    coda t _ := by
      rw [crit_star]
      exact (S.peal L).vertex_δ t _
    f := post R L
    deg_f i := by
      have := (u.degrees i).2
      refine zone_of p (x := slot L.peg (R.f.row i))
        ?_ (.slot (latch_peg p)) (by omega)
      exact ((R.pure_row i).slot L.C.toGrade L.peg).change
        (by rw [L.rk_peg, add_zero]) (by rw [L.deg_peg, add_zero])
    chain_f i := by
      exact (S.diff_peg L (R.f.row i)).trans (congrArg _ (R.chain_row i))
    fetch i := by
      rw [crit_star]
      change (S.slots L.Θ).bare (slot L.peg (R.f.row i)) (S.vertex r, L.peg) = _
      rw [Fan.slots_bare_apply, coord_slot_self, R.coeff]
    h := fill p z
    deg_h := by
      refine zone_of p ?_ ((p.latch_h.slotsMap _).add (.slot (latch_peg p))) le_rfl
      refine (((S.strike_maps L ⟨0⟩).slotsMap_pure p.h_pure).change (add_zero _) rfl).add ?_
      exact (hz.slot L.C.toGrade L.peg).change
        (by rw [L.rk_peg, add_zero]) (by rw [L.deg_peg, add_zero])
    δ_h := diff_fill p R hz'
    L := op p
    deg_L y _ := op_zone p y
    chain_L y _ _ := diff_op p y _
    L_f y i := op_peg p y (R.f.row i)
    k := second p
    deg_k := zone_second p
    δ_k y := diff_second p y z
    entry x y := op_coeff p y x
    entry_k y := coeff_second p y hu
  }, rfl⟩

end Stroke

theorem filled_of (ht : SharpBelfry F) {S : Carillon F} (hs : S.Responds)
    {L : Lacuna S.A r} (hp : L.Sends)
    (hl : 2 ≤ m) (hu : m ≤ r) : Filled F r m := by
  intro u
  obtain ⟨R⟩ := hs u
  obtain ⟨c, hc⟩ := R.exists_representative L
  have hb := S.blocked L ht
  obtain ⟨p⟩ := hp hb m hl hu c hc.pure hc.cycle
  obtain ⟨C, _⟩ := Stroke.cargo p R hb hu hc
  exact ⟨C⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
