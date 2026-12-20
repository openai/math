module
public import OAI.NumberTheory.BSD.C02.Tent.Drawing
public import OAI.NumberTheory.BSD.C02.Tent.Synthesis
public import OAI.NumberTheory.BSD.C02.Charge.Charge
public import OAI.NumberTheory.BSD.C02.Courier.API
public import OAI.NumberTheory.BSD.C02.Chime.API
public import OAI.NumberTheory.BSD.C02.Model.LatFacts
public import OAI.NumberTheory.BSD.C02.Model.BoxFacts
public import OAI.NumberTheory.BSD.C02.Charge.RowFacts
public import OAI.NumberTheory.BSD.C02.Rot.Exists
import OAI.NumberTheory.BSD.C02.Tent.Tiles
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Emission from box to digit slot. Assembly of Drawing

For each active cell, take the complementary factor to write row
equations in ordinary rectangle ideals, at the same duration as
the branch. The corresponding digit taps are granted for free by
the box taps, using profile domination (band mask).

The two shear cases, matrix and slot, follow the same pattern:

* Find the appropriate rows (mosaic) realizing the target lattice.
* Choose this particular representation. (We already know all
  choices are compatible, by the energy calculation.)
* Verify the prepaid criterion, giving invisibility of the shear.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent
open Plane RankCircuits Momentum Filter MeasureTheory NumberField

variable {s : Scale} {K : NF} {v : K.Pl} {k : ℕ} {h : ℝ} {n d : ℕ+} {c : Cell n}

namespace Token

variable (T : Tower v) (A : Target K s)

abbrev here (c : Cell n) (j : WPrism.Shift (T.P n).J) :=
  Active v.1 A.B.band j.val (c.left v.1)

/-- Complementary factor at the given precision and duration depth. -/
abbrev Strong (k : ℕ) (h : ℝ) (c : Cell n) (j : WPrism.Shift (T.P n).J)
    (z : (T.P n).T A.F) :=
  (T.packet n A.le).RectComp (j, A.σ) (Bud.order A n) (n.val*k) z (T.d h n c)

theorem exists_strong [BoxFacts] (hh : 0 < h) (hk : Enough v.1 k A.B h) :
    ∀ᶠ n in divF, ∀ (c : Cell n) j, here T A c j → ∃ z, Strong T A k h c j z := by
  filter_upwards [T.d_short h hh 0] with n hd c j hj
  have L := log_pos v.1
  have a := A.B.band.lower_pos
  unfold Enough at hk
  have hk₀ : A.B.h ≤ k := hk.le.trans' (le_add_of_nonneg_right (by positivity))
  have m : Bud.order A n ≤ n.val*k := Nat.ceil_le.mpr (by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hk₀ (by positivity))
  refine BoxFacts.exists_rectComp _ m ?_
  rw [←Nat.cast_le (α := ℝ), Nat.cast_mul,
    ←mul_le_mul_iff_left₀ (T.P n).μ_pos, mul_assoc, RingPrism.e_mul]
  have d := hd c
  rw [add_zero] at d
  refine d.trans ?_
  rw [zpow_neg, Nat.cast_add, Nat.cast_sub m, Nat.cast_mul, Nat.cast_one]
  have mp : (Bud.order A n : ℝ) ≤ n * A.B.h + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by positivity) A.B.pos.le)).le
  have p : 0 < (v.1.val : ℝ) ^ j.val := zpow_pos (by exact_mod_cast v.1.property.pos) _
  have l : c.left v.1 ≤ ((v.1.val : ℝ)^j.val)⁻¹ * A.B.band.lower⁻¹ :=
    (le_inv_mul_iff₀ p).mpr hj.2.le
  calc
    _ ≤ n * (((v.1.val : ℝ)^j.val)⁻¹ * A.B.band.lower⁻¹) * h := by gcongr
    _ = (n * (h / A.B.band.lower / Real.log v.1.val)) *
          (((v.1.val : ℝ)^j.val)⁻¹ * Real.log v.1.val) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      cash only [mul_le_mul_of_nonneg_left hk.le (by positivity : (0:ℝ) ≤ n), mp]

abbrev X := A.X.base A.F
abbrev ker (h : ℝ) (c : Cell n) :=
  T.slotKer A.le A.X A.B {A.σ} h n c

/-- The tile of tests at an active cell. -/
def active (k : ℕ) (z : (T.P n).T A.F) : Tile T (X A) k n where
  ι := A.X n × A.F.Ix
  test i :=
    (Over.coord (RingOfIntegers.basis A.F) i.2).comp ((LinearMap.mulLeft _ z).comp
      ((LinearMap.proj i.1).comp ((T.P n).pack A.F _).toLinearMap))

variable {j : WPrism.Shift (T.P n).J} {z : (T.P n).T A.F}

theorem ker_active [BoxFacts] (hj : here T A c j) (hz : Strong T A k h c j z) :
    (active T A k z).ker h c = ker T A h c := by
  ext x
  rw [ker, Tower.slotKer, Tower.slotIdeal,
    T.slotβ_of_active A.le _ _ _ hj, Finset.prod_singleton, Submodule.mem_comap,
    Submodule.mem_pi, Tile.ker, RingPrism.mem_rowKer]
  simp only [Set.mem_univ, forall_true_left]
  refine Prod.forall.trans (forall_congr' fun i => ?_)
  exact (BoxFacts.mem_kernelB _ (RingOfIntegers.basis A.F) hz le_rfl
    (x := (T.P n).pack A.F (A.X n) x i)).symm

theorem ker_inactive (g : ¬ ∃ j, here T A c j) :
    (Tile.empty T (X A) k n).ker h c = ker T A h c := by
  rw [ker, Tower.slotKer, T.slotIdeal_of_inactive _ _ _ _ _ g, Tile.ker_empty]
  simp

/-- In slot the ordinary rectangle term is then redundant. -/
theorem rect_le [BoxFacts] (a : Tile T (X A) k n) :
    T.rect (X A) k h n c ≤ a.ker h c := by
  intro x hx
  rw [Tile.ker, RingPrism.mem_rowKer]
  intro i
  rw [RingPrism.gridBox_eq]
  exact (((T.P n).map_liftSub_le (a.test i)).trans ((T.P n).liftSub_mono le_top)) ⟨_,hx,rfl⟩

variable (N : Modulus)

/-- Integer lifts for reading the box label into the digit slot. -/
def lifts (x : letter (A.lab N) n) : X A n → ℤ := fun i => (x i).val

theorem read_lifts (x : letter (A.lab N) n) :
    Sheet.readLift v.1 (X A) k (lifts A N x) =
      (X A).read N (.digit v.1 k) n x :=
  funext (fun _ => Int.cast_natCast ..)

def symbol (i : A.X n) (x : letter (A.lab N) n) : 𝓞 A.F :=
  Bud.sym A N n ((Bud.pack A N n).symm x i)

theorem pack_lifts (i : A.X n) (x : letter (A.lab N) n) :
    (T.P n).pack A.F (A.X n) (fun a => (lifts A N x a : T.R n)) i =
      Over.ofR (T.R n) (symbol A N i x) := by
  change ((RingOfIntegers.basis A.F).baseChange (T.R n)).equivFun.symm
    (fun a => (lifts A N x (i,a) : T.R n)) = _
  rw [Module.Basis.equivFun_symm_apply, symbol, Bud.sym, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Int.cast_smul_eq_zsmul, Module.Basis.baseChange_apply, map_zsmul, Over.ofR_apply]
  rfl

/-! ## Granting the taps -/

def peak (h : ℝ) (c : Cell n) (d : ℕ+) : Plane → ℝ :=
  (shellAt v.1 1 d).indicator fun q => plate T h c (bandMask T h A.B.band n c) (freq d q)

theorem peak_le (q : Plane) : peak T A h c d q ≤ depth T h c :=
  Set.indicator_apply_le' (fun _ => plate_le _) (fun _ => depth_nonneg ..)

theorem peak_costed : Costed (peak T A h c d) :=
  Costed.indicator ((plate_tent.comp_div (by positivity)).integrable_fst).pos_part
    (shellAt_shell zero_lt_one).measurableSet

def crest (n : ℕ+) (h : ℝ) (d : ℕ+) (q : Plane) :=
  n*h*Bud.ψ A n (freq d q)

theorem crest_costed : Costed (crest A n h d) :=
  ((((flare_isTent ..).comp_div (by positivity)).integrable_fst).const_mul _).pos_part

theorem under_crest (hj : here T A c j) (q : Plane) :
    peak T A h c d q ≤ ((v.1.val : ℝ)^(-j.val) *
      crest A n h d ((v.1.val : ℝ)^j.val • q))⁺ := by
  refine Set.indicator_apply_le' (fun _ => ?_) (fun _ => posPart_nonneg _)
  apply le_of_not_gt
  intro e
  obtain ⟨keep, mem, _⟩ := plate_pos ((posPart_nonneg _).trans_lt e)
  refine e.not_ge ((plate_le _).trans ((le_posPart _).trans' ?_))
  rw [zpow_neg, le_inv_mul_iff₀ (zpow_pos (by exact_mod_cast v.1.property.pos) _), crest,
    show freq d ((v.1.val : ℝ)^j.val • q) = (v.1.val : ℝ)^j.val * freq d q from mul_div_assoc ..]
  exact keep _ hj _ mem

variable [Timbre] [RunFacts] [Charge]

abbrev source (v : K.Pl) (n : ℕ+) (h : ℝ) (d : ℕ+) :=
  Box.cart A N v n d h 0

omit [Charge] in
theorem taps_crest (i : A.X n) :
    (source A N v n h d).Gives
      (branch 0 (Bud.color A v) 0 (symbol A N i) (Bud.order A n) (crest A n h d)) := by
  let := (letter (A.lab N) n).fin
  rw [source, Box.cart, Cart.pull_sum]
  simp only [Bud.cart, Cart.pull_branch]
  exact Cart.Gives.single (Finset.mem_univ i)

theorem taps_peak (i : A.X n) (hj : here T A c j) :
    (source A N v n h d).Gives
      (branch 0 (Bud.color A v) j.val (symbol A N i) (Bud.order A n) (peak T A h c d)) := by
  let := (letter (A.lab N) n).fin
  apply (taps_crest A N i).trans
  apply (Charge.branch_frob _ _ _ _ _ _ j.val).gives.trans
  rw [zero_add]
  exact Charge.branch_mono _ _ _ _ _
    ((Charge.costed_frob ..).mpr (crest_costed A)) (peak_costed T A)
    (.of_forall (under_crest T A hj))

/-- Source grant for an active test, via complementary-factor conversion. -/
theorem taps_digit (hj : here T A c j) (hz : Strong T A k h c j z)
    (i : A.X n) (r : A.F.Ix) :
    (source A N v n h d).Gives
      (digit 0
        (fun x => (T.P n).map (Over.coord (RingOfIntegers.basis A.F) r
          (z * Over.ofR (T.R n) (symbol A N i x))))
        (n.val*k) (peak T A h c d)) := by
  let := (letter (A.lab N) n).fin
  exact (taps_peak T A N i hj).trans
    ((Charge.branch_rect 0 _ hz (symbol A N i) (RingOfIntegers.basis A.F)
      (peak T A h c d) (.of_forall (peak_le T A))).gives.trans (.inr (.single (Finset.mem_univ r))))

def Paid (h : ℝ) (c : Cell n) (a : Tile T (X A) k n) : Prop :=
  ∀ d i, (source A N v n h d).Gives
    (digit 0
      (fun x => (T.P n).map (a.test i (fun j => (lifts A N x j : T.R n))))
      (n.val*k) (peak T A h c d))

theorem paid_active (hj : here T A c j) (hz : Strong T A k h c j z) :
    Paid T A N h c (active T A k z) := by
  rintro d ⟨i,r⟩
  have eq (x) :
      (active T A k z).test (i,r) (fun j => (lifts A N x j : T.R n)) =
        Over.coord (RingOfIntegers.basis A.F) r
          (z * Over.ofR (T.R n) (symbol A N i x)) := by
    rw [←pack_lifts T A N]
    rfl
  simp_rw [eq]
  exact taps_digit T A N hj hz i r

/-! ## Choosing representatives -/

abbrev slot (k : ℕ) (h : ℝ) := T.slot A.le A.X k A.B {A.σ} h

variable [BoxFacts]

theorem tile (hh : 0 < h) (hk : Enough v.1 k A.B h) :
    ∀ᶠ n in divF, ∀ c, ∃ a : Tile T (X A) k n,
      a.ker h c = ker T A h c ∧ Paid T A N h c a := by
  filter_upwards [exists_strong T A hh hk] with n g c
  by_cases e : ∃ j, here T A c j
  · obtain ⟨j,hj⟩ := e
    obtain ⟨z,hz⟩ := g c j hj
    exact ⟨_, ker_active T A hj hz, paid_active T A N hj hz⟩
  exact ⟨_, ker_inactive T A e, fun _ i => Empty.elim i⟩

variable [Synthesis]

/-- Choose slot representative with row-tests granted by box cart. -/
theorem token (hh : 0 < h) (hk : Enough v.1 k A.B h) :
    ∃ y, Rep (slot T A k h) y ∧
      ∃ B : Draft T (X A) k, B.Render y ∧
        ∀ᶠ n in divF, ∀ d, (B n).Prepaid d (source A N v n h d) (lifts A N) := by
  obtain ⟨a,g⟩ := Tile.mosaic (tile T A N hh hk)
  have hc : a.Covers h (slot T A k h) := by
    filter_upwards [g, T.eventually_slot A.le A.X k A.B {A.σ} h] with n hg eq c
    unfold ker at hg
    rw [slot, eq, ← (hg c).1]
    exact (sup_eq_left.mpr (rect_le ..)).symm
  obtain ⟨y,hy,r⟩ := a.exists_rep h _ hc hh.le (bandMask_allowed T hh A.B.band)
  refine ⟨y,hy,_,r,?_⟩
  filter_upwards [g] with n hg d
  rintro ⟨c,i⟩
  exact (hg c).2 d i

end Token

/-! ## Sketch and slot shear -/

variable [Timbre] [Synthesis] [RunFacts] [Charge] [CourierAPI] [Chime.API]
  [LatFacts] [BoxFacts] [RingPrism.RowFacts] [Rot.InvariantPF]

def sketch (s : Scale) (T : Tower v) : Sketch v.1 s (T.diorama s) where
  self U := Tower.Lat.dsq_self U
  symm := Tower.Lat.dsq_comm
  reps U := {y | Rep U y}
  nonempty := rep_exists
  fits h := (Rep.funded h).fits
  origin i := rep_origin T i.1 i.2
  anchor i _ h := rep_staff T i.1 i.2 h.le
  energy := Rep.energy
  shear e := by cases e with | mk f h => exact rep_shear h

open Token in
theorem emit (T : Tower v) {A : Target K s} {b : Bud A} (hb : b.Displays (fun C => C.run))
    {N} (hr : Bud.Room A N v) (hh : 0 < h) (hk : Enough v.1 k A.B h) :
    ∃ y, Rep (slot T A k h) y ∧
      ((b.X N v).dilate h).Emits ((X A).read N (.digit v.1 k)) y := by
  obtain ⟨y,hy,B,r,g⟩ := token T A N hh hk
  refine ⟨y,hy,Note.emits_of_tilt ((X_ray hb hr).funded h hh) hy.funded ?_⟩
  filter_upwards [r.shows, g, tendsto_real.eventually (eventually_ge_atTop h)]
    with n hs hg hn d
  exact shear_fix (Box.caption N v n d hb hh.le hn 0) (hs d) (hg d) (read_lifts A N)

public theorem drawing : Drawing where
  bud_exists := Box.exists_display
  staff_ray := staff_ray
  X_ray := X_ray
  sketch s a v := by
    refine ⟨sketch s (a v), ?_⟩
    intro A b hb N hr h hh i y f e
    cases e with | mk k hk => exact emit _ hb hr hh hk

end OAI.NumberTheory.BSD.C02.Tent
