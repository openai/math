module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Assembly.Retract
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Excursion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Diagonal.Diagonal


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Odd.Assembly
open P2 P4 Log BSD.Bound
open SharedCat

variable (R : Realization) [R.World] {β : ℝ}

/-- Action on [0,t). -/
public abbrev run {y : ℝ} {k : Pole} (f : R.OSat (realAxis y) k) (t : ℝ) :
    R.arch y 0 t ⟶ R.arch y 0 t :=
  f.onPane (face 0 t) (face 0 t)

lemma run_id (y t : ℝ) : run R (Sat.id (R.sWire (realAxis y))) t = 𝟙 _ := by
  rw [run, Sat.onPane_id, Pane.move_self (R.binary_sWire _)]

/-! ## Composite -/

section
variable (q : Route β)

def rate : ℕ → Pole
  | 0 => 0
  | n + 1 => rate n + (q.list n).fee

lemma rate_eq (n : ℕ) :
    rate q n = (32 * ∑ i ∈ Finset.range n, (q.list i).amt) • Drop.Z := by
  induction n with
  | zero => simp [rate]
  | succ n ih =>
    rw [rate, ih, Finset.sum_range_succ, mul_add, add_smul]; rfl

lemma rate_swing (n : ℕ) (t : ℝ) : (rate q n).CanSwing 0 t 0 t := by
  induction n with
  | zero => exact .zero le_rfl le_rfl
  | succ n ih => exact ih.add ((q.list n).fee_swing ..)

public abbrev cap (q : Route β) := (G * q.a) • Drop.Z

lemma rate_le : rate q q.n ≤ cap q := by
  rw [rate_eq]
  exact smul_le_smul_of_nonneg_right q.total (Pole.atBase_nonneg _)

lemma cap_swing (t : ℝ) : (cap q).CanSwing 0 t 0 t := by
  have h (s) : (cap q).PaysArch s s := by
    intro x hx
    simp [cap, Drop.Z, Pole.atBase_inl, show x.base = _ from hx]
  exact ⟨h _, h _⟩

def part : (n : ℕ) → R.OSat (realAxis q.y) (rate q n)
  | 0 => Sat.id _
  | n + 1 => (part n).comp ((q.list n).jumper R _)

lemma part_init (t : ℝ) : run R (part R q 0) t = 𝟙 _ :=
  run_id R q.y t

lemma part_step (n : ℕ) (t : ℝ) :
    run R (part R q (n + 1)) t =
      run R (part R q n) t ≫ run R ((q.list n).jumper R (realAxis q.y)) t :=
  Sat.onPane_comp (R.binary_sWire _) (R.binary_sWire _) _ _
    (rate_swing q n t).move ((q.list n).fee_swing ..).move

public def chain : R.OSat (realAxis q.y) (cap q) :=
  (part R q q.n).relax (rate_le q)

lemma chain_run (t : ℝ) :
    run R (chain R q) t = run R (part R q q.n) t :=
  Sat.onPane_relax (R.binary_sWire _) _ _ (cap_swing q t).move

public lemma chain_many (P : Primary) (t : ℝ) :
    (Raw.copies P.obj.ι).map (run R (chain R q) t).raw =
      many R P q.y q.list 0 t q.n := by
  rw [chain_run]
  generalize q.n = n
  induction n with
  | zero =>
    rw [part_init, many]; rfl
  | succ n ih =>
    rw [part_step, Proj.Hom.raw_comp, Functor.map_comp, ih, many]; rfl

end

/-! ## Shift for a defect -/

section
variable (y : ℝ) (d : Drop)

lemma lag_exists :
    ∃ g : R.OSat (realAxis y) d.lag, ∀ t,
      run R (d.jumper R (realAxis y)) t - Drop.factor d.k • 𝟙 _ = run R g t := by
  obtain ⟨f, hf⟩ := d.laggard_admits (R.costs (realAxis y))
  refine ⟨-f, fun t => ?_⟩
  have := (R.binary_sWire (realAxis y)).monic
  let f₁ := (Sat.id (R.sWire (realAxis y))).relax d.fee_nonneg
  have h : d.jumper R (realAxis y) - Drop.factor d.k • f₁ =
      (-f).relax d.lag_le_fee := by
    apply Sat.motion_injective
    simp [f₁, hf, Drop.laggard_eq]
  let F : R.OSat (realAxis y) d.fee →+ (R.arch y 0 t ⟶ R.arch y 0 t) :=
    ⟨⟨fun g => run R g t, Sat.onPane_zero⟩, fun _ _ => Sat.onPane_add ..⟩
  have eval {k} (g : R.OSat (realAxis y) k) (le : k ≤ d.fee) :
      F (g.relax le) = run R g t :=
    Sat.onPane_relax (R.binary_sWire _) _ _ (d.fee_swing ..).move
  have e₁ : F f₁ = 𝟙 _ := (eval ..).trans (run_id ..)
  have e := congrArg F h
  rw [map_sub, map_nsmul, e₁, eval] at e
  exact e

def shift (S : Time) : Time :=
  ⟨(S.fst + d.amt, S.snd + 32*d.amt), add_le_add S.fst_le_snd (by linarith [d.amt_pos])⟩

abbrev window (S : Time) := face S.fst S.snd

lemma shift_τ (S : Time) : (window S).τ + d.lag = (window (shift d S)).τ := by
  simp only [window, face, Pane.band_τ, max_eq_right (shift d S).fst_le_snd,
    max_eq_right S.fst_le_snd]
  change -S.fst • Pole.H + S.snd • Drop.Z + ((32*d.amt) • Drop.Z - d.amt • Pole.H) =
    (-(S.fst + d.amt)) • Pole.H + (S.snd + 32*d.amt) • Drop.Z
  rw [neg_add, add_smul, neg_smul d.amt, add_smul]
  abel

lemma read_eq_cut {S T : Time} (h : T.fst ≤ S.fst) :
    (window T).read (R.sWire (realAxis y)) (window S).τ = cut (clockX R y) S T :=
  (Pane.crop_move _ (R.binary_sWire _) h).symm

/-- The block image of a cell S factors via a shift; so remains
localized even if shift goes beyond the interval T. -/
@[reassoc]
lemma cut_shift {S T : Time} (h : T.fst ≤ S.fst) (g : R.OSat (realAxis y) d.lag) :
    cut (clockX R y) S T ≫ g.onPane (window T) (window T) =
      g.app _ _ (shift_τ d S).le ≫ cut (clockX R y) (shift d S) T := by
  have h' : T.fst ≤ (shift d S).fst := h.trans (le_add_of_nonneg_right d.amt_pos.le)
  rw [← read_eq_cut R y h, ← read_eq_cut R y h']
  exact Sat.read_onPane (R.binary_sWire _) (R.binary_sWire _) g
    ((d.fee_swing ..).mono d.lag_le_fee).move (Pane.below_band _ h) _
    (Pane.below_band _ h').fits

def tab (T S : Time) : End (ban (clockX R y) T) :=
  cut (clockX R y) T S ≫ cut (clockX R y) S T

lemma tab_total (T : Time) {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, tab R y T (T.cell i) = 1 :=
  cut_cells (clockX R y) T hn

@[reassoc]
lemma cut_zero {S U : Time} (T : Time) (h : S.snd ≤ U.fst ∨ U.snd ≤ S.fst) :
    cut (clockX R y) S T ≫ cut (clockX R y) T U = 0 := by
  apply CropSystem.crop_comp_zero
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨⟨a,b⟩,-⟩,c,f⟩
  rcases h with h|h <;> linarith

lemma tab_orth (T : Time) {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    tab R y T (T.cell i) * tab R y T (T.cell j) = 0 := by
  rw [End.mul_def, tab, tab, Category.assoc,
    cut_zero_assoc R y T (T.cell_disj h.symm), zero_comp, comp_zero]

lemma tab_step {S T U : Time} (h : T.fst ≤ S.fst) (g : R.OSat (realAxis y) d.lag)
    (hs : S.length ≤ d.amt/2) (hu : U.length ≤ d.amt/2)
    (ne : tab R y T S ≫ g.onPane (window T) (window T) ≫ tab R y T U ≠ 0) :
    d.amt/2 ≤ U.fst - S.fst ∧ U.fst - S.fst ≤ 33*d.amt := by
  have overlap : ¬((shift d S).snd ≤ U.fst ∨ U.snd ≤ (shift d S).fst) := by
    intro bad
    apply ne
    rw [tab, tab, Category.assoc, cut_shift_assoc R y d h,
      cut_zero_assoc R y T bad, zero_comp, comp_zero, comp_zero]
  change ¬(S.snd + 32*d.amt ≤ U.fst ∨ U.snd ≤ S.fst + d.amt) at overlap
  push Not at overlap
  unfold NonemptyInterval.length at hs hu
  constructor <;> linarith [d.amt_pos]

end

/-! ## The colors -/

variable (q : Route β)

abbrev band : Time := ⟨(0, q.a), q.pos.le⟩

def us (j : ℕ) := (q.list j).amt

lemma us_pos (j : ℕ) : 0 < us q j := (q.list j).amt_pos

def zoom := 1 + 2 * ∑ j : Fin q.n, (us q j)⁻¹

lemma zoom_pos : 0 < zoom q := by
  unfold zoom
  have : 0 ≤ ∑ j : Fin q.n, (us q j)⁻¹ :=
    Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (us_pos ..).le
  positivity

def cells := (band q).mesh (zoom q)⁻¹

abbrev tile (i : Fin (cells q)) := (band q).cell i

lemma tiny {k : ℕ} (hk : k < q.n) (i : Fin (cells q)) :
    (tile q i).length ≤ us q k / 2 := by
  refine ((band q).length_cell_mesh (inv_pos.mpr (zoom_pos q)) i).trans ?_
  have hs : (us q k)⁻¹ ≤ ∑ j : Fin q.n, (us q j)⁻¹ :=
    Finset.single_le_sum (f := fun j : Fin q.n => (us q j)⁻¹)
      (fun _ _ => inv_nonneg.mpr (us_pos ..).le) (Finset.mem_univ ⟨k,hk⟩)
  rw [← inv_inv (us q k / 2)]
  have := us_pos q k
  apply inv_anti₀
  · positivity
  · rw [inv_div, div_eq_mul_inv]
    unfold zoom
    linarith

abbrev bandY := R.arch q.y 0 q.a

abbrev tick (i : Fin (cells q)) : End (bandY R q) :=
  tab R q.y (band q) (tile q i)

def posn (i : Fin (cells q)) := (tile q i).fst

public abbrev Colors (q : Route β) := Fin q.n → Fin 512

public def ink (c : Colors q) : R.arch q.y 0 q.a ⟶ R.arch q.y 0 q.a :=
  Diagonal.mask (R := End (bandY R q)) (tick R q) (posn q) (us q) q.n c

abbrev M (n : ℕ) : End (bandY R q) :=
  run R (part R q n) q.a

def wt (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Drop.factor (q.list i).k

public lemma ink_chain :
    ∑ c, ink R q c ≫ run R (chain R q) q.a ≫ ink R q c = q.weight • 𝟙 _ := by
  rw [chain_run]
  let masks := Diagonal.mask (tick R q) (posn q) (us q) q.n
  change ∑ c, masks c * M R q q.n * masks c = (wt q q.n) • 1
  rw [nsmul_one]
  refine Diagonal.diagonal (tick R q)
    (tab_total R _ _ (NonemptyInterval.mesh_pos ..)) (tab_orth R _ _)
    _ _ _ _ _ ?_ ?_ (fun k _ => us_pos q k) q.sparse
  · rw [wt, Finset.range_zero, Finset.prod_empty, Nat.cast_one]
    exact part_init ..
  intro k hk
  let d := q.list k
  refine ⟨run R (d.jumper R (realAxis q.y)) _, Drop.factor d.k, part_step R q k _, ?_, ?_⟩
  · rw [mul_comm, wt, Finset.prod_range_succ]; rfl
  intro i j ne
  rw [← nsmul_one] at ne
  obtain ⟨g,hg⟩ := lag_exists R q.y d
  refine tab_step R q.y d ((band q).cell_le i).1 g (tiny q hk i) (tiny q hk j) ?_
  change _ ≫ run R g q.a ≫ _ ≠ 0
  rw [← hg]
  exact ne

/-! ## Price -/

abbrev bucket (c : Colors q) : Log.Shape :=
  .of {i | Diagonal.tags (posn q) (us q) q.n i = c}

lemma ink_sum (c : Colors q) :
    ∑ i : bucket q c, tab R q.y (band q) (tile q i.1) = (ink R q c : End (bandY R q)) := by
  let tag := Diagonal.tags (posn q) (us q) q.n
  exact (Finset.sum_subtype (p := fun i => tag i = c)
    (Finset.univ.filter (fun i => tag i = c)) (by simp) (tick R q)).symm

variable {I J : Type} {u : I → ℝ} {qs : I → Route β}

lemma quick_zoom (h : Route.Speed u qs) : ExpLin u (fun i => zoom (qs i)) := by
  refine (ExpLin.const _ 1).add ((ExpLin.const _ 2).mul ?_)
  apply Budget.quick_sm.mp
  refine ScaledModerate.sum (fun i (j : Fin (qs i).n) => (us (qs i) j)⁻¹) ?_ ?_
  · simp only [Fintype.card_fin]
    exact Budget.quick_sm.mpr h.count.expLin
  · apply (Budget.quick_sm (u := u ∘ Sigma.fst)).mpr
    refine h.list.of_le' fun i => ?_
    let d := (qs i.1).list i.2
    change |d.amt⁻¹| ≤ d.a⁻¹
    rw [abs_of_pos (inv_pos.mpr d.amt_pos)]
    exact inv_anti₀ d.a_pos (le_mul_of_one_le_left d.a_pos.le (Drop.one_le_loss _))

lemma length_band : (band q).length = q.a := sub_zero _

lemma fits_cells (h : Route.Speed u qs) :
    (Budget.quick u).Fits (fun i => .of (Fin (cells (qs i)))) := by
  apply Budget.quick_fits.mpr
  refine ((h.cutoff.mul (quick_zoom h)).add (ExpLin.const _ 1)).of_le' fun i => ?_
  have a := (band (qs i)).mesh_bound (inv_pos.mpr (zoom_pos (qs i)))
  rw [div_inv_eq_mul, length_band] at a
  change |(Fintype.card (Fin (cells _)) : ℝ)| ≤ _
  rw [abs_of_nonneg (Nat.cast_nonneg _), Fintype.card_fin]; exact a

lemma good_mask {b : Budget I} (hc : b.Fits (fun i => .of (Fin (cells (qs i)))))
    (ht : Speed b (fun i => band (qs i))) (c : ∀ i, Colors (qs i)) :
    R.plot.GoodOver b (fun i => ink R (qs i) (c i)) := by
  let k i := bucket (qs i) (c i)
  let y i := (qs i).y
  have hx := (good_ban R y ht).src
  have hk : b.Fits k := hc.of_le fun _ => Fintype.card_subtype_le _
  let f (i : I) (j : k i) : R.arch (y i) 0 (qs i).a ⟶ R.arch (y i) 0 (qs i).a :=
    tick R (qs i) j.1
  refine (Plot.GoodOver.sum hk f hx hx ?_).congr (fun _ => ink_sum ..)
  let r : (Σ i, k i) → I := Sigma.fst
  have ht' : Speed (b.comp r) (fun j => band (qs (r j))) :=
    ScaledModerate.comp ht r
  have ht'' := ht'.cell (fun j => j.2.1)
  exact (good_cut R (y ∘ r) ht' ht'').comp (good_cut R _ ht'' ht')

public lemma good_ink (h : Route.Speed u qs) (r : J → I)
    (c : ∀ j, Colors (qs (r j))) :
    R.plot.GoodOver (.quick (u ∘ r)) (fun j => ink R (qs (r j)) (c j)) := by
  refine good_mask R ((fits_cells h).comp r) ?_ c
  exact Budget.quick_sm.mpr ((h.cutoff.comp r).congr fun _ => (length_band _).symm)

end BSD.P3.Odd.Assembly

end OAI.NumberTheory.BirchSwinnertonDyer
