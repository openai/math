module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPaste
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamSolver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthPelMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewFog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The cell partition and global residual

A partition by cell views permits gluing solutions. In particular,
we prove a global residual law under full act matches, but also
some compatibility under just sender matches. Tools:

* Elementary partition identities and estimates (priority
  interaction cells; fill-in leg cells).
* Transfer across seams: compare records from two cells on their
  overlap, using uniqueness for regions of the downstream cell.
* Compare pasted and global quantities on each cell (`cohere`),
  including for a balance law (`combine`).
* Thus residuals expressed using pasted data, even paste of
  sources not assumed to match at seams.

For the full act matches case
see `Logged.identity` below. We also treat raw paste with trace
errors, and prepare for past-testing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section

open scoped Price

open Fifth

variable [Epoch]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Filter
local notation "Ω" => View.all K (X 4)

-- begin internal

open Far (Charge)

-- Assume BeamOK throughout the internal arguments; even if
-- not needed in some elementary (e.g., window shift) steps.

set_option linter.unusedSectionVars false

-- end internal

/-! ## Elementary identities -/

section

variable [Cur]

-- begin internal

theorem paste_apply (u : Cell → X 4 → E) (x : X 4) :
    paste u x = ∑ i ∈ tiles (x 0), tileWeight (x 0 - mark i) •
      (∑ k ∈ board.pieces, (Cell.mk k i).part x • u ⟨k, i⟩ x) := by
  simp only [paste, cellSum, tile, Finset.sum_apply, Cell.trim]

-- end internal

public theorem paste_linear : IsLinearMap ℝ (paste (E := E)) := /-impl-/
  ⟨fun u v => funext fun x => by
      simp only [Pi.add_apply, paste_apply, smul_add, Finset.sum_add_distrib],
    fun a u => funext fun x => by
      simp only [Pi.smul_apply, paste_apply, ← smul_comm a, Finset.smul_sum]⟩

public theorem paste_map (L : E →ₗ[ℝ] F) (u : Cell → X 4 → E) :
    paste (fun c x => L (u c x)) = fun x => L (paste u x) := /-impl-/
  funext fun x => by simp only [paste_apply, map_sum, map_smul]

public theorem paste_congr {u v : Cell → X 4 → E} (h : ∀ c : Cell, c.Ok → u c = v c) :
    paste u = paste v := /-impl-/
  funext fun x => by
    rw [paste_apply, paste_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [h _ (Board.mem_pieces.mp hk)]

-- begin internal

theorem paste_repeat (u : X 4 → E) (x : X 4) :
    paste (fun _ => u) x = paste (fun _ _ => (1 : ℝ)) x • u x := by
  simp only [paste_apply, smul_eq_mul, mul_one, Finset.sum_smul, mul_smul, Finset.smul_sum]

theorem paste_add (u v : Cell → X 4 → E) : paste (u + v) = paste u + paste v :=
  paste_linear.map_add u v

theorem paste_sub (u v : Cell → X 4 → E) : paste (u - v) = paste u - paste v :=
  paste_linear.map_sub u v

-- end internal

end

variable [BeamOK] {c : ℋ Cell} {x : ℋ (X 4)}

public theorem pieces_count : K.Bd 0 (Nat.cast (R := ℝ) board.pieces.card) := /-impl-/ by
  have h : Fifth.Small (board.gates.card + 1 + 1 + board.ports.card * 2) := by
    have h := gates_small
    have h' := ports_small
    unfold Fifth.Small at h h' ⊢
    push_cast
    exact ((h.add (K.const_bd 1)).add (K.const_bd 1)).add (by simpa using h'.mul (K.const_bd 2))
  refine h.mono (n := board.pieces.card) ?_
  evt []
  unfold Board.pieces Board.vertices
  refine Finset.card_union_le .. |>.trans (Nat.add_le_add ?_ ?_)
  · grw [Finset.card_image_le, Finset.card_insert_le, Finset.card_insert_le,
      Finset.card_image_le]
  · refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans
      (Nat.mul_le_mul_right 2 (Finset.card_le_card Finset.subset_union_right))
    intro p _
    refine Finset.card_image_le.trans ?_
    unfold Board.verticesOn
    split
    · exact (Finset.card_insert_le ..).trans (by simp)
    · rw [Finset.card_singleton]; decide

/-! ## Partition cutoffs -/

-- begin internal

theorem cellSum_band {w : ℋ (Cell → X 4 → E)} {v : View K (X 4)}
    {n : ℕ} {e b : ℝ} (hw : ∀ c : ℋ Cell, Ev c.Ok → v.Band n e b (w c)) :
    v.Band n e b (cellSum w) := by
  refine tile_band fun i => ?_
  rw [← add_zero b]
  refine (View.Band.hsum pieces_count (a := fun k => w ⟨k, i⟩)
    (fun k hk => hw ⟨k, i⟩ (hk.mono Board.mem_pieces.mp))).congr ?_
  evt []; exact funext fun _ => (Finset.sum_apply ..).symm

-- end internal

namespace Cell

-- begin internal

theorem window_band (c : ℋ Cell) : (Ω).Band 0 a 0 c.window :=
  fog_band (Ev.all (Real.rpow_pos_of_pos K.pos _)) (K.pow_mag _).lo _

/-- First choice in the partition: use interaction windows, at most
one nonzero at any point; fill in the balance using leg windows. -/
def first [Cur] : X 4 → ℝ :=
  cellSum fun c => if c.leg = none then c.window else 0

theorem first_band : (Ω).Band 0 a 0 first := by
  refine cellSum_band fun c _ => ?_
  by_cases h : Ev (c.leg = none)
  · exact (window_band c).congr (h.mono fun e => (ite_eq_left e).symm)
  · exact View.Band.zero.congr ((Ev.not_iff.mpr h).mono fun e => (ite_eq_right e).symm)

section
variable [Cur]

theorem window_shift (c : Cell) (n : ℤ) (x : X 4) :
    (c.shift n).window (x + X.cons (mark n) 0) = c.window x := by
  refine fog_shift_eq (Real.rpow_pos_of_pos K.pos _) fun z _ => ?_
  rw [add_right_comm]
  simp only [Set.mem_ofPred, aperture_shift]
  rfl

theorem first_shift (n : ℤ) (x : X 4) :
    first (x + X.cons (mark n) 0) = first x := by
  unfold first cellSum
  rw [tile_shift]
  refine congrArg (fun f => tile f x) ?_
  funext i y
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split
  · exact window_shift ⟨k, i⟩ n y
  · rfl

theorem part_shift_eq (c : Cell) (n : ℤ) (x : X 4) :
    (c.shift n).part (x + X.cons (mark n) 0) = c.part x := by
  unfold part
  rw [show (c.shift n).leg = c.leg from rfl]
  split
  · exact window_shift ..
  · change _ * (1 - first _) = _ * (1 - first _)
    rw [window_shift, first_shift]

end

theorem window_one {p : ℋ Port} (hp : Ev (c.Has p))
    (ha : Ev (c.Aperture p 0.5 x)) :
    Ev (c.window =ᶠ[nhds x] 1) := by
  evt [hp, ha]
  exact fog_eventually_one (Real.rpow_pos_of_pos K.pos _) ⟨p, hp, ha⟩
    (by rw [dist_self]; exact Real.rpow_nonneg K.pos.le _)

theorem window_zero (hx : ¬ (view c).has x) :
    Ev (c.window =ᶠ[nhds x] 0) := by
  have h : Ev (∀ y p, c.Has p → c.Aperture p 0.5 y →
      2 * K.val ^ (-a) ≤ dist x y) := by
    refine Ev.forall_iff.mpr fun y => Ev.forall_imp.mpr fun p hp =>
      Ev.imp_iff.mpr fun ha => ?_
    by_contra h
    have hb := (K.const_bd (2:ℝ)).mul (K.pow_mag (-a)).bd
    rw [zero_add] at hb
    refine hx (view_ball ⟨p, hp, 0.5, by price, ha⟩ (hb.mono_left ?_))
    evt [Ev.not_iff.mpr h] with h
    rw [← dist_eq_norm]
    exact (lt_of_not_ge h).le.trans (le_abs_self _)
  evt [h]
  exact fog_eventually_zero (Real.rpow_pos_of_pos K.pos _) fun y ⟨p, hp, ha⟩ => h y p hp ha

theorem contact {p : ℋ Port} (hp : Ev (c.Has p)) (hl : Ev (c.leg = none))
    {b : ℝ} (hb : b < -0.9994*a) (hx : K.Bd b (x - c.loc)) :
    Ev (c.Aperture p 0.5 x) := by
  have hb' : max b (-a) < -0.9994*a := by price only [hb, a_pos]
  have hc : max b (-a) < -0.998*a := by price only [hb', a_pos]
  obtain ⟨hi, ht, hy⟩ := contact_coords hl hp (le_max_right ..) hc.le (hx.mono (le_max_left ..))
  evt [hi.eq, narrower hy hb' clear_mag.lo (Ev.all clear_pos)
      (by price : (0:ℝ) < 0.5),
    narrower ht hc cut_mag.lo (Ev.all cut_pos) one_pos, hl] with e y t hl
  refine ⟨e, y, ?_⟩
  rw [During, (int_ends hl).1, (int_ends hl).2]; price

-- end internal

/-- At a vertex event with a track, partition is one throughout distance
of cost a and even a slightly larger halo. -/
public theorem part_one {p : ℋ Port} (hp : Ev (c.Has p)) (hl : Ev (c.leg = none))
    {b : ℝ} (hb : b < -0.9994 * a) (hx : K.Bd b (x - c.loc)) :
    Ev (c.part =ᶠ[nhds x] 1) := /-impl-/ by
  evt [window_one hp (contact hp hl hb hx), hl] with h hl
  rw [part, ite_eq_left hl]
  exact h

-- Keep Ok arguments parallel to other APIs.

set_option linter.unusedVariables false in
public theorem part_band (hc : Ev c.Ok) : (Ω).Band 0 a 0 c.part := /-impl-/ by
  by_cases hl : Ev (c.leg = none)
  · exact (window_band c).congr (hl.mono fun h => (ite_eq_left h).symm)
  · have one : (Ω).Band 0 a 0 (fun _ => (1:ℝ)) := .const (K.const_bd 1)
    have he : Ev (c.window * (1 - first) = c.part) :=
      (Ev.not_iff.mpr hl).mono fun h => (ite_eq_right h).symm
    simpa only [add_zero] using
      ((window_band c).mul_right (one.sub first_band)).congr he

set_option linter.unusedVariables false in
public theorem part_zero (hc : Ev c.Ok) (hx : ¬ (view c).has x) :
    Ev (c.part =ᶠ[nhds x] 0) := /-impl-/ by
  evt [window_zero hx] with h
  filter_upwards [h] with y e
  unfold part; split
  · exact e
  · rw [Pi.mul_apply, e]
    exact zero_mul _

-- begin internal

section

variable {d : ℋ Cell}

theorem adjacent (hc : (view c).has x) (hd : (view d).has x)
    (hne : Ev (c ≠ d)) :
    (∃ i j : ℋ Addr, Ev (c.Edge i d j)) ∨
    (∃ i j : ℋ Addr, Ev (d.Edge i c j)) := by
  obtain ⟨p, hp, h⟩ := hc
  obtain ⟨q, hq, g⟩ := hd
  have hover := SceneOK.overlap (ok_of_has hp) (ok_of_has hq) hne hp hq
    (h.aperture (by price)) (g.aperture (by price))
  rcases Ev.or_iff.mp (hover.mono And.right) with f|f
  · refine .inl ⟨c.slot p, c.nextSlot (c.slot p), ?_⟩
    evt [cellNet, hp, f]
    rw [← f.2]
    exact hp.ok.forward f.1 hp.slot
  · refine .inr ⟨d.slot q, d.nextSlot (d.slot q), ?_⟩
    evt [cellNet, hq, f]
    rw [← f.2]
    exact hq.ok.forward f.1 hq.slot

theorem window_view (hc : Ev (c.window x = 1)) : (view c).has x := by
  by_contra h
  exact Ev.not_iff.mp ((window_zero h).mono fun h => by
    rw [h.self_of_nhds]; exact zero_ne_one) hc

omit [Epoch] [BeamOK] in
theorem half_tile {s : ℋ ℝ} {b : ℝ} (h : K.Bd b (Real.exp s)) :
    Ev (s ≤ tileRadius) := by
  evt [h (b+1) (by price),
    K.log_tendsto.eventually (eventually_ge_atTop (b+1))] with h l
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos K.pos,
    Real.exp_le_exp] at h
  rw [tileRadius, sq]
  exact le_trans (le_trans h (mul_le_mul_of_nonneg_left l
    (Real.log_pos K.one_lt).le)) (le_add_of_nonneg_left zero_le_one)

theorem full_tile (hx : (view c).has x) :
    Ev (c.ep ∈ tiles (x 0) ∧ tileWeight (x 0 - mark c.ep) = 1) := by
  have h : K.Bd (0 + duration c) (Real.exp (x 0 - mark c.ep)) :=
    ((view_upper hx).mul (duration_epoch (view_ok hx)).bd).congr (by
      evt []; rw [← Real.exp_add, sub_add_sub_cancel])
  evt [half_tile h, half_tile (view_lower hx)] with hu hl
  have hh : |x 0 - mark c.ep| ≤ tileRadius := abs_le.mpr ⟨by price, hu⟩
  exact ⟨(mem_tiles ..).mpr (by price), tileWeight_one hh⟩

theorem on_single {u : ℋ (Cell → X 4 → E)} (hc : (view c).has x)
    (h : ∀ d : ℋ Cell, Ev (d ≠ c) → Ev (u d x = 0)) :
    Ev (cellSum u x = u c x) := by
  have off : Ev (∀ d, d ≠ c → u d x = 0) := Ev.forall_imp.mpr h
  evt [full_tile hc, view_ok hc, off] with pair ok off
  simp only [cellSum, tile, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem c.ep pair.1, pair.2, one_smul]
  · rw [Finset.sum_eq_single_of_mem c.toPiece (Board.mem_pieces.mpr ok)]
    intro k _ hk
    exact off _ fun e => hk (congrArg toPiece e)
  · intro i _ hi
    rw [Finset.sum_eq_zero, smul_zero]
    intro k _
    exact off _ fun e => hi (congrArg ep e)

theorem neighbor_zero (hc : (view c).has x) (hn : Ev (d ≠ c)) :
    Ev ((d.leg = none ↔ c.leg = none) → d.window x = 0) := by
  refine Ev.imp_iff.mpr fun he => ?_
  have notView : ¬ (view d).has x := by
    intro hd
    rcases adjacent hd hc hn with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact Ev.not_iff.mp (h.mono fun g f => iff_not_self (f.symm.trans g.alternating)) he
    · exact Ev.not_iff.mp (h.mono fun g f => iff_not_self (f.trans g.alternating)) he
  exact (window_zero notView).mono fun h => h.self_of_nhds

theorem vertex_full (u : ℋ (Cell → X 4 → E)) (hc : Ev (c.window x = 1))
    (hl : Ev (c.leg = none)) : Ev (paste u x = u c x) := by
  have hv := window_view hc
  have hf : Ev (first x = 1) := by
    have h : Ev (first x = (if c.leg = none then c.window else 0) x) :=
      on_single hv fun _ hn => by
        evt [neighbor_zero hv hn, hl] with h hl
        split
        · exact h (iff_of_true ‹_› hl)
        · rfl
    evt [h, hl, hc]; rw [h, ite_eq_left hl, hc]
  have h : Ev (paste u x = c.part x • u c x) :=
    on_single hv fun d hn => by
      evt [neighbor_zero hv hn, hl, hf] with h hl hf
      unfold trim part; split
      · rw [h (iff_of_true ‹_› hl), zero_smul]
      · change (_ * (1 - first x)) • _ = _
        rw [hf, sub_self, mul_zero, zero_smul]
  evt [h, hc, hl]; rw [h, part, ite_eq_left hl, hc, one_smul]

theorem full (hc : Ev (c.window x = 1)) :
    Ev (paste (fun _ _ => (1:ℝ)) x = 1) := by
  by_cases hl : Ev (c.leg = none)
  · exact vertex_full (fun _ _ => 1) hc hl
  have hv := window_view hc
  have hl' := Ev.not_iff.mpr hl
  let r : ℋ (Cell → X 4 → ℝ) := fun d =>
    d.part - (if d.leg = none then d.window else 0)
  have h : Ev (cellSum r x = r c x) :=
    on_single hv fun d hn => by
      evt [neighbor_zero hv hn, hl'] with e hl
      unfold r part; split
      · exact sub_self _
      · rw [Pi.sub_apply, Pi.mul_apply, e (iff_of_false ‹_› hl), zero_mul]
        exact sub_self _
  evt [h, hl', hc] with h hl hc
  have id : cellSum r x = paste (fun _ _ => 1) x - first x := by
    simp only [cellSum, tile, Finset.sum_apply, first, paste_apply, r, Pi.sub_apply,
      Finset.sum_sub_distrib, smul_sub]
    simp
  suffices paste (fun _ _ => 1) x - first x = 1 - first x by exact sub_left_injective this
  rw [← id, h]
  unfold r
  rw [part, ite_eq_right hl, ite_eq_right hl, sub_zero, Pi.mul_apply, hc, one_mul]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem from_window {s t : ℋ (X 4 → E)} {p : ℋ Port} (hp : Ev (c.Has p))
    (ha : Ev (c.Aperture p 0.5 x))
    (h : ∀ y : ℋ (X 4), Ev (c.window y = 1) → Ev (s y = t y)) :
    Ev (s =ᶠ[nhds x] t) := by
  have e : Ev (∀ y, c.window y = 1 → s y = t y) := Ev.forall_imp.mpr h
  evt [e, window_one hp ha] with e w
  exact w.mono fun y => e y

end

-- end internal

end Cell

open Cell

section

variable {u : ℋ (Cell → X 4 → E)} {b : ℝ}

public theorem paste_loc {p : ℋ Port} (hp : Ev (c.Has p)) (hl : Ev (c.leg = none))
    (hb : b < -0.9994 * a) (hx : K.Bd b (x - c.loc)) :
    Ev (paste u =ᶠ[nhds x] u c) := /-impl-/
  from_window hp (contact hp hl hb hx) fun _ h => vertex_full u h hl

public theorem paste_partition (hx : Ev (x ∈ work 30)) (ha : beamActive x) :
    Ev (paste (fun _ _ => (1 : ℝ)) =ᶠ[nhds x] 1) := /-impl-/ by
  obtain ⟨c, p, _, hp, ha⟩ := SceneOK.cover hx ha
  refine from_window hp (ha.mono fun h => ?_) fun _ => full
  exact h.mono (by price)

end

/-! ## Growth and compatibility of pasting -/

namespace Cell

-- begin internal

theorem trim_on (hc : Ev c.Ok) {v : View K (X 4)}
    {n : ℕ} {d b : ℝ} (hd : a ≤ d) {u : ℋ (X 4 → E)}
    (hu : ((view c).restrict v.has).Band n d b u) :
    v.bare.Band n d (b + n*a) (c.trim u) := by
  have hp : (Ω).Band n d (n*a) c.part := by
    simpa [max_eq_left a_pos.le] using ((part_band hc).trade n).widen hd
  have on : ((view c).restrict v.has).Band n d (b + n*a) (c.trim u) := by
    rw [add_comm b]
    exact hu.smul_left (hp.restrict View.bare_sub_all)
  intro m x hx
  by_cases h : (view c).has x
  · exact on m x ⟨h, hx⟩
  · have z : v.bare.Band n d (b + n*a) (fun _ => (0:E)) := .zero
    refine (z m x hx).congr ?_
    evt [part_zero hc h] with h
    filter_upwards [h] with y e
    rw [trim, e]
    exact zero_smul _ _

-- end internal

public theorem trim_band (hc : Ev c.Ok)
    {n : ℕ} {d b : ℝ} (hd : a ≤ d) {u : ℋ (X 4 → E)}
    (hu : (view c).Band n d b u) :
    (Ω).Band n d (b + n*a) (c.trim u) := /-impl-/
  trim_on hc (v := Ω) hd (hu.restrict fun _ h => ⟨h.1, .refl⟩)

end Cell

section
variable {u v : ℋ (Cell → X 4 → E)} {n : ℕ} {d b : ℝ}

public theorem paste_band (hd : a ≤ d)
    (h : ∀ c : ℋ Cell, Ev c.Ok → (Cell.view c).Band n d b (u c)) :
    (Ω).Band n d (b + n*a) (paste u) := /-impl-/
  cellSum_band fun c hc => trim_band hc hd (h c hc)

public theorem paste_band₀ (hd : a ≤ d)
    (h : ∀ c : ℋ Cell, Ev c.Ok → (Cell.view c).Band 0 d b (u c)) :
    (Ω).Band 0 d b (paste u) := /-impl-/
  by simpa using paste_band hd h

-- begin internal

theorem paste_on {v : View K (X 4)} (hd : a ≤ d)
    (h : ∀ c : ℋ Cell, Ev c.Ok → ((view c).restrict v.has).Band 0 d b (u c)) :
    v.bare.Band 0 d b (paste u) :=
  cellSum_band fun c hc => by simpa using trim_on hc hd (h c hc)

theorem paste_vanish {v : View K (X 4)}
    (h : ∀ c : ℋ Cell, Ev c.Ok → ((view c).restrict v.has).Null (u c)) :
    v.bare.Null (paste u) :=
  (View.null_iff_band 0 a).mpr (fun _ => paste_on le_rfl fun c hc => (h c hc).band)

-- end internal

public theorem paste_null {p : ℋ (X 4) → Prop}
    (h : ∀ c : ℋ Cell, Ev c.Ok → ((Cell.view c).restrict p).Null (u c)) :
    ((Ω).restrict p).Null (paste u) := /-impl-/
  paste_vanish (v := Ω |>.restrict p) fun c hc =>
    (h c hc).restrict fun _ h => ⟨⟨h.1, h.2.2⟩, .refl⟩

-- begin internal

theorem paste_val
    (h : ∀ c : ℋ Cell, Ev c.Ok → (view c).has x → K.Bd b (u c x)) :
    K.Bd b (paste u x) := by
  have trim (c : ℋ Cell) (hc : Ev c.Ok) : K.Bd (0+b) (c.part x • u c x) := by
    by_cases hx : (view c).has x
    · exact ((part_band hc).bd.all_val x).smul (h c hc hx)
    · exact Scale.Bd.zero.congr (by
        evt [part_zero hc hx] with g; rw [g.self_of_nhds]; exact (zero_smul _ _).symm)
  apply Scale.Bd.mono _ (by simp : 0+(0+(0+(0+b))) ≤ b)
  simp only [paste_apply]
  refine .hsum (tiles_card _) fun i _ => ?_
  refine ((tileWeight_band _).bd.all_val x).smul ?_
  exact .hsum pieces_count fun k hk => trim _ (hk.mono Board.mem_pieces.mp)

-- end internal

public theorem paste_negl
    (h : ∀ c : ℋ Cell, Ev c.Ok → (Cell.view c).has x → K.Negl (u c x)) :
    K.Negl (paste u x) := /-impl-/
  fun b => paste_val fun c hc hx => h c hc hx b

public theorem paste_bd
    (h : ∀ c : ℋ Cell, Ev c.Ok → (Cell.view c).Bd b (u c)) :
    (Ω).Bd b (paste u) := /-impl-/
  View.bd_all.mpr fun x =>
    paste_val fun c hc hx => (h c hc).bare_val (d := view c) x hx

public theorem paste_plot {m : PlotKind} {u : ℋ (ℝ → Cell → X 4 → E)}
    (h : ∀ c : ℋ Cell, Ev c.Ok → (Cell.view c).Plot m (fun t => u t c)) :
    (Ω).Plot m (fun t => paste (u t)) := /-impl-/
  fun x _ => by
    have trim (c : ℋ Cell) (hc : Ev c.Ok) :
        K.Plot m (fun t => c.part x • u t c x) := by
      by_cases hx : (view c).has x
      · exact (Scale.Plot.const_bd ((part_band hc).bd.all_val x)).smul (h c hc x hx)
      · exact Scale.Plot.zero.congr fun _ _ => by
          evt [part_zero hc hx] with g; rw [g.self_of_nhds]; exact (zero_smul _ _).symm
    simp only [paste_apply]
    refine .hsum (tiles_card _) fun i _ => ?_
    refine (Scale.Plot.const_bd ((tileWeight_band _).bd.all_val x)).smul ?_
    exact .hsum pieces_count fun k hk => trim _ (hk.mono Board.mem_pieces.mp)

-- begin internal

theorem paste_shift [Cur] (u : Cell → X 4 → E) (n : ℤ) (x : X 4) :
    paste u (x + X.cons (mark n) 0) =
      paste (fun c y => u (c.shift n) (y + X.cons (mark n) 0)) x := by
  unfold paste cellSum
  rw [tile_shift]
  refine congrArg (fun f => tile f x) ?_
  funext i y; simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (· • _) (part_shift_eq ⟨k, i⟩ n y)

-- end internal

public theorem paste_agrees {τ : RefTime}
    (h : ∀ c : ℋ Cell, Ev c.Ok → τ.Agrees (Cell.view c) (u c) (v (c.shift τ.epochs))) :
    τ.Agrees (Ω) (paste u) (paste v) := /-impl-/
  fun x _ ht => by
    let w : ℋ (Cell → X 4 → E) := fun c y => v (c.shift τ.epochs) (y + τ.offset)
    refine (paste_negl (u := u - w) (fun c hc hx => h c hc x hx ht)).congr ?_
    evt []; rw [paste_sub, Pi.sub_apply, RefTime.offset, RefTime.seconds, paste_shift]
    rfl

end

section
variable {u v : ℋ (Cell → Entry)} {d b : ℝ}

public theorem pasteEntry_env (hd : a ≤ d)
    (h : ∀ c : ℋ Cell, Ev c.Ok → (Cell.view c).Env carrier d b (u c)) :
    (Ω).Env carrier d b (pasteEntry u) := /-impl-/
  ⟨fun q hq => paste_band₀ hd (fun c hc => (h c hc).band q hq),
    fun q hq => paste_null (fun c hc => (h c hc).support q hq)⟩

public theorem pasteEntry_plots {m : PlotKind} {u : ℋ (ℝ → Cell → Entry)}
    (h : ∀ c : ℋ Cell, Ev c.Ok → EntryPlots (Cell.view c) m (fun t => u t c)) :
    EntryPlots (Ω) m (fun t => pasteEntry (u t)) := /-impl-/
  fun q hq => paste_plot fun c hc => h c hc q hq

public theorem pasteEntry_sync {τ : RefTime}
    (h : ∀ c : ℋ Cell, Ev c.Ok →
      EntrySync (Cell.view c) τ (u c) (v (c.shift τ.epochs))) :
    EntrySync (Ω) τ (pasteEntry u) (pasteEntry v) := /-impl-/
  fun q hq => paste_agrees fun c hc => h c hc q hq

public theorem pasteEntry_real
    (h : ∀ c : ℋ Cell, Ev c.Ok → EntryReal (Cell.view c) (u c)) :
    EntryReal (Ω) (pasteEntry u) := /-impl-/
  fun q hq => by
    let v : ℋ (Cell → CTenF) := fun c => (u c).flip q
    refine (paste_vanish (v := Ω) (u := (fun c => u c q) - v)
      (fun c hc => (h c hc q hq).restrict fun _ hx => ⟨hx.1, .refl⟩)).congr ?_
    evt []
    rw [paste_sub, Pi.sub_apply]
    exact congrArg (_ - ·) (paste_map (starLinearEquiv ℝ).toLinearMap
      (fun c => u c (carrier.flip q)))

end

-- begin internal

namespace Cell

/-! ## The seam between adjacent cells

On the common domain of computation, every ray passage in the
downstream cell must be on the single shared track. It runs back
within the domain to the common cut, where its initial value is
specified by the same trace (possibly with a sup-value tolerance).
We can thus compare both fields on this whole domain as a region
of the downstream cell.
-/

variable {d : ℋ Cell} {i j : ℋ Addr}

def Bridge (c : ℋ Cell) (i : ℋ Addr) (d : ℋ Cell) (j : ℋ Addr) : Prop :=
  Ev (c.Edge i d j)

def seam (c d : ℋ Cell) : View K (X 4) :=
  (view c).restrict (view d).has

theorem left : (seam c d).Sub (view c) := fun _ h => ⟨h.1, .refl⟩

theorem right : (seam c d).Sub (view d) := fun _ h => ⟨h.2, .refl⟩

theorem swap : (seam c d).Sub (seam d c) := fun _ h => ⟨h.symm, .refl⟩

theorem seam_room {e : ℝ} (he : BeamCap e) : Room (seam c d) d e where
  cap := he
  sub := right
  thick hx hb :=
    ⟨⟨((Room.full c he).thick hx.1 hb).1, ((Room.full d he).thick hx.2 hb).1⟩, .refl⟩

namespace Bridge

variable {p : ℋ Port} {y : ℋ (X 3)} {t : ℋ ℝ} (br : Bridge c i d j)
include br

theorem edge : Ev (c.Edge i d j) := br

theorem ne : Ev (c ≠ d) := br.edge.mono Edge.ne
theorem src : Ev c.Ok := br.edge.mono Edge.src
theorem dst : Ev d.Ok := br.edge.mono Edge.dst

theorem src_port : Ev (c.Has (c.port i)) := by
  evt [cellNet, br.edge] with net h; exact h.src.has h.slot

theorem dst_port : Ev (d.Has (d.port j)) := by
  evt [cellNet, br.edge] with net h; exact h.dst.has (d.inputs_sub h.input)

theorem hi : Ev (c.hi = d.lo) := by
  evt [cellNet, br.edge] with net h; exact h.hi

theorem track (r : Passage d p t y) (hc : (view c).has (d.spot p t y)) :
    Ev (p = d.port j) := by
  obtain ⟨q, hq, g⟩ := hc
  have n := r.window.near r.port r.op
  have e := (SceneOK.overlap br.src br.dst br.ne hq r.port
    (g.aperture (by price)) (n.aperture (by price))).mono And.left
  evt [e, hq, br.src_port, r.port, br.dst_port, br.edge] with e hq ci hp dj h
  by_cases l : c.leg = none
  · have l' := h.alternating.mp l
    exact Option.some.inj ((hp.leg l').symm.trans (dj.leg l'))
  · exact e.symm.trans ((Option.some.inj ((hq.leg l).symm.trans (ci.leg l))).trans h.port)

variable {u v : ℋ Entry} {b : ℝ}

theorem within : Within (seam c d) d u where
  back {p _ t y} r hx _ := .inl fun {s} hs => by
    have tube : Ev (c.tube (c.port i) = d.tube p) := by
      evt [br.edge, br.track r hx.1] with h e
      rw [e, h.tube]
    have last : Window c t :=
      (view_window hx.1 br.src_port).congr (by
        evt [tube, r.time] with e time; rw [e, time])
    have pass : Passage c (c.port i) s y :=
      ⟨br.src_port, ((window_end br.src).congr br.hi).uIcc last hs, r.op⟩
    refine ⟨view_ball pass.at_view (Scale.Bd.zero.congr ?_), (r.shorter hs).at_view⟩
    evt [tube]
    unfold spot; rw [tube, sub_self]

theorem initial
    (h : ∀ n : ℋ ℤ, ∀ Y : ℋ (X 3), K.Bd b ((c.give u i - d.take v j) n Y)) :
    Initial (seam c d) d b (u-v) := by
  intro p n Y hl _ hx
  refine (h n Y).congr ?_
  evt [cellNet, br.edge, br.track hl.start hx.1] with net h e
  rw [e, (launch_linear ..).map_sub, give_grab, take_grab, h.cut]
  rfl

theorem initial_similar (h : K.TrSimilar (c.give u i) (d.take v j)) :
    Initial (seam c d) d b (u-v) :=
  br.initial fun n Y => h n Y b

/-- Gain weight uniformly small on a seam. -/
theorem weight (hx : (seam c d).has x) :
    K.Bd (-duration d) ((viewGain d).w x) := by
  have hc : K.Bd 0 (Real.exp (x 0 - c.hi)) := view_hi hx.1
  have h := hc.mul (duration_mag br.dst).inv.bd
  rw [zero_add] at h
  refine h.congr ?_
  evt [br.hi] with h
  rw [h, ← Real.exp_neg, ← Real.exp_add]
  rw [show x 0 - d.lo + -(d.hi - d.lo) = x 0 - d.hi by ring]
  rfl

theorem raw {e k : ℝ} {f : ℋ LF} (he : BeamCap e)
    (hu : Radiation (seam c d) e f 0 u) (hv : Radiation (seam c d) e f 0 v)
    (h : K.TrPays k (c.give u i - d.take v j)) :
    (seam c d).Env carrier e (3 - k) (u-v) := by
  have P : Room (seam c d) d e := seam_room he
  have g := (stable_raw P.region hu.fit hv.fit br.within
    (br.initial (fun n Y => h n Y)) (hu.law.bd (-k)) (hv.law.bd _) null_refl.band).env
  refine (g.restrict P.under).renew P.reg fun q hq =>
    View.bd_bare.mpr fun y hy => Scale.of_dom_bd ((g.band q hq).bd y hy) ?_
  exact ((br.weight hy).mul (K.pow_mag _).bd).mono (by price)

end Bridge

/-! ## Pasting with errors

We repeatedly want to say that a family of local fields equals
(possibly up to a given exponent) some global one. It is enough
to have the comparison on every cell, provided the global field
is null where the partition isn't known to add up to one.
All regions use bare weights in these lemmas.
-/

abbrev inside (v : View K (X 4)) (c : ℋ Cell) :=
  (view c).restrict v.has

abbrev shade (v : View K (X 4)) :=
  v.bare.restrict (fun x => ¬beamActive x)

variable {v : View K (X 4)}

theorem in_cell : (inside v c).Sub (view c) := fun _ h => ⟨h.1, .refl⟩

theorem internal_sub : (inside v c).Sub v.bare := fun _ h => ⟨h.2, .refl⟩

theorem shade_sub : (shade v).Sub v.bare := fun _ h => ⟨h.1, .refl⟩

theorem echo (hv : v.bare.Sub (workV 30)) {g : ℋ (X 4 → E)}
    (hg : (shade v).Null g) :
    v.bare.Null (paste (fun _ => g) - g) := by
  have hshade : (shade v).Null (paste (fun _ => g) - g) :=
    (paste_vanish (v := shade v) fun c _ => hg.restrict internal_sub).sub hg
  intro m b x hx
  by_cases h : beamActive x
  · refine (View.Null.zero (d := v.bare) (F := E) m b x hx).congr ?_
    evt [paste_partition (hv x hx).1 h] with e
    filter_upwards [e] with y hy
    rw [Pi.sub_apply, paste_repeat, hy, Pi.one_apply, one_smul, sub_self]
  · exact hshade m b x ⟨hx, h⟩

variable {e b : ℝ}

theorem follow (hv : v.bare.Sub (workV 30)) (he : a ≤ e)
    {u : ℋ (Cell → X 4 → E)} {g : ℋ (X 4 → E)}
    (hg : (shade v).Null g)
    (h : ∀ c : ℋ Cell, Ev c.Ok → (inside v c).Band 0 e b (u c - g)) :
    v.bare.Band 0 e b (paste u - g) := by
  have hp := paste_on (v := v) (u := u - fun _ => g) he h
  exact (hp.add (echo hv hg).band).congr (by
    evt []; rw [paste_sub]; exact sub_add_sub_cancel ..)

abbrev pageRegion (c : ℋ Cell) := inside (workV 30) c

theorem cohere {u : ℋ (Cell → X 4 → E)} (he : a ≤ e)
    (hu : (shade (view c)).Null (u c))
    (h : ∀ {c d : ℋ Cell} {i j : ℋ Addr}, Bridge c i d j →
      (seam c d).Band 0 e b (u c - u d)) :
    (pageRegion c).Band 0 e b (paste u - u c) := by
  refine follow (v := pageRegion c) internal_sub he
    (hu.restrict (fun _ hx => ⟨⟨hx.1.1, hx.2⟩, .refl⟩)) fun d _ => ?_
  suffices (seam d c).Band 0 e b (u d - u c) from
    this.restrict fun _ hx => ⟨⟨hx.1, hx.2.1⟩, .refl⟩
  by_cases hn : Ev (d = c)
  · exact View.Band.zero.congr (by evt [hn]; rw [hn, sub_self]; rfl)
  intro m x hx
  rcases adjacent hx.1 hx.2 (Ev.not_iff.mpr hn) with ⟨_, _, g⟩ | ⟨_, _, g⟩
  · exact h g m x hx
  · have k := (h g).neg.restrict swap
    exact k.congr (Ev.all (neg_sub ..)) m x hx

theorem cohere_null {u : ℋ (Cell → X 4 → E)}
    (hu : (shade (view c)).Null (u c))
    (h : ∀ {c d : ℋ Cell} {i j : ℋ Addr}, Bridge c i d j →
      (seam c d).Null (u c - u d)) :
    (pageRegion c).Null (paste u - u c) :=
  (View.null_iff_band 0 a).mpr fun _ => cohere le_rfl hu fun br => (h br).band

/-- Pasting a balance law. The displacement can be an approximate
match to local data; the source field is pasted by the partition. -/
theorem combine {f : ℋ LF} {A : ℋ CTenF} {D S : ℋ (Cell → CTenF)}
    (hv : v.bare.Sub (workV 30))
    (localLaw : ∀ c : ℋ Cell, Ev c.Ok → Balance (view c) f 0 (D c) (S c))
    (low : CanF v.bare 1 f 0) (high : CanF v.bare 1 f A)
    (shadeA : (shade v).Null A)
    (near : ∀ c : ℋ Cell, Ev c.Ok → (inside v c).Band 0 1 b (A - D c)) :
    v.bare.Band 0 1 (b + 5) (beamF f A - beamF f 0 + paste S) := by
  have glow : (shade v).Null (beamF f 0 - beamF f A) :=
    ((low.restrict (d' := shade v) shade_sub).transfer
      null_refl (shadeA.neg.congr (Ev.all (zero_sub _).symm))).2
  have small : a ≤ 1 := by price only [low.min, a_z, z_eps]
  refine (follow (u := S) hv small glow ?_).congr (by evt []; abel)
  intro c hc
  have h := (localLaw c hc).restrict (d' := inside v c) in_cell
  have k := (high.restrict (d' := inside v c) internal_sub).lipschitz
    h.hi null_refl.band (near c hc)
  refine (k.add h.law.band).congr ?_
  evt []; funext x; simp only [Pi.add_apply, Pi.sub_apply]; abel

theorem below (he : BeamCap e) : a ≤ e := a_z.trans (z_cap he)
theorem below_one (he : BeamCap e) : e ≤ 1 := by price only [he.2]

theorem canWork (hv : v.bare.Sub (workV 30)) {f : ℋ LF} {A : ℋ CTenF}
    (hf : BeamLF e f) (ha : v.bare.Band 0 1 (-15) A) :
    CanF v.bare 1 f A :=
  have le := below_one hf.cap
  have s : v.bare.Sub lfView := hv.trans (BeamOK.rim.work_sub (by price))
  ⟨hf.cap.1.trans le, le_rfl, s, rfl,
    ((hf.good.restrict s).widen le).grow (by price), ha.grow (by price)⟩

/-! ## Comparing records across a seam -/

variable {w w' : ℋ Page} {f : ℋ LF}

theorem Record.change (h : Record v e f w) (hw : Ev (w = w')) :
    Record v e f w' where
  env i := (h.env i).congr (by evt [hw]; rw [hw])
  high i hi := (h.high i hi).congr (by evt [hw]; rw [hw])
  act := by apply h.act.congr_ev <;> evt [hw] <;> rw [hw]
  cmp := by refine h.cmp.congr_ev (Ev.all rfl) ?_ ?_ <;> evt [hw] <;> rw [hw]
  driver := by refine h.driver.congr_ev (Ev.all rfl) ?_ ?_ <;> evt [hw] <;> rw [hw]

theorem Computed.record (h : Computed c e f w) (hf : BeamLF e f) :
    Record (view c) e f w := by
  obtain ⟨_, _, hu, hv, hw⟩ := h
  exact (tickets hf hu hv).record.change (hw.mono Eq.symm)

theorem Computed.link (h : Computed c e f w) : Link (view c) c w := by
  obtain ⟨u, v, _, _, hw⟩ := h
  have l : Link (view c) c (c.solve f u v) := solve_link
  exact ⟨l.bound.congr (by evt [hw]; rw [hw]), l.rem.congr (by evt [hw]; rw [hw])⟩

theorem Computed.support (h : Computed c e f w) (hf : BeamLF e f)
    (r : FieldTag) : (shade (view c)).EnvNull carrier (w r) := by
  obtain ⟨_, _, hu, hv, hw⟩ := h
  have b := ((tickets hf hu hv).page_bounds.at_field r).support
  exact b.congr (by evt [hw]; rw [hw])

theorem Room.by_value (P : Room v c e) {f g : ℋ CTenF}
    (h : v.Null f) (hfg : ∀ x : ℋ (X 4), v.has x → Ev (f x = g x)) :
    v.Null g :=
  h.germ fun _ hx => Scale.monad_nhds fun y hy => hfg y (P.thick hx (hy _)).1

theorem Link.masked (P : Room v c e) (h : Link v c w)
    (hoff : ∀ x : ℋ (X 4), v.has x → Ev (c.elMask x = 0)) :
    v.Null (w .bound).low := by
  refine P.by_value h.bound fun x hx => ?_
  evt [hoff x hx] with e
  rw [Pi.sub_apply, sub_eq_self]
  funext i; rw [correction, elPi, Pel.pi_apply, Pel.op_apply, e, zero_smul]; rfl

theorem Computed.supply (h : Computed c e f w) (he : BeamCap e)
    (hs : Ev c.zone.Supply) : (view c).Null (w .bound).low :=
  h.link.masked (.full c he) fun _ _ =>
    hs.mono fun s => congrFun (elMask_supply s) _

theorem Link.seam (he : BeamCap e) (h : Link (seam c d) c w) :
    Link (seam c d) d w := by
  have P : Room (Cell.seam c d) d e := seam_room he
  have same (x : ℋ (X 4)) (hx : (Cell.seam c d).has x) (p : Pel) :
      Ev (c.elPi p (w .driver).low x = d.elPi p (w .driver).low x) := by
    evt [elMask_overlap hx.1 hx.2] with e
    funext i; simp only [elPi, Pel.pi_apply, Pel.op_apply, e]
  constructor
  · exact P.by_value h.bound fun x hx => (same x hx .W).mono fun e => by
      rw [Pi.sub_apply, Pi.sub_apply, correction, correction, e]
  · exact P.by_value h.rem fun x hx => (same x hx .S).mono fun e => by
      simp only [leftover, filtered, Pi.sub_apply, e]

variable {l : ℋ Logbook}

namespace Bridge
variable (br : Bridge c i d j) (h : Logged e f l)
include br h

/-- Even without a global match, the low displacement matches.
Use full record uniqueness on sender seams; elsewhere the
division mask vanishes throughout the overlap. -/
theorem bound :
    (seam c d).Null ((l c .bound).low - (l d .bound).low) := by
  have P : Room (seam c d) d e := seam_room h.lf.cap
  have src := h.at_cell c br.src
  have dst := h.at_cell d br.dst
  have t := (src.link.restrict (left (d := d))).seam h.lf.cap
  have r := dst.link.restrict (right (c := c))
  by_cases sent : Ev (∃ k, c.zone = .send k)
  · exact (Record.unique P h.lf ((src.record h.lf).restrict left)
      ((dst.record h.lf).restrict right) t r br.within br.within
      (fun _ => br.initial_similar (h.act c d i j br.edge sent))
      (fun _ => br.initial_similar (h.cmp c d i j br.edge sent)) .bound).low
  have off (x : ℋ (X 4)) (hx : (seam c d).has x) : Ev (d.elMask x = 0) := by
    refine elMask_overlap_zero hx.2 hx.1 (br.ne.mono Ne.symm) ?_
    evt [Ev.not_iff.mpr sent] with h
    intro e k hk
    exact h ⟨k, e.symm.trans hk⟩
  exact (t.masked P off).sub (r.masked P off)

theorem act (hm : Matches (fun c => l c .act)) :
    (seam c d).EnvNull carrier (l c .act - l d .act) := by
  have P : Room (seam c d) d e := seam_room h.lf.cap
  exact Radiation.unique P.region
    (Record.raw_act P.toPatch h.lf (((h.at_cell c br.src).record h.lf).restrict left))
    (Record.raw_act P.toPatch h.lf (((h.at_cell d br.dst).record h.lf).restrict right))
    br.within (br.bound h)
    (fun _ => br.initial_similar (hm c d i j br.edge))

end Bridge

/-! ## Pasting with raw trace errors -/

theorem paste_dark {z : ℋ (Cell → Entry)}
    (h : ∀ c : ℋ Cell, Ev c.Ok → (shade (view c)).EnvNull carrier (z c)) :
    (shade Ω).EnvNull carrier (pasteEntry z) :=
  fun q hq => paste_null fun c hc => h c hc q hq

theorem dark_all : (shade v).Sub (shade Ω) :=
  fun _ hx => ⟨⟨trivial, hx.2⟩, .refl⟩

end Cell

-- end internal

/-- Raw pasting estimate, allowing mismatches that are small in sup cost. -/
public theorem raw_paste_gap {d : ℝ} {f : ℋ LF} {z : ℋ (Cell → Entry)} (hf : BeamLF d f)
    (hz : ∀ c : ℋ Cell, Ev c.Ok →
      ∃ u : ℋ Feed, Cell.disk c d u ∧ Ev (z c = c.raw f u))
    {k : ℝ}
    (hgap : ∀ (c c' : ℋ Cell) (i j : ℋ Addr), Ev (c.Edge i c' j) →
      K.TrPays k (c.give (z c) i - c'.take (z c') j)) :
    (workV 30).Band 0 1 (10 - k)
      (beamF f (pasteEntry z).wave - beamF f 0 + (pasteEntry z).low) := /-impl-/ by
  -- View each raw entry as the comparison field of a page.
  choose u hu eq using hz
  let w (c : ℋ Cell) (hc : Ev c.Ok) : ℋ Page :=
    fun | .cmp => z c | i => c.solve f (u c hc) (u c hc) i
  have hw (c) (hc) : Computed c d f (w c hc) := by
    refine ⟨_, _, hu c hc, hu c hc, ?_⟩
    evt [eq c hc] with q; funext i; unfold w; split
    · rw [q, solve_cmp]
    · rfl
  have recd (c : ℋ Cell) (hc : Ev c.Ok) : Record (view c) d f (w c hc) :=
    (hw c hc).record hf
  have env (c : ℋ Cell) (hc : Ev c.Ok) :
      (view c).Env carrier d (-15) (z c) :=
    (recd c hc).env .cmp
  have sh (c : ℋ Cell) (hc : Ev c.Ok) :
      (shade (view c)).EnvNull carrier (z c) :=
    (hw c hc).support hf .cmp
  have law (c : ℋ Cell) (hc : Ev c.Ok) :
      Balance (view c) f 0 (z c).wave (z c).low := by
    have h := (recd c hc).cmp
    simp only [zero_add] at h
    exact h
  -- Radiation stability with the given error controls discrepancies
  -- on each seam; cohere with the pasted field; paste the balance.
  have edge {c c' : ℋ Cell} {i j : ℋ Addr} (br : Bridge c i c' j) :
      (seam c c').Env carrier d (3 - k) (z c - z c') := by
    have P : Room (seam c c') c' d := seam_room hf.cap
    exact br.raw hf.cap
      (Record.raw_cmp P.toPatch hf ((recd c br.src).restrict left))
      (Record.raw_cmp P.toPatch hf ((recd c' br.dst).restrict right))
      (hgap c c' i j br.edge)
  have total := pasteEntry_env (below hf.cap) env
  have near (c : ℋ Cell) (hc : Ev c.Ok) :
      (pageRegion c).Env carrier d (3-k) (pasteEntry z - z c) :=
    { band := fun q hq => cohere (u := fun c => z c q) (below hf.cap) (sh c hc q hq)
        fun br => (edge br).band q hq
      support :=
        ((total.restrict (show (pageRegion c).Sub Ω from fun _ _ => ⟨trivial, .refl⟩)).sub
          ((env c hc).restrict in_cell)).support }
  have hv : (workV 30).bare.Sub (workV 30) := View.Sub.refl
  have he := below_one hf.cap
  exact (combine (D := fun c => (z c).wave) (S := fun c => (z c).low) hv law
    (canWork hv hf .zero)
    (canWork hv hf ((total.wave he).restrict View.bare_sub_all))
    ((paste_dark sh).wave.restrict dark_all)
    (fun c hc => ((near c hc).wave he).congr (Ev.all (Entry.wave_sub ..)))).grow (by price)

/-! ## Pasting the log -/

namespace Logged

variable {l : ℋ Logbook} {d : ℝ} {f : ℋ LF} (h : Logged d f l)
include h

public theorem env (r : FieldTag) : (Ω).Env carrier d (-15) (pastePage l r) := /-impl-/
  pasteEntry_env (below h.lf.cap) fun c hc => ((h.at_cell c hc).record h.lf).env r

public theorem support (r : FieldTag) :
    ((Ω).restrict (fun x => ¬ beamActive x)).EnvNull carrier (pastePage l r) := /-impl-/
  paste_dark fun c hc => (h.at_cell c hc).support h.lf r

/-- Metric correction agrees on each cell, even with open cuts other than
sender cuts. -/
public theorem bound (hc : Ev c.Ok) :
    ((Cell.view c).restrict (fun x => Ev (x ∈ work 30))).Null
      ((pastePage l .bound).low - (l c .bound).low) := /-impl-/
  cohere_null (u := fun c => (l c .bound).low) (((h.at_cell c hc).support h.lf .bound).low)
    fun br => br.bound h

public theorem bound_supply (hc : Ev c.Ok) (hs : Ev c.zone.Supply) :
    ((Cell.view c).restrict (fun x => Ev (x ∈ work 30))).Null
      (pastePage l .bound).low := /-impl-/
  have q := ((h.at_cell c hc).supply h.lf.cap hs).restrict (in_cell (v := workV 30))
  ((h.bound hc).add q).congr (Ev.all (sub_add_cancel ..))

/-- With full act matches, local agreement also for the whole act field. -/
public theorem act_local (hm : Matches (fun c => l c .act)) (hc : Ev c.Ok) :
    ((Cell.view c).restrict (fun x => Ev (x ∈ work 30))).EnvNull carrier
      (pastePage l .act - l c .act) := /-impl-/
  fun q hq =>
    cohere_null (u := fun c => l c .act q)
      ((h.at_cell c hc).support h.lf .act q hq) fun br => br.act h hm q hq

-- begin internal

/-- Residual lemma accepting another (accurate) high wave.
Used in past testing. -/
theorem with_high {v : View K (X 4)} {H : ℋ CTenF} {b : ℝ}
    (hv : v.bare.Sub (workV 30))
    (cap : v.bare.Band 0 1 (-15) H)
    (sz : (shade v).Null H)
    (near : ∀ c : ℋ Cell, Ev c.Ok → (inside v c).Band 0 1 b (H - (l c .act).wave)) :
    v.bare.Band 0 1 (b + 5)
      (beamF f ((pastePage l .bound).low + H) - beamF f 0 +
        (pastePage l .cmp).low + (pastePage l .rem).low) := by
  let D : ℋ (Cell → CTenF) := fun c => (l c .bound).low + (l c .act).wave
  let S : ℋ (Cell → CTenF) := fun c => (l c .cmp).low + (l c .rem).low
  have g := canWork hv h.lf
    ((((h.env .bound).low.widen (below_one h.lf.cap)).restrict View.bare_sub_all).add cap)
  refine (combine (D := D) (S := S) hv
    (fun c hc => ((h.at_cell c hc).record h.lf).identity)
    (canWork hv h.lf .zero) g
    (((h.support .bound).low.restrict dark_all).add sz)
    (fun c hc => ?_)).congr ?_
  · have s : (inside v c).Sub (pageRegion c) := fun x hx =>
      ⟨⟨hx.1, (hv x hx.2).1⟩, .refl⟩
    refine (((h.bound hc).restrict s).band.add (near c hc)).congr (Ev.all ?_)
    intro; exact sub_add_sub_comm ..
  · evt []
    have s : paste S = (pastePage l .cmp).low + (pastePage l .rem).low :=
      paste_add (fun c => (l c .cmp).low) (fun c => (l c .rem).low)
    rw [s, ← add_assoc]; rfl

-- end internal

/-- Global radiation decomposition (acceleration equation). -/
public theorem identity (hm : Matches (fun c => l c .act)) :
    (workV 30).Null
      (beamF f ((pastePage l .bound).low + (pastePage l .act).wave) - beamF f 0 +
        (pastePage l .cmp).low + (pastePage l .rem).low) := /-impl-/ by
  refine (View.null_iff_band 0 1).mpr fun b => ?_
  rw [← sub_add_cancel b 5]
  have hv : (workV 30).bare.Sub (workV 30) := View.Sub.refl
  exact h.with_high hv
    (((h.env .act).wave (below_one h.lf.cap)).restrict View.bare_sub_all)
    ((h.support .act).wave.restrict dark_all)
    fun c hc => (h.act_local hm hc).wave.band.congr (Ev.all (Entry.wave_sub ..))

end Logged

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
