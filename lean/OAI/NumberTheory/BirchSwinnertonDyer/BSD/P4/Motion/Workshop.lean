module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Matched
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
import Mathlib.Tactic.Module


/-!
## Perturbing uniformly to match nearby cells

A request is a source cell together with precision. We choose a
slightly larger rational parameter `τ` so the perturbed positive
cutoffs correspond to another source cell. The parameter still only
depends on the request, not on the target cell or the band.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open P2 hiding Cell
open P3.Global P3.Mask
open Filter Topology Pillow

variable {d : Type}

namespace Request

/-- Cushion parameter rational enough for `shrink`. -/
def τ (r : Request d) : ℝ :=
  if h : 0 < r.δ then (exists_rat_btwn (show r.δ < 2 * r.δ by linarith)).choose else 0

lemma δ_pos : ∀ᶠ r : Request d in fine, 0 < r.δ :=
  tendsto_comap self_mem_nhdsWithin

lemma τ_bound : ∀ᶠ r : Request d in fine, r.δ < r.τ ∧ r.τ < 2 * r.δ := by
  filter_upwards [δ_pos] with r h
  rw [τ, _root_.dite_eq_left h]
  exact (exists_rat_btwn (by linarith)).choose_spec

lemma τ_pos : ∀ᶠ r : Request d in fine, 0 < r.τ := by
  filter_upwards [δ_pos, τ_bound] with r h₁ h₂
  exact h₁.trans h₂.1

lemma τ_tends : Tendsto (@τ d) fine (𝓝[>] 0) := by
  have h : Tendsto (@δ d) fine (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' h ?_ (τ_bound.mono fun _ h => h.1.le)
    (τ_bound.mono fun _ h => h.2.le), τ_pos⟩
  simpa using h.const_mul 2

structure Ready (r : Request d) : Prop where
  pos : 0 < r.τ
  big : r.δ ≤ r.τ
  shrink_pos : 0 < shrink r.τ

lemma ready : ∀ᶠ r : Request d in fine, Ready r := by
  have h := (continuous_shrink.tendsto 0).comp
    ((τ_tends (d := d)).mono_right nhdsWithin_le_nhds)
  filter_upwards [τ_pos, τ_bound, h.eventually (lt_mem_nhds (show 0 < shrink 0 by simp))]
    with _ a b c
  exact ⟨a, b.1.le, c⟩

lemma Ready.smaller {r : Request d} (hr : r.Ready) :
    ∃ u : Cell d, u.side = r.q.side * shrink r.τ := by
  have pos := mul_pos r.q.side_pos hr.shrink_pos
  have le : r.q.side * shrink r.τ ≤ r.q.side :=
    mul_le_of_le_one_right r.q.side_pos.le (by unfold shrink; linarith only [hr.pos])
  refine ⟨⟨_, _, r.q.lo_nonneg, fun i => (add_le_add le_rfl le).trans (r.q.end_le i), pos,
    le.trans r.q.side_le, ?_⟩, rfl⟩

  obtain ⟨z, hz⟩ : ∃ z : ℚ, r.q.side * shrink r.τ = z := by
    obtain ⟨w, hw⟩ : ∃ w : ℚ, r.τ = w := by
      unfold τ
      split
      · exact ⟨_, rfl⟩
      · exact ⟨0, by simp⟩
    obtain ⟨m, n, _, _, h⟩ := r.q.rat
    exact ⟨m / n * (1 - 4 * w), by simp [shrink, hw, h]⟩
  have hnum := Rat.num_pos.mpr (Rat.cast_pos.mp (pos.trans_eq hz))
  refine ⟨z.num.toNat, z.den, by omega, z.den_pos, ?_⟩
  rw [hz, Rat.cast_def]
  congr 1
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]

end Request

def plinth (axis : d → ℝ) (b : ℝ) (B : Band) : Plain d :=
  Twist.rectangle fun i => B.baseline b (axis i)

namespace Near

variable {axis : d → ℝ} {b : ℝ} {B : Band} {r : Request d} {u : Cell d}
  (h : Near axis B r u) (ready : r.Ready) {θ : ℝ} (hθ : θ ∈ B.slope)

include h ready hθ

omit h in
lemma error_le :
    r.δ * θ * r.q.side ≤ (θ * r.q.side) * r.τ := by
  rw [mul_assoc, mul_comm r.δ]
  exact mul_le_mul_of_nonneg_left ready.big
    (mul_pos (B.slope.pos_of_mem hθ) r.q.side_pos).le

lemma podium_bound (hb : 0 ≤ b) :
    plinth axis b B + θ • (podium b r.q - plinth axis b B) ≤
      podium b u + ((θ * r.q.side) * r.τ) • cost b := by
  constructor
  · intro i
    have hl := (abs_le.mp (h.endpoints hθ i le_rfl (Arc.le _)).1).2.trans
      (error_le ready hθ)
    have hh := (neg_le_neg (error_le ready hθ)).trans
      (abs_le.mp (h.endpoints hθ i (Arc.le _) le_rfl).2).1
    simp only [plinth, Band.baseline, Arc.pole, cost, Twist.pole_add, Twist.pole_smul,
      Twist.pole_sub, podium, Twist.pole_rectangle, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      arc_l, arc_r]
    rw [← sub_nonneg]
    convert add_nonneg
      (smul_nonneg (mul_nonneg hb (sub_nonneg.mpr hh)) Pole.H_nonneg)
      (smul_nonneg (mul_nonneg hb (sub_nonneg.mpr hl)) dy_nonneg) using 1
    module
  · simp [podium, plinth, cost]

variable [Nonempty d]

lemma side_bound :
    |u.side - θ * r.q.side| ≤ 2 * ((θ * r.q.side) * r.τ) := by
  obtain ⟨i⟩ := ‹Nonempty d›
  obtain ⟨hl, hh⟩ := h.endpoints hθ i le_rfl (Arc.le _)
  unfold Cell.hi at hh
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hl, abs_le.mp hh, error_le ready hθ]

lemma side_strict :
    (θ * r.q.side) * shrink r.τ < u.side ∧
    u.side < (θ * r.q.side) * fat r.τ := by
  have pos := mul_pos (mul_pos (B.slope.pos_of_mem hθ) r.q.side_pos) ready.pos
  have hs := abs_le.mp (h.side_bound ready hθ)
  unfold shrink fat
  constructor <;> linarith only [pos, hs]

end Near

private lemma Pillow.Fits.le_residual {b : ℝ} {p : Pillow d} {x : Address d}
    (hp : p.Fits b x.D) (t c a : ℝ) (small : c * shrink t ≤ a)
    (big : a - c * shrink t ≤ c * (6 * t)) :
    c • ((p.press b x t).D - hub b) ≤
      a • (x.D - hub b) - (c * t) • cost b := by
  rw [← sub_nonneg]
  simp only [press]
  convert add_nonneg
    (smul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr hp.le))
    (smul_nonneg (sub_nonneg.mpr big) (neg_nonneg.mpr p.nonpos)) using 1
  module

lemma Pillow.Fits.press_le {b : ℝ} {p : Pillow d} {x : Address d}
    (hp : p.Fits b x.D) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    (p.press b x t).D ≤ x.D := by
  have h := hp.le_residual t 1 1 (by unfold shrink; linarith)
    (by unfold shrink; linarith)
  rw [one_smul, one_smul, one_mul] at h
  exact sub_le_sub_iff_right _ |>.mp (h.trans (sub_le_self _ (smul_nonneg ht (cost_nonneg hb))))

lemma Near.match_press [Nonempty d] {axis : d → ℝ} {b : ℝ} {B : Band}
    {r : Request d} {u : Cell d} {p : Pillow d} {x : Address d}
    (h : Near axis B r u) (hb : 0 ≤ b) (hr : r.Ready) (hp : p.Fits b x.D) :
    B.slope.Match (plinth axis b B) (plinth axis b B)
      ((p.press b x r.τ).place b r.q).D (x.place b u).D := by
  intro θ hθ
  simp only [Address.D_place, plant]
  have h₁ := h.podium_bound hr hθ hb
  have small := (h.side_strict hr hθ).1.le
  have h₂ := hp.le_residual _ _ _ small (by
    unfold shrink; linarith only [(abs_le.mp (h.side_bound hr hθ)).2])
  convert add_le_add h₁ h₂ using 1 <;> module

/-- Full cutoff match and twist match. -/
structure Flow (axis : d → ℝ) (b : ℝ) (B : Band) (x y : Address d) : Prop where
  cut : WW.Matched B.slope x.w y.w
  pos : B.slope.Match (plinth axis b B) (plinth axis b B) x.D y.D

variable {axis : d → ℝ} {b : ℝ} {B : Band} {r : Request d} {u : Cell d}
  {p : Pillow d} {x y : Address d}

lemma flow_one_iff : Flow axis b 1 x y ↔ WW.Matched 1 x.w y.w ∧ x.D ≤ y.D := by
  constructor
  · intro h
    exact ⟨h.cut, by simpa using h.pos⟩
  · rintro ⟨hw, h⟩
    exact ⟨hw, by simpa⟩

lemma matched_offset {J : P3.Slope} {f g : Letter → ℝ}
    (hm : ∀ a : Letter, a.Matched J (f a) (g a)) (w : Wrd d) :
    WW.Matched J (w.offset f) (w.offset g) := by
  induction w with
  | base => exact .base _
  | mul _ _ hx hy => exact .mul hx hy
  | ins a _ _ =>
    apply WW.Matched.ins
    simpa only [Letter.Matched, add_assoc, add_le_add_iff_left] using hm a

lemma matched_jump {J : P3.Slope} (hr : r.Ready)
    (bound : ∀ θ ∈ J, (θ * r.q.side) * shrink r.τ < u.side ∧
      u.side < (θ * r.q.side) * fat r.τ)

    (w : Wrd d) :
    WW.Matched J ((w.offset (jump r.τ)).shift (Real.log r.q.side)) (w.shift (Real.log u.side)) := by
  rw [WW.shift_eq_offset, WW.shift_eq_offset, WW.offset_offset]
  refine matched_offset (fun a => Letter.matched_iff.mpr ?_) _
  intro θ hθ
  simp only [Pi.add_apply, jump]
  have hp := J.pos_of_mem hθ
  split
  · have h := Real.log_lt_log u.side_pos (bound θ hθ).2
    have hf : 0 < fat r.τ := by unfold fat; linarith only [hr.pos]
    rw [Real.log_mul (mul_pos hp r.q.side_pos).ne' hf.ne',
      Real.log_mul hp.ne' r.q.side_pos.ne'] at h
    linarith only [h]
  · have h := Real.log_lt_log (mul_pos (mul_pos hp r.q.side_pos) hr.shrink_pos) (bound θ hθ).1
    rw [Real.log_mul (mul_pos hp r.q.side_pos).ne' hr.shrink_pos.ne',
      Real.log_mul hp.ne' r.q.side_pos.ne'] at h
    linarith only [h]

lemma Near.flow_press [Nonempty d] (h : Near axis B r u)
    (hb : 0 ≤ b) (hr : r.Ready) (hp : p.Fits b x.D) :
    Flow axis b B ((p.press b x r.τ).place b r.q) (x.place b u) :=
  ⟨matched_jump hr (fun _ hh => h.side_strict hr hh) x.w, h.match_press hb hr hp⟩

lemma Pillow.Fits.flow_press (hp : p.Fits b x.D) (hb : 0 ≤ b) (hr : r.Ready) :
    Flow axis b 1 ((p.press b x r.τ).place b r.q) (x.place b r.q) := by
  refine flow_one_iff.mpr ⟨matched_jump hr ?_ _, plant_mono _ _ (hp.press_le hb hr.pos.le)⟩
  intro θ hθ
  have : θ = 1 := by simpa using hθ
  have hpos := mul_pos r.q.side_pos hr.pos
  subst θ
  unfold shrink fat
  constructor <;> linarith only [hpos]

/-! Loose common target. -/

private lemma offset_both (J : P3.Slope) (f g : Letter → ℝ) :
    ∃ k : Letter → ℝ,
      (∀ a : Letter, a.Matched J (f a) (k a)) ∧
      (∀ a : Letter, a.Matched 1 (g a) (k a)) := by
  refine ⟨fun a => if a.neg then min (f a + Real.log J.lo) (g a) else
    max (f a + Real.log J.hi) (g a), ?_, ?_⟩
  · intro a; simp only [Letter.Matched]
    split
    · exact min_le_left ..
    · exact le_max_left ..
  · intro a
    simp only [Letter.Matched, P3.Slope.one_lo, P3.Slope.one_hi, Real.log_one, add_zero]
    split
    · exact min_le_right ..
    · exact le_max_right ..

lemma exists_loose {k : Letter → ℝ} (hx : x.Room k)
    (axis : d → ℝ) (b : ℝ) (B : Band) (q u : Cell d) :
    ∃ z, Address.Room k z ∧ Flow axis b B (x.place b q) z ∧ Flow axis b 1 (x.place b u) z := by
  obtain ⟨off, h₁, h₂⟩ := offset_both B.slope (fun _ => Real.log q.side) (fun _ => Real.log u.side)
  let a := x.place b q
  let c := x.place b u
  let w := x.w.offset off
  let r := plinth axis b B
  let p := a.D.pole ⊔ c.D.pole ⊔ r.pole
  let cost (i) := max 0 (w.margin k i - (p i).width + 1)
  let P (i) := p i + cost i • Pole.H
  let D : Plain d := Twist.rectangle P
  have h : p ≤ P := fun _ => le_add_of_nonneg_right (smul_nonneg (le_max_left ..) Pole.H_nonneg)
  have h₃ : r ≤ D := ⟨le_trans le_sup_right h, le_rfl⟩
  have h₄ : a.D ≤ D := by
    refine ⟨le_trans le_sup_left (le_trans le_sup_left h), ?_⟩
    simpa [a, D] using smul_nonpos_of_nonneg_of_nonpos q.side_pos.le hx.sparse.nonpos
  have h₅ : c.D ≤ D := by
    refine ⟨le_trans le_sup_right (le_trans le_sup_left h), ?_⟩
    simpa [c, D] using smul_nonpos_of_nonneg_of_nonpos u.side_pos.le hx.sparse.nonpos

  refine ⟨⟨w, D⟩, .rect rfl ?_, ⟨matched_offset h₁ _, ?_⟩,
    flow_one_iff.mpr ⟨matched_offset h₂ _, h₅⟩⟩
  · intro i
    have hc : w.margin k i - (p i).width + 1 ≤ cost i := le_max_right ..
    simp [D, P]
    linarith only [hc]
  · suffices B.slope.Match r r D D from this.weaken h₄ le_rfl
    exact P3.Slope.match_iff_sub.mpr fun _ ht =>
      smul_le_of_le_one_left (sub_nonneg.mpr h₃) (B.le_one ht)

end BSD.P4.Motion

end

/-!
## Mobile lifts of sections

Synthetic layer atop placement and germs. This uses "roomy" addresses,
strict flow (identical syntax except for cutoff tightening), and a
rank law. For lifting operations we have global (`sandwich`) and
*pillow* (`single`) tests. These are the key tools to apply in arithmetic.
-/

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
open BSD.SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Motion

open Entries Germ

variable {C : Type*} [Category* C] [Abelian C]

section Germ

open scoped ZeroObject

variable {I J : Type*} {D : J → Type*} [∀ j, Category* (D j)] [∀ j, Preadditive (D j)]
  {r : J → I} {F : ∀ j, C ⥤ D j} [∀ j, (F j).PreservesEpimorphisms]
  {s : Scale I C} {X X' : I → C} {Y : ∀ j, D j}

lemma extend_total {i : X ⟶ X'} (hm : ∀ᶠ a in s.fine, Mono (i a))
    (hi : s.dense i) (v : (scatter r F).obj X ⟶ Y) :
    ∃ x : Germ s.tiny (scatter r F) X' Y, pre i x = total _ _ v := by
  have pick (a : I) : ∃ (Z : C) (z : Z ⟶ X a), Mono (z ≫ i a) ∧ (Mono (i a) → Epi z) := by
    by_cases h : Mono (i a)

    · exact ⟨_, 𝟙 _, inferInstance, fun _ => inferInstance⟩
    · exact ⟨0, 0, (isZero_zero _).mono _, fun g => False.elim (h g)⟩
  choose Z z hzero using pick
  change Z ⟶ X at z
  have hz := s.dense_of_eventually_epi z (hm.mono fun a h => (hzero a).2 h)
  let p : Patch s.tiny X' :=
    { obj := Z
      i := z ≫ i
      mono := Entries.mono _ fun a => (hzero a).1
      dense := s.dense.comp_mem _ _ hz hi }
  refine ⟨Germ.mk p ((scatter r F).map z ≫ v), pre_cancel hz ?_⟩
  rw [pre_total, ← pre_comp]
  exact pre_patch p _

lemma pre_eventually {i i' : X ⟶ X'} (h : ∀ᶠ a in s.fine, i a = i' a)
    (x : Germ s.tiny (scatter r F) X' Y) : pre i x = pre i' x := by
  classical

  let z : X ⟶ X := fun a => if i a = i' a then 𝟙 _ else 0
  have hz := s.dense_of_eventually_epi z (h.mono fun a e => by
    rw [show z a = _ from _root_.ite_eq_left e]
    infer_instance)
  have w : z ≫ i = z ≫ i' := funext fun a => by
    change z a ≫ i a = z a ≫ i' a
    by_cases e : i a = i' a
    · rw [e]
    · rw [show z a = _ from _root_.ite_eq_right e, zero_comp, zero_comp]
  apply pre_cancel hz
  rw [← pre_comp, ← pre_comp, w]

end Germ

namespace Station

variable {R : Type*} [Ring R] {W : RObj R C} {M : Masks W.X} {r : Len C ℝ}
  {d : Type} [Fintype d] {s : Station W M r d} {X Y Z : Ground R d}

omit [Fintype d] in
abbrev Move.V (j : s.Move) : MatP R ⥤ j.a.D := W.evalP ⋙ j.a.F

variable (s X) in
structure Tight where
  src : Request d → MatP R
  i (a) : src a ⟶ X a.q
  v (j : s.Move) : j.V.obj (src j.src) ⟶ j.V.obj (X j.tgt)

namespace Tight
variable (p : Tight s X)

def map : (fun a => W.evalP.obj (p.src a)) ⟶ s.L.obj X := fun a => W.evalP.map (p.i a)

def Fits (x : s.T.Hom X X) : Prop := pre p.map x = total _ _ p.v

def Good : Prop := (∀ᶠ a in Request.fine, Mono (W.evalP.map (p.i a))) ∧
  (reqScale r d).dense p.map

lemma Good.of_length (hm : ∀ᶠ a in Request.fine, Mono (W.evalP.map (p.i a)))
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in Request.fine,
      r (W.evalP.obj (X a.q)) ≤ r (W.evalP.obj (p.src a)) + a.q.vol * ε) :
    p.Good := by
  refine ⟨hm, (Scale.dense_iff ..).mpr fun ε hε => ?_⟩
  filter_upwards [hm, hs ε hε] with a ha hh
  rw [← r.len_add_len_cokernel (W.evalP.map (p.i a)), add_le_add_iff_left] at hh
  exact hh

lemma Good.exists_fit (h : p.Good) : ∃ x, p.Fits x := extend_total h.1 h.2 _

end Tight

variable (s Y) in
structure Loose where
  tgt : s.Move → MatP R
  k (j) : Y j.tgt ⟶ tgt j
  v (j : s.Move) : j.V.obj (Y j.src.q) ⟶ j.V.obj (tgt j)

namespace Loose
variable (q : Loose s Y)

def map : s.R'.obj Y ⟶ (fun j => j.V.obj (q.tgt j)) := fun j => j.V.map (q.k j)

def Fits (y : s.T.Hom Y Y) : Prop := post q.map y = total _ _ q.v

def Good : Prop := ∀ᶠ j in s.fine, Mono (q.map j)

omit [Fintype d] in
lemma Good.of_mono (h : ∀ j, Mono (W.evalP.map (q.k j))) : q.Good :=
  Eventually.of_forall fun j => inferInstanceAs (Mono (j.a.F.map (W.evalP.map (q.k j))))

end Loose

variable {x : s.T.Hom X X} {p : Tight s X}

def Mesh (p : Tight s X) (q : Loose s X) : Prop := ∀ᶠ j in s.fine,
  p.v j ≫ j.V.map (q.k j) = j.V.map (p.i j.src) ≫ q.v j

lemma Mesh.loose {q : Loose s X} (h : Mesh p q) (hp : p.Good) (hx : p.Fits x) :
    q.Fits x := by
  apply pre_cancel hp.2
  rw [pre_post, hx, post_total, pre_total]
  exact total_eventually _ _ _ h

lemma Mesh.tight {q : Loose s X} (h : Mesh p q) (hq : q.Good) (hx : q.Fits x) :
    p.Fits x := by
  refine post_cancel_eventually Move.src _ (reqScale r d) (p := q.map) hq ?_
  rw [← pre_post, hx, pre_total, post_total]
  symm; exact total_eventually _ _ _ h

variable {y : s.T.Hom Y Y}

lemma equivar_mesh {q : Loose s Y} (hp : p.Good) (hq : q.Good)
    (hx : p.Fits x) (hy : q.Fits y) (f : X ⟶ Y)
    (h : ∀ᶠ j in s.fine,
      p.v j ≫ j.V.map (f j.tgt ≫ q.k j) =
        j.V.map (p.i j.src ≫ f j.src.q) ≫ q.v j) :
    s.T.Equivar f x y := by
  refine sandwich _ _ _ _ _ hp.2 hq hx hy ?_
  filter_upwards [h] with j hj
  rw [Functor.map_comp] at hj
  refine hj.trans ?_
  change j.a.F.map (W.evalP.map (_ ≫ _)) ≫ _ = _
  rw [W.evalP.map_comp]
  rfl

private lemma pick {I : Type*} {A : I → Type*} [∀ i, Nonempty (A i)]
    {P : ∀ i, A i → Prop} {l : Filter I} (h : ∀ᶠ i in l, ∃ a, P i a) :
    ∃ f : ∀ i, A i, ∀ᶠ i in l, P i (f i) := by
  classical
  refine ⟨fun i => if h : ∃ a, P i a then h.choose else Classical.arbitrary _, ?_⟩
  filter_upwards [h] with i hi
  rw [_root_.dite_eq_left hi]
  exact hi.choose_spec

/-- Test after a projection on the output side. Interpolate the operation
between two simultaneously tightened sources before knowing the move.
Here `π` will be the slot projection; `f` may already include a projection
on its input side. We use a request-local existential rather than supplying
the interpolating family in advance. -/
lemma equivar_slot {q : Tight s Y} {z : s.T.Hom Z Z}
    (hp : p.Good) (hx : p.Fits x) (hy : q.Fits y) {π : Y ⟶ Z} (hπ : s.T.Equivar π y z)
    (f : X ⟶ Z)
    (h : ∀ᶠ a in Request.fine, ∃ k : p.src a ⟶ q.src a,
      p.i a ≫ f a.q = k ≫ q.i a ≫ π a.q ∧
      (∀ (t : M.Test) (u : P3.Global.Cell d) active near,
        let j : s.Move := ⟨t, a, u, active, near⟩
        p.v j ≫ j.V.map (f u) = j.V.map k ≫ q.v j ≫ j.V.map (π u))) :
    s.T.Equivar f x z := by
  classical
  obtain ⟨K, hK⟩ := pick h
  let k : (fun a => W.evalP.obj (p.src a)) ⟶ (fun a => W.evalP.obj (q.src a)) :=
    fun a => W.evalP.map (K a)
  have sq : ∀ᶠ a in Request.fine, (p.map ≫ s.L.map f) a = (k ≫ q.map ≫ s.L.map π) a := by
    filter_upwards [hK] with a ha
    have hsq := congrArg W.evalP.map ha.1
    simp only [Functor.map_comp] at hsq
    exact hsq
  change post (s.R'.map π) y = pre (s.L.map π) z at hπ
  change post (s.R'.map f) x = pre (s.L.map f) z
  apply pre_cancel hp.2
  rw [pre_post, hx, post_total, ← pre_comp, pre_eventually sq z, pre_comp, pre_comp, ← hπ,
    pre_post _ _ y, hy, post_total, pre_total]
  apply total_eventually
  filter_upwards [tendsto_comap.eventually hK]
  rintro ⟨t, a, u, act, near⟩ ha
  exact ha.2 t u act near

end Station
end BSD.P4.Motion

namespace BSD.P4.Motion

open P3.Global Entries

variable {C : Type*} [Category* C] [Abelian C]
  {R : Type*} [Ring R] {W : RObj R C} {M : Masks W.X} {r : Len C ℝ}
  {d : Type} [Fintype d] {s : Station W M r d}

structure Workshop (s : Station W M r d) where
  b : ℝ
  hb : 0 < b
  k : Letter → ℝ
  /-- Sheet of sections and two kinds of operations; junk values outside
  the relevant regimes. -/
  S : Address d → MatP R
  grow (x y) : S x ⟶ S y
  jet (j : s.Move) (x y) : j.V.obj (S x) ⟶ j.V.obj (S y)
  mono {x y : Address d} : x.Room k → y.Room k → Flow s.axis b 1 x y →
    Mono (W.evalP.map (grow x y))
  mesh (j : s.Move) {x x' y y' : Address d} :
    x.Room k → x'.Room k → y.Room k → y'.Room k →
    Flow s.axis b 1 x x' → Flow s.axis b 1 y y' →

    Flow s.axis b (M.band j.t) x y → Flow s.axis b (M.band j.t) x' y' →
    jet j x y ≫ j.V.map (grow y y') = j.V.map (grow x x') ≫ jet j x' y'
  ρ : Address d → ℝ
  length {x} (hx : x.Room k) (q : Cell d) :
    r (W.evalP.obj (S (x.place b q))) = q.vol * ρ x
  limit {p : Pillow d} {x} (hx : x.Room k) (hp : p.Fits b x.D) :
    Tendsto (fun t => ρ (p.press b x t)) (𝓝[>] 0) (𝓝 (ρ x))

namespace Workshop

variable (ws : Workshop s) {x y : Address d} {p : Pillow d}

abbrev page (x : Address d) : Ground R d := fun q => ws.S (x.place ws.b q)

abbrev low (p : Pillow d) (x : Address d) (a : Request d) : Address d :=
  (p.press ws.b x a.τ).place ws.b a.q

def tight (p : Pillow d) (x : Address d) : Station.Tight s (ws.page x) where
  src a := ws.S (ws.low p x a)
  i _ := ws.grow _ _
  v j := ws.jet j _ _

lemma eventually_low (hx : x.Room ws.k) (hp : p.Fits ws.b x.D) :
    ∀ᶠ a in Request.fine, (ws.low p x a).Room ws.k :=
  (Request.τ_tends.eventually (hp.eventually_room hx)).mono fun _ h => h.place _ _

lemma good_tight (hx : x.Room ws.k) (hp : p.Fits ws.b x.D) :
    (ws.tight p x).Good := by
  apply Station.Tight.Good.of_length
  · filter_upwards [Request.ready, ws.eventually_low hx hp] with a ha hl
    exact ws.mono hl (hx.place ..) (hp.flow_press ws.hb.le ha)
  intro ε hε
  have hr : ∀ᶠ t in 𝓝[>] 0, ws.ρ x - ε < ws.ρ (p.press ws.b x t) :=
    (ws.limit hx hp).eventually (lt_mem_nhds (sub_lt_self _ hε))
  filter_upwards [Request.τ_tends.eventually ((hp.eventually_room hx).and hr)] with a h
  change r (W.evalP.obj (ws.S _)) ≤ r (W.evalP.obj (ws.S (Address.place ..))) + _
  rw [ws.length hx, ws.length h.1, ← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp h.2.le) a.q.vol_pos.le

lemma exists_loose_j (hx : x.Room ws.k) (j : s.Move) :
    ∃ z : Address d,
      z.Room ws.k ∧ Flow s.axis ws.b (M.band j.t) (x.place ws.b j.src.q) z ∧
      Flow s.axis ws.b 1 (x.place ws.b j.tgt) z :=
  exists_loose hx s.axis ws.b (M.band j.t) ..

def loose (hx : x.Room ws.k) : Station.Loose s (ws.page x) where
  tgt j := ws.S (ws.exists_loose_j hx j).choose
  k _ := ws.grow _ _
  v j := ws.jet j _ _

lemma good_loose (hx : x.Room ws.k) : (ws.loose hx).Good := by
  apply Station.Loose.Good.of_mono
  intro j
  have h := (ws.exists_loose_j hx j).choose_spec
  exact ws.mono (hx.place ..) h.1 h.2.2

variable [Nonempty d]

lemma mesh_fit (hx : x.Room ws.k) (hp : p.Fits ws.b x.D) :
    Station.Mesh (ws.tight p x) (ws.loose hx) := by
  filter_upwards [tendsto_comap.eventually (Request.ready.and (ws.eventually_low hx hp))]
    with j hj
  have h := (ws.exists_loose_j hx j).choose_spec
  exact ws.mesh j hj.2 (hx.place ..) (hx.place ..) h.1 (hp.flow_press ws.hb.le hj.1) h.2.2
    (j.near.flow_press ws.hb.le hj.1 hp) h.2.1

lemma exists_fit (hx : x.Room ws.k) : ∃ g, (ws.loose hx).Fits g := by
  obtain ⟨p, hp⟩ := Pillow.exists_one ws.b hx
  obtain ⟨g, hg⟩ := (ws.good_tight hx hp).exists_fit
  exact ⟨g, (ws.mesh_fit hx hp).loose (ws.good_tight hx hp) hg⟩

open scoped Classical in
def fly (x : Address d) : s.T.Hom (ws.page x) (ws.page x) :=
  if hx : x.Room ws.k then (ws.exists_fit hx).choose else 0

lemma fits_loose (hx : x.Room ws.k) : (ws.loose hx).Fits (ws.fly x) := by
  rw [fly, _root_.dite_eq_left hx]
  exact (ws.exists_fit hx).choose_spec

lemma fits_tight (hx : x.Room ws.k) (hp : p.Fits ws.b x.D) :
    (ws.tight p x).Fits (ws.fly x) :=
  (ws.mesh_fit hx hp).tight (ws.good_loose hx) (ws.fits_loose hx)

@[instance_reducible]
def book (x : Address d) : s.Mobile := ⟨ws.page x, ws.fly x⟩

/-- Global operation criterion. -/
lemma sandwich (hx : x.Room ws.k) (hy : y.Room ws.k)
    (f : ws.page x ⟶ ws.page y)
    (h : ∀ (j : s.Move) (l u : Address d),
      l.Room ws.k → u.Room ws.k →
      Flow s.axis ws.b 1 l (x.place ws.b j.src.q) →
      Flow s.axis ws.b 1 (y.place ws.b j.tgt) u →
      Flow s.axis ws.b (M.band j.t) l (x.place ws.b j.tgt) →
      Flow s.axis ws.b (M.band j.t) (y.place ws.b j.src.q) u →
      ws.jet j l _ ≫ j.V.map (f j.tgt ≫ ws.grow _ u) =
        j.V.map (ws.grow l _ ≫ f j.src.q) ≫ ws.jet j _ u) :
    s.T.Equivar f (ws.fly x) (ws.fly y) := by
  obtain ⟨p, hp⟩ := Pillow.exists_one ws.b hx
  refine Station.equivar_mesh (ws.good_tight hx hp) (ws.good_loose hy)
    (ws.fits_tight hx hp) (ws.fits_loose hy) f ?_
  filter_upwards [tendsto_comap.eventually (Request.ready.and (ws.eventually_low hx hp))]
    with j hj
  have h' := (ws.exists_loose_j hy j).choose_spec
  exact h j _ _ hj.2 h'.1 (hp.flow_press ws.hb.le hj.1) h'.2.2
    (j.near.flow_press ws.hb.le hj.1 hp) h'.2.1

/-- Reference criterion. -/
lemma to_anchor (hx : x.Room ws.k) (f : ws.page x ⟶ groundUnit R d)
    (h : ∀ (j : s.Move) (l : Address d), l.Room ws.k →
      Flow s.axis ws.b 1 l (x.place ws.b j.src.q) →
      Flow s.axis ws.b (M.band j.t) l (x.place ws.b j.tgt) →
      ws.jet j l _ ≫ j.V.map (f j.tgt) =
        j.V.map (ws.grow l _ ≫ f j.src.q) ≫ s.anchorMap j) :
    s.T.Equivar f (ws.fly x) s.anchor.act := by
  let q : Station.Loose s (groundUnit R d) :=
    { tgt := fun _ => MatP.unit R, k := fun _ => 𝟙 _, v := s.anchorMap }
  have hq : q.Good := by
    apply Station.Loose.Good.of_mono; intro j; change Mono (W.evalP.map (𝟙 _)); infer_instance
  have hfit : q.Fits s.anchor.act := by
    have : q.map = 𝟙 _ := funext fun j => j.V.map_id _
    erw [Station.Loose.Fits, this, Germ.post_id]
    rfl
  obtain ⟨p, hp⟩ := Pillow.exists_one ws.b hx
  refine Station.equivar_mesh (ws.good_tight hx hp) hq (ws.fits_tight hx hp) hfit f ?_
  filter_upwards [tendsto_comap.eventually (Request.ready.and (ws.eventually_low hx hp))]
    with j hj
  erw [show q.k j = 𝟙 _ from rfl, Category.comp_id]
  exact h j _ hj.2 (hp.flow_press ws.hb.le hj.1)
    (j.near.flow_press ws.hb.le hj.1 hp)

/-! The single-slot test uses four corners of high address. An
operation on a quotient is tested after precomposition with the
projection, so we don't have to deal with lower corners on the mobile
side. The interpolation criterion allows *any* lift `k` of the
translated operation back to the target top (before projecting).

The fee itself need not scale linearly; e.g., one could use
representatives with wildly different fees on different cells. All
that matters is that there is an operation with the desired matrix
at the original positions at *each* cell. Then we also have it at
any translation by a common background.
-/

end Workshop

structure Address.Top (k : Letter → ℝ) (x : Address d) (P : Plain d) : Prop where
  room : x.Room k
  lo : (x.lower P).Room k

structure Address.Clear (k : Letter → ℝ) (x : Address d) (P : Plain d) : Prop
    extends Top k x P where
  rect : x.D.seam = 0
  plus : x.w.All (fun a _ => a.neg = false)

lemma Address.Top.place (b : ℝ) (q : Cell d) {k} {x : Address d} {P}
    (h : x.Top k P) :
    (x.place b q).Top k (q.side • P) :=
  ⟨h.room.place .., by rw [← lower_place]; exact h.lo.place ..⟩

def SlotFlow (axis : d → ℝ) (b : ℝ) (B : P3.Mask.Band)
    (x : Address d) (P : Plain d) (y : Address d) (Q : Plain d) : Prop :=
  Flow axis b B x y ∧ Flow axis b B (x.lower P) (y.lower Q)

namespace Workshop

variable (ws : Workshop s) {x y : Address d} {p : Pillow d}

def toPage (P : Plain d) (u v : Cell d) (B : P3.Mask.Band) (x₀ x : Address d) : Prop :=
  SlotFlow s.axis ws.b B x₀ (u.side • P) (x.place ws.b v) (v.side • P)

def Interpolate (P : Plain d) {Z : Ground R d} (π : ws.page y ⟶ Z) (f : ws.page x ⟶ Z) : Prop :=
  ∀ (u : Cell d) (x₀ y₀ : Address d),
    x₀.w = (x.place ws.b u).w → y₀.w = (y.place ws.b u).w →
    y₀.D - x₀.D = (y.place ws.b u).D - (x.place ws.b u).D →
    x₀.Top ws.k (u.side • P) → y₀.Top ws.k (u.side • P) →
    ∃ k : ws.S x₀ ⟶ ws.S y₀,
      (∀ v : Cell d, u.side ≤ v.side → ws.toPage P u v 1 x₀ x → ws.toPage P u v 1 y₀ y →
        ws.grow x₀ _ ≫ f v = k ≫ ws.grow y₀ _ ≫ π v) ∧
      (∀ j : s.Move, ws.toPage P u j.tgt (M.band j.t) x₀ x →
        ws.toPage P u j.tgt (M.band j.t) y₀ y →
        ws.jet j x₀ _ ≫ j.V.map (f j.tgt) =
          j.V.map k ≫ ws.jet j y₀ _ ≫ j.V.map (π j.tgt))

variable [Nonempty d] {P : Plain d}

lemma eventually_top (hx : x.Clear ws.k P) (hp : p.Fits ws.b x.D)
    (hp' : p.Fits ws.b (x.lower P).D) :
    ∀ᶠ a in Request.fine, ∀ u : Cell d, u.side = a.q.side * Pillow.shrink a.τ →
      (ws.low p x a).w = (x.place ws.b u).w ∧
      (ws.low p x a).Top ws.k (u.side • P) ∧
      ws.toPage P u a.q 1 (ws.low p x a) x ∧
      ∀ B v, Near s.axis B a v → ws.toPage P u v B (ws.low p x a) x := by
  filter_upwards [ws.eventually_low hx.room hp, ws.eventually_low hx.lo hp', Request.ready]
    with a hr hl ha u hu
  have e : (ws.low p x a).lower (u.side • P) = ws.low p (x.lower P) a := by
    rw [low, low, Pillow.press_lower, Address.lower_place, hu, mul_smul]
  refine ⟨p.word_rescale _ hx.plus ha.shrink_pos hu, ⟨hr, e.symm ▸ hl⟩, ?_, ?_⟩
  · refine ⟨hp.flow_press ws.hb.le ha, ?_⟩
    rw [e, ← Address.lower_place]
    exact hp'.flow_press ws.hb.le ha
  · intro B v hn
    refine ⟨hn.flow_press ws.hb.le ha hp, ?_⟩
    rw [e, ← Address.lower_place]
    exact hn.flow_press ws.hb.le ha hp'

lemma single (hx : x.Clear ws.k P) (hy : y.Clear ws.k P)
    {Z : Ground R d} {π : ws.page y ⟶ Z} {z : s.T.Hom Z Z}
    (hπ : s.T.Equivar π (ws.fly y) z)
    {f : ws.page x ⟶ Z} (h : ws.Interpolate P π f) :
    s.T.Equivar f (ws.fly x) z := by
  have hs : Sparse (-P.seam) := by
    simpa [Address.lower, hx.rect] using hx.lo.sparse
  obtain ⟨p, hx₁, hy₁, hx₂, hy₂⟩ := Pillow.exists_slot ws.b hs hx.rect hy.rect
  apply Station.equivar_slot (ws.good_tight hx.room hx₁)
    (ws.fits_tight hx.room hx₁) (ws.fits_tight hy.room hy₁) hπ
  filter_upwards [Request.ready, ws.eventually_top hx hx₁ hx₂, ws.eventually_top hy hy₁ hy₂]
    with a ha hx' hy'
  obtain ⟨u, hu⟩ := ha.smaller
  obtain ⟨hxw, hxt, hxg, hxj⟩ := hx' u hu
  obtain ⟨hyw, hyt, hyg, hyj⟩ := hy' u hu
  obtain ⟨k, hk, hj⟩ := h u _ _ hxw hyw (p.diff_rescale _ _ _ hu) hxt hyt
  have uv : u.side ≤ a.q.side := by
    rw [hu]
    exact mul_le_of_le_one_right a.q.side_pos.le (by unfold Pillow.shrink; linarith only [ha.pos])
  exact ⟨k, hk _ uv hxg hyg, fun t v act near =>
    hj ⟨t, a, v, act, near⟩ (hxj _ _ near) (hyj _ _ near)⟩

end Workshop
end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
