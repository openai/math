module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier.Arc

/-!
# Relative bands of arcs

Valid if in frame. Square-sum budget.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
open _root_.MeasureTheory TimeGroup Set Pump Surface

variable {μ : Mission} {k : ℕ}
section Install

variable {I : Type} [Fintype I] [Nonempty I] (i : Bool) (d : I → (μ.B k).D)

open scoped Classical in
def normalized (w : I → ℝ) : FinLaw I :=
  if h : (∀ j, 0 ≤ w j) ∧ 0 < ∑ j, w j then
    FinLaw.ofFintype (fun j => w j / ∑ x, w x)
      (fun j => div_nonneg (h.1 j) h.2.le) (by rw [← Finset.sum_div, div_self h.2.ne'])
  else FinLaw.unif _

def install : Band (μ.B k) :=
  ⟨i, I, d, normalized fun c => (μ.B k).D.deg (d c) i⟩

lemma install_good (h : ∀ j, (μ.B k).Slot (d j))
    (e : ∀ j t, j ≠ t → d j ⊓ d t = 0) (p : 0 < (install i d).T) :
    (install i d).Good where
  slot := h
  apart := e _ _
  pos := p
  law c := by
    let b := install i d
    have : Nonempty b.Cell := inferInstanceAs (Nonempty I)
    change normalized b.mass c = _
    have m t : 0 ≤ b.mass t := (μ.B k).D.deg_nonneg (h t).nonneg i
    rw [normalized,dite_eq_left ⟨m,b.mass_sum.symm ▸ p⟩,FinLaw.ofFintype_apply,b.mass_sum]
end Install

namespace Arc

open Analysis.Langlands

variable (b : Arc μ k)
open scoped Classical

def slope := if b.falls then -(1/2:ℝ) else 1/2

variable (s : Set (Code μ k))

def test : Set (Code μ k) := {d | μ.C.dye k d.1 = 1 ∧ d ∈ s}
def patch : Set (Step μ k) := b.zone ∩ shoot μ ⁻¹' s

lemma patch_eq : b.patch s = {z | pitch μ z ∈ b.win ∧ shoot μ z ∈ test s} := by
  ext z
  exact and_assoc.trans (and_congr_right fun _ =>
    and_congr (μ.C.dye_record_eq_one k z).symm Iff.rfl)

lemma selection : MeasurableSet (shoot μ ⁻¹' s) := by
  rw [show shoot μ ⁻¹' s = ⋃ i : s, {z | shoot μ z = i.val} from Set.ext fun _ => by simp]
  exact MeasurableSet.iUnion fun i => shoot_meas μ i.val

lemma patch_meas : MeasurableSet (b.patch s) := b.zone_meas.inter (selection s)

variable {b}

lemma Framed.tile (h : b.Framed) : Age.Tile (b.patch s) := by
  rw [patch_eq]
  exact tiles μ k b.low b.high h.1 h.2 _

def age (b : Arc μ k) (s : Set (Code μ k)) :=
  if h : b.Framed then
    (b.a • Age.box b.slope b.low b.high).restrict (h.tile s)
  else (0 : Age (μ.C.G k))

abbrev whole (b : Arc μ k) := b.age univ

variable {s} {z : Step μ k}

namespace Framed
variable (h : b.Framed)
include h

lemma zero (m : z ∉ b.patch s) : b.age s z = 0 := by
  rw [age,dite_eq_left h,Age.coe_restrict,indicator_of_notMem m]

lemma miss (m : z ∉ b.zone) (s) : b.age s z = 0 := h.zero (fun q => m q.1)

lemma hit (m : z ∈ b.patch s) : b.age s z = b.depth (pitch μ z) := by
  rw [age,dite_eq_left h,Age.coe_restrict,indicator_of_mem m,Age.smul_apply,Age.box_apply,
    ite_eq_left m.1.1,slope,depth]
  split <;> norm_num [pitch]

lemma full (m : z ∈ b.zone) : b.whole z = b.depth (pitch μ z) :=
  h.hit ⟨m,trivial⟩

lemma restrict (s) : ⇑(b.age s) = (shoot μ ⁻¹' s).indicator b.whole := by
  ext z
  by_cases m : z ∈ shoot μ ⁻¹' s
  · rw [indicator_of_mem m]
    by_cases q : z ∈ b.zone
    · rw [h.hit ⟨q,m⟩,h.full q]
    · rw [h.miss q,h.miss q]
  · rw [indicator_of_notMem m]; exact h.zero (fun q => m q.2)

lemma rect (s z) :
    b.age s z = (if shoot μ z ∈ test s then b.a else 0) * Age.box b.slope b.low b.high z := by
  rw [age,dite_eq_left h,Age.coe_restrict,patch_eq]
  split
  case isTrue m =>
    by_cases t : pitch μ z ∈ b.win
    · rw [indicator_of_mem (show _ ∈ {z | pitch μ z ∈ b.win ∧ shoot μ z ∈ test s} from ⟨t,m⟩)]; rfl
    · rw [indicator_of_notMem (show _ ∉ {z | pitch μ z ∈ b.win ∧ shoot μ z ∈ test s} from fun e => t e.1),
        Age.box_apply,ite_eq_right t,mul_zero]
  case isFalse m =>
    rw [zero_mul,indicator_of_notMem (show _ ∉ {z | pitch μ z ∈ b.win ∧ shoot μ z ∈ test s} from fun e => m e.2)]

lemma nn (s) : 0 ≤ b.age s := Age.le_iff.mpr fun z => by
  rw [Age.zero_apply,rect h]
  exact mul_nonneg (by split; exact b.pos.le; exact le_rfl)
    (Age.le_iff.mp (Age.box_nonneg b.slope b.low b.high) z)


lemma inPitch (s) : (b.age s).InPitch (Icc b.low b.high) :=
  fun _ q => h.miss (fun e => q ⟨e.1.1.le,e.1.2⟩) s

lemma short (s) : Short (b.age s) := ⟨_,_,b.short,h.inPitch s⟩

lemma overlap (s t : Set (Code μ k)) (e : Disjoint s t) : b.age s ⊓ b.age t = 0 := by
  ext z
  rw [Age.inf_apply,Age.zero_apply]
  by_cases m : z ∈ b.patch s
  · rw [h.zero (show z ∉ b.patch t from fun g => Set.disjoint_left.mp e m.2 g.2)]
    exact min_eq_right (Age.le_iff.mp (h.nn s) z)
  · rw [h.zero m]
    exact min_eq_left (Age.le_iff.mp (h.nn t) z)

lemma sum : ∑ c, b.age {c} = b.whole := by
  ext z
  rw [Age.sum_apply,Finset.sum_eq_single (shoot μ z)]
  · rw [h.restrict,indicator_of_mem (show z ∈ shoot μ ⁻¹' {shoot μ z} from rfl)]
  · exact fun c _ m => h.zero (fun g => m (Eq.symm g.2))
  · simp

lemma tracks (j) :
    stroke j b.whole = b.zone.indicator (fun z => b.density j (pitch μ z)) := by
  ext z
  by_cases m : z ∈ b.zone
  · rw [indicator_of_mem m,stroke,h.full m]; rfl
  · rw [indicator_of_notMem m,stroke,h.miss m,mul_zero]

lemma moment (j) : moment b.whole j = b.mass j := by
  rw [← integral_stroke, h.tracks,integral_indicator b.zone_meas,b.integrate]

lemma signal (z : Step μ k) :
    b.whole.sig z ^ 2 ≤ (2 * b.U b.i) * (2 * b.U (!b.i)) := by
  have e :
      b.whole.sig z ^ 2 = stroke b.i b.whole z * stroke (!b.i) b.whole z := by
    unfold stroke
    rw [Age.sig_apply]
    cases b.i <;> simp [← Age.rt_mul_rt] <;> ring
  rw [e, h.tracks,h.tracks]
  by_cases m : z ∈ b.zone
  · rw [indicator_of_mem m,indicator_of_mem m]
    exact mul_le_mul (b.density_le m.1 _) (b.density_le m.1 _) (b.density_pos ..).le
      (by linarith [b.U_pos b.i])
  · rw [indicator_of_notMem m,zero_mul]
    have := b.U_pos b.i
    have := b.U_pos (!b.i)
    positivity

lemma grid {C} (g : (view μ k).Estimate μ.S (1/10) C)
    {I : Type} [Fintype I] (s : I → Set (Code μ k))
    (e : ∑ i, b.age (s i) = b.whole) :
    ∑ i, ‖(μ.B k).cls ((μ.B k).rel (b.age (s i)))‖ ^ 2 ≤
      C * (1 + k) * ((2 * b.U b.i) * (2 * b.U (!b.i))) := by
  simp_rw [cls_rel]
  have t := (sq_nonneg _).trans (h.signal 1)
  rw [← Real.sq_sqrt t]
  refine g _ _ b.slope h.1 h.2 b.short.le ?_ _
    (fun i c => if c ∈ test (s i) then b.a else 0) _ (fun i => h.rect _) ?_
  · unfold slope; split <;> norm_num
  · intro z
    calc
      _ = ∑ i, (b.age (s i)).sig z := Finset.sum_congr rfl fun i _ =>
        abs_eq_self.mpr (Age.sig_nonneg.mpr (h.nn (s i)) z)
      _ = b.whole.sig z := by rw [← e,Age.sig_sum,Finset.sum_apply]
      _ ≤ _ := Real.le_sqrt_of_sq_le (h.signal z)

end Framed

abbrev band (b : Arc μ k) :=
  install b.i (fun c => (μ.B k).rel (b.age {c}))

namespace Framed
variable (h : b.Framed)
include h

lemma D : b.band.D = (μ.B k).rel b.whole :=
  (map_sum (μ.B k).rel (fun c => b.age {c}) Finset.univ).symm.trans
    (congrArg _ h.sum)

lemma T : b.band.T = b.T := by rw [Band.T,h.D,deg_rel,h.moment]; rfl

lemma leak : b.band.leak = b.mass (!b.i) := by
  rw [Band.leak,h.D,deg_rel,h.moment]; rfl

lemma good : b.band.Good := by
  refine install_good _ _ (fun _ => .rel (h.nn _) (h.short _)) ?_
    ((b.mass_pos _).trans_eq h.T.symm)
  intro x y n
  rw [← map_inf,h.overlap _ _ (disjoint_singleton.mpr n),map_zero]

lemma energy {C} (g : (view μ k).Estimate μ.S (1/10) C) :
    b.band.energy ≤ 8 * C * (1 + k) * b.U b.i * b.U (!b.i) := by
  rw [Band.energy,h.D]
  have w := h.grid g (fun _ : Unit => univ) (by simp [whole])
  rw [Fintype.sum_unique] at w
  exact (add_le_add w (h.grid g _ h.sum)).trans_eq (by ring)

lemma apart {c : Arc μ k} (t : c.Framed) (d : Disjoint b.win c.win) :
    b.band.D ⊓ c.band.D = 0 := by
  have e : b.whole ⊓ c.whole = 0 := by
    ext z
    rw [Age.inf_apply,Age.zero_apply]
    by_cases m : z ∈ b.zone
    · rw [t.miss (fun g => disjoint_left.mp d m.1 g.1)]
      exact min_eq_right (Age.le_iff.mp (h.nn _) z)
    · rw [h.miss m]; exact min_eq_left (Age.le_iff.mp (t.nn _) z)
  rw [h.D,t.D, ← map_inf,e,map_zero]

end Framed
end Arc

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Pier
