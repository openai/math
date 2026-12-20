module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.SlicedDefs
public import OAI.NumberTheory.BSD.RADCOM.Pressure.ScoreCover
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Pressure along an interval presentation
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Set OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} {s : C.Slice} {x y : C.Cut}

namespace Sheet.Slice.Valid
variable [C.Length] (h : s.Valid)
include h

lemma gap_pull_sub (hx : x ≤ s.obj.full) (y : C.Cut) :
    gap (s.pull x) y - gap s.lo y = gap x (s.push y) := by
  have hly : y ⊓ s.pull x ≤ s.hi := inf_le_right.trans (s.pull_le_hi _)
  have e := h.len_push hly
  rw [h.push_inf (s.lo_le_pull x), h.push_pull hx, gap,
    inf_assoc, inf_eq_right.mpr (s.lo_le_pull x)] at e
  rw [gap, gap, gap, h.len_pull hx, inf_comm x, e, inf_comm y, inf_comm s.lo]
  ring

lemma loss_pull_sub {ι : Type*} [Fintype ι] (hx : x ≤ s.obj.full) (p : Pens ι C.Cut) :
    p.loss (s.pull x) - p.loss s.lo = (p.map s.push).loss x := by
  rw [Pens.loss_eq, Pens.loss_eq, Pens.loss_eq, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, h.gap_pull_sub hx]
  rfl

lemma loss_map_pull {ι : Type*} [Fintype ι] (hx : x ≤ s.obj.full) (p : Pens ι C.Cut) :
    (p.map s.pull).loss (s.pull x) = p.loss x := by
  simp [Pens.loss_eq, h.gap_pull hx]

end Sheet.Slice.Valid

namespace Deg.Sliced

section
variable {V : Type*} [Sub V] {D E : Deg C.Cut V}
variable (h : D.Sliced s E)
include h

lemma le (hx : E.Reg x) : x ≤ s.obj.full := ((h.reg _).mp hx).1

lemma pull (hx : E.Reg x) : D.Reg (s.pull x) := ((h.reg _).mp hx).2

lemma push (hy : D.Reg y) (hlo : s.lo ≤ y) (hhi : y ≤ s.hi) : E.Reg (s.push y) :=
  (h.reg _).mpr ⟨h.valid.push_le _, by rwa [h.valid.pull_push hlo hhi]⟩

lemma bot : E.Reg ⊥ := (h.reg _).mpr ⟨bot_le,h.lo⟩

lemma full : E.Reg s.obj.full :=
  (h.reg _).mpr ⟨le_rfl, by rw [h.valid.pull_full]; exact h.hi⟩

lemma deg_full : E.deg s.obj.full = D.deg s.hi - D.deg s.lo := by
  rw [h.deg h.full, h.valid.pull_full]

lemma same : E.Same (D.slice s) :=
  ⟨h.reg, fun hx => h.deg hx⟩

end

section Law
variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
variable {D E : Deg C.Cut V} (h : D.Sliced s E)
include h

omit [PartialOrder V] [IsOrderedAddMonoid V] in
lemma deg_bot : E.deg ⊥ = 0 := by rw [h.deg h.bot, Slice.pull_bot, sub_self]

lemma law_of_sort
    (inf : ∀ {x y}, D.Reg x → D.Reg y → D.Reg (x ⊓ y))
    (sup : ∀ {x y}, D.Reg x → D.Reg y → D.Reg (x ⊔ y))
    (supermod : ∀ {x y}, D.Reg x → D.Reg y →
      D.deg x + D.deg y ≤ D.deg (x ⊓ y) + D.deg (x ⊔ y)) :
    E.Law := by
  have hi {x y} (hx : E.Reg x) (hy : E.Reg y) : E.Reg (x ⊓ y) :=
    (h.reg _).mpr ⟨inf_le_left.trans (h.le hx), h.valid.pull_inf x y ▸ inf (h.pull hx) (h.pull hy)⟩
  have hs {x y} (hx : E.Reg x) (hy : E.Reg y) : E.Reg (x ⊔ y) :=
    (h.reg _).mpr ⟨sup_le (h.le hx) (h.le hy), h.valid.pull_sup x y ▸ sup (h.pull hx) (h.pull hy)⟩
  refine ⟨hs, hi, h.bot, h.deg_bot, fun hx hy => ?_⟩
  rw [h.deg hx, h.deg hy, h.deg (hi hx hy), h.deg (hs hx hy),
    h.valid.pull_inf, h.valid.pull_sup, ← add_sub_add_comm,
    ← add_sub_add_comm]
  exact sub_le_sub (supermod (h.pull hx) (h.pull hy)) le_rfl

lemma law (hd : D.Law) : E.Law := h.law_of_sort hd.inf hd.sup hd.supermod

end Law

variable {D E : Deg C.Cut ℝ} (h : D.Sliced s E)
include h

lemma feasible (hd : D.Feasible) : E.Feasible where
  nonempty := ⟨_, h.bot⟩
  bdd := by
    obtain ⟨c, hc⟩ := hd.bdd
    refine ⟨c - D.deg s.lo, fun _ hx => ?_⟩
    rw [h.deg hx]
    exact sub_le_sub_right (hc (h.pull hx)) _
  host := ⟨_, fun _ hx => h.le hx⟩

variable [C.Length]

lemma weak (hd : D.RelativeLaw) : E.Weak where
  toLaw := h.law_of_sort hd.inf hd.sup hd.supermod
  bdd := (h.feasible hd.toFeasible).bdd
  host := (h.feasible hd.toFeasible).host
  usc := by
    intro x hx c hc
    rw [h.deg hx, sub_lt_iff_lt_add] at hc
    filter_upwards [self_mem_nhdsWithin,
      (s.continuous_pull.continuousWithinAt.tendsto_nhdsWithin
        (show MapsTo s.pull {x | E.Reg x} {x | D.Reg x} from fun _ hx => h.pull hx)).eventually
        (hd.usc _ (h.pull hx) _ hc)]
      with y hy hy'
    rwa [h.deg hy, sub_lt_iff_lt_add]

section
variable [C.Ranked]

lemma good (hd : D.ClosedLaw) : E.Good where
  toLaw := h.law_of_sort hd.inf hd.sup hd.supermod
  bdd := (h.feasible hd.toFeasible).bdd
  host := (h.feasible hd.toFeasible).host
  closed := by
    have hi : IsClosed {p : C.Cut × ℝ | p.1 ≤ s.obj.full} :=
      isClosed_le continuous_fst continuous_const
    have hc := hi.inter (hd.usc.preimage ((s.continuous_pull.comp continuous_fst).prodMk
      (continuous_snd.add (continuous_const (y := D.deg s.lo)))))
    convert hc using 1
    ext ⟨x, t⟩
    change (E.Reg x ∧ t ≤ E.deg x) ↔ x ≤ s.obj.full ∧ D.Reg (s.pull x) ∧ _
    rw [← and_assoc, ← h.reg]
    exact and_congr_right fun hx => by rw [h.deg hx, le_sub_iff_add_le]; rfl

lemma fullOn (hd : D.ClosedLaw) : E.FullOn s.obj.full where
  toGood := h.good hd
  top := h.full
  le := h.le

end

variable {ι : Type*} [Fintype ι]

lemma penalize (p : Pens ι C.Cut) :
    (D.penalize p).Sliced s (E.penalize (p.map s.push)) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    rw [deg_penalize, deg_penalize, deg_penalize,
      h.deg hx, ← h.valid.loss_pull_sub (h.le hx)]
    abel

lemma penalize_pull (q : Pens ι C.Cut) :
    (D.penalize (q.map s.pull)).Sliced s (E.penalize q) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    rw [deg_penalize, deg_penalize, deg_penalize, h.deg hx,
      h.valid.loss_map_pull (h.le hx), ← s.pull_bot,
      h.valid.loss_map_pull bot_le, Pens.loss_bot]
    abel

lemma shift (c : ℝ) : (D.shift c).Sliced s (E.shift c) where
  valid := h.valid
  lo := h.lo
  hi := h.hi
  reg := h.reg
  deg {x} hx := by
    change E.Reg x at hx
    simp only [Deg.shift, plus, h.deg hx, h.valid.len_pull (h.le hx)]
    ring

lemma score (hx : E.Reg x) (t : ℝ) :
    E.score t x = D.score t (s.pull x) - D.score t s.lo := by
  simp only [Deg.score, h.deg hx, h.valid.len_pull (h.le hx)]
  ring

private lemma cover_of {D' E' : Deg C.Cut ℝ}
    (push : ∀ x, D'.Reg x →
      D.Reg x ∧ x ∈ Icc s.lo s.hi ∧ E'.Reg (s.push x))
    (pull : ∀ y, E'.Reg y → E.Reg y ∧ D'.Reg (s.pull y))
    (dd : D'.deg = D.deg) (de : E'.deg = E.deg) (t : ℝ) :
    D'.ScoreCover E' s.push t t 1 (-D.score t s.lo) where
  pos := one_pos
  reg hx := (push _ hx).2.2
  onto {y} hy := ⟨_,(pull _ hy).2,h.valid.push_pull (h.le (pull _ hy).1)⟩
  score {x} hx := by
    have ⟨_, ⟨hl,hu⟩,hx⟩ := push x hx
    have e := h.score (pull _ hx).1 t
    rw [h.valid.pull_push hl hu] at e
    simpa [Deg.score, dd, de, sub_eq_add_neg] using e

lemma cover (t : ℝ) :
    (D.restrict (· ∈ Icc s.lo s.hi)).ScoreCover E s.push t t 1 (-D.score t s.lo) :=
  h.cover_of (D' := D.restrict (· ∈ Icc s.lo s.hi)) (E' := E)
    (fun _ hx => ⟨hx.1,hx.2,h.push hx.1 hx.2.1 hx.2.2⟩)
    (fun _ hy => ⟨hy,h.pull hy,s.lo_le_pull _,s.pull_le_hi _⟩)
    rfl rfl t

lemma cover_Icc {a : C.Cut} (ha : a ≤ s.obj.full) (b : C.Cut) (t : ℝ) :
    (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ScoreCover
      (E.restrict (· ∈ Icc a b)) s.push t t 1 (-D.score t s.lo) := by
  refine h.cover_of (D' := D.restrict (· ∈ Icc (s.pull a) (s.pull b)))
    (E' := E.restrict (· ∈ Icc a b))
    ?_ (fun _ hy => ⟨hy.1,h.pull hy.1,s.pull_mono hy.2.1,s.pull_mono hy.2.2⟩)
    rfl rfl t
  rintro x ⟨hx,hl,hu⟩
  have lx := (s.lo_le_pull _).trans hl
  have ux := hu.trans (s.pull_le_hi _)
  exact ⟨hx,⟨lx,ux⟩,h.push hx lx ux,
    (h.valid.push_pull ha).ge.trans (s.push_mono hl), (h.valid.push_le_iff ux).mpr hu⟩

lemma cover_le (b : C.Cut) (t : ℝ) :
    (D.restrict (· ∈ Icc s.lo (s.pull b))).ScoreCover
      (E.restrict (· ≤ b)) s.push t t 1 (-D.score t s.lo) := by
  simpa using h.cover_Icc bot_le b t


section
variable (hd : D.Feasible)
include hd

lemma H (t : ℝ) :
    E.H t =
      (D.restrict (· ∈ Icc s.lo s.hi)).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover t).H (hd.restrict ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)

lemma H_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).H t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover_le b t).H (hd.restrict ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)

lemma H_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).H t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).H t - D.score t s.lo := by
  simpa [sub_eq_add_neg] using
    (h.cover_Icc (h.le ha) b t).H (hd.restrict ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)

lemma P (p : Pens ι C.Cut) (t : ℝ) :
    E.P (p.map s.push) t =
      (D.restrict (· ∈ Icc s.lo s.hi)).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H (hd.penalize _) (-t)

lemma P_pull (p : Pens ι C.Cut) (t : ℝ) :
    E.P p t =
      (D.restrict (· ∈ Icc s.lo s.hi)).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H (hd.penalize _) (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

lemma P_le (b : C.Cut) (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).P (p.map s.push) t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H_le (hd.penalize _) b (-t)

lemma P_pull_le (b : C.Cut) (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).P p t =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H_le (hd.penalize _) b (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

lemma P_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).P (p.map s.push) t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).P p t - D.pObj p t s.lo := by
  rw [pObj_eq_score]
  exact (h.penalize p).H_Icc (hd.penalize _) ha hab (-t)

lemma P_pull_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (p : Pens ι C.Cut) (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).P p t =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).P (p.map s.pull) t - D.score (-t) s.lo := by
  have e := (h.penalize_pull p).H_Icc (hd.penalize _) ha hab (-t)
  rw [Deg.score, deg_penalize, ← s.pull_bot, h.valid.loss_map_pull bot_le, Pens.loss_bot, sub_zero] at e
  exact e

end

section
variable [C.Complete] (hd : D.ClosedLaw)
include hd

lemma hi_push (t : ℝ) :
    E.hi t =
      s.push ((D.restrict (· ∈ Icc s.lo s.hi)).hi t) :=
  (h.cover t).hi (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi (t : ℝ) :
    s.pull (E.hi t) =
      (D.restrict (· ∈ Icc s.lo s.hi)).hi t := by
  rw [h.hi_push hd t]
  have h' : (D.restrict (· ∈ Icc s.lo s.hi)).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push l u

lemma lo_push (t : ℝ) :
    E.lo t =
      s.push ((D.restrict (· ∈ Icc s.lo s.hi)).lo t) :=
  (h.cover t).lo (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo (t : ℝ) :
    s.pull (E.lo t) =
      (D.restrict (· ∈ Icc s.lo s.hi)).lo t := by
  rw [h.lo_push hd t]
  have h' : (D.restrict (· ∈ Icc s.lo s.hi)).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_hi⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push l u

lemma hi_push_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).hi t =
      s.push ((D.restrict (· ∈ Icc s.lo (s.pull b))).hi t) :=
  (h.cover_le b t).hi (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi_le (b : C.Cut) (t : ℝ) :
    s.pull ((E.restrict (· ≤ b)).hi t) =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).hi t := by
  rw [h.hi_push_le hd b t]
  have h' : (D.restrict (· ∈ Icc s.lo (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push l (u.trans (s.pull_le_hi _))

lemma lo_push_le (b : C.Cut) (t : ℝ) :
    (E.restrict (· ≤ b)).lo t =
      s.push ((D.restrict (· ∈ Icc s.lo (s.pull b))).lo t) :=
  (h.cover_le b t).lo (hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo_le (b : C.Cut) (t : ℝ) :
    s.pull ((E.restrict (· ≤ b)).lo t) =
      (D.restrict (· ∈ Icc s.lo (s.pull b))).lo t := by
  rw [h.lo_push_le hd b t]
  have h' : (D.restrict (· ∈ Icc s.lo (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.lo,le_rfl,s.lo_le_pull _⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push l (u.trans (s.pull_le_hi _))

lemma hi_push_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).hi t =
      s.push ((D.restrict (· ∈ Icc (s.pull a) (s.pull b))).hi t) :=
  (h.cover_Icc (h.le ha) b t).hi (hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_hi_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    s.pull ((E.restrict (· ∈ Icc a b)).hi t) =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).hi t := by
  rw [h.hi_push_Icc hd ha hab t]
  have h' : (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩
  obtain ⟨l,u⟩ := (h'.hi_reg t).2
  exact h.valid.pull_push ((s.lo_le_pull _).trans l) (u.trans (s.pull_le_hi _))

lemma lo_push_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    (E.restrict (· ∈ Icc a b)).lo t =
      s.push ((D.restrict (· ∈ Icc (s.pull a) (s.pull b))).lo t) :=
  (h.cover_Icc (h.le ha) b t).lo (hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩)
    (fun _ _ _ _ hxy => s.push_mono hxy)

lemma pull_lo_Icc {a b : C.Cut} (ha : E.Reg a) (hab : a ≤ b)
    (t : ℝ) :
    s.pull ((E.restrict (· ∈ Icc a b)).lo t) =
      (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).lo t := by
  rw [h.lo_push_Icc hd ha hab t]
  have h' : (D.restrict (· ∈ Icc (s.pull a) (s.pull b))).ClosedLaw :=
    hd.restrict_Icc ⟨_,h.pull ha,le_rfl,s.pull_mono hab⟩
  obtain ⟨l,u⟩ := (h'.lo_reg t).2
  exact h.valid.pull_push ((s.lo_le_pull _).trans l) (u.trans (s.pull_le_hi _))

end
end Deg.Sliced
end OAI.NumberTheory.BSD.RADCOM
