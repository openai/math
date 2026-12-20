module

public import OAI.NumberTheory.BSD.C14.Separate.Area
public import OAI.NumberTheory.BSD.C14.Separate.Price

/-!
# Test consequences

* Transfer displacement from one coset grid to another.
* Uniform bound on span fraction at a level.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR

variable {σ : Type*} {B : Bank σ} {V : Type*}

def move (B : Bank σ) (g : Gate) (x : B.X) : ℝ :=
  d1 x (B.act g x)

lemma move_le (B : Bank σ) (g : Gate) (x y : B.X) :
    move B g x ≤ move B g y + 2 * d1 x y := by
  unfold move
  have h := d1_triangle y (B.act g y) (B.act g x)
  rw [B.d1_act, d1_comm y x] at h
  linarith only [h, d1_triangle x y (B.act g x)]

lemma tail_act (B : Bank σ) (g : Gate) (x : B.X) (t) :
    tail (B.act g x) t = tail x t := by
  rw [tail, B.cut_act]
  exact (B.gate g).len_eq _

lemma Boxed.act {x : B.X} (hx : Boxed x) (g : Gate) : Boxed (B.act g x) := by
  unfold Boxed
  simpa using And.intro (B.act_mono g hx.1) (B.act_mono g hx.2)

lemma Boxed.inf {X : Type*} [Flags X] {x y : X} (hx : Boxed x) (hy : Boxed y) :
    Boxed (x ⊓ y) := ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩

lemma Boxed.sup {X : Type*} [Flags X] {x y : X} (hx : Boxed x) (hy : Boxed y) :
    Boxed (x ⊔ y) := ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩

variable {M : Market B V} {I : Finset ℕ} {u : Param} {n d : ℕ} {rad err : ℝ}
  {S : Finset (Site u d)} {p : Site u d → V → B.X} {g : Gate}

lemma Listed.here_levels (h : Listed M I rad err S p) (t) :
    HereAll B I (levels M I S p t) := by
  intro b
  rw [levels]; split
  · exact M.supp (h.input b) t
  · exact B.here_bot _

lemma Listed.act (h : Listed M I rad err S p) (hg : g.On I) :
    Listed M I rad err S (fun b v => B.act g (p b v)) where
  input b := (h.input b).act hg
  box b v := (h.box b v).act _
  localBudget v s hs hS hc := by
    calc
      _ ≤ len (B.act g (s.sup' hs fun b => p b v)) :=
        len_mono (Finset.sup'_le _ _ fun b hb => B.act_mono g (Finset.le_sup' _ hb))
      _ ≤ _ := by rw [B.len_act]; exact h.localBudget v s hs hS hc

lemma span_anti (mass : (Site u d → B.L) → ℝ)
    (mono : ∀ {k l}, HereAll B I k → HereAll B I l → k ≤ l → mass k ≤ mass l)
    (h : Listed M I rad err S p) :
    Antitone (fun t => mass (levels M I S p t)) := by
  intro t t' ht
  refine mono (h.here_levels _) (h.here_levels _) fun b => ?_
  rw [levels, levels]; split
  · exact antitone_cut _ ht
  · exact le_rfl

variable (T : Test M I u n d rad err)

/-- Prices on a coset grid are copies of `x` by gates commuting with `g`. -/
def Copies (M : Market B V) (I : Finset ℕ) (n : ℕ) (g : Gate)
    (S : Finset (Site u d)) (p : Site u d → V → B.X) (x : B.X) : Prop :=
  ∃ offset, ∀ b, GridCell n offset b → b ∈ S ∧
    ∃ r, Commute r g ∧ M.price I (p b) = B.act r x

include T

/-- Transfer motion under `g` between two coset grids. -/
lemma Test.compare (hg : g.On I) (hp : Listed M I rad err S p)
    {x y : B.X} (hx : Boxed x) (hy : Boxed y)
    (lx : -err ≤ len x) (ly : -err ≤ len y)
    (cx : Copies M I n g S p x) (cy : Copies M I n g S p y) :
    move B g x ≤ move B g y + 12 * err := by
  have hp' := hp.act hg
  have h := area_pair (tail_anti (y ⊓ B.act g y)) (tail_anti (x ⊔ B.act g x))
    (span_anti _ T.mono hp) (span_anti _ T.mono hp') fun t => by
      refine le_trans (add_le_add ?_ ?_) (T.submod (hp.here_levels t) (hp'.here_levels t))
      · obtain ⟨off, hh⟩ := cy
        refine T.lower (fun b => (hp.here_levels t b).inf (hp'.here_levels t b)) off fun b hb => ?_
        obtain ⟨hb', r, hr, e⟩ := hh b hb
        rw [levels, ite_eq_left hb', levels, ite_eq_left hb', M.act (hp.input b) hg, e,
          ← B.act_mul, ← hr.eq, B.act_mul, ← cut_inf, ← B.act_inf, ← tail, tail_act]
      · obtain ⟨off, hh⟩ := cx
        refine T.lower (fun b => (hp.here_levels t b).sup (hp'.here_levels t b)) off fun b hb => ?_
        obtain ⟨hb', r, hr, e⟩ := hh b hb
        rw [levels, ite_eq_left hb', levels, ite_eq_left hb', M.act (hp.input b) hg, e,
          ← B.act_mul, ← hr.eq, B.act_mul, ← cut_sup, ← B.act_sup, ← tail, tail_act]
  rw [(hy.inf (hy.act g)).area B.rate_eq, (hx.sup (hx.act g)).area B.rate_eq] at h
  have h' := h.trans (add_le_add (T.upper hp) (T.upper hp'))
  rw [move, move, d1, d1, gap_eq_sup x, gap_eq_sup _ x, sup_comm _ x, gap, gap,
    inf_comm _ y, B.len_act, B.len_act]
  linarith only [h', lx, ly]

/-- Span fraction bound at a single level given shifted copies and
the base level mass in an interval of radius `r`. -/
lemma Test.span {x : B.X} (hx : Boxed x) (lx : -err ≤ len x)
    (hp : Listed M I rad err Finset.univ p)
    (gates : Site u d → Gate) (he : ∀ b, M.price I (p b) = B.act (gates b) x)
    {t r : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) (hr : 0 < r) (hr' : r ≤ 1) :
    T.mass (fun b => B.gate (gates b) (cut x t)) ≤ tail x (t-r) + 3*err/r := by
  have dom (z : ℝ) : tail x z ≤ T.mass (levels M I Finset.univ p z) := by
    refine T.lower (hp.here_levels z) 0 fun b _ => ?_
    rw [levels, ite_eq_left (Finset.mem_univ _), he, ← tail, tail_act]
  have bnd := gap_area (tail_anti x) (span_anti _ T.mono hp) dom (t := t)
    (by linarith only [ht.2]) hr (by linarith only [hr', ht.1])
  rw [hx.area B.rate_eq] at bnd
  have key : (fun b => B.gate (gates b) (cut x t)) = levels M I Finset.univ p t := by
    funext b; rw [levels, ite_eq_left (Finset.mem_univ _), he, B.cut_act]
  rw [key]
  refine bnd.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hr.le))
  linarith only [T.upper hp, lx]

end OAI.NumberTheory.BSD.C14.Separate
