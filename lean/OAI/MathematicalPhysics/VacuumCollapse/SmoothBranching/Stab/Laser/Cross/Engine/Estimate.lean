module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Lens

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Estimates in the crossing algebra

`Hot` at a lit spot is simply the scaled jet estimate there. `Tame` is the full
paired-symbol estimate, with weight indexed by one of four levels. Includes the
important property of global representation.

These are ordinary asymptotic estimates; in particular we can take arbitrary gains
by iterating a gain step. Back and forth to the slow transport calculus is exact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {z : Hy (V 5)} {b b' : Budget} {r r' : Hy ℝ} {S : Stage}

namespace G

variable {f g : Fn} {a a' : G z} {T : ℝ} {L : Hy (V 5)}

def Est (b : Budget) (L : Hy (V 5)) (r : Hy ℝ) (a : G z) : Prop :=
  ∀ f : Fn, a = germ z f →
    ∀ θ : Hy ℝ, Mag b (tx 1 L) r f (tx θ z)

theorem est_germ :
    Est b L r (germ z f) ↔ ∀ θ : Hy ℝ, Mag b (tx 1 L) r f (tx θ z) :=
  ⟨fun h => h _ rfl, fun h _ e θ => (h θ).congr ((germ_eq.mp e.symm).near.center θ)⟩

namespace Est

theorem mag (h : Est b L r (germ z f)) (θ : Hy ℝ) :
    Mag b (tx 1 L) r f (tx θ z) := h _ rfl _

theorem mono (h : Est b L r a) (hr : r ≲[b] r') : Est b L r' a :=
  fun _ e θ => (h _ e θ).mono hr

theorem mono_budget (h : Est b L r a) (hb : b ≤ b') : Est b' L r a :=
  fun _ e θ => (h _ e θ).mono_budget hb

theorem zero : Est b L r (0 : G z) := by
  rw [zero_rw, est_germ]
  exact fun _ => .zero

theorem const {c : Hy ℂ} (hc : ‖c‖ ≲[b] r) : Est b L r (germ z (fun _ => c)) :=
  est_germ.mpr fun _ => .const hc

theorem add (h : Est b L r a) (h' : Est b L r a') : Est b L r (a + a') := by
  cases a; cases a'; rw [add_germ]
  exact est_germ.mpr fun θ => (h.mag θ).add (h'.mag θ)

theorem neg (h : Est b L r a) : Est b L r (-a) := by
  cases a; rw [neg_germ]
  exact est_germ.mpr fun θ => (h.mag θ).neg

theorem sub (h : Est b L r a) (h' : Est b L r a') : Est b L r (a - a') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul (h : Est b L r a) (h' : Est b L r' a') : Est b L (r * r') (a * a') := by
  cases a; cases a'; rw [mul_germ]
  exact est_germ.mpr fun θ => (h.mag θ).mul (h'.mag θ)

theorem bar (h : Est b L r a) : Est b L r (bar a) := by
  cases a; rw [bar_germ]
  exact est_germ.mpr fun θ => (h.mag θ).map Complex.conjCLE.toContinuousLinearMap

theorem prim (h : Est b L r a) : Est b L r (prim T a) := by
  cases a with | _ f =>
  rw [prim_germ]
  exact est_germ.mpr fun θ => mag_fiber_iff.mpr (Primitive.jets (T := T)
    (f := fun y => f (tx (y 0) (z + L * sp y)))
    (fun θ => mag_fiber_iff.mp (h.mag θ)) θ)

protected theorem d (h : Est b L r a) (hl : Awake L) (i) :
    Est b L (r / tx 1 L i) (d i a) := by
  cases a; rw [d_germ]
  exact est_germ.mpr fun θ => (h.mag θ).pd hl.prepend i

theorem angle (h : Est b L r a) (hl : Awake L) : Est b L r (d 0 a) := by
  simpa only [tx_zero, div_one] using h.d hl 0

theorem d_one (h : Est b 1 r a) (i) : Est b 1 r (d i a) := by
  simpa only [tx_one, Pi.one_apply, div_one] using h.d .one i

theorem zoom (h : Est b 1 r a) (hl : ∀ i : Fin 5, L i ≲[b] 1) : Est b L r a := by
  intro _ e θ
  have h := h _ e θ
  simp only [tx_one, Mag.one] at h
  refine Mag.of_plain h fun i => ?_
  cases i using Fin.cases
  · exact .refl _
  · exact hl _

theorem regular (h : Est b L r a) (hl : Awake L) (hT : 0 < T)
    (hp : a.Per T) : Regular T a := by
  cases a
  exact .of_point hp hT fun n θ => (h.mag θ).cd hl.prepend n

end Est

theorem est_lift {u : Hy (V 5 → ℂ)} :
    Est b L r (germ z (fun y => u (sp y))) ↔ Mag b L r u z := by
  simp only [est_germ, Mag.lift_iff]
  exact ⟨fun h => h 0, fun h _ => h⟩

theorem eq_lift {u v : Hy (V 5 → ℂ)} :
    germ z (fun y => u (sp y)) = germ z (fun y => v (sp y)) ↔ Ev (u =ᶠ[𝓝 z] v) := by
  simp only [germ_eq, Over, sp_tx, forall_const]
  rfl

theorem d_sub (ha : Regular T a) (ha' : Regular T a') (i) :
    d i (a - a') = d i a - d i a' := by
  have h := d_add (ha.sub ha') ha' i
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

end G

/-! ## Four weight levels -/

/-- `φ` for phase, `a` for principal coefficient, `b` for first-order coefficient
and amplitude, `c` for regular part of potential (also sources). -/
inductive Level where | φ | a | b | c deriving DecidableEq

def Level.rank : Level → ℕ | .φ => 0 | .a => 1 | .b => 2 | .c => 3

instance : LE Level := ⟨fun l l' => l.rank ≤ l'.rank⟩

instance : DecidableLE Level := fun _ _ => inferInstanceAs (Decidable (_ ≤ ( _ : ℕ)))

instance : Max Level := ⟨fun l l' => if l ≤ l' then l' else l⟩

def Level.next : Level → Level | .φ => .a | .a => .b | .b | .c => .c

theorem Level.le_max_left (l l') : l ≤ max (α := Level) l l' := by
  cases l <;> cases l' <;> decide

theorem Level.le_max_right (l l') : l' ≤ max (α := Level) l l' := by
  cases l <;> cases l' <;> decide

def Level.weight (l : Level) (W : Window) : Hy (V 5 → ℝ) :=
  match l with
  | .φ => W.wHJ
  | .a => W.w
  | .b => W.w1
  | .c => W.w2

structure Lane (S : Stage) where
  z : Hy (V 5)
  band : S.W.Band z

structure Fire (S : Stage) extends Lane S where
  active : S.active z

variable {l l' : Level}

namespace Lane

variable (p : Lane S)

abbrev over : Spot S := ⟨true, p.z, .inr p.band⟩
abbrev under : Spot S := ⟨false, p.z, p.band.1⟩

/-- The two localizations, into the same germ ring. -/
def top : A S →+* G p.z := p.over.loc
def bot : A S →+* G p.z := p.under.loc

def gap (x : A S) : G p.z := p.top x - p.bot x

theorem off : ¬p.under.Lit := fun h => Bool.false_ne_true h.1

theorem n : S.W.NormalAt p.z := S.normal p.z p.band

abbrev d : Hy ℝ := S.W.d p.z
abbrev w : Hy ℝ := S.W.w p.z
abbrev L : Hy (V 5) := S.W.L p.z
abbrev X : Hy (V 4) := fun i => p.L i.succ

abbrev wt (l : Level) : Hy ℝ := l.weight S.W p.z

theorem facts : Ev (0 < p.d) ∧ p.d ≲ 1 ∧ Ev (0 < p.w) ∧ p.w ≲ p.d ^ 3 :=
  ⟨p.n.d_pos, p.n.d_le, p.n.w_pos, p.n.w_le⟩

theorem len (i : Fin 5) : Ev (0 < p.L i) ∧ p.d ≲ p.L i ∧ p.L i ≲ 1 :=
  ⟨p.n.L_pos i, p.n.d_L i, p.n.L_le i⟩

theorem wid (i : Fin 4) : Ev (0 < p.X i) ∧ p.d ≲ p.X i ∧ p.X i ≲ 1 :=
  p.len i.succ

theorem wt_φ [UIdx] : p.wt .φ = p.w * p.d := rfl
theorem wt_a [UIdx] : p.wt .a = p.w := rfl
theorem wt_b [UIdx] : p.wt .b = p.w / p.d := rfl
theorem wt_c [UIdx] : p.wt .c = p.w / p.d ^ 2 := rfl

theorem wt_le (h : l ≤ l') : p.wt l ≲ p.wt l' := by
  cases l <;> cases l' <;>
    simp only [wt_φ, wt_a, wt_b, wt_c] <;>
    first | exact False.elim ((by decide : ¬_) h) | ugrow [p.facts]

theorem wt_bound (l : Level) : p.wt l ≲ 1 :=
  (p.wt_le (show l ≤ .c by cases l <;> decide)).trans (by simp only [wt_c]; ugrow [p.facts])

theorem wt_cost (h : l ≠ .c) : p.wt l / p.d ≲ p.wt l.next := by
  cases l
  case c => contradiction
  all_goals simp only [Level.next, wt_φ, wt_a, wt_b, wt_c]; ugrow [p.facts]

theorem flat (h : S.W.Flat) : p.d ≐ 1 ∧ p.w ≐ 1 := by
  have hf : Ev (p.d = 1) ∧ Ev (p.w = 1) :=
    ⟨(h _ p.band).mono (·.1), (h _ p.band).mono (·.2.1)⟩
  ugrow [hf]

theorem wt_flat (h : S.W.Flat) (l : Level) : p.wt l ≐ 1 := by
  cases l <;> simp only [wt_φ, wt_a, wt_b, wt_c] <;> ugrow [p.flat h]

open A

variable {x y : A S}

theorem gap_C (c : Hy ℂ) : p.gap (C c) = 0 := by
  rw [gap, top, bot, loc_C, loc_C]
  exact sub_self _

theorem gap_add : p.gap (x + y) = p.gap x + p.gap y := by
  rw [gap, RingHom.map_add, RingHom.map_add]
  exact add_sub_add_comm ..

theorem gap_neg : p.gap (-x) = -p.gap x := by
  rw [gap, RingHom.map_neg, RingHom.map_neg, gap, neg_sub, neg_sub_neg]

theorem gap_mul : p.gap (x * y) = p.top x * p.gap y + p.gap x * p.bot y := by
  rw [gap, RingHom.map_mul, RingHom.map_mul, gap, gap, mul_sub, sub_mul, sub_add_sub_cancel]

theorem bot_D (i) : p.bot (D i x) = G.d i (p.bot x) := loc_D i p.under

theorem top_D (i) : p.top (D i x) = G.d i (p.top x) := loc_D i p.over

theorem gap_D (i) : p.gap (D i x) = G.d i (p.gap x) := by
  rw [gap, top_D, bot_D]
  exact (G.d_sub (x.reg p.over) (x.reg p.under) _).symm

theorem gap_prim : p.gap (prim x) = G.prim S.T (p.gap x) := by
  rw [gap, top, bot, loc_prim, loc_prim]
  exact (G.prim_sub (x.reg p.over) (x.reg p.under)).symm

end Lane

theorem Fire.lit (p : Fire S) : p.over.Lit := ⟨rfl, p.active⟩

theorem fire_cases {q : Spot S → Prop} (h : ∀ p : Fire S, q p.over)
    (s : Spot S) (hs : s.Lit) : q s := by
  obtain ⟨i, z, hz⟩ := s
  obtain rfl : i = true := hs.1
  exact h ⟨⟨z, hs.band⟩, hs.2⟩

namespace A

structure Soft (b : Budget) (r : Hy ℝ) (x : A S) : Prop where
  exact : x.Exact
  under (z : Hy (V 5)) (hz : S.W.under z) :
    G.Est b 1 r ((Spot.mk false z hz).loc x)
  low (z : Hy (V 5)) (hz : S.W.Low z) :
    (Spot.mk true z (.inl hz)).loc x = (Spot.mk false z hz.1).loc x

structure Tame (b : Budget) (l : Level) (r : Hy ℝ) (x : A S) : Prop extends soft : Soft b r x where
  gap (p : Lane S) : G.Est b p.L (r * p.wt l) (p.gap x)

variable {x y : A S} {c : Hy ℂ} {ι : Type}

namespace Soft

theorem mono (h : Soft b r x) (hr : r ≲[b] r') : Soft b r' x :=
  { h with under := fun z hz => (h.under z hz).mono hr }

theorem mono_budget (h : Soft b r x) (hb : b ≤ b') : Soft b' r x :=
  { h with under := fun z hz => (h.under z hz).mono_budget hb }

theorem bot (h : Soft b r x) (p : Lane S) : G.Est b p.L r (p.bot x) :=
  (h.under p.z p.band.1).zoom fun i => b.of_bound (p.n.L_le i)

theorem const (hc : ‖c‖ ≲[b] r) : Soft b r (C (S := S) c) where
  exact := .const
  under z hz := by rw [loc_C]; exact .const hc
  low z hz := by rw [loc_C, loc_C]

theorem add (hx : Soft b r x) (hy : Soft b r y) : Soft b r (x + y) where
  exact := hx.exact.add hy.exact
  under z hz := by rw [RingHom.map_add]; exact (hx.under z hz).add (hy.under z hz)
  low z hz := by rw [RingHom.map_add, RingHom.map_add, hx.low z hz, hy.low z hz]

theorem neg (hx : Soft b r x) : Soft b r (-x) where
  exact := hx.exact.neg
  under z hz := by rw [RingHom.map_neg]; exact (hx.under z hz).neg
  low z hz := by rw [RingHom.map_neg, RingHom.map_neg, hx.low z hz]

theorem mul (hx : Soft b r x) (hy : Soft b r' y) : Soft b (r * r') (x * y) where
  exact := hx.exact.mul hy.exact
  under z hz := by rw [RingHom.map_mul]; exact (hx.under z hz).mul (hy.under z hz)
  low z hz := by rw [RingHom.map_mul, RingHom.map_mul, hx.low z hz, hy.low z hz]

protected theorem D (hx : Soft b r x) (i) : Soft b r (D i x) where
  exact := hx.exact.D i
  under z hz := by rw [loc_D]; exact (hx.under z hz).d_one _
  low z hz := by rw [loc_D, loc_D, hx.low z hz]

end Soft

namespace Flash

theorem soft (h : Flash x) : Soft b r x where
  exact := h.exact
  under z hz := by
    rw [h.off _ (fun g => Bool.false_ne_true g.1)]
    exact .zero
  low z hz := by
    rw [h.off _ (fun g => S.low z hz g.2), h.off _ (fun g => Bool.false_ne_true g.1)]

theorem bot (h : Flash x) (p : Lane S) : p.bot x = 0 := h.off _ p.off

theorem gap (h : Flash x) (p : Lane S) : p.gap x = p.top x := by
  rw [Lane.gap, h.bot, sub_zero]

end Flash

namespace Tame

theorem mono (h : Tame b l r x) (hr : r ≲[b] r') : Tame b l r' x where
  soft := h.soft.mono hr
  gap p := (h.gap p).mono (hr.mul (.refl _))

theorem mono_budget (h : Tame b l r x) (hb : b ≤ b') : Tame b' l r x where
  soft := h.soft.mono_budget hb
  gap p := (h.gap p).mono_budget hb

theorem widen (h : Tame .base l r x) : Tame b l r x :=
  h.mono_budget b.base_le

theorem raise (h : Tame b l r x) (hl : l ≤ l' := by decide) : Tame b l' r x where
  soft := h.soft
  gap p := (h.gap p).mono ((Budget.Bound.refl _).mul (b.of_bound (p.wt_le hl)))

theorem weaken (h : Tame b l r x) (hr : r ≲[b] r')
    (hl : l ≤ l' := by decide) : Tame b l' r' x :=
  (h.mono hr).raise hl

theorem flat (h : Tame b l r x) (hf : S.W.Flat) : Tame b l' r x where
  soft := h.soft
  gap p := (h.gap p).mono ((Budget.Bound.refl _).mul
    (b.of_bound ((p.wt_flat hf l).1.trans (p.wt_flat hf l').2)))

theorem top (h : Tame b l r x) (p : Lane S) : G.Est b p.L r (p.top x) := by
  have he : p.top x = p.gap x + p.bot x := (sub_add_cancel ..).symm
  rw [he]
  exact ((h.gap p).mono (by ugrow [p.wt_bound l])).add (h.bot p)

theorem const (hc : ‖c‖ ≲[b] r) : Tame b l r (C (S := S) c) where
  soft := .const hc
  gap p := by rw [Lane.gap_C]; exact .zero

theorem standard (c : ℂ) : Tame b l 1 (C (S := S) c) :=
  .const (.const _)

theorem zero : Tame b l r (0 : A S) := by
  rw [←C_zero]; exact .const (by simp only [norm_zero]; exact .zero)

theorem one : Tame b l 1 (1 : A S) := C_one ▸ standard 1

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Tame b l 1 (ofNat(n) : A S) :=
  C_ofNat n ▸ standard _

theorem add (hx : Tame b l r x) (hy : Tame b l r y) : Tame b l r (x + y) where
  soft := hx.soft.add hy.soft
  gap p := by rw [Lane.gap_add]; exact (hx.gap p).add (hy.gap p)

theorem neg (hx : Tame b l r x) : Tame b l r (-x) where
  soft := hx.soft.neg
  gap p := by rw [Lane.gap_neg]; exact (hx.gap p).neg

theorem sub (hx : Tame b l r x) (hy : Tame b l r y) : Tame b l r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem sum {f : ι → A S} {s : Finset ι} (hf : ∀ i, Tame b l r (f i)) :
    Tame b l r (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun _ _ => hf _

theorem mul_same (hx : Tame b l r x) (hy : Tame b l r' y) :
    Tame b l (r * r') (x * y) where
  soft := hx.soft.mul hy.soft
  gap p := by
    rw [Lane.gap_mul]
    exact (((hx.top p).mul (hy.gap p)).mono (by ugrow [])).add
      (((hx.gap p).mul (hy.bot p)).mono (by ugrow []))

theorem mul (hx : Tame b l r x) (hy : Tame b l' r' y) :
    Tame b (max l l') (r * r') (x * y) :=
  (hx.raise (Level.le_max_left ..)).mul_same (hy.raise (Level.le_max_right ..))

theorem angle (hx : Tame b l r x) : Tame b l r (D 0 x) where
  soft := hx.soft.D _
  gap p := by rw [Lane.gap_D]; exact (hx.gap p).angle p.n.awake

theorem loss (hx : Tame b l r x) (i : Fin 5) (hl : l ≠ .c := by decide) :
    Tame b l.next r (D i.succ x) where
  soft := hx.soft.D _
  gap p := by
    rw [Lane.gap_D]
    exact ((hx.gap p).d p.n.awake _).mono (by
      simp only [tx_succ]; ugrow [p.wt_cost hl, p.n.d_pos, p.len i])

theorem loss_flat (hx : Tame b l r x) (hf : S.W.Flat) (i : Fin 5) :
    Tame b l r (D i.succ x) :=
  ((hx.flat (l' := .φ) hf).loss i).flat hf

protected theorem prim (hx : Tame b l r x) : Tame b l r (prim x) where
  soft := flash_prim.soft
  gap p := by rw [Lane.gap_prim]; exact (hx.gap p).prim

protected theorem mean (hx : Tame b l r x) : Tame b l r (mean x) :=
  hx.sub hx.prim.angle

end Tame

/-- Alignment bound on band (the principal coefficient). -/
def Align (b : Budget) (i j : Fin 4) (x : A S) : Prop :=
  ∀ p : Lane S, G.Est b p.L (p.X i * p.X j / p.d) (p.top x)

variable {i j : Fin 4}

namespace Align

theorem add (hx : Align b i j x) (hy : Align b i j y) : Align b i j (x + y) := by
  intro p; rw [RingHom.map_add]; exact (hx p).add (hy p)

theorem widen (h : Align .base i j x) : Align b i j x :=
  fun p => (h p).mono_budget b.base_le

theorem of_flash (h : Tame b .a 1 x) (hx : Flash x) : Align b i j x := by
  intro p; rw [←hx.gap]
  exact (h.gap p).mono (by simp only [Lane.wt_a]; ugrow [p.facts, p.wid i, p.wid j])

end Align

abbrev dx (i : Fin 4) : A S → A S := D i.succ.succ
abbrev ds : A S → A S := D (Fin.succ 0)

theorem Tame.second (hx : Tame b .a 1 x) (ha : Align b i j x) (hy : Tame b .b r y) :
    Tame b .c r (x * dx i (dx j y)) where
  soft := by simpa only [one_mul] using hx.soft.mul ((hy.soft.D _).D _)
  gap p := by
    rw [Lane.gap_mul]
    apply G.Est.add
    · rw [Lane.gap_D, Lane.gap_D]
      apply ((ha p).mul (((hy.gap p).d p.n.awake _).d p.n.awake _)).mono
      simp only [tx_succ, Lane.wt_b, Lane.wt_c]
      change _ * (_ / p.X j / p.X i) ≲[b] _
      ugrow []
    · apply ((hx.gap p).mul (((hy.soft.D _).D _).bot p)).mono
      ugrow [p.wt_le (show Level.a ≤ .c by decide)]

/-! ### Hot estimates -/

/-- Estimate at a lit spot. -/
def Hot (b : Budget) (p : Fire S) (r : Hy ℝ) (x : A S) : Prop :=
  G.Est b p.L r (p.top x)

namespace Hot

variable {p : Fire S}

theorem top (h : Hot b p r x) : G.Est b p.L r (p.top x) := h

theorem mono (h : Hot b p r x) (hr : r ≲[b] r') : Hot b p r' x :=
  h.top.mono hr

theorem widen (h : Hot .base p r x) : Hot b p r x :=
  h.top.mono_budget b.base_le

theorem const (hc : ‖c‖ ≲[b] r) : Hot b p r (C c) := by
  rw [Hot, Lane.top, loc_C]; exact .const hc

theorem standard (c : ℂ) : Hot b p 1 (C c) :=
  .const (.const _)

theorem zero : Hot b p r 0 := by rw [Hot, RingHom.map_zero]; exact .zero

theorem one : Hot b p 1 1 := C_one ▸ standard 1

theorem ofNat (n : ℕ) [n.AtLeastTwo] : Hot b p 1 ofNat(n) :=
  C_ofNat n ▸ standard _

theorem add (hx : Hot b p r x) (hy : Hot b p r y) : Hot b p r (x + y) := by
  rw [Hot, RingHom.map_add]; exact hx.top.add hy

theorem neg (hx : Hot b p r x) : Hot b p r (-x) := by
  rw [Hot, RingHom.map_neg]; exact hx.top.neg

theorem sub (hx : Hot b p r x) (hy : Hot b p r y) : Hot b p r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem sum {f : ι → A S} {s : Finset ι} (hf : ∀ i, Hot b p r (f i)) :
    Hot b p r (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun _ _ => hf _

theorem mul (hx : Hot b p r x) (hy : Hot b p r' y) : Hot b p (r * r') (x * y) := by
  rw [Hot, RingHom.map_mul]; exact hx.top.mul hy

theorem angle (h : Hot b p r x) : Hot b p r (D 0 x) := by
  rw [Hot, Lane.top_D]; exact h.top.angle p.n.awake

theorem loss (h : Hot b p r x) (i : Fin 5) : Hot b p (r / p.L i) (D i.succ x) := by
  rw [Hot, Lane.top_D]; exact h.top.d p.n.awake _

protected theorem dx (h : Hot b p r x) (i) : Hot b p (r / p.X i) (dx i x) :=
  h.loss i.succ

theorem flat_loss (h : Hot b p r x) (hf : S.W.Flat) (i : Fin 5) :
    Hot b p r (D i.succ x) :=
  (h.loss i).mono (by ugrow [p.flat hf, p.len i])

protected theorem prim (h : Hot b p r x) : Hot b p r (prim x) := by
  rw [Hot, Lane.top, loc_prim]; exact h.top.prim

protected theorem mean (h : Hot b p r x) : Hot b p r (mean x) :=
  h.sub h.prim.angle

end Hot

theorem Align.hot (h : Align b i j x) (p : Fire S) :
    Hot b p (p.X i * p.X j / p.d) x := h p.toLane

theorem Tame.hot (h : Tame b l r x) (p : Fire S) : Hot b p r x :=
  h.top p.toLane

theorem Tame.hot_flash (h : Tame b l r x) (hx : Flash x) (p : Fire S) :
    Hot b p (r * p.wt l) x := by
  rw [Hot, ←hx.gap]
  exact h.gap _

theorem Tame.hot_angle (h : Tame b l r x) (p : Fire S) :
    Hot b p (r * p.wt l) (D 0 x) :=
  h.angle.hot_flash flash_D p

theorem Tame.hot_prim (h : Tame b l r x) (p : Fire S) :
    Hot b p (r * p.wt l) (prim x) :=
  h.prim.hot_flash flash_prim p

theorem Flash.tame (hx : Flash x)
    (h : ∀ p : Fire S, Hot b p (r * p.wt l) x) : Tame b l r x where
  soft := hx.soft
  gap p := by
    rw [hx.gap]
    by_cases ha : S.active p.z
    · exact h ⟨p, ha⟩
    · rw [Lane.top, hx.off _ (fun e => ha e.2)]; exact .zero

theorem Flash.tame_flat (hx : Flash x) (hf : S.W.Flat)
    (h : ∀ p : Fire S, Hot b p r x) : Tame b l r x :=
  hx.tame fun p => (h p).mono (by ugrow [p.wt_flat hf l])

/-! ## Transfer through the slow presentation -/

variable {u v : Pair ℂ} {w : Pair ℝ}

theorem Shows.gap (h : Shows x u) (p : Lane S) :
    p.gap x = germ p.z (fun y => u true (sp y) - u false (sp y)) := by
  rw [Lane.gap, Lane.top, Lane.bot, h.loc, h.loc]
  exact G.sub_germ

theorem Shows.tame_iff (h : Shows x u) :
    Tame b l r x ↔ S.W.Bounds b r (l.weight S.W) u := by
  constructor
  · intro hx
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · have hu := hx.under z hz
      rw [h.loc, G.est_lift, Mag.one] at hu
      exact hu
    · have hu := hx.low z hz
      rw [h.loc, h.loc, G.eq_lift] at hu
      exact hu
    · have hu := hx.gap ⟨z, hz⟩
      rw [h.gap] at hu
      exact (G.est_lift (u := fun z => u true z - u false z)).mp hu
  · intro hx
    refine ⟨⟨h.exact, fun z hz => ?_, fun z hz => ?_⟩, fun p => ?_⟩
    · rw [h.loc, G.est_lift, Mag.one]
      exact hx.under z hz
    · rw [h.loc, h.loc, G.eq_lift]
      exact hx.low z hz
    · rw [h.gap]
      exact (G.est_lift (u := fun z => u true z - u false z)).mpr
        (hx.band p.z p.band).mag

theorem exists_shows
    (hu : ∀ (n : ℕ) (s : Spot S), Ev (ContDiffAt ℝ n (u s.i) s.z)) :
    ∃ x : A S, Shows x u := by
  have hq (s : Spot S) : (germ s.z (fun y => u s.i (sp y))).Quiet :=
    .dep (u s.i)
  exact exists_rep _ (fun s => .of_point (hq s).per S.pos fun n θ =>
    (hu n s).mono fun h => ContDiffAt.comp (tx θ s.z) (f := sp) h (spCLM 5).contDiff.contDiffAt)
    (fun s _ => hq s)

theorem lift (l : Level) (h : S.W.Bounds b r (l.weight S.W) u) :
    ∃ x : A S, Shows x u ∧ Tame b l r x := by
  obtain ⟨x, hx⟩ := exists_shows (fun n s => h.cd S.normal n s.i s.z s.here)
  exact ⟨x, hx, hx.tame_iff.mpr h⟩

theorem lift_real (l : Level) (h : S.W.Bounds b r (l.weight S.W) w) :
    ∃ x : A S, Shows x (fun i y => w i y) ∧ Tame b l r x :=
  lift l (h.map Complex.ofRealCLM)

theorem Tame.shows (h : Tame b l r x) (hm : Mute x) :
    ∃ u, Shows x u ∧ S.W.Bounds b r (l.weight S.W) u := by
  obtain ⟨u, hu⟩ := h.exact.shows hm
  exact ⟨u, hu, hu.tame_iff.mp h⟩

theorem Tame.shows_real (h : Tame b l r x) (hm : Mute x) (hr : bar x = x) :
    ∃ w : Pair ℝ, Shows x (fun i y => w i y) ∧ S.W.Bounds b r (l.weight S.W) w := by
  obtain ⟨w, hw⟩ := h.exact.shows_real hm hr
  exact ⟨w, hw, (hw.tame_iff.mp h).map Complex.reCLM⟩

/-- Real constant. -/
abbrev R (r : Hy ℝ) : A S := C ↑r

theorem tame_R : Tame b l r (R (S := S) r) :=
  .const (by simp only [Complex.norm_real, Real.norm_eq_abs]; ugrow [])

theorem hot_R {p : Fire S} : Hot b p r (R r) := tame_R (l := .φ) |>.hot p

theorem R_mul : R (S := S) (r * r') = R r * R r' := by
  simp only [R, Complex.ofReal_mul, C_mul]

theorem R_inverse (h : Ev (r * r' = 1)) : R (S := S) r * R r' = 1 := by
  rw [←R_mul, ←C_one]
  exact C_congr (h.mono fun h => (congrArg Complex.ofReal h).trans Complex.ofReal_one)

abbrev Mild (l : Level) (r : Hy ℝ) (x : A S) := Tame S.ω.sub l r x

/-! ### Slow transports -/

def flow (σ : ℝ) (v : Fin 4 → A S) (x : A S) : A S :=
  R σ * ds x + ∑ i, v i * dx i x

def data (launch : Bool) (kick : Hy (V 4 → ι → ℂ)) : Hy (V 4 → ι → ℂ) :=
  if launch then kick else fun _ => 0

/-- Slow solving property in the algebra. -/
structure Solves [Fintype ι] (σ : ℝ) (v : Fin 4 → A S) (kick : Hy (V 4 → ι → ℂ)) :
    Prop where
  scalar {r : Hy ℝ} {F : A S} : Ev (0 < r) → Mild .a r F → Mute F → bar F = F →
    ∃ x, Mild .φ r x ∧ Mute x ∧ bar x = x ∧ Rested x ∧ flow σ v x = F
  system {r : Hy ℝ} {F : ι → A S} {M : ι → ι → A S} (launch : Bool) :
    Ev (0 < r) → (launch = true → Ev (r = 1)) →
    (∀ i, Mild .c r (F i)) → (∀ i, Mute (F i)) → (∀ i, Tight (F i)) →
    (∀ i j, Tame .base .b 1 (M i j)) → (∀ i j, Mute (M i j)) →
    ∃ x : ι → A S, (∀ i, Mild .b r (x i)) ∧ (∀ i, Mute (x i)) ∧ (∀ i, Tight (x i)) ∧
      (∀ i, Starts (x i) (fun y => data launch kick y i)) ∧
      ∀ i, flow σ v (x i) + ∑ j, M i j * x j = F i

variable {σ : ℝ} {V₀ : Pair (V 4)} {V' : Fin 4 → A S}

theorem Shows.flow_real
    (hv : ∀ i, Shows (V' i) (fun j y => V₀ j y i))
    (hx : Shows x (fun j y => w j y)) :
    Shows (flow σ V' x) (fun j y => (transport σ (V₀ j y) (w j) y : ℝ)) := by
  simp only [flow, transport, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sum]
  exact ((Shows.const _).mul (hx.pd_real _)).add
    (Shows.sum (u := fun i j y => (V₀ j y i : ℂ) * ↑(SmoothBranching.pd i.succ (w j) y : ℝ))
      fun i => (hv i).mul (v := fun j y => (SmoothBranching.pd i.succ (w j) y : ℝ))
        (hx.pd_real i.succ))

theorem Shows.flow_complex
    (hv : ∀ i, Shows (V' i) (fun j y => V₀ j y i))
    (hx : Shows x u) :
    Shows (flow σ V' x) (fun j y => transport σ (V₀ j y) (u j) y) :=
  ((Shows.const _).mul (hx.pd _)).add
    (Shows.sum (u := fun i j y => V₀ j y i * SmoothBranching.pd i.succ (u j) y)
      fun i => (hv i).mul (hx.pd _))

variable [Fintype ι]

theorem transport_apply (σ : ℝ) (v : V 4) {f : V 5 → ι → ℂ} {z : V 5}
    (hf : DifferentiableAt ℝ f z) (i : ι) :
    transport σ v (fun y => f y i) z = transport σ v f z i := by
  simp only [transport, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, pd_apply hf i]

theorem flow_system_eq {M : ι → ι → A S} {F x : ι → A S}
    {f u : Pair (ι → ℂ)} {m : Pair (Matrix ι ι ℂ)}
    (hv : ∀ i, Shows (V' i) (fun j y => V₀ j y i))
    (hm : ∀ i k, Shows (M i k) (fun j y => m j y i k))
    (hu : ∀ i, Shows (x i) (fun j y => u j y i))
    (hf : ∀ i, Shows (F i) (fun j y => f j y i))
    (hb : S.W.Bounds b r S.W.w1 u)
    (he : S.W.Agree (fun j y => transport σ (V₀ j y) (u j) y + m j y *ᵥ u j y) f)
    (i : ι) : flow σ V' (x i) + ∑ k, M i k * x k = F i := by
  apply (((hu i).flow_complex hv).add (Shows.sum (u := fun k j y => m j y i k * u j y k)
    fun k => (hm i k).mul (hu k))).eq (hf i)
  intro j z hz
  filter_upwards [hb.cd S.normal 1 j z hz, he j z hz] with _ hc he
  filter_upwards [hc.eventually (by simp), he] with y hc he
  simp only [transport_apply _ _ (hc.differentiableAt (by simp))]
  exact congrFun he i

theorem solves {kick : Hy (V 4 → ι → ℂ)}
    (hv : ∀ i, Shows (V' i) (fun j y => V₀ j y i))
    (ht : S.W.Transports σ S.ω.sub V₀ kick) :
    Solves σ V' kick where
  scalar := by
    intro r F hr hf hm hrF
    obtain ⟨f, hF, hb⟩ := hf.shows_real hm hrF
    obtain ⟨u, hb, hs, he⟩ := ht.scalar r f hr hb
    obtain ⟨x, hx, ht⟩ := lift_real .φ hb
    refine ⟨x, ht, hx.mute, hx.real, hx.starts ?_, (hx.flow_real hv).eq hF ?_⟩
    · intro j z hz hs'
      exact (hs j z hz hs').mono fun e => (congrArg Complex.ofReal e).trans Complex.ofReal_zero
    · intro j z hz
      exact (he j z hz).mono fun h => h.mono fun _ => congrArg Complex.ofReal
  system := by
    intro r F M launch hr hl hf hf' hf'' hm hm'
    choose f hF hb using fun i => (hf i).shows (hf' i)
    choose m hM hmb using fun i k => (hm i k).shows (hm' i k)
    let f' : Pair (ι → ℂ) := fun j y i => f i j y
    let m' : Pair (Matrix ι ι ℂ) := fun j y i k => m i k j y
    have hfs : S.W.Supported f' :=
      Window.supported_pi.mpr fun i => (hF i).tight_iff.mp (hf'' i)
    obtain ⟨u, hb, hs, hstart, he⟩ := ht.system m' r f' launch (.matrix hmb) hr (.pi hb) hfs hl
    choose x hx ht' using fun i => lift .b (hb.apply i)
    refine ⟨x, ht', fun i => (hx i).mute, fun i => (hx i).tight_iff.mpr
      (Window.supported_pi.mp hs i), fun i => (hx i).starts ?_,
      flow_system_eq (f := f') (m := m') hv hM hx hF hb he⟩
    exact fun j z hz hs => (hstart j z hz hs).mono fun e => congrFun e i

/-- Agree at lit spots only. Enough, e.g., to exchange speeds in a product with
a fast-angle derivative. -/
def Matches (x y : A S) : Prop :=
  ∀ p : Fire S, p.top x = p.top y

theorem Matches.loc (h : Matches x y) (s : Spot S) (hs : s.Lit) : s.loc x = s.loc y :=
  fire_cases (q := fun s => s.loc x = s.loc y) h s hs

theorem Matches.symm (h : Matches x y) : Matches y x := fun p => (h p).symm

theorem Matches.hot {p : Fire S} (h : Matches x y) (hy : Hot b p r y) :
    Hot b p r x := by
  rw [Hot, h p]; exact hy

theorem Matches.sub_right {t : A S} (h : Matches x y) : Matches (x - t) (y - t) := by
  intro p; rw [RingHom.map_sub, RingHom.map_sub, h p]

theorem Matches.sub_left {t : A S} (h : Matches x y) : Matches (t - x) (t - y) := by
  intro p; rw [RingHom.map_sub, RingHom.map_sub, h p]

theorem Matches.mul {t : A S} (h : Matches x y) (ht : Flash t) :
    x * t = y * t := by
  refine ext fun s => ?_
  rw [RingHom.map_mul, RingHom.map_mul]
  by_cases hs : s.Lit
  · rw [h.loc s hs]
  · rw [ht.off s hs, mul_zero, mul_zero]

end A

/-! ## Inverting the speed -/

theorem mag_inv {n : ℕ} {f : Hy (V n → ℂ)} {L z : Hy (V n)}
    (h : Mag b L r f z) (hn : Ev (r ≠ 0)) (hb : r ≲[b] ‖f z‖) :
    Mag b L r⁻¹ (fun y => (f y)⁻¹) z := by
  have hn' := hb.nz hn
  have hf : Ev (f z ≠ 0) := hn'.mono norm_ne_zero_iff.mp
  have hi : Mag b L r⁻¹ (fun _ => (f z)⁻¹) z :=
    .const (by simp only [norm_inv]; ugrow [hb, hn])
  have he : Ev ((1 : ℂ) = f z * (f z)⁻¹) :=
    hf.mono fun h => (mul_inv_cancel₀ h).symm
  have hfix : AllJetAt b 1 (fun y : ℂ => y⁻¹) 1 :=
    fun _ => ⟨.of_forall (contDiffAt_id.inv one_ne_zero), .const _⟩
  have h' := (((h.mul hi).mono (by ugrow [])).post (hfix.congr_point he)).mul hi
  simp only [one_mul] at h'
  refine h'.congr (hf.mono fun hn => Eventually.of_forall fun y => ?_)
  simp only [mul_inv, inv_inv, mul_inv_cancel_right₀ hn]

namespace G

variable {a a' : G z} {L : Hy (V 5)}

def Lower (b : Budget) (r : Hy ℝ) (a : G z) : Prop :=
  ∃ f : Fn, a = germ z f ∧ ∀ θ : Hy ℝ, r ≲[b] ‖f (tx θ z)‖

theorem Lower.nonzero (h : Lower b r a) (hn : Ev (r ≠ 0)) : a.Nonzero := by
  obtain ⟨f, rfl, h⟩ := h
  exact ⟨_, rfl, ((h 0).nz hn).mono norm_ne_zero_iff.mp⟩

theorem Est.inv (h : Est b L r a) (hn : Ev (r ≠ 0))
    (hb : Lower b r a) (he : a * a' = 1) : Est b L r⁻¹ a' := by
  obtain ⟨f, rfl, hb⟩ := hb
  rw [inv_eq he]
  exact est_germ.mpr fun θ => mag_inv (h.mag θ) hn (hb θ)

end G

namespace A

theorem speed_guard {x : A S}
    (hx : Mute x) (hr : bar x = x)
    (h : ∀ p : Fire S, Hot b p (1 / p.d) x)
    (hb : ∀ p : Fire S, G.Lower b (1 / p.d) (p.top x)) :
    ∃ y v : A S, Mute y ∧ Mute v ∧ bar y = y ∧ bar v = v ∧ y * v = 1 ∧
      Matches y x ∧ ∀ p : Fire S, Hot b p p.d v := by
  have hd (p : Fire S) : Ev (1 / p.d ≠ 0) := by ugrow [p.n.d_pos]
  have hn : ∀ s : Spot S, s.Lit → (s.loc x).Nonzero :=
    fire_cases fun p => (hb p).nonzero (hd p)
  obtain ⟨y, v, ym, vm, yr, vr, he, h'⟩ := guard hx hr hn
  have hm : Matches y x := fun p => h' _ p.lit
  refine ⟨y, v, ym, vm, yr, vr, he, hm, fun p => ?_⟩
  have he := congrArg p.top he
  rw [RingHom.map_mul, RingHom.map_one, hm p] at he
  simpa only [Hot, one_div, inv_inv] using (h p).top.inv (hd p) (hb p) he

end A

/-! ## Representatives at one spot; inserting lit data -/

namespace A

def Reads (s : Spot S) (x : A S) (f : Fn) : Prop :=
  s.loc x = germ s.z f

variable {s : Spot S} {x y : A S} {f g : Fn} {p : Fire S}

theorem Rep.reads {f : Duo ℂ} (h : Rep x f) (s : Spot S) :
    Reads s x (f s.i) := h s

theorem Shows.reads {f : Pair ℂ} (h : Shows x f) (s : Spot S) :
    Reads s x (fun y => f s.i (sp y)) := h s

namespace Reads

theorem loc (h : Reads s x f) : s.loc x = germ s.z f := h

theorem top {p : Lane S} (h : Reads p.over x f) : p.top x = germ p.z f := h

theorem reg (h : Reads s x f) : G.Regular S.T (germ s.z f) :=
  h.loc ▸ x.reg s

theorem over_eq (h : Reads s x f) (h' : Reads s x g) : Over s.z fun y => f y = g y :=
  germ_eq.mp (h.loc.symm.trans h'.loc)

theorem congr (h : Reads s x f) (he : Over s.z fun y => f y = g y) : Reads s x g :=
  h.loc.trans (germ_eq.mpr he)

theorem const (c : Hy ℂ) : Reads s (C c) (fun _ => c) := loc_C s c
theorem zero : Reads s 0 (fun _ => 0) := C_zero ▸ const 0
theorem one : Reads s 1 (fun _ => 1) := C_one ▸ const 1
theorem ofNat (n : ℕ) [n.AtLeastTwo] : Reads s ofNat(n) (fun _ => ofNat(n)) :=
  C_ofNat n ▸ const _

theorem add (hx : Reads s x f) (hy : Reads s y g) :
    Reads s (x + y) (fun z => f z + g z) := by
  rw [Reads, RingHom.map_add, hx.loc, hy.loc, G.add_germ]

theorem mul (hx : Reads s x f) (hy : Reads s y g) :
    Reads s (x * y) (fun z => f z * g z) := by
  rw [Reads, RingHom.map_mul, hx.loc, hy.loc, G.mul_germ]

theorem sub (hx : Reads s x f) (hy : Reads s y g) :
    Reads s (x - y) (fun z => f z - g z) := by
  rw [Reads, RingHom.map_sub, hx.loc, hy.loc, G.sub_germ]

theorem sum {ι : Type*} {t : Finset ι} {x : ι → A S} {f : Hy (ι → V 6 → ℂ)}
    (h : ∀ i, Reads s (x i) (f i)) :
    Reads s (∑ i ∈ t, x i) (fun z => ∑ i ∈ t, f i z) := by
  rw [Reads, map_sum, ←G.sum_germ]
  exact Finset.sum_congr rfl fun i _ => h i

protected theorem D (hx : Reads s x f) (i) : Reads s (D i x) (pd i f) := by
  rw [Reads, loc_D, hx.loc, G.d_germ]

protected theorem map (hx : Reads s x f) (u : ℂ → ℂ) (hu) :
    Reads s (map u hu x) (fun z => u (f z)) := by
  rw [Reads, loc_map, hx.loc, G.map_germ]

theorem hot_iff (hx : Reads p.over x f) : Hot b p r x ↔ Fiber S.W p.z b r f := by
  rw [Hot, hx.top, G.est_germ]; rfl

end Reads

theorem has_read (s : Spot S) (x : A S) : ∃ f, Reads s x f := by
  unfold Reads; cases s.loc x; exact ⟨_, rfl⟩

theorem Rep.real {f : Duo ℝ} (h : Rep x (fun j y => f j y)) : bar x = x := by
  refine ext fun s => ?_
  rw [loc_bar, h.loc]
  exact G.bar_real (f s.i)

/-- Insert an angle-independent function regular on lit spots only. -/
structure Insert (x : A S) (f : Hy (V 5 → ℂ)) : Prop where
  over (p : Fire S) : Reads p.over x (fun y => f (sp y))
  off (s : Spot S) : ¬s.Lit → s.loc x = 0

namespace Insert

variable {u : Hy (V 5 → ℂ)}

theorem lit (h : Insert x u) (hs : s.Lit) : Reads s x (fun y => u (sp y)) :=
  fire_cases (q := fun s => Reads s x _) h.over _ hs

theorem mute (h : Insert x u) : Mute x := by
  intro s
  by_cases hs : s.Lit
  · rw [(h.lit hs).loc]
    exact .dep u
  · exact x.off s hs

theorem real {u : Hy (V 5 → ℝ)} (h : Insert x (fun z => u z)) : bar x = x := by
  refine ext fun s => ?_
  rw [loc_bar]
  by_cases hs : s.Lit
  · rw [(h.lit hs).loc]
    exact G.bar_real (fun y => u (sp y))
  · rw [h.off _ hs, RingHom.map_zero]

end Insert

theorem insert_hot {u : Hy (V 5 → ℂ)} (r : Fire S → Hy ℝ)
    (h : ∀ p : Fire S, Mag b p.L (r p) u p.z) :
    ∃ x : A S, Insert x u ∧ ∀ p : Fire S, Hot b p (r p) x := by
  let f : Duo ℂ := fun _ y => u (sp y)
  have hq (s : Spot S) : (s.read f).Quiet := .dep u
  have hr : ∀ s : Spot S, s.Lit → G.Regular S.T (s.read f) :=
    fire_cases fun p => (G.est_lift.mpr (h p)).regular p.n.awake S.pos (hq p.over).per
  obtain ⟨x, hx, hoff⟩ := exists_ext f hr (fun _ _ => hq _)
  have hi : Insert x u := ⟨fun p => hx _ p.lit, hoff⟩
  exact ⟨x, hi, fun p => (hi.over p).hot_iff.mpr (fiber_mag.mpr fun _ => (h p).lift)⟩

/-- Insert a fast correction as a globally represented element concentrated on lit spots. -/
theorem add_fast (u : Duo ℂ) (l : Level) (r : Hy ℝ)
    (h : ∀ p : Fire S, OverPeriodic S.T p.z (u true) ∧
      Fiber S.W p.z b (r * p.wt l) (u true))
    (ho : ∀ s : Spot S, ¬s.Lit → Over s.z (fun y => u s.i y = 0)) :
    ∃ x : A S, Rep x u ∧ Flash x ∧ Tame b l r x := by
  have off (s : Spot S) (hs : ¬s.Lit) : s.read u = 0 :=
    G.zero_rw ▸ germ_eq.mpr (ho s hs)
  have hr : ∀ s : Spot S, s.Lit → G.Regular S.T (s.read u) :=
    fire_cases fun p => (G.est_germ.mpr (fiber_mag.mp (h p).2)).regular
      p.n.awake S.pos (G.per_germ.mpr (h p).1)
  have hr' (s) : G.Regular S.T ((s : Spot S).read u) := by
    by_cases hs : s.Lit
    · exact hr s hs
    · rw [off s hs]
      exact .zero
  obtain ⟨x, hx⟩ := exists_rep u hr' (fun s hs => (off s hs).symm ▸ G.Quiet.zero)
  have hf : Flash x := ⟨⟨u, hx⟩, fun s hs => (hx s).trans (off s hs)⟩
  exact ⟨x, hx, hf, hf.tame fun p => (hx.reads p.over).hot_iff.mpr (h p).2⟩

end A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine
