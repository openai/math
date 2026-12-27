module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Transit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Exact

/-!
# Schedules for the dual seed

`Chord` fixes the edge for both the signed-word projector and the
restriction-and-return construction. For this return (extension from
the edge) we choose the pad Q (`Return`), of **exact** y-mass m/6,
guarding the final y reading with a fixed x allowance g.

`Schedule` is the scalar parameters. We work directly at height r, using
a little more length in the output of the edge seed. On x we use price p,
paid from r; on y from our free increase L. We need not specify the
price here; it will be chosen to exceed all cost tests.
`Run` sets up the notation on any plot. Weft/cell versions later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P2 Short SharedCat

/-- Initial spare width coefficient. -/
def Chord.v₀ (e : Chord) : ℝ := e.m / 3 - 2

/-- Pair endpoint slack. -/
def Chord.η (e : Chord) : ℝ := e.m / 100

lemma Chord.η_pos (e : Chord) : 0 < e.η := div_pos e.m_pos (by norm_num)

structure Return where
  e : Chord
  q : Seam
  q_nonneg : 0 ≤ q
  light : mass (rev q) = e.m / 6
  residual : q - e.E ∈ nulls Seam
  g : ℝ
  g_nn : 0 ≤ g
  pays : Guard (rev q) (2*e.m) g

lemma Chord.returns (e : Chord) : ∃ f : Return, f.e = e := by
  let q := (rev e.E).padUpper (e.m / 6) 0
  have nn : 0 ≤ q := Seam.padUpper_nonneg _ _ _
  refine ⟨⟨e,rev q,?_,?_,?_,

    max 0 (Real.exp ((rev e.E).padBound (e.m / 6) 0 - 1) *
      (2*e.m + 6*q.decayNorm (1/2) 1)), le_max_left .., ?_⟩,rfl⟩
  · simpa using nn
  · rw [SeamFlip.rev_rev]
    exact Seam.padUpper_mu _ _ _ (div_pos e.m_pos (by norm_num))
  · rw [← rev_mem_nulls_iff, map_sub, SeamFlip.rev_rev]
    exact Seam.padUpper_nulls ..
  · rw [SeamFlip.rev_rev]
    exact Guard.of_cap nn (fun _ h => Seam.padUpper_below h)
      (mul_nonneg (by norm_num) e.m_pos.le) (le_max_right ..)

structure Schedule extends Return where
  p : ℝ
  p_nn : 0 ≤ p
  K : ℝ
  K_nn : 0 ≤ K
  r : ℝ
  current : K + g ≤ r
  price : p ≤ r
  x_residual : p ≤ r + mass (q - e.E)
  L : ℝ
  y_price : p + 10 ≤ L
  carries : Guard e.E (3*r) L

lemma Return.schedule (f : Return) (p K A : ℝ) (hp : 0 ≤ p) (hK : 0 ≤ K) :
    ∃ s : Schedule, s.toReturn = f ∧ s.p = p ∧ s.K = K ∧ A ≤ s.r := by
  let r := max (max A (K + f.g)) (max p (p - mass (f.q - f.e.E)))
  have hr : p ≤ r := (le_max_left ..).trans (le_max_right ..)
  obtain ⟨b,hb⟩ := f.e.guards (mul_nonneg (show 0 ≤ (3:ℝ) by norm_num) (hp.trans hr))
  exact ⟨⟨f,p,hp,K,hK,r,
    (le_max_right ..).trans (le_max_left ..), hr,
    sub_le_iff_le_add.mp ((le_max_right ..).trans (le_max_right ..)),

    max _ b, le_max_left .., hb.mono (le_max_right ..)⟩, rfl,rfl,rfl,
    (le_max_left ..).trans (le_max_left ..)⟩

namespace Schedule

variable (s : Schedule)

/-- y width of the residual. -/
def v : ℝ := s.L - s.e.m / 2 - 2

lemma r_nn : 0 ≤ s.r := s.p_nn.trans s.price

lemma large : s.K ≤ s.r :=
  le_trans (le_add_of_nonneg_right s.g_nn) s.current

lemma tall : 2*s.e.m ≤ s.L := by
  linarith [s.p_nn, s.y_price, s.e.m_le]

lemma L_nn : 0 ≤ s.L := by linarith [s.tall, s.e.m_pos]

lemma v_price : s.p + 3 ≤ s.v := by
  unfold v
  linarith [s.y_price, s.e.m_le]

lemma v_eq : s.v = s.e.v₀ + s.L + mass (rev (s.q - s.e.E)) := by
  rw [map_sub,map_sub,s.light]
  unfold v Chord.v₀ Chord.m
  ring

end Schedule

variable {α : Type} {u : α → ℝ}

/-- A schedule with scale. -/
structure Run (u : α → ℝ) extends Schedule where
  c : Scale u

namespace Run

variable (s : Run u)

def height := s.c.times s.r

def short := s.c.span (s.r - (s.K + s.g)) (sub_nonneg.mpr s.current)

def short' := s.c.span (s.r - s.K) (sub_nonneg.mpr s.large)

def mid := s.c.span (s.r + s.K) (add_nonneg s.r_nn s.K_nn)

def long := s.c.span (3*s.r - s.g) (by linarith [s.current,s.K_nn,s.r_nn])

def long' := s.c.span (3*s.r) (mul_nonneg (by norm_num) s.r_nn)

def fee := s.c.span s.g s.g_nn


lemma short_fee : s.short + s.fee = s.short' :=
  s.c.span_add (by ring)

lemma long_fee : s.long + s.fee = s.long' :=
  s.c.span_add (by ring)

lemma short_short' : s.short ≤ s.short' :=
  s.c.span_le (by linarith [s.g_nn])

lemma short'_mid : s.short' ≤ s.mid :=
  s.c.span_le (by linarith [s.K_nn])

lemma short_mid : s.short ≤ s.mid := s.short_short'.trans s.short'_mid

lemma mid_long : s.mid ≤ s.long :=
  s.c.span_le (by linarith [s.current,s.r_nn])

lemma long_long' : s.long ≤ s.long' :=
  s.c.span_le (by linarith [s.g_nn])

lemma mid_long' : s.mid ≤ s.long' := s.mid_long.trans s.long_long'

def v₀ := s.c.times s.e.v₀

def H := s.c.span s.e.m s.e.m_pos.le

def P := s.c.span s.L s.L_nn

def P' := s.c.span (s.L - s.e.m) (by linarith [s.tall, s.e.m_pos])

def retHeight := s.c.times s.v

lemma H_P : s.H ≤ s.P :=
  s.c.span_le (by linarith [s.tall, s.e.m_pos])

lemma H_add : s.H + s.H ≤ s.P := by
  rw [← show s.c.span (2*s.e.m) (by linarith [s.e.m_pos]) = s.H + s.H from
    (s.c.span_add (show s.e.m + s.e.m = 2*s.e.m by ring)).symm]
  exact s.c.span_le s.tall

lemma Ps : s.H + s.P' = s.P :=
  s.c.span_add (by ring)

def S := s.e.cut s.c

def Q : Cut (Tw u Ax) :=
  seamCut x y ⟨_,s.c.seam_nonneg s.q_nonneg⟩

lemma coe_Q : s.Q.val = Twist.pair x y (s.c.seam s.q) := rfl


lemma guardS {t : Span u} (ht : t ≤ s.long') : FrameRule s.S (iarch x t) (iarch y s.P) :=
  s.e.rule s.c s.carries ht le_rfl

lemma guardQ {t : Span u} (ht : t ≤ s.H + s.H) :
    FrameRule s.Q (iarch y t) (iarch x s.fee) := by
  rw [iarch_eq, iarch_eq]
  have hp : 0 ≤ rev s.q := by simpa using s.q_nonneg
  have : s.Q = (Plus.ends ()).flip.seam ⟨_,s.c.seam_nonneg hp⟩ := by
    apply Subtype.ext
    change _ = Twist.pair y x (s.c.seam (rev s.q))
    simp [← s.c.rev_seam,s.coe_Q]
  rw [this]
  have he : t.val ≤ s.c.times (2*s.e.m) := by
    rw [two_mul,map_add]; exact ht
  exact Guides.rule _ ((s.c.guides s.pays).le he)

/-- Rectangle for dual passage. D is the active argument, low or high. -/
def T₀ (d : Tw u Unit) : Tw u Ax :=
  hang d s.v₀

def T (d : Tw u Unit) : Tw u Ax :=
  s.T₀ d + s.Q.val

lemma initial : s.T₀ (iheft () s.height) = s.c.initial s.r s.e.v₀ := rfl

def toll : Ctrl u ℝ := s.c.times s.p

lemma toll_height : s.toll ≤ s.height :=
  s.c.times.monotone' s.price

lemma transit {v : α → ℝ} {d : Tw u Unit} (hc : Lin v s.c)
    (hd : Temper v d.width) (hr : s.height ≤ d.width ())
    (E : Edge u) (hε : E.ε ≤ s.c.unit) :
    Transit v E (s.T d + (iarch y s.P).val - s.S.val)
      (fun _ => s.toll) s.toll s.retHeight := by

  have hsmall (a) : Small v (s.c.times a) := (ExpLin.const _ a).mul hc.exp
  have hz i j : d.seam i j = 0 := by cases i; cases j; simp
  have da : Air v d d.width :=
    ⟨(show d.Null from fun i j => hz i j ▸ (nulls _).zero_mem).wideWith_iff.mpr le_rfl,
      hd,hd⟩
  have ht : Ticket v (s.c.seam (s.q - s.e.E)) 0 0 :=
    ⟨.of_null (fun i => Seam.smul_mem_nulls _ s.residual), .zero, .zero,
     by rw [s.c.mass_seam]; exact hsmall _,
     by rw [s.c.rev_seam,s.c.mass_seam]; exact hsmall _⟩
  rw [show s.T d + (iarch y s.P).val - s.S.val =
       hang d (s.c.times (s.e.v₀+s.L)) +
        Twist.pair x y (s.c.seam (s.q - s.e.E)) by
    rw [map_add,hang.add_new,s.c.seam_sub,T,T₀,coe_Q,iarch_eq,S,Chord.coe_cut,Twist.pair_sub]
    change _ + heft u y (s.c.times s.L) - _ = _
    unfold v₀
    abel]
  refine Transit.residual () da (hsmall _)
    ?_ ?_ ht (mul_nonneg E.ε_nonneg E.w_nonneg) ?_ (fun i hi => False.elim (hi rfl))
  · rw [s.c.rev_seam,s.c.mass_seam,← map_add,← s.v_eq]; rfl
  · have : (3:Ctrl u ℝ) * s.c.unit = s.c.times 3 := rfl
    exact (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hε (by norm_num)).trans this.le)).trans
      ((map_add _ _ _).symm.trans_le (s.c.times.monotone' s.v_price))

  · rw [s.c.mass_seam, sub_zero]
    exact (s.c.times.monotone' s.x_residual).trans ((map_add ..).trans_le (add_le_add hr le_rfl))

lemma transit_X {v : α → ℝ} {d : Tw u Unit} (hc : Lin v s.c)
    (hd : Temper v d.width) (hr : s.height + s.long'.val ≤ d.width ())
    (E : Edge u) (hε : E.ε ≤ s.c.unit) {t : Span u} (ht : t ≤ s.long') :
    Transit v E (s.T d + (iarch y s.P).val - s.S.val - (iarch x t).val)
      (fun _ => s.toll) s.toll s.retHeight := by
  rw [show s.T d + (iarch y s.P).val - s.S.val - (iarch x t).val =
    s.T (d - heft u () t.val) + (iarch y s.P).val - s.S.val by
    rw [T,T,T₀,T₀,hang.sub_old,extend_heft,iarch_eq x, val_archMark]; abel]
  exact s.transit hc
    (by rw [Twist.width_sub]; exact hd.sub (temper_heft
      ((show Small v s.long'.val from (ExpLin.const _ _).mul hc.exp).le t.property ht) ()))
    (by simpa using le_sub_iff_add_le.mpr ((add_le_add le_rfl (show t.val ≤ _ from ht)).trans hr)) E hε

end Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response
