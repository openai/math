module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Lifting
import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Lift
import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Flags

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum.Lifting
open Sheet Ob Cut Arr Coh OAI.NumberTheory.HeckeWeil.AR

/-- One test, generic picture.
`f` = evaluation, `j` = insertion of last block.
Source `A` slot, `B` tape, `C` last tape.
`X` old survivors, `H` early, `X'` new survivors, `Z` image plus early,
`L` last freedom, `Y` lifted cut. -/
structure Span {W : Coh} (A B C : W.C.Ob) (f j : W.C.Back.Arr)
    (X H X' Z L Y : W.G.Back.Cut) : Prop where
  x : W.Regular A X
  h : W.Free B H
  c : W.Neutral C
  hf : f :ₒ A.back ⟶ B.back
  hj : j :ₒ C.back ⟶ B.back
  x'_eq : X ⊓ (W.Harr f).comap H = X'
  z_eq : H ⊔ (W.Harr f).map X = Z
  l_eq : (W.Harr j).comap H = L
  y_eq : (W.Harr j).comap Z = Y
  last : Z ≤ H ⊔ (W.Harr j).im

namespace Span

variable {W : Coh} [BackAPI]
variable {A B C : W.C.Ob} {f j : W.C.Back.Arr} {X H X' Z L Y : W.G.Back.Cut}
variable (s : Span A B C f j X H X' Z L Y)
include s

theorem z : W.Regular B Z := s.z_eq ▸
  s.h.toRegular.sup (s.x.map s.h.bundle s.hf)

theorem l : W.Free C L := s.l_eq ▸ s.h.comap s.c s.hj

theorem y : W.Regular C Y := s.y_eq ▸ s.z.comap s.c.bundle s.hj

attribute [local wt_fwd] x h c hf hj

theorem len_Z : len Z - len H = len X - len X' := by
  rwₒ [← s.z_eq, ← s.x'_eq, sup_comm, ← gap_eq_sup, Arr.gap_map]
  rfl

theorem len_Y : len Y - len L = len X - len X' := by
  have hz : H ≤ Z := s.z_eq ▸ le_sup_left
  rw [← s.len_Z, ← s.y_eq, ← s.l_eq, ← gap_of_ge ((W.Harr j).comap_mono hz),
    ← Arr.gap_map _ (comap_le_full ..), map_comap, gap_eq_sup, sup_comm,
    ← sup_inf_assoc_of_le _ hz, inf_eq_right.mpr s.last]

theorem cost : W.cost C Y ≤ W.cost B Z := by
  have c := s.c.free_full
  have n := c.toRegular.map_submod s.z s.hj
  rwₒ [s.y_eq, inf_eq_right.mpr s.y.le, c.cost, zero_add] at n
  exact le_trans (le_add_of_nonneg_right ((s.z.sup (c.toRegular.map s.h.bundle s.hj)).cost_nonneg
    s.h.neutral)) n

variable [W.Strict] [BackLocal] {v : W.Place} (n : v.Normal)
variable {T d : ℝ} {G : W.C.Back.Cut}
include n

/-- The part of the last block reached through the gate has to be long:
specialized `Y` modulo it injects into specialized `Z` modulo gate image
plus early. This direction needs only inclusions under specialization. -/
theorem through (hd : 0 ≤ d) (g : G ≤ v.bar d A X) :
    W.bmass.gap ((v.bredArr d f).map G) (v.bar d B H) ≤
      W.bmass (v.bar d C Y ⊓ (v.bredArr d j).comap
        ((v.bredArr d f).map G ⊔ v.bar d B H)) - d * len L := by
  have z := s.z
  have y := s.y
  have m : (v.bredArr d f).map G ⊔ v.bar d B H ≤ v.bar d B Z :=
    sup_le ((map_mono _ g).trans (n.map_bar hd (by wt) (by wt) s.hf (s.z_eq ▸ le_sup_right)))
      (n.bar_mono hd (by wt) (s.z_eq ▸ le_sup_left))
  have p : (v.bredArr d j).map (v.bar d C Y) ≤ v.bar d B Z := by
    apply n.map_bar hd (by wt) (by wt) s.hj
    rw [← s.y_eq, map_comap]; exact inf_le_right
  have e := (v.strict_bred hd B).gap_mono_left (by wt) p ((v.bredArr d f).map G ⊔ v.bar d B H)
  rwₒ [W.bmass.gap_map, W.bmass.gap_of_ge m, Charge.gap, n.bmass_bar hd, n.bmass_bar hd] at e
  rwₒ [W.bmass.gap_eq_sup, n.bmass_bar hd]
  have l := (s.len_Z.trans s.len_Y.symm)
  linear_combination e + d*l

/-- Charge through a span. The image of the gate is required to go to early
on the suffix and, back on the lifted side, land inside `P` on the prefix. -/
theorem charge (hT : 0 ≤ T) (ht : T ≤ d) (g : G ≤ v.bar d A X)
    (tail : (v.bredArr d f).map G ≤ v.tailPre T d B (v.bar (d-T) B H))
    {P : W.C.Back.Cut}
    (prefixOK : ∀ U ≤ v.bar d C Y,
      U ≤ (v.bredArr d j).comap ((v.bredArr d f).map G ⊔ v.bar d B H) →
      v.frontPart T d C U ≤ P) :
    W.cost C Y + W.bmass.gap (v.bar T C Y) P ≤
      W.cost A X - W.cost A X' -
      W.bmass.gap G (v.bar d A X') + T * (len X - len X') := by
  have hd := hT.trans ht
  have hr := sub_nonneg.mpr ht
  have l := s.l
  have y := s.y
  let U := v.bar d C Y ⊓ (v.bredArr d j).comap ((v.bredArr d f).map G ⊔ v.bar d B H)
  have u : U ≤ v.bar d C Y := inf_le_left
  have p : v.frontPart T d C U ≤ v.bar T C Y ⊓ P := by
    apply le_inf _ (prefixOK U u inf_le_right)
    rwₒ [← n.frontPart_bar hT ht]
    exact v.frontPart_mono _ _ _ u
  have q : v.tailPart T d C U ≤ v.bar (d-T) C L := by
    rwₒ [v.tailPart_le_iff hT ht, ← s.l_eq, s.h.bar_comap s.c s.hj v hr,
      v.tailPre_comap hT ht s.hj]
    refine inf_le_right.trans (comap_mono _ (sup_le tail ?_))
    rwₒ [← v.tailPart_le_iff hT ht, n.tailPart_bar hT ht]
  have b := add_le_add ((v.strict_bred hT C).mono_le (by wt) p)
    ((v.strict_bred hr C).mono_le (by wt) q)
  rwₒ [v.bmass_split hT ht, n.bmass_bar hr] at b
  have a := s.x.charge s.h.toRegular s.hf v hd g
  rw [s.x'_eq, s.h.cost, s.z_eq] at a
  rwₒ [Charge.gap, n.bmass_bar hT, ← s.len_Y]
  linear_combination a + s.through n hd g + b + s.cost

end Span

/-!
## Generic schedule

Test at widths spaced by Δ. At each width survivors are defined by
evaluation into the early cut. Identify the slot across widths via q.
-/

structure Plan {W : Coh} (_D : Drum W) (_B : Box) (_Δ : ℝ) where
  V : Strip W
  H : Strip W

namespace Plan
variable {W : Coh} {D : Drum W} {B : Box} {Δ : ℝ}
variable (P : Plan D B Δ)

structure Valid [W.Here] : Prop where
  h : D.Good
  pos : 0 < Δ
  v : D.Stable B P.V
  free {w} : 0 ≤ w → W.Free (D.T w) (P.H w)
  tree : D.tape.Tree P.H

/-- Survivors, considered on the slot across all widths. -/
def X (u : ℝ) : Strip W :=
  D.tie B u (P.V u ⊓ (D.ev B u).comap (P.H u))

/-- In a step from width u to width w=u+Δ, the old survivors' image
plus early cut. -/
def Z (u w : ℝ) := P.H w ⊔ (D.ev B w).map (P.X u w)

def L (w : ℝ) := D.tape.last Δ w (P.H w)

def Y (u w : ℝ) := D.tape.last Δ w (P.Z u w)

namespace Valid
variable {P} [W.Here] [BackAPI] (p : P.Valid)
include p
variable {u w : ℝ}

omit [BackAPI] in
theorem nn : 0 ≤ Δ := p.pos.le

attribute [local wt_fwd] h v free nn

theorem pin (hu : 0 ≤ u) : D.Pinned B (P.X u) := by
  apply p.h.pinned_tie
  wt

theorem x_eq (u) : P.X u u = P.V u ⊓ (D.ev B u).comap (P.H u) :=
  p.h.tie_eq (by wt)

theorem x_le (hu : 0 ≤ u) : P.X u ≤ P.V :=
  (p.pin hu).le_of_le p.h p.v.toPinned ((p.x_eq u).le.trans inf_le_left)

/-- Formula for earlier survivors at a wider width. -/
theorem x_wide (hu : 0 ≤ u) (hw : u ≤ w) :
    P.X u w = P.V w ⊓ (D.ev B w).comap ((D.tape.pre w u).comap (P.H u)) := by
  rwₒ [← (p.pin hu).comap_q p.h hw, p.x_eq, comap_inf, p.v.comap_q p.h hw,
    ← comap_comp, ← p.h.pre_ev, comap_comp]

theorem x_step (hu : 0 ≤ u) (hw : u ≤ w) :
    P.X u w ⊓ (D.ev B w).comap (P.H w) = P.X w w := by
  rw [p.x_wide hu hw, p.x_eq w, inf_assoc, ← comap_inf]
  have l : P.H w ≤ (D.tape.pre w u).comap (P.H u) :=
    (map_le_iff_le_comap (by wt)).mp (p.tree.pre_le hu hw)
  rw [inf_eq_right.mpr l]

theorem x_zero : P.X 0 = P.V := by
  refine (p.pin le_rfl).eq_of_eq p.h p.v.toPinned ((p.x_eq 0).trans (inf_eq_left.mpr ?_))
  apply (map_le_iff_le_comap (by wt)).mp
  rw [p.tree.zero p.h.calibrated, ← p.h.calibrated.zero]
  wt

/-- The generic span for one scheduled test. -/
theorem span (hu : 0 ≤ u) (e : u+Δ=w) :
    Span (D.S B w) (D.T w) (D.T Δ) (D.bev B w) (D.btape.put Δ w)
      (P.X u w) (P.H w) (P.X w w) (P.Z u w) (P.L w) (P.Y u w) := by
  have hw : u ≤ w := e ▸ le_add_of_nonneg_right p.nn
  have hd : Δ ≤ w := e ▸ le_add_of_nonneg_left hu
  refine ⟨(p.pin hu).regular w, p.free (hu.trans hw), by wt, by wt, by wt,
    p.x_step hu hw, rfl, ?_, ?_, ?_⟩
  · rw [p.h.Harr_put p.nn hd]; rfl
  · rw [p.h.Harr_put p.nn hd]; rfl
  refine sup_le le_sup_left ?_
  rw [p.x_wide hu hw, map_inf_comap, p.h.Harr_put p.nn hd, p.h.tape.put_im p.nn hd,
    show w - Δ = u by rw [← e, add_sub_cancel_right]]
  refine inf_le_right.trans ?_
  rw [← p.tree.pre_eq hu hw, comap_map, sup_comm]
  exact sup_le_sup inf_le_left le_rfl

theorem len_L (hu : 0 ≤ u) (e : u+Δ=w) :
    len (P.L w) = len (P.H w) - len (P.H u) := by
  subst w
  rw [L, p.tree.len_last p.h.tape p.nn (le_add_of_nonneg_left hu), add_sub_cancel_right]

end Valid

theorem y_le (u w) :
    P.Y u w ≤ D.tape.last Δ w (P.H w ⊔ D.ink B w) :=
  comap_mono _ (sup_le_sup le_rfl (map_le_im ..))

/--
Charge certificate for a target flag on last tape. Tests spaced by Δ,
endpoint w−2Δ. The potential evolves with the survivors; its decreases
represent the part of the schedule cost not available for buying lifts.
-/
structure Award [W.Here] (T : ℝ) (g : Strip W) (r : Strip W → ℝ) : Prop where
  bot : r ⊥ = 0
  charge {u w} (hu : 0 ≤ u) (e : u+Δ=w) {s} (hs : s ≤ w-2*Δ) :
    W.cost (D.T Δ) (P.Y u w) + W.bmass.gap
      (D.v.bar T (D.T Δ) (P.Y u w)) (D.v.bar T (D.T Δ) (g s)) ≤
    D.cost B (P.X u) w - D.cost B (P.X w) w - (r (P.X u) - r (P.X w))

end Plan

attribute [local wt_fwd] Plan.Valid.h Plan.Valid.v Plan.Valid.free Plan.Valid.nn

/-!
## Price by scheduling

Use `pay` (tail-adjusted integration) to book the schedule directly.
Split distance as twice outward gap plus a difference of masses; the
difference term for a lift reflects last-block entropy and the slot
survivor rank drop. Shift scores so we use integration windows
`(u,u+Δ]` for each step; these score shifts account for error terms.
-/

section
open Filter

theorem account {α β : Type*} [PartialOrder α] [OrderBot α] [PartialOrder β] [OrderBot β]
    {A : α} {B : β} {f : ℝ → α} {g : ℝ → β} (hf : Ladder A f) (hg : Ladder B g)
    (k : α → ℝ) (l : β → ℝ) (hk : k ⊥ = 0) (hl : l ⊥ = 0)
    (a b : ℝ) (ha : f (-a) = A) (hb : g (-b) = B)
    {Δ : ℝ} (hd : 0 < Δ) (E : ℝ → ℝ) (endval : ℝ)
    (tail : ∀ᶠ n : ℕ in atTop, E (n * Δ) = endval)
    (step : ∀ (n : ℕ) (u w t : ℝ), (n : ℝ)*Δ=u → u+Δ=w → t ≤ w →
      k (f (t-a)) - l (g (t-b)) ≤ E u - E w) :
    pay (fun t => k (f t)) + a * k A - (pay (fun t => l (g t)) + b * l B) ≤
      Δ * (E 0 - endval) := by
  let F (t : ℝ) := k (bump f a t) - l (bump g b t)
  have s := hf.bump_ok a
  have p := hg.bump_ok b
  have sa : bump f a 0 = A := by simpa [bump]
  have pb : bump g b 0 = B := by simpa [bump]
  have z : Stepped F := (s.step.map k).sub (p.step.map l)
  have top : Tendsto (fun n : ℕ => (n:ℝ) * Δ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  obtain ⟨n,he,h1,h2⟩ := (tail.and (top.eventually (s.eventually_ceil.and p.eventually_ceil))).exists
  have i1 := hf.pay_bump k a
  have i2 := hg.pay_bump l b
  rw [hk, sub_zero] at i1
  rw [hl, sub_zero] at i2
  rw [← i1, ← i2, s.pay_formula sa h1 k, p.pay_formula pb h2 l, zero_mul, zero_mul, hk, hl,
    mul_zero, sub_zero, sub_zero, zero_add, zero_add,
    ← intervalIntegral.integral_sub (s.step.map k).ii (p.step.map l).ii, ← he]
  change (∫ t in (0:ℝ)..n*Δ, F t) ≤ _
  clear he h1 h2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    let u : ℝ := n * Δ
    have h : (∫ t in u..u+Δ, F t) ≤ ∫ _ in u..u+Δ, E u - E (u+Δ) :=
      intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd.le) z.ii intervalIntegrable_const
        (fun t ht => step n u (u+Δ) t rfl rfl ht.2)
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := u) z.ii z.ii]
    exact (add_le_add ih h).trans_eq (by unfold u; ring)

/-- Unnormalized lift price after subtracting off target mass. -/
def net {W : Coh} (v : W.Place) (T : ℝ) (C : W.C.Ob) (Y : W.G.Back.Cut) :=
  (T * W.r C) * v.liftPrice T C (v.bar T C Y) - T * len Y

section
variable {W : Coh} [W.Strict] [BackLocal] [BackAPI] {v : W.Place} {T : ℝ}
variable {C : W.C.Ob} (r : v.Rate T C)
include r

theorem net_bot : net v T C ⊥ = 0 := by
  rw [net, r.liftPrice_free r.register.neutral.free_bot]
  simp

theorem net_full : net v T C (W.H C).full = -(T * W.r C) := by
  rw [net, r.liftPrice_free r.register.neutral.free_full]
  simp

theorem net_le {X Y : W.G.Back.Cut} (x : W.Regular C X) (y : W.BHost C Y) :
    net v T C Y ≤ 2 * (W.cost C X + W.bmass.gap (v.bar T C X) (v.bar T C Y)) - T * len X := by
  have h := r.liftPrice_le_bill (v.bar_le T C Y) x
  rw [Place.liftBill, fee, ← add_div, le_div_iff₀ r.den_pos, Charge.d1, Charge.gap, Charge.gap,
    inf_comm (v.bar T C Y), r.normal.bmass_bar r.tnonneg y] at h
  rw [net, Charge.gap]
  linear_combination h - r.normal.bmass_bar r.tnonneg x.toBHost

end

namespace Plan
variable {W : Coh} {D : Drum W} {B : Box} {Δ : ℝ}
variable (P : Plan D B Δ) [W.Here]

/-- The charge and schedule assumptions used to bound lift price. -/
structure Paid (T μ : ℝ) (g : Strip W) (K : ℝ → Strip W)
    (r : Strip W → ℝ) : Prop extends P.Valid where
  t : 0 < T
  total : ∀ᶠ w in atTop, len (P.H w) = D.ρ * μ
  target : Ladder (W.H (D.T Δ)).full g
  floor : g 0 = (W.H (D.T Δ)).full
  slot : Ladder P.V K
  stable : ∀ s, D.Stable B (K s)
  catchX (i : ℕ) : P.X (i * Δ) ≤ K (i * Δ - B.mass)
  award : P.Award T g r

namespace Paid
variable {P} {T μ : ℝ} {g : Strip W} {K : ℝ → Strip W} {r : Strip W → ℝ}
variable (p : P.Paid T μ g K r)
attribute [local wt_fwd] toValid

/-- Book the remaining credit at each width u. -/
def credit (P : Plan D B Δ) (T : ℝ) (r : Strip W → ℝ) (u : ℝ) :=
  2 * (D.cost B (P.X u) u - r (P.X u)) + T * (len (P.H u) - len (P.X u u))

variable [BackAPI]
include p

theorem credit_zero :
    credit P T r 0 = 2 * (D.cost B P.V 0 - r P.V) - T * len (P.V 0) := by
  rw [credit, p.tree.zero p.h.calibrated, p.x_zero, Cut.len_bot]
  ring

theorem credit_tail : ∀ᶠ n : ℕ in atTop, credit P T r (n * Δ) = T * (D.ρ * μ) := by
  have top : Tendsto (fun n : ℕ => (n:ℝ) * Δ) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const p.pos
  filter_upwards [top.eventually p.total,
    (tendsto_atTop_add_const_right _ (-B.mass) top).eventually p.slot.nil] with n hh hnil
  have z : P.X (n * Δ) = ⊥ := bot_unique ((p.catchX n).trans_eq (by simpa [sub_eq_add_neg] using hnil))
  rw [credit, z, hh, p.award.bot]
  simp [cost]

omit [BackAPI] in
theorem tape_rate : D.v.Rate T (D.T Δ) :=
  ⟨normal _, p.t, p.h.neutral _, (p.h.rank_T p.nn).symm ▸ mul_pos p.h.pos p.pos⟩

variable [BackLocal] [DrumAPI]

theorem cost_drop {u w s : ℝ} (hu : 0 ≤ u) (e : u+Δ=w) (l : P.X u ≤ K s) :
    D.cost B (P.X u) w - D.cost B (P.X u) u ≤ Δ * D.rate B (K s) := by
  have hw : u ≤ w := e ▸ le_add_of_nonneg_right p.nn
  refine ((p.pin hu).cost_sub_mono p.h (p.stable s).toPinned l hw).trans_eq ?_
  rw [(p.stable s).cost_affine p.h w u, add_sub_cancel_left, ← e, add_sub_cancel_left]

/-- Compare aligned target and slot scores, pointwise on one schedule window. -/
theorem step (i : ℕ) (u w t : ℝ) (hi : i * Δ = u) (e : u+Δ=w) (ht : t ≤ w) :
    net D.v T (D.T Δ) (g (t-2*Δ)) - 2*Δ * D.rate B (K (t-(B.mass+Δ))) ≤
      credit P T r u - credit P T r w := by
  have hu : 0 ≤ u := hi ▸ mul_nonneg (Nat.cast_nonneg _) p.nn
  have s := p.span hu e
  have l : P.X u ≤ K (t-(B.mass+Δ)) :=
    (show P.X u ≤ K (u-B.mass) from hi ▸ p.catchX i).trans (p.slot.anti (by linarith))
  have y : W.BHost (D.T Δ) (g (t-2*Δ)) := ⟨by wt, p.target.le _⟩
  have len_eq := s.len_Y
  rw [p.len_L hu e, (p.pin hu).len_eq p.h w u] at len_eq
  unfold credit
  linear_combination net_le p.tape_rate s.y y +
    2 * p.award.charge hu e (sub_le_sub_right ht (2*Δ)) +
    2 * p.cost_drop hu e l - T * len_eq

/-- End result of schedule accounting (later divide by `T*Δ`). -/
theorem bound :
    pay (fun t => net D.v T (D.T Δ) (g t)) ≤
      Δ * (2 * (D.cost B P.V B.mass + pay (fun t => D.rate B (K t)) - r P.V +
            Δ * D.rate B P.V) +
          T * (D.ρ * (2*Δ - μ) - len (P.V 0))) := by
  have v : K (-(B.mass+Δ)) = P.V := by
    have l : P.V ≤ K (-B.mass) := by simpa [p.x_zero] using p.catchX 0
    exact p.slot.floor ((p.slot.le _).antisymm l) (by linarith only [p.nn])
  have h := account p.target p.slot (net D.v T (D.T Δ)) (fun U => 2*Δ * D.rate B U)
    (net_bot p.tape_rate) (by simp) (2*Δ) (B.mass+Δ)
    (p.target.floor p.floor (by linarith only [p.nn])) v p.pos _ _ p.credit_tail p.step
  rw [net_full p.tape_rate, p.h.rank_T p.nn, pay_const_mul, p.credit_zero] at h
  rw [p.v.cost_affine p.h B.mass 0]
  linear_combination h

end Paid
end Plan
end

/-!
## Through-charge gates for lifting

The potential for a pinned survivor strip is its specialized overlap
with a fixed basket (the posts flag restricted to V). Charge through
that basket, with T time prepended. On the suffix its image lands in
early; through the whole interval it lands in early plus mask.
-/

section
namespace Plan
variable {W : Coh} {D : Drum W} {B : Box} {Δ : ℝ}
variable (P : Plan D B Δ) [W.Here]

structure Ready (F : ℝ → Thread W) (T e : ℝ) (x y : W.G.Back.NFlag)
    (Q : ℝ → ℝ → W.C.Back.Cut) (J : ℝ → Strip W) : Prop extends P.Valid where
  f : D.Bright F
  base : P.H = D.early F
  t : 0 < T
  he : 0 ≤ e
  low : T ≤ B.lowDepth D.p e
  light : D.Flood F Δ x
  posts : D.Posts B F Δ e x y Q J

def onV (J : ℝ → Strip W) (s : ℝ) : Strip W := P.V ⊓ J s

/-- Potential: overlap with basket. -/
def reserve (J : ℝ → Strip W) (d : ℝ) (U : Strip W) :=
  W.bmass (D.bar D.p d B 0 (U 0) ⊓ D.basket d B (P.onV J) 0)

variable [BackAPI]

variable {P} {F : ℝ → Thread W} {T e : ℝ} {x y : W.G.Back.NFlag}
  {Q : ℝ → ℝ → W.C.Back.Cut} {J : ℝ → Strip W}

theorem Valid.graded (p : P.Valid) (g : D.Graded B (D.full B) J) :
    D.Graded B P.V (P.onV J) where
  toLadder := g.map (P.V ⊓ ·) (fun _ _ l _ => inf_le_inf le_rfl l)
    (inf_eq_left.mpr p.v.le_full) (by simp)
  stable s := p.v.inf p.h (g.stable s)

namespace Ready
variable (p : P.Ready F T e x y Q J)
include p

theorem g : D.Graded B P.V (P.onV J) := p.graded p.posts.toGraded

omit [BackAPI] in
theorem g0 : P.onV J 0 = P.V := by
  rw [onV, p.posts.nn, inf_eq_left.mpr p.v.le_full]

attribute [local wt_fwd] toValid

variable [BackLocal] {d : ℝ} (hd : 0 ≤ d)
include hd

/-- Same overlap at later widths by q deletion. -/
theorem reserve_eq {w : ℝ} (hw : 0 ≤ w) {U : Strip W} (a : D.Pinned B U) :
    P.reserve J d U = W.bmass (D.bar D.p d B w (U w) ⊓ D.basket d B (P.onV J) w) := by
  rwₒ [reserve, ← a.map_q_bar p.h hd hw, ← p.g.basket_q p.h hd hw,
    ← (p.h.iso_q hd B hw).mono.map_inf, W.bmass.map_mono_arr (p.h.iso_q hd B hw).mono]

/-- If G on suffix is contained in basket, then ev(G) on suffix
is contained in early. -/
theorem tail [Reception] (w : ℝ) {G}
    (hg : G ≤ D.v.tailPre T (T+d) (D.S B w) (D.basket d B (P.onV J) w)) :
    (D.v.bredArr (T+d) (D.bev B w)).map G ≤
      D.v.tailPre T (T+d) (D.T w) (D.v.bar (T+d-T) (D.T w) (P.H w)) := by
  have t := p.t.le
  have l : T ≤ T+d := le_add_of_nonneg_right hd
  have hz : G ≤ (D.v.bred (T+d) (D.S B w)).full :=
    (hg.trans (D.v.tailPre_le t l ..))
  rwₒ [map_le_iff_le_comap, ← D.v.tailPre_comap t l (p.h.bev_on ..),
    add_sub_cancel_left, p.base]
  refine hg.trans (D.v.tailPre_mono _ _ _ (Finset.sup_le fun s hs => ?_))
  have s0 := p.g.jump_lower p.g0 hs
  rwₒ [← map_le_iff_le_comap]
  have st := p.f.stable s B
  exact (p.h.arrival_mono hd (st.regular w).le (inf_le_right.trans (p.posts.leFlag s w)) s0 le_rfl).trans
    (p.f.receives p.h B w s0 d hd)

theorem image [DrumAPI] (w : ℝ) {G}
    (hg : G ≤ D.v.refill T d (D.S B w) (P.V w) (D.basket d B (P.onV J) w)) :
    (D.v.bredArr (T+d) (D.bev B w)).map G ≤
      D.v.bar (T+d) (D.T w) (P.H w) ⊔ Q (T+d) w := by
  have z := add_nonneg p.t.le hd
  rwₒ [p.base, map_le_iff_le_comap]
  refine hg.trans (p.g.refill_basket_le p.h p.g0 p.t.le hd (fun s hs => ?_))
  refine (p.h.refill_gate_le p.t.le hd ((p.g.stable s).regular _).le hs p.he p.low).trans ?_
  rwₒ [← map_le_iff_le_comap]
  exact (p.h.arrival_mono z ((p.posts.stable s).regular w).le inf_le_right
    (add_nonneg p.he hs) le_rfl).trans (p.posts.arrival w z hs)

variable {u w s : ℝ}

/-- Transport to the target on the last block, on a general duration d.
The image lies modulo early in the mask, so upon last-insertion pullback
it lies modulo last freedom in the mask. For its part inside specialized Y,
the bonus now gives the claimed level. -/
theorem bonus (hu : 0 ≤ u) (e' : u+Δ=w) (hs : s ≤ w-2*Δ) {U}
    (uy : U ≤ D.v.bar d (D.T Δ) (P.Y u w))
    (um : U ≤ (D.v.bredArr d (D.btape.put Δ w)).comap
      (D.v.bar d (D.T w) (P.H w) ⊔ Q d w)) :
    U ≤ D.v.bar d (D.T Δ) (y.cut s) := by
  let bar := D.v.bar d (D.T Δ)
  have hw : Δ ≤ w := e' ▸ le_add_of_nonneg_left hu
  have j := p.span hu e'
  have put := p.posts.put hd hw
  rw [← p.base] at put
  have masked : U ≤ bar (P.L w) ⊔ Q d Δ := by
    rw [← j.l_eq]; unfold bar
    rw [j.h.bar_comap j.c j.hj D.v hd]
    exact um.trans put
  have l : P.L w ≤ x.cut s := by
    rw [L, p.base]
    exact (p.light.plain hw).trans (x.anti (by linarith only [hs, p.nn]))
  have m : P.Y u w ≤ x.cut (s-B.mass) := by
    apply (P.y_le u w).trans
    rw [p.base]
    exact (p.light.ink B hw).trans (x.anti (sub_le_sub_right hs B.mass))
  have shift : bar (x.cut s) ≤ bar (x.cut (s-B.mass)) :=
    (W.extended D.p).bar_mono hd (p.light.free _).toBHost
      (x.anti (sub_le_self _ B.mass_nonneg))
  apply le_trans _ (p.posts.bonus s hd)
  rw [inf_comm, ← sup_inf_assoc_of_le _ shift]
  exact le_inf
    (masked.trans (sup_le_sup ((W.extended D.p).bar_mono hd (p.light.free _).toBHost l) le_rfl))
    (uy.trans ((W.extended D.p).bar_mono hd (p.light.free _).toBHost m))

variable [DrumAPI] [Reception]

theorem award : P.Award T y.cut (P.reserve J d) where
  bot := by simp [reserve, p.h.bar_bot _ hd]
  charge {u w} hu e' {s} hs := by
    let M := D.basket d B (P.onV J) w
    let G := D.v.refill T d (D.S B w) (P.X u w) M
    have t := p.t.le
    have z := add_nonneg t hd
    have n : D.v.Normal := normal _
    have uw : u ≤ w := e' ▸ le_add_of_nonneg_right p.nn
    have hw := hu.trans uw
    have hg : G ≤ D.v.refill T d (D.S B w) (P.V w) M := inf_le_inf
      (n.bar_mono z (p.v.regular _).toBHost (p.x_le hu w)) le_rfl
    have j := p.span hu e'
    have l : T ≤ T+d := le_add_of_nonneg_right hd
    refine (j.charge n t l (G := G) inf_le_left (p.tail hd w inf_le_right) ?_).trans_eq ?_
    · intro U uy ue
      have um := p.image hd w hg
      rw [← n.frontPart_bar t l (p.posts.stepF.regular s).toBHost]
      apply D.v.frontPart_mono
      exact p.bonus z hu e' hs uy (ue.trans (comap_mono _ (sup_le um le_sup_left)))
    · have l' : P.X w w ≤ P.X u w := j.x'_eq ▸ inf_le_left
      rw [n.gap_refill t hd j.x.toBHost l' (D.basket_le ..),
        p.reserve_eq hd hw (p.pin hu), p.reserve_eq hd hw (p.pin hw)]
      unfold cost bar Drum.v
      abel

omit hd in
theorem exists_award : ∃ r, P.Award T y.cut r ∧ D.bill B J P.V ≤ r P.V := by
  have : ∃ d : ℝ, 0 ≤ d ∧ ∀ s ∈ jumps (P.onV J), B.highDepth D.p s ≤ d := by
    obtain ⟨c,hc⟩ := ((jumps (P.onV J)).finite_toSet.image (B.highDepth D.p)).bddAbove
    exact ⟨max c 0, le_max_right .., fun s hs => (hc ⟨s,hs,rfl⟩).trans (le_max_left ..)⟩
  obtain ⟨d,h,h'⟩ := this
  refine ⟨_, p.award h, ?_⟩
  rw [reserve, inf_eq_right.mpr (p.g.basket_bar p.h h 0)]
  exact p.g.basket_mass p.h p.g0 0 h h'

end Ready
end Plan
end

section
variable {W : Coh} {D : Drum W} {B : Box} {Δ : ℝ}
variable [W.Here] [BackAPI] [BackLocal]

theorem pay_net {v : W.Place} {T : ℝ} {C : W.C.Ob} (r : v.Rate T C)
    {y : W.G.Back.NFlag} (hy : W.StepF C y) :
    pay (fun t => net v T C (y.cut t)) =
      (T * W.r C) * (v.liftPriceF T C y - y.mean) := by
  let k u := v.liftPrice T C (v.bar T C u)
  have h := hy.simple.ladder hy.host
  have i : pay (fun t => k (y.cut t)) = v.liftPriceF T C y :=
    (h.step.map k).pay_integral
      (h.full.mono fun _ hu => hu.symm ▸ r.liftPrice_free r.register.neutral.free_full)
      (h.nil.mono fun _ hu => hu.symm ▸ r.liftPrice_free r.register.neutral.free_bot)
  unfold net
  rw [pay_sub, pay_const_mul, i, pay_const_mul, hy.simple.pay_len hy.host, W.rk_H]
  ring

variable [DrumAPI] [Reception] [FiniteSurvival] [Reel.Entropy]

theorem finish {P : Plan D B Δ} {F : ℝ → Thread W} {T e : ℝ}
    {x y : W.G.Back.NFlag} {Q : ℝ → ℝ → W.C.Back.Cut} {G J : ℝ → Strip W}
    (p : P.Ready F T e x y Q J) (g : D.Lantern B F Δ G) :
    D.ρ * D.v.liftPriceF T (D.T Δ) y ≤
      (2 / T) * (D.cost B P.V B.mass + D.bill B G P.V - D.bill B J P.V + Δ * D.rate B P.V) +
        D.ρ * (y.mean - D.mean F + 2*Δ) - len (P.V 0) := by
  obtain ⟨r,a,l⟩ := p.exists_award
  have paid : P.Paid T (D.mean F) y.cut (P.onV G) r := {
    toValid := p.toValid
    t := p.t
    total := by rw [p.base]; exact p.f.eventually_len p.h
    target := p.posts.stepF.simple.ladder p.posts.stepF.host
    floor := p.posts.bright
    slot := (p.graded g.toGraded).toLadder
    stable := (p.graded g.toGraded).stable
    catchX i := by
      let u : ℝ := i * Δ
      have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) p.nn
      apply le_inf (p.x_le hu)
      apply (p.pin hu).le_of_le p.h (g.stable _).toPinned (w := u)
      rw [p.x_eq, p.base]
      exact inf_le_right.trans (g.catchStep i)
    award := a
  }
  have h := paid.bound
  rw [pay_net paid.tape_rate p.posts.stepF, p.h.rank_T p.nn] at h
  rw [show pay (fun t => D.rate B (P.onV G t)) = D.bill B G P.V from rfl] at h
  have hd := p.pos
  rw [← mul_le_mul_iff_right₀ p.t, mul_sub, mul_add T, ← mul_assoc T (2/T), mul_div_cancel₀ _ p.t.ne',
    ← mul_le_mul_iff_right₀ hd]
  linear_combination h + 2 * Δ * l

public theorem liftBound : LiftBound where
  bound := by
    intro W _ D h B F f T Δ e ht hd he low x y G J Q light g posts V v
    let P : Plan D B Δ := ⟨V, D.early F⟩
    have hp : P.Ready F T e x y Q J :=
      ⟨⟨h, hd, v, fun _ => f.free h _, f.tree h⟩, f, rfl, ht, he, low, light, posts⟩
    have := finish hp g
    exact this
end

end OAI.NumberTheory.BSD.RADCOM.C14.Drum.Lifting
