module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Dock
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Two corners of the room, and the larger grid before quotient

These are the contexts of bounded lengths. We record their formulas.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join.Dock

noncomputable section
open Script Twist
open scoped Ac

/-- Output context. -/
abbrev Form (P J μ : Type) := (P × J) × Band μ

/-- Restrict output to pins. -/
abbrev Rim (J μ : Type) := (Pin × J) × Band μ

section Maps

variable {P J μ : Type} {A : Anch}

section
variable (k : Beacon P A) (n : k.I)

/-- Output embedded (before quotient). -/
@[instance_reducible] def bow (p : Form P J μ) : (P × J) × Context A μ :=
  (p.1, Base.full (k.coin n, p.2))

/-- Output at the rim, in the room. -/
@[instance_reducible] def left (p : Rim J μ) : Cell J μ :=
  (p.1, (k.coin n, p.2))

/-- Opposite corner. -/
@[instance_reducible] def right (p : Rim J μ) : Cell J μ :=
  ((k.coin n, p.1.2), (p.1.1, p.2))

/-- Cell for comparing their ranges. -/
@[instance_reducible] def center (p : Rim J μ) : Cell J μ :=
  ((k.coin n ⊔ p.1.1, p.1.2), (k.coin n ⊔ p.1.1, p.2))

variable [Lattice J]

theorem left_le (p : Rim J μ) : left k n p ≤ center k n p :=
  ⟨⟨le_sup_right, le_rfl⟩, ⟨le_sup_left, le_rfl⟩⟩

theorem right_le (p : Rim J μ) : right k n p ≤ center k n p :=
  ⟨⟨le_sup_left, le_rfl⟩, ⟨le_sup_right, le_rfl⟩⟩

theorem mono_left : Monotone (left (J := J) (μ := μ) k n) :=
  fun _ _ h => ⟨h.1, ⟨le_rfl, h.2⟩⟩

theorem mono_bow [Lattice P] : Monotone (bow (J := J) (μ := μ) k n) :=
  fun _ _ h => ⟨h.1, Base.full_mono ⟨le_rfl, h.2⟩⟩

theorem bow_inf [Lattice P] (p q : Form P J μ) :
    bow k n (p ⊓ q) = bow k n p ⊓ bow k n q :=
  Prod.ext rfl (Prod.ext (Prod.ext ((inf_idem _).symm) ((inf_idem _).symm)) rfl)

end

variable [AddCommGroup P] [Lattice P] [AddCommGroup J] (b : Piers P)

@[instance_reducible] def edge : Rim J μ →+ Form P J μ :=
  (atPin b).prodMap (AddMonoidHom.id _)

theorem mono_edge [Lattice J] : Monotone (edge (J := J) (μ := μ) b) :=
  fun _ _ h => ⟨mono_atPin b h.1, h.2⟩

theorem amb_left (k : Beacon P A) (n : k.I) (p : Rim J μ) :
    amb b (left k n p) = bow k n (edge b p) :=
  rfl

/-- Marker shift on rim. -/
def dye (s : Base μ) : Rim J μ :=
  ((s.1, 0), s.2)

end Maps

variable {P J μ : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup J] [Lattice J] [IsOrderedAddMonoid J]
  {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  {A : Anch} {b : Piers P} {k : Beacon P A}
  (d : Dock C b k J μ)
  (n : k.I)

/-- Finite-stage output before quotient. -/
@[instance_reducible] def bowGrid : Grid C (Form P J μ) :=
  (d.board n).reindex _ (mono_bow k n)


theorem meet_bowGrid : (d.bowGrid n).Meet :=
  (d.meet_board n).reindex _ _ (bow_inf k n)

theorem len_board (p) :
    len C ((d.board n).obj p) = len C (d.W.obj p.1) * len C ((d.M n).obj p.2) :=
  cross_len _ _ _

theorem len_pin (p : Pin × J) :
    len C (d.W.obj (atPin b p)) = max (Pin.width p.1) 0 * d.wt p.2 := by
  rw [lenW]
  change b.size (b.pin p.1) * d.wt p.2 = _
  rw [Piers.size, b.mass_pin]

theorem len_full (p : Base μ) :
    len C ((d.M n).obj p.full) =
      (k.δ n)⁻¹ * (max (Pin.width p.1) 0 * bandVol p.2) := by
  rw [(d.rect n).length]
  simp [vol, wWidth, Base.full, Base.attach, A.width_top]

theorem len_cell (p : Cell J μ) :
    len C ((d.board n).obj (amb b p)) =
      max (Pin.width p.1.1) 0 * d.wt p.1.2 *
        ((k.δ n)⁻¹ * (max (Pin.width p.2.1) 0 * bandVol p.2.2)) :=
  (d.len_board n _).trans (congrArg₂ _ (d.len_pin _) (d.len_full n _))

theorem len_coin (I : Band μ) :
    len C ((d.M n).obj (Base.full (k.coin n, I))) = bandVol I := by
  rw [len_full]
  change _ * (max (k.δ n) _ * bandVol I) = _
  rw [max_eq_left (d.valid.pos n).le, inv_mul_cancel_left₀ (d.valid.pos n).ne']


theorem len_bowGrid (p) :
    len C ((d.bowGrid n).obj p) = len C (d.W.obj p.1) * bandVol p.2 :=
  (d.len_board n (bow k n p)).trans (congrArg₂ _ rfl (d.len_coin n p.2))

def weight (p : Rim J μ) := d.wt p.1.2 * bandVol p.2

def amount (p : Rim J μ) := max (Pin.width p.1.1) 0 * d.weight p

theorem len_left (p : Rim J μ) :
    len C ((d.board n).obj (amb b (left k n p))) = d.amount p :=
  (d.len_bowGrid n (edge b p)).trans <| (congrArg₂ _ (d.len_pin p.1) rfl).trans (mul_assoc ..)

theorem len_right (p : Rim J μ) :
    len C ((d.board n).obj (amb b (right k n p))) = d.amount p := by
  rw [len_cell]
  change max (k.δ n) _ * d.wt p.1.2 *
    (_ * (max (Pin.width p.1.1) _ * bandVol p.2)) = _
  rw [max_eq_left (d.valid.pos n).le, mul_mul_mul_comm,
    mul_inv_cancel₀ (d.valid.pos n).ne', one_mul]
  exact mul_left_comm ..

/-! ### Detection -/

open Filter

theorem board_inlet {p q} (h : p ≤ q) :
    (d.board n).inlet h =
      (d.W.inlet h.1).tensor ((d.M n).inlet h.2) :=
  cross_range _ _ h

theorem len_cut_zero (p : Pin × J) (x) (h : Pin.width p.1 ≤ b.mass x) :
    len C (d.W.obj (cut b p x)) = 0 := by
  rw [lenW]
  change b.size (b.pin p.1-x) * _ = _
  rw [Piers.size, map_sub, b.mass_pin, max_eq_right (sub_nonpos.mpr h), zero_mul]

theorem len_attach_zero (p : Base μ) (a : A) (h : A.width a ≤ -Pin.width p.1) :
    len C ((d.M n).obj (p.attach a)) = 0 := by
  rw [(d.rect n).length]
  change _ * (max (Pin.width p.1 + A.width a) 0 * _) = _
  rw [max_eq_right (show Pin.width p.1 + A.width a ≤ 0 by linarith), zero_mul, mul_zero]


theorem mask_left (p : Rim J μ) :
    ∀ᶠ n in k.u.f, (d.mask n).N (left k n p) = ⊥ := by
  filter_upwards [d.valid.tail_many (Pin.width p.1.1)] with n hn
  obtain ⟨ne, mass⟩ := hn
  let q := left k n p
  refine (d.meet_board n).inlet_test ne (fun i => (OrderDual.toDual i.1))
    (fun x => (cut b q.1 (OrderDual.ofDual x), q.2.full)) ?_ ?_ ?_
  · exact fun x y => Prod.ext (Prod.ext (sub_sup _ _ _) ((inf_idem _).symm)) (inf_idem _).symm
  · intro a ha
    let i : k.Hook n := ⟨a, (k.mem_hooks).mpr (.inr ha)⟩
    have zero : d.inletM n q.2 i = ⊥ :=
      (d.M n).inlet_bot _ (d.len_attach_zero n _ _ (d.valid.tail_large n a ha))
    refine ⟨⟨d.cut_le n q.1 i, le_refl q.2.full⟩, (d.mask_le n q i).trans ?_⟩
    rw [slot, zero, bar, Sb.tensor_bot, sup_bot_eq, board_inlet]
    change _ ≤ Sb.tensor _ ((d.M n).inlet (le_refl q.2.full))
    rw [Grid.inlet_self]
    exact le_rfl
  · rw [len_board]
    have hx := d.len_cut_zero q.1 _ mass
    exact mul_eq_zero_of_left hx _


theorem mask_right (p : Rim J μ) :
    ∀ᶠ n in k.u.f, (d.mask n).N (right k n p) = ⊥ := by
  filter_upwards [d.valid.head_many (Pin.width p.1.1)] with n hn
  obtain ⟨ne, mass⟩ := hn
  let q := right k n p
  refine (d.meet_board n).inlet_test ne Prod.snd
    (fun a => (atPin b q.1, q.2.attach a)) ?_ ?_ ?_
  · exact fun _ _ => Prod.ext (inf_idem _).symm
      (Prod.ext (Prod.ext (inf_idem _).symm rfl) (inf_idem _).symm)
  · intro a ha
    let i : k.Hook n := ⟨a, (k.mem_hooks).mpr (.inl ha)⟩
    have zero : d.inletW n q.1 i = ⊥ :=
      d.W.inlet_bot _ (d.len_cut_zero _ _ (d.valid.head_large n a ha))
    refine ⟨⟨le_rfl, attach_le ..⟩, (d.mask_le n q i).trans ?_⟩
    rw [slot, zero, bar, Sb.bot_tensor, bot_sup_eq, board_inlet]
    change _ ≤ Sb.tensor (d.W.inlet (le_refl _)) _
    rw [Grid.inlet_self]
    exact le_rfl
  · rw [len_board]
    exact mul_eq_zero_of_right _ (d.len_attach_zero n q.2 _ mass)


theorem proj_iso (p) (h : (d.mask n).N p = ⊥) :
    ((d.mask n).proj p).IsIso :=
  Mor.isIso_iff.mpr
    ⟨Mor.monic_iff_ker.mpr ((Sb.ker_proj _).trans h), ((d.mask n).N p).proj_epic⟩

theorem left_iso (p : Rim J μ) :
    ∀ᶠ n in k.u.f, ((d.mask n).proj (left k n p)).IsIso :=
  (d.mask_left p).mono fun n => d.proj_iso n _

theorem room_left (p : Rim J μ) :
    ∀ᶠ n in k.u.f, len C ((d.room n).obj (left k n p)) = d.amount p :=
  (d.left_iso p).mono fun n h => ((len C).isIso h).symm.trans (d.len_left n p)

theorem room_right (p : Rim J μ) :
    ∀ᶠ n in k.u.f, len C ((d.room n).obj (right k n p)) = d.amount p :=
  (d.mask_right p).mono fun n h =>
    ((len C).isIso (d.proj_iso n _ h)).symm.trans (d.len_right n p)

/-!
### Corner swap (estimate)

The cost in the Twin condition is precisely the rank of the join
of the two room corners. Their mutual gap goes to zero.
-/

private theorem project {p q : Cell J μ} (h : p ≤ q) :
    ((d.mask n).proj q).push ((d.board n).inlet (mono_amb b h)) =
      (d.room n).inlet h := by
  unfold Grid.inlet
  have epi : ((d.mask n).proj p).Epic := ((d.mask n).N p).proj_epic
  rw [← Mor.range_seq, ← (d.mask n).natural, Mor.range_seq, epi.range, Mor.push_top]
  rfl

variable (p : Rim J μ)

private def west : Node (k.Hook n) → Sb (d.W.obj (atPin b (center k n p).1)) :=
  tracks (slice d.W p.1.2) (d.valid.pole_le k n p.1.1)

private def east : Node (k.Hook n) → Sb ((d.M n).obj (center k n p).2.full) :=
  tracks (window (d.M n) p.2) (k.shore_le n p.1.1)

private def test :
    Probe (k.Hook n) (Sb ((d.board n).obj (amb b (center k n p)))) :=
  toProbe (d.west n p) (d.east n p)

private theorem veil :
    (d.test n p).veil = (d.mask n).N (center k n p) := by
  have w : d.west n p .root = ⊤ := d.W.inlet_self
  have e : d.east n p .root = ⊤ := (d.M n).inlet_self
  have sl : (d.test n p).slot = d.slot n (center k n p) := by
    funext i
    unfold Probe.slot test toProbe
    rw [w, e]
    rfl
  rw [Probe.veil, sl]
  unfold test toProbe
  rw [w, e, Sb.top_tensor_top, top_inf_eq]
  rfl

private theorem corners :
    (d.test n p).corners =
      (d.board n).inlet (mono_amb b (right_le k n p)) ⊔
      (d.board n).inlet (mono_amb b (left_le k n p)) := by
  rw [board_inlet, board_inlet]
  rfl

private theorem bill :
    rk ((d.room n).inlet (left_le k n p) ⊔ (d.room n).inlet (right_le k n p)) =
      (d.test n p).cost := by
  rw [sup_comm, ← project, ← project, ← Mor.push_sup, ← corners, Probe.cost, veil,
    Sb.gap_eq_rk, Length.rk_incl_seq]
  rfl

private theorem priced (pos : 0 < Pin.width p.1.1) :
    rk ((d.room n).inlet (left_le k n p) ⊔ (d.room n).inlet (right_le k n p)) ≤
      k.fee n p.1.1 / k.δ n * d.weight p := by
  rw [bill]
  refine (d.twin n p.1.2 p.2 n p.1.1 pos (d.valid.pole_le k n p.1.1)).trans_eq ?_
  change _ * (len C (d.W.obj (atPin b (Pin.H, p.1.2))) *
    len C ((d.M n).obj (Base.full (Pin.H, p.2)))) = _
  rw [len_pin, len_full, weight]
  dsimp only
  rw [Pin.width_H, max_eq_left zero_le_one]
  ring

private theorem left_amt :
    ∀ᶠ n in k.u.f, rk ((d.room n).inlet (left_le k n p)) = d.amount p :=
  (d.room_left p).mono fun n h => ((d.room n).sb_range_inc _).trans h

private theorem right_amt :
    ∀ᶠ n in k.u.f, rk ((d.room n).inlet (right_le k n p)) = d.amount p :=
  (d.room_right p).mono fun n h => ((d.room n).sb_range_inc _).trans h

private theorem sum_amt :
    Tendsto (fun n => rk ((d.room n).inlet (left_le k n p) ⊔
      (d.room n).inlet (right_le k n p))) k.u.f (nhds (d.amount p)) := by
  rcases lt_or_ge 0 (Pin.width p.1.1) with h|h
  · have t := (d.valid.tendsto_fee _ h).mul_const (d.weight p)
    have e : d.amount p = Pin.width p.1.1 * d.weight p := by
      rw [amount, max_eq_left h.le]
    rw [← e] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
      ((d.left_amt p).mono fun n e => e.symm.trans_le (rk_mono le_sup_left))
      (.of_forall fun n => d.priced n p h)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [d.left_amt p, d.right_amt p] with n i j
    have e : (d.room n).inlet (left_le k n p) = ⊥ :=
      (len_faithful C).sb_eq_zero.mp (i.trans (by rw [amount, max_eq_right h, zero_mul]))
    rw [e, bot_sup_eq, j]

theorem gap_lr :
    Tendsto (fun n => gap
      ((d.room n).inlet (left_le k n p)) ((d.room n).inlet (right_le k n p)))
      k.u.f (nhds 0) := by
  have t := (d.sum_amt p).sub_const (d.amount p)
  rw [sub_self] at t
  exact t.congr' ((d.right_amt p).mono fun n h => by dsimp only; rw [gap_eq, h])

theorem gap_rl :
    Tendsto (fun n => gap
      ((d.room n).inlet (right_le k n p)) ((d.room n).inlet (left_le k n p)))
      k.u.f (nhds 0) := by
  have t := (d.sum_amt p).sub_const (d.amount p)
  rw [sub_self] at t
  exact t.congr' ((d.left_amt p).mono fun n h => by dsimp only; rw [gap_eq, h, sup_comm])

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join.Dock
