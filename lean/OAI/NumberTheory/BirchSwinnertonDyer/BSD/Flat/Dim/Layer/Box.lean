module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Algebra
import Mathlib.Tactic.Linarith

/-!
## Assembling one box

The exact radix reductions on parent tags combine into an Easy
surround `X`: closing its short tape calls recovers the validity
predicate. At each of these calls (slot set U), and pooling catalyst
rails, plug in one copy of the short emulator. Aggregate reports,
then hide individual reports.

Here we do all that given `X`, short emulator, and parameter
bounds; see `Box`.
-/

set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
noncomputable section
open BSD.H
open Fintype (card)
@[expose] public section

/-- Associated short parameters. -/
abbrev Config.base (c : Config) (r p : ℕ) : Base :=
  ⟨c.k,c.B,c.n,c.M,r,c.g',p,c.v'⟩

/-- Ingredients for box replication. -/
structure Box (c : Config) where
  r : ℕ
  p : ℕ
  sub : Short (c.base r p)
  U : Type
  [finite : Fintype U]
  [dec : DecidableEq U]
  X : c.Parent × (U → TagTape c.g' p) → ℚ
  easy : Easy (c.B * c.w) X
  surround (p : c.Parent) : ∏ j, (p j).wt = ∑ t, X (p,t) * ∏ i, (t i).wt
  size_eq : card U * c.R' = 256 * c.w
  cat_eq : card U * (c.base r p).cats = c.C₀ * c.w
  k_le : c.k ≤ c.B
  M_le : c.M ≤ c.B
  big : 2^20 ≤ c.B
  n_ge : c.B ≤ c.n
  width : c.g' ≤ c.v'
  width_le : c.v' ≤ p
  width_cap : p ≤ c.B*c.v'
  w_pos : 1 ≤ c.w
  /-- Bit allowance for report fields. -/
  q : ℕ
  q_pos : 1 ≤ q
  q_width : c.n*c.w < 2^q
  q_cost : q*c.B^100 ≤ c.R'

attribute [instance] Box.finite Box.dec

end

namespace Box

variable {c : Config} (s : Box c)

abbrev base := c.base s.r s.p
abbrev Cat := s.U × s.sub.Cat
abbrev Slot := s.U × s.sub.Slot
abbrev Pins := c.Pins s.Cat
abbrev Child := c.Child s.Slot
abbrev Calls := s.U → TagTape c.g' s.p
abbrev Vector := s.U → Report s.sub.limit

/-- Total accuracy volume. -/
def V := card s.U * (2^c.g'*s.p)

/-- Bits for individual reports. -/
def bits := s.q * 7 * card s.U

syntax "box_cost " term:max (" [" term,* "]")? : tactic
macro_rules
| `(tactic| box_cost $s $[[$facts,*]]?) => do
  let ts := facts.map (·.getElems) |>.getD #[]
  `(tactic| trop (unfold := [V,Config.R',bits]) only [
    size_eq $s,k_le $s,M_le $s,big $s,n_ge $s,width $s,width_le $s,
    width_cap $s,w_pos $s,q_pos $s,q_cost $s,$ts,*])

theorem count_pos : 1 ≤ card s.U := by box_cost s

theorem fee : s.bits * (c.k * 2 * c.M) ≤ c.w := by box_cost s

theorem cnt_lim : card s.U * s.sub.limit ≤ c.n*c.w := by
  have h : 256*s.sub.limit ≤ c.n*c.R' := s.sub.limit_le
  refine le_of_mul_le_mul_left ?_ (by decide : 0 < 256)
  calc
    _ = card s.U * (256*s.sub.limit) := by ring
    _ ≤ card s.U * (c.n*c.R') := Nat.mul_le_mul_left _ h
    _ = _ := by rw [mul_left_comm,s.size_eq]; ring

def packed (r : s.Vector) : c.Msg := Report.aggregate s.cnt_lim r

theorem vector_card : card s.Vector ≤ 2^s.bits := by
  have k : s.sub.limit < 2^s.q := calc
    _ ≤ card s.U * s.sub.limit := Nat.le_mul_of_pos_left _ s.count_pos
    _ < _ := s.cnt_lim.trans_lt s.q_width
  rw [Fintype.card_fun,Report.card,bits,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left k _) _

theorem calls_card : card s.Calls ≤ 2^(4*s.V) := by
  rw [Fintype.card_fun,TagTape.card, ← pow_mul]
  have h : c.g' + s.p + s.p ≤ 4*s.p := by
    have := s.width.trans s.width_le
    omega
  refine Nat.pow_le_pow_right (by decide) ?_
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans (by unfold V; exact le_of_eq (by ring))

theorem cat_card : card s.Cat = c.C₀*c.w := by
  rw [Fintype.card_prod,s.sub.cat_card,s.cat_eq]

theorem physical : card s.Slot * c.R' ≤ c.B^100 * c.w := by
  have k : card s.sub.Slot ≤ c.B^80 := s.sub.physical
  rw [Fintype.card_prod]; box_cost s [k]

theorem X_bound (a) : Tame (c.B*c.w) (s.X a) := by
  obtain ⟨z,h⟩ := s.easy.integral a
  exact Tame.integral ⟨z,h.symm⟩ (by rw [PowBd,zpow_natCast]; exact s.easy.abs_le a)

/-- Pins for one subdevice. -/
def input (p : s.Pins) (t : s.Calls) (i : s.U) : s.base.Pins s.sub.Cat :=
  (t i, fun j b k ↦ p.2 j b (i,k))

def child (y : s.Child) (i : s.U) := fun j ↦ y (i,j)

/-- Open. -/
def piece (p : s.Pins) (v : s.Vector) (y : s.Child) (t : s.Calls) :=
  s.X (p.1,t) * ∏ i, s.sub.core (s.input p t i, v i, s.child y i)

def core (x : s.Pins × c.Msg × s.Child) :=
  Report.push s.packed (fun v ↦ ∑ t, s.piece x.1 v x.2.2 t) x.2.1

/-- Closed. -/
def plug (p : s.Pins) (v : s.Vector) (t : s.Calls) :=
  s.X (p.1,t) * ∏ i, s.sub.closed (v i) (s.input p t i)

def closed (r : c.Msg) (p : s.Pins) :=
  Report.push s.packed (fun v ↦ ∑ t, s.plug p v t) r

theorem enabled_piece (p v y t) (h : s.piece p v y t ≠ 0) :
    FlagTape.enabled y = (s.packed v).enabled := by
  rw [FlagTape.enabled,Fintype.sum_prod_type,packed,Report.aggregate_enabled]
  have nz := right_ne_zero_of_mul h
  exact Finset.sum_congr rfl fun i hi ↦ s.sub.enabled _ _ _
    (fun z ↦ nz (Finset.prod_eq_zero hi z))

theorem enabled (p r y) (h : s.core (p,r,y) ≠ 0) :
    FlagTape.enabled y = r.enabled := by
  simp only [core,Report.push] at h
  obtain ⟨v,_,k⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at k
  · subst r
    obtain ⟨t,_,u⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
    exact s.enabled_piece p v y t u
  · contradiction

theorem plug_eq (p v t) :
    s.plug p v t = ∑ y, s.piece p v y t * ∏ i, (y i).wt := by
  simp_rw [plug,piece, s.sub.closed_eq,Fintype.prod_sum,Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.curry _ _ _) _ _ (fun y ↦ ?_)
  rw [mul_assoc, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  rfl

theorem closed_eq (r p) :
    s.closed r p = ∑ y, s.core (p,r,y) * ∏ i, (y i).wt := by
  simp only [closed,core,Report.push,Finset.sum_mul]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases e : s.packed v = r
  · simp only [e,ite_true,s.plug_eq,Finset.sum_mul]
    rw [Finset.sum_comm]
  · simp [e]

theorem piece_mag (p v y t) :
    PowBd ((c.B*c.w + card s.U*(c.B^80*c.R') : ℕ) : ℤ) (s.piece p v y t) := by
  unfold piece
  refine ((s.X_bound _).1.mul (PowBd.prod (fun _ ↦ s.sub.mag _))).mono ?_
  change ↑(c.B*c.w) + (∑ _ : s.U, ((c.B^80*c.R' : ℕ) : ℤ)) ≤ _
  simp

theorem mag (x) : PowBd ((c.B^100*c.w : ℕ) : ℤ) (s.core x) := by
  simp only [core,Report.push]
  refine (PowBd.sum (k := ↑(c.B*c.w + card s.U*(c.B^80*c.R') : ℕ) + ↑(4*s.V : ℕ))
    s.vector_card (fun v ↦ ?_)).mono ?_
  · split
    · exact PowBd.sum s.calls_card fun _ ↦ s.piece_mag ..
    · exact .zero
  · rw [← Int.natCast_add, ← Int.natCast_add, Int.ofNat_le]
    box_cost s

/-! Easy hardware -/

abbrev Room := s.Pins × s.Vector × s.Child × s.Calls

def combined (a : s.Room) := s.piece a.1 a.2.1 a.2.2.1 a.2.2.2

theorem combined_easy :
    Easy (c.B*c.w + card s.U*((c.base s.r s.p).n^800*(c.base s.r s.p).R)) s.combined := by
  have h := s.easy.tensor (Easy.pi (fun _ : s.U ↦ s.sub.easy))
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  let u (a : s.Room) := ((a.1.1, a.2.2.2), fun i ↦
    (s.input a.1 a.2.2.2 i,a.2.1 i,s.child a.2.2.1 i))
  refine h.pull (u:=u) (v:=fun t ↦
    ((t.1.1, fun j b k ↦ (t.2 k.1).1.2 j b k.2), fun i ↦ (t.2 i).2.1,
      fun i ↦ (t.2 i.1).2.2 i.2, t.1.2)) ?_ ?_ (fun _ ↦ rfl)
  · refine (Wired.id.fst.fst.pair Wired.id.snd.snd.snd).pair (.pi fun i ↦
      .pair ?_ ((Wired.id.snd.fst.app i).pair (.pi fun j ↦ Wired.id.snd.snd.fst.app (i,j))))
    exact (Wired.id.snd.snd.snd.app i).pair (.pi fun j ↦ .pi fun b ↦ .pi fun k ↦
      ((Wired.id.fst.snd.app j).app b).app (i,k))
  · exact (Wired.id.fst.fst.pair (.pi fun j ↦ .pi fun b ↦ .pi fun k ↦
      (((Wired.id.snd.app k.1).fst.snd.app j).app b).app k.2)).pair
      (.pair (.pi fun i ↦ (Wired.id.snd.app i).snd.fst)
        (.pair (.pi fun i ↦ (Wired.id.snd.app i.1).snd.snd.app i.2) Wired.id.fst.snd))

def portal (a : s.Room) := (a.1,s.packed a.2.1,a.2.2.1)

theorem pushed (x) :
    (∑ a, if s.portal a = x then s.combined a else 0) = s.core x := by
  rcases x with ⟨p,r,y⟩
  -- Expand just outer products.
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single p (by
    intro q h; simp [portal,h])]
  rw [Fintype.sum_prod_type]
  simp only [core,Report.push]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_prod_type,Fintype.sum_eq_single y (by intro z h; simp [portal,h])]
  by_cases h : s.packed v = r <;> simp [portal,combined,h]

theorem core_easy : Easy (c.n^1000*c.w) s.core := by
  have run : Runs (7*(64*(s.q+1)*card s.U)) s.portal := by
    apply Stable.reads
    apply Pay.stable
    apply Pay.start
    have i := Pay.input (id : s.Room → s.Room)
    buy k := i.snd.fst.aggregate s.cnt_lim s.q s.q_width
    exact .finish (i.fst.both (k.both i.snd.snd.fst)) (by simp)
  have h := s.combined_easy.map_runs run
  rw [funext s.pushed] at h
  refine h.mono ?_
  simp only [Base.R,Base.N]
  box_cost s

/-! Accuracy -/

/-- Rail predicate is product across call slots. -/
theorem rail (p : s.Pins) (t : s.Calls) :
    ∏ i, railId (s.input p t i).2 = railId p.2 := by
  by_cases h : ∀ j, p.2 j false = p.2 j true
  · simp [railId,input,h]
  · have k : ¬∀ i j, (s.input p t i).2 j false = (s.input p t i).2 j true := by
      intro a; apply h; intro j; funext ⟨i,b⟩; exact congrFun (a i j) b
    obtain ⟨i,k⟩ := not_forall.mp k
    unfold railId; rw [_root_.ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (_root_.ite_eq_right k)

theorem plug_poly (p) :
    ∑ t, sc (s.X (p.1,t)) *
      ∏ i, Report.poly (fun r ↦ s.sub.closed r (s.input p t i)) =
      Report.poly (fun r ↦ s.closed r p) := by
  simp only [closed,Report.poly_push,packed,Report.aggregate_stamp]
  simp_rw [map_sum, Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Report.poly,Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [plug,map_mul,map_prod,Stamp.term_sum,Finset.prod_mul_distrib,mul_left_comm]

set_option exponentiation.threshold 1100 in
theorem accurate :
    Accurate (c.B^200) (c.B^8) s.V (c.B^1000)
      c.target (fun p ↦ Report.poly (fun r ↦ s.closed r p)) := by
  have rep :
      Accurate (c.B^200) (c.B^8) s.V (c.B^1001)
        (fun a : s.Pins × s.Calls ↦ ∏ i, s.base.target (s.input a.1 a.2 i))
        (fun a ↦ ∏ i, Report.poly (fun r ↦ s.sub.closed r (s.input a.1 a.2 i))) :=
    s.sub.accurate.replicate (fun a : s.Pins × s.Calls ↦ s.input a.1 a.2)
  have wm : c.w ≤ s.V := by box_cost s
  have full := rep.contract (r' := c.B^1000) (b:=c.B)
    (fun (p : s.Pins) t ↦ (p,t)) (fun p t ↦ s.X (p.1,t))
    (fun _ _ ↦ (s.X_bound _).mono (Nat.mul_le_mul_left _ wm)) s.calls_card (by box_cost s)
  refine full.congr (fun p ↦ ?_) s.plug_poly
  rw [Config.target,s.surround,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold Base.target
  rw [Finset.prod_mul_distrib,s.rail,mul_assoc]; rfl

theorem through {I : Type} [Fintype I] [DecidableEq I] (p : I → s.Pins) :
    Through ((c.B^1000 * c.W I : ℕ) : ℤ) (∏ i, c.target (p i))
      (∑ r : I → c.Msg,
        if c.Cut r then 2^(∑ i, (r i).exponent) * ∏ i, s.closed (r i) (p i) else 0) := by
  have h : card I * s.V ≤ c.B^8 * c.W I := by
    rw [Config.W,mul_left_comm (c.B^8)]
    exact Nat.mul_le_mul_left _ (by box_cost s)
  have k := s.accurate I p h
  rw [Report.cutoff_prod_poly] at k
  exact k

/-! Price -/

def fmt := (c.fmt s.Cat).prod (Format.leg 0 s.Calls)

theorem input_morph (i) :
    s.fmt.Morph (s.base.fmt s.sub.Cat) (fun a ↦ s.input a.1 a.2 i) := by
  intro p x y h
  simp only [fmt,Config.fmt,Format.prod_agrees, Format.leg_agrees,railFmt_agrees] at h
  rw [Base.fmt_agrees]
  exact ⟨fun e ↦ congrFun (h.2 e) i,
    fun j b e ↦ funext fun _ ↦ congrFun (h.1.2 j b e) _⟩

theorem plug_cheap (v : s.Vector) :
    Cheap (c.fmt s.Cat) (∑ i, s.base.price (v i)) (fun p ↦ ∑ t, s.plug p v t) := by
  have x : Cheap s.fmt 0 (fun a ↦ s.X (a.1.1,a.2)) := by
    refine .of_local (p:=0) fun a b h ↦ ?_
    simp [fmt,Config.fmt] at h
    rw [h.1.1,h.2]
  have y := Cheap.prod (fun i ↦ (s.sub.cheap (v i)).pre _ (s.input_morph i))
  exact (x.mul y).hide.mono (by rw [zero_add])

theorem stretch :
    card s.U * (s.base.stretch + 16*s.base.R) =
    2*c.k*c.M*c.C₀*c.w + 4096*(c.w : ℝ) := by
  unfold Base.stretch
  have e : s.base.R = c.R' := rfl
  rw [e]
  calc
    _ = (2*(c.k : ℝ)*c.M)*(card s.U * s.base.cats : ℕ)
          + 16*(card s.U * c.R' : ℕ) := by
      push_cast
      ring
    _ = _ := by rw [s.cat_eq,s.size_eq]; push_cast; ring

theorem sum_price (v : s.Vector) :
    ∑ i, s.base.price (v i) ≤ c.price (s.packed v) - c.w := by
  have sumcharge :
      ∑ i, ∑ j, ((v i).f j : ℝ) = ∑ j, ((s.packed v).f j : ℝ) := by
    rw [Finset.sum_comm]
    simp only [packed,Report.aggregate_f,Nat.cast_sum]
  have enabled : ∑ i, ((v i).enabled : ℝ) = (s.packed v).enabled := by
    rw [packed,Report.aggregate_enabled,Nat.cast_sum]
  simp only [Base.price,Config.price,div_eq_mul_inv]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,s.stretch, ← Finset.sum_mul, ← Finset.sum_mul,enabled,
    ← Finset.mul_sum,sumcharge]
  rw [show s.base.R = c.R' from rfl]
  linarith only [Nat.cast_nonneg (α:=ℝ) c.w]

theorem cheap (r : c.Msg) :
    Cheap (c.fmt s.Cat) (c.price r) (s.closed r) := by
  refine (fmt_sum (b := c.price r - c.w) s.vector_card ?_).mono ?_
  · intro v
    split
    · subst r; exact (s.plug_cheap v).mono (s.sum_price v)
    · exact .zero
  · rw [sub_add]
    exact sub_le_self _ (sub_nonneg.mpr (by exact_mod_cast s.fee))

public theorem device (b : Box c) : Nonempty (Device c) := ⟨{
  Cat := b.Cat
  Slot := b.Slot
  core := b.core
  closed := b.closed
  cat_card := b.cat_card
  physical := b.physical
  easy := b.core_easy
  mag := b.mag
  enabled := b.enabled
  closed_eq := b.closed_eq
  cheap := b.cheap
  through := b.through
}⟩

end Box
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer
