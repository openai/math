module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Clean
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Slate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Rebate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Linear
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Rails
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Cloth.Floor

/-!
# The two-price coupon

Splitting within a vertical band away from zero.

Use a fresh oscillator U with rails for that band, with the same initial
grade d as x. Buy a high price on U, and the complementary price on x−U.
The two tolls sum to the absolute price gap (from d) integrated on the band.
For slow implementations, this cost estimate holds. For the lower bound in
the very same transaction, apply a tax that cheapens U and the two prices
simultaneously, then exploit the knowledge of x.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Cloth

open Assembly Oscillator Literal _root_.MeasureTheory Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {w : World D} {f : Loom Unit}
variable (C : Cloth w f) (a : Apt N) (x : Raw p Ls) (h : Price) (m : Ω → ℕ)

local notation "d" => f.d ()
local notation "l" => f.lo ()
local notation "u" => f.hi ()
local notation "y" => C.x ()
local notation "R" => toll l u h + toll l u (-h)

/-- Basket for splitting, also used under tax. -/
def pair (b : ℝ) : D.Basket :=
  D.varStep (a.site h.1) y ((d+h.2)+b) m ⊔
    D.varStep (a.site (-h).1) (x-y) ((d+(-h).2)+b) m

variable {x} (hx : w.Rails x (f.lo ()) (f.hi ()) (f.d ()))

include hx in
private lemma taxes {b} (hb : b ≤ 0) : C.Taxes b (C.pair a x h m 0) (C.pair a x h m b) := by
  simp only [pair,add_zero]
  exact Taxes.sup ((C.mild_x ()).taxes hb ..)
    (((C.mild_of_open (hx.live 0).isOpen).sub (C.mild_x ())).taxes hb ..)

variable [Nontrivial N] [BaseLaw D.rawData]
variable [Process] [Helpers] [GateAPI]

include hx

private lemma legal (b) : (C.over b).Legal (C.pair a x h m b) := by
  have k := (C.rails b ()).compact
  have k' := (hx.compact.extend (C.le_over b)).sub k
  exact (k.live 0).isOpen.legal_varStep.union (k'.live 0).isOpen.legal_varStep

variable {m}

lemma prices {v} (hm : Tendsto m D.U atTop)
    (b) (hv : C.over b ≤ v) (hs : v.Has (C.pair a x h m b)) :
    v.Secured a y (vert 0 (d+b) + h) ∧ v.Secured a (x-y) (vert 0 (d+b) + -h) := by
  have k := ((C.rails b ()).extend hv).compact
  have k' := (hx.compact.extend ((C.le_over b).trans hv)).sub k
  have p := World.Firm.read (World.Has.varStep_firm (hs.subset le_sup_left) (k.live 0).isOpen hm)
  have q := World.Firm.read (World.Has.varStep_firm (hs.subset le_sup_right) (k'.live 0).isOpen hm)
  rw [add_right_comm] at p q
  constructor
  · simpa [Data.Secured,vert,World.Secured] using p
  · simpa [Data.Secured,vert,World.Secured] using q

variable [Bose.NuAPI] [IncrementAPI]

lemma pay_const (i : ℕ) : (C.over 0).Afford (C.pair a x h (fun _ => i) 0) R := by
  have k : (C.over 0).Rails y l u d := by simpa using C.rails 0 ()
  have k' := (hx.extend (C.le_over 0)).sub k
  have ho := C.good.out ()
  simp only [pair,add_zero]
  exact (k.buy_step (h := h) (.inl ho) a _).union (k'.buy_step (h := -h) (.inl ho) a _)

private lemma pay :
    ∀ᶠ m in D.diagonal, (C.over 0).Afford (C.pair a x h m 0) R := by
  filter_upwards [World.diag_afford (.of_forall fun i => C.pay_const a h hx i)] with m hp
  rw [World.diag_const] at hp
  exact hp

variable [Pad.Law] [StripAPI] [PlusLaw D]

lemma refund (hm : Tendsto m D.U atTop) : C.Floor (C.pair a x h m 0) R := by
  have ho := C.good.out ()
  refine Floor.limit (fun t ht => ?_)
  obtain ⟨B,ht',hb⟩ := (((World.tendsto_rebate ho h).eventually_const_lt ht).and
    (eventually_ge_atTop 0)).exists
  have hi := C.legal a h m hx
  have hv := World.le_add (hi (-B))
  obtain ⟨p,q⟩ := C.prices a h hx hm _ hv (World.has_add _)
  have k := (hx.extend ((C.le_over _).trans hv)).rebate B
    ((C.rails _ ()).extend hv) ho p q
  rw [show D.full (0,0) y d = C.center f.d by simp [center_eq]] at k
  refine ⟨_,?_,floor (hi 0) (hi _) (C.taxes a h m hx (neg_nonpos.mpr hb)) k⟩
  simpa [Loom.mass,Loom.band,zone] using ht'


lemma side :
    ∃ v, w.Free v ∧ w.Prints v ∧ v.Sight Set.univ y ∧ v.Rails y l u d ∧
      v.Secured a y (vert 0 d + h) ∧ v.Secured a (x-y) (vert 0 d + -h) := by
  obtain ⟨m,p,hm⟩ := ((C.pay a h hx).and tendsto_slow).exists
  have hv := World.le_add p.legal
  have r : (C.over 0).Rails y l u d := by simpa using C.rails 0 ()
  refine ⟨_,(C.refund a h hx hm).free p,?_,(C.sight 0 ()).extend hv,r.extend hv,
    by simpa using C.prices a h hx hm _ hv (World.has_add _)⟩
  have o := (r.live 0).isOpen
  have o' := (((hx.extend (C.le_over _)).sub r).live 0).isOpen
  have pr : w.Prints (C.over 0) := by
    intro hw
    filter_upwards [hw,w.good,(C.over 0).good,o] with n pk gw gv op
    exact Program.union (Program.extend pk (Pad.sub_over ..) gw gv)
      (.iUnion fun | () => .span _ op _)
  refine pr.trans (World.prints_add ?_)
  filter_upwards [o,o'] with n op op'
  exact .union (.step _ op _ _) (.step _ op' _ _)

end Cloth

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
