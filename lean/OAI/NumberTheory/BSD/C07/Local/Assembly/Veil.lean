module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Widen
public import OAI.NumberTheory.BSD.C07.Local.Cube.Panel
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Arrow

/-!
# Vertical scenario and the two lamps

Fix an index, freeze all other vertical axes, and fix one lower
slot. Vertical axis `ay`. Lower pole has the ordinary lower lamp
and the transported upper lamp. Also the connector from lower to
upper pole intertwines both step operators and transported labels.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

structure Veil (κ : Type) where
  i : κ
  a : κ → ℚ
  pos : ∀ j ≠ i, 0 < a j
  B : Box
  w : ℝ

/-- Suitable horizontal axis. -/
structure Port (m : Axis) : Prop where
  ne : ay ≠ m
  color : m.color = .E
  div : m.div = true

theorem port_x : Port ax := ⟨y_ne_x, rfl, rfl⟩
theorem port_z : Port az := ⟨y_ne_z, rfl, rfl⟩

namespace Veil

variable {κ : Type} (v : Veil κ)

def shift (p : Nat.Primes) : Veil κ := { v with B := v.B.shift (logp p) }

def view := View.one ay v.i v.a
def fill (q : ℚ) : κ → ℚ := v.view.fill (fun _ => q)

theorem valid_view : v.view.Valid .E :=
  View.valid_one rfl rfl v.pos

@[simp] theorem fill_i (q : ℚ) : v.fill q v.i = q :=
  v.view.fill_e (fun _ => q) ⟨ay,by simp⟩

theorem fill_pos {q : ℚ} (hq : 0 < q) : ∀ j, 0 < v.fill q j :=
  v.valid_view.fill_pos (fun _ => hq)

theorem axis (q : ℚ) : AxisStep v.i v.a (v.fill q) := by
  classical
  intro j hj
  rw [fill, view, View.fill_one, Function.update_of_ne hj]

theorem axis_step (q t : ℚ) : AxisStep v.i (v.fill q) (v.fill t) :=
  (v.axis q).symm.trans (v.axis t)

def studio (m : Axis) : Studio κ Unit {ay} {m} {ay,m} where
  B := v.B
  w := v.w
  view := v.view
  z := Equiv.ofUnique _ _

theorem valid_studio {m} (hm : Port m) : (v.studio m).Valid :=
  ⟨v.valid_view, by simp [Uniform, AllDiv, hm.div, hm.color],
    ⟨by simp [hm.ne], by simp⟩⟩

end Veil

open ShaFiniteness Stage Obj
open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}

namespace Veil

variable [RFClosed]
variable {κ : Type} [Finite κ] (v : Veil κ)
variable (b : Beacon S E p ω) (D : Kit S E ⊤ κ)

abbrev width (q : ℚ) := Herm.diag (v.fill q)

abbrev bundle (q : ℚ) := D.pkt.slot (v.width q) v.B v.w
abbrev arrow (q t : ℚ) (s : MarkVal) :=
  (D.act.arrow ay v.i (v.fill q) (v.fill t) s).rf

@[implicit_reducible] def pole : Pole b.pt.D where
  obj q := b.pt.obj (v.bundle D q)
  op q t s := b.pt.map ((v.arrow D q t s).slot v.B v.w)

def lower : Lamp (v.pole b D) :=
  fun q => (D.mask (v.width q)).lower b.pt v.B v.w

variable [SlotAPI]

def upper : Lamp (v.pole b D) :=
  fun q => (D.mask (v.width q)).upper b.r (D.pkt.pre _) v.B v.w

def step (q : ℚ) :
    (v.pole b D).obj q ≅ₒ ((v.shift p).pole b D).obj q :=
  b.r.step (D.pkt.pre _) v.B v.w

theorem step_op (q t : ℚ) (s : MarkVal) :
    Sq (v.step b D q).hom (v.step b D t).hom
      ((v.pole b D).op q t s) (((v.shift p).pole b D).op q t s) :=
  ⟨b.r.step_natural _ _ (v.arrow D q t s) v.B v.w⟩

theorem step_lamp (q : ℚ) :
    (v.upper b D q).Intertwines (v.step b D q).hom ((v.shift p).lower b D q) :=
  (D.mask _).upper_intertwines b.r _ v.B v.w

variable {D} {P : Probes E S.A.N} {K : ℝ} (h : Ready D K P)
include h

theorem commute {q : ℚ} (hq : 0 < q) :
    (v.lower b D q).Comm (v.upper b D q) :=
  (h.special (v.fill_pos hq)).step_comm b.r (h.cross (v.fill_pos hq)) v.B v.w

theorem inter_op {q t : ℚ} (hq : 0 < q) (ht : 0 < t) (s : MarkVal) :
    (v.lower b D q).Intertwines ((v.pole b D).op q t s) (v.lower b D t) ∧
    (v.upper b D q).Intertwines ((v.pole b D).op q t s) (v.upper b D t) :=
  inter (h.special (v.fill_pos hq)) (h.special (v.fill_pos ht)) b.r
    (f := v.arrow D q t s) (h.mask_act v.i _ _ _) v.B v.w

theorem shine {g : Grid E} (hg : 0 < g.o ay) :
    Shines ay (v.lower b D) g ∧ Shines ay (v.upper b D) g :=
  ⟨⟨fun m => (v.inter_op b h (hg.trans_le (m.src.le _)) (hg.trans_le (m.tgt.le _)) _).1⟩,
   ⟨fun m => (v.inter_op b h (hg.trans_le (m.src.le _)) (hg.trans_le (m.tgt.le _)) _).2⟩⟩

/-- It suffices to get matching at arbitrarily large parameters. -/
theorem sufficient [PacketSys.Shortening] [Nonempty κ]
    (exists_match : ∀ (v : Veil κ) (m : ℚ), ∃ q, 0 < q ∧ m ≤ q ∧
      Matches (v.lower b D q) (v.upper b D q) (b.c P) p.val.val)
    {a : κ → ℚ} (ha : ∀ i, 0 < a i) (B w) :
    b.Test h ha B w := by
  let v : Veil κ := ⟨Classical.ofNonempty, a, fun i _ => ha i, B, w⟩
  obtain ⟨q,hq,hqi,u⟩ := exists_match v (a v.i)
  exact b.widen h ha (v.fill_pos hq) (v.axis q) (by rw [fill_i]; exact hqi) u

end Veil
end OAI.NumberTheory.BSD.C07.Local
