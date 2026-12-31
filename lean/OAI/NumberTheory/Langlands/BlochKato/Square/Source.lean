module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Shadow
public import OAI.NumberTheory.Langlands.BlochKato.Square.Orchard
public import OAI.NumberTheory.Langlands.BlochKato.Square.InteractionSplit
public import OAI.NumberTheory.Langlands.BlochKato.Spines
import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps

/-!
# Visible shifts of the square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

namespace Palette

variable {C : Canopy} {D : DivSys}

def Spans (A : Palette C D) : Prop :=
  ∀ {p q : D.pr}, 0 ≤ p → 0 ≤ q → (p:D) ⊓ q = 0 →
    C.shift (A.ink (p + q)) ⊤ = C.shift (A.ink p) ⊤ ⊓ C.shift (A.ink q) ⊤

theorem rich [MulAction Sym C.Crown] (I : Interaction C) {A : Palette C D} (h : A.Spans) :
    A.Rich I.reader := by
  intro i a ha
  obtain ⟨p,k,t⟩ := D.axis i ha.le
  obtain ⟨q,k',m,t'⟩ := D.fresh i (show 0 ≤ (p:D) from k) ha.le
  refine ⟨p,q,k,k',t,t',?_⟩
  intro e _ he
  apply I.splits _ _ _ _ ((A.wt k).trans t) ((A.wt k').trans t')
  intro d hd
  let w := e+d
  have hw : a+a < w i := by
    rw [← two_mul]; exact he.trans_le (le_add_of_nonneg_right (hd i).le)
  apply eq_of_le_of_rk_ge le_top
  let x := C.shift (A.ink p) ⊤ w
  let y := C.shift (A.ink q) ⊤ w
  change _ ≤ rk (x ⊔ y)
  have s : x ⊓ y = C.shift (A.ink p + A.ink q) ⊤ w :=
    congrFun ((h k k' m).symm.trans (by rw [A.add k k'])) w
  apply add_le_add_iff_right (rk (x ⊓ y)) |>.mp
  rw [rk_sup_add_rk_inf,s]
  simp only [x,y,C.rk_shift', Pi.top_apply, C.b.whole, map_add,A.wt k,A.wt k',t,t',
    wp_add,vol_eq i, Pi.sub_apply, wp_self, wp_not, zero_add, sub_zero]
  change max (w i) 0 * max (w (!i)) 0 + _ ≤ _
  rw [max_eq_left (by linarith : 0 ≤ w i),max_eq_left (sub_nonneg.mpr hw.le),
    max_eq_left (by linarith : 0 ≤ w i-a)]
  exact le_of_eq (by ring)

end Palette

set_option linter.unusedSectionVars false

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [T2Space G] [SecondCountableTopology G] [Uncountable ι]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {w : Width}
variable [DivisorTheory] [GeometryTheory]
variable {c d : Compound A} {M : Age.Score G}
variable [Setup A]
variable {P' R' : Post G ι}
variable {F F' : Packets G ι}
variable [Zoom] [ZoomGeometry] [SeamTheory]
variable {X Y Z : Cut (zoom S 2)}
variable [Amplification]
variable {u v : Width} {x y z : Fronds A}
variable {B : Surface G}

/-- Square inputs for a single scene of packet geometry. -/
structure Source (A : Slots G ι S) (B : Surface G) where
  sp : Spines B A
  pay : Payload A B.score

namespace Source

variable (T : Source A B) {d e : B.D}

def mark (d : B.D) : Compound A := (B.age d,fun i => T.sp.axis (B.side i d))

@[simp] theorem mark_zero : T.mark 0 = 0 := by simp [mark];rfl

theorem eff (hd : 0 ≤ d) : 0 ≤ (T.mark d).1 := (B.nonneg_iff.mp hd).1

theorem load_mark (hd : 0 ≤ d) : load (T.mark d) = B.D.deg d := by
  funext i; rw [B.deg_eq]
  exact congrArg _ (T.sp.deg ((B.nonneg_iff.mp hd).2 i))

theorem mark_add (hd : 0 ≤ d) (he : 0 ≤ e) : T.mark (d+e) = T.mark d + T.mark e := by
  simp only [mark,map_add]
  exact Prod.ext rfl (funext fun i =>
    T.sp.add ((B.nonneg_iff.mp hd).2 i) ((B.nonneg_iff.mp he).2 i))

theorem mark_sup (d e) : T.mark (d ⊔ e) = T.mark d ⊔ T.mark e := by
  simp only [mark,map_sup,T.sp.sup]
  rfl

theorem mark_rel (f) : T.mark (B.rel f) = (f,0) := by simp [mark]; rfl

theorem mark_axis (i x) : T.mark (B.axis i x) = singleAxis i (T.sp.axis x) := by
  refine Prod.ext (B.age_axis ..) (funext (fun j => ?_))
  by_cases h : j = i
  · simp [mark,h,singleAxis]
  · simp [mark,singleAxis,h]

variable {p q : B.D.pr}

theorem admit_mark (hp : 0 ≤ p) : Admit (T.mark p) :=
  T.pay.admissible (T.eff hp) ((B.mem_pr p).mp p.prop)

abbrev PosPr (D : DivSys) := {p : D.pr // 0 ≤ p}

abbrev book : Book A where
  M := PosPr B.D × Packets G ι
  op := {
    toFun := fun m => T.mark m.1.val + tickets A m.2
    map_zero' := by change T.mark 0 + tickets A 0 = _; simp
    map_add' m n := by
      change T.mark (m.1.val.val + n.1.val.val) + tickets A (m.2+n.2) = _
      rw [mark_add T m.1.prop n.1.prop,tickets_add bs]; ac_rfl
  }
  ok m := (T.admit_mark m.1.prop).add (.tickets _)
  tag := AddMonoidHom.inr ..
  tag_eq F := by change T.mark 0 + _ = _; rw [mark_zero,zero_add];rfl

open scoped Classical

abbrev C := T.book.canopy

def ink (p : B.D.pr) : T.C.P :=
  if h : 0 ≤ p then (⟨p,h⟩,0) else 0

theorem ink_eq (hp : 0 ≤ p) : T.ink p = (⟨p,hp⟩,0) := dite_eq_left hp

theorem op_ink (hp : 0 ≤ p) : T.book.op (T.ink p) = T.mark p := by
  rw [ink_eq T hp]; change T.mark _ + tickets A 0 = _; simp

def palette : Palette T.C B.D where
  ink := T.ink
  zero := ink_eq T le_rfl
  add hp hq := by rw [ink_eq T hp,ink_eq T hq,ink_eq T (add_nonneg hp hq)]; exact Prod.ext rfl (zero_add _).symm
  wt hp := by rw [T.book.wt,T.op_ink hp,T.load_mark hp]

theorem shadow_ink (hp : 0 ≤ p) :
    T.C.shift (T.palette.ink p) ⊤ = shadow (T.mark p) := by
  change T.book.canopy.shift (T.ink p) _ = _
  rw [← T.book.shadow_op,T.op_ink hp]

theorem spans : T.palette.Spans := by
  intro p q hp hq d
  rw [T.shadow_ink hp,T.shadow_ink hq,T.shadow_ink (add_nonneg hp hq),
    ← shadow_sup,← mark_sup]
  congr 2
  exact (by simpa [d] using (inf_add_sup (p:B.D) q).symm)

theorem op_axis (i) (z : B.Axis) :
    ∃ m, T.book.op m = singleAxis i (T.sp.axis z) := by
  have hp : 0 ≤ B.ax i (z ⊔ 0) := by simp
  refine ⟨T.ink _, (T.op_ink hp).trans ?_⟩
  rw [B.coe_ax,T.mark_axis,T.sp.pos]

def orchard : Orchard T.C B.D where
  R := T.book.reader
  A := T.palette
  rich := Palette.rich T.book.action T.spans
  scalar d := shadow (T.mark d)
  natural d := T.book.natural_shadow (fun _ => T.op_axis ..)
  zero := by rw [mark_zero,shadow_zero]
  sup _ _ := by rw [mark_sup,shadow_sup]
  shift hp hd := by
    change T.book.canopy.shift (T.ink _) _ = _
    rw [T.mark_add hp hd, ← T.op_ink hp, shadow_add (T.book.ok _) (T.eff hd)]
  cost {d} hd := ⟨B.score.Q (T.mark d).1, fun w => by rw [← T.load_mark hd]; exact shadow_cost T.pay (T.eff hd) w⟩
  detect hx _ := T.book.detect hx

end Source

end OAI.NumberTheory.Langlands.BlochKato.Square
