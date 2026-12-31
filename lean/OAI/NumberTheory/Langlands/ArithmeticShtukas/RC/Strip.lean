module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Pass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.PathCost
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Certifying an ink row along compiled programs

`Pass` has a reading on **any** state space with chosen letters
and program. `Strip` is the row template.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Law

variable {N I : Ac.{0}} [Tensor N] [Tensor I]

structure Strip (i : TFun N I) (U V : N) (ι : Type) where
  Y : N
  p : Option ι → Path i U V Y Y
  e : Mor (i Y) (i Y)
  idem : e ≫ₐ e = e

namespace Strip

variable {D : Ac.{0}} {i : TFun N I} {U V : N} {ι : Type}
    {w w' : N → D} (s : Strip i U V ι)

variable [Fintype ι]

@[expose] def row (a : Program i U V w) (x : ι → Mor (w s.Y) (w s.Y)) :=
  ∑ j, Ink.adjoin x j ≫ₐ a.eval (s.p j)

@[expose] def OK (a : Program i U V w) (x : ι → Mor (w s.Y) (w s.Y)) : Prop :=
  Ink.Pass (s.row a x) (a.act s.e)

variable {s} {a : Program i U V w} {x : ι → Mor (w s.Y) (w s.Y)}


theorem OK.post (h : s.OK a x) {E : Ac.{0}} (F : AF D E) :
    s.OK (a.post F) (fun j => F.map (x j)) := by
  have e : s.row (a.post F) (fun j => F.map (x j)) = F.map (s.row a x) := by
    simp [row,Ink.adjoin_map,Program.post_eval]
  rw [OK,e]
  exact Ink.Pass.map h F

section
variable {b : Program i U V w'} {y : ι → Mor (w' s.Y) (w' s.Y)}
  (t : ∀ X, Mor (w X) (w' X))
  (ha : ∀ {X Y} (f : Mor (i X) (i Y)), a.act f ≫ₐ t Y = t X ≫ₐ b.act f)
  (hg : a.gate ≫ₐ t V = t U ≫ₐ b.gate)
  (hx : ∀ j, x j ≫ₐ t s.Y = t s.Y ≫ₐ y j)
include ha hg hx

theorem intertwine : s.row a x ≫ₐ t s.Y = t s.Y ≫ₐ s.row b y := by
  rw [row,row,Mor.sum_seq,Mor.seq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Ink.adjoin x j ≫ₐ t s.Y = t s.Y ≫ₐ Ink.adjoin y j := by
    cases j <;> simp [Ink.adjoin,hx]
  rw [Mor.seq_assoc,a.intertwine b t ha hg,← Mor.seq_assoc,h,Mor.seq_assoc]


theorem OK.iso [Abel D] (h : s.OK a x) (hi : (t s.Y).IsIso) : s.OK b y :=
  pass_iso h hi.iso (intertwine t ha hg hx) (ha _)

theorem OK.onto [Abel D] (h : s.OK a x) (hi : (t s.Y).Epic)
    (fin : ∀ f : Mor (w' s.Y) (w' s.Y), f.Epic → f.IsIso) : s.OK b y :=
  pass_onto h hi (intertwine t ha hg hx) (ha _) (fin _)

end

@[expose] def cost (s : Strip i U V ι) : ℝ := ∑ j, (s.p j).cost

theorem cost_nonneg (s : Strip i U V ι) : 0 ≤ s.cost := Finset.sum_nonneg fun _ _ => Path.cost_nonneg _

theorem row_dist [Abel D] [Measured D] {b : Program i U V w} {ε : ℝ}
    (h : Cheap a b ε) (x : ι → Mor (w s.Y) (w s.Y)) :
    dist (s.row a x) (s.row b x) ≤ s.cost * ε :=
  h.row s.p (Ink.adjoin x)


variable {H E : Ac.{0}}

structure Reads (s : Strip i U V ι) (a : Program i U V w) (k : Ink ι (w s.Y)) : Prop where
  b (j) : k.b j = a.eval (s.p j)
  e : k.e = a.act s.e

namespace Reads

variable {k : Ink ι (w s.Y)}
    (r : s.Reads a k)
    {S : BiAF H D E} {Z : H} {x : ι → Mor Z Z}
include r

theorem total :
    k.B S x = s.row (a.post (S.left Z)) (fun j => (S.right (w s.Y)).map (x j)) := by
  unfold Ink.B Ink.eval row
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [r.b,Program.post_eval,Ink.adjoin_map]
  change S.map _ _ = S.map _ _ ≫ₐ S.map _ _
  rw [← BiAF.map_seq,Mor.seq_aid,Mor.aid_seq]

theorem ok [Abel E] [Measured E] (h : k.Holds S x) :
    s.OK (a.post (S.left Z)) (fun j => (S.right (w s.Y)).map (x j)) := by
  have pass := h.pass
  rw [r.total,Ink.E,r.e] at pass
  exact pass

end Reads
end Strip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
