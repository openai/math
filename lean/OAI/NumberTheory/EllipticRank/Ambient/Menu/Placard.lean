module

public import OAI.NumberTheory.EllipticRank.Ambient.Choreography
public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Retail
public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Baskets

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Placard

def set (b ε : ℝ) := Set.Icc ⌊-b / ε⌋ ⌊b / ε⌋

instance (b ε : ℝ) : Finite (set b ε) := by unfold set; infer_instance

variable {b ε x y : ℝ}

def box (e : 0 < ε) (h : |x| ≤ b) : set b ε :=
  ⟨⌊x / ε⌋, Int.floor_mono (by gcongr; exact (abs_le.mp h).1),
   Int.floor_mono (by gcongr; exact (abs_le.mp h).2)⟩

theorem approx {bx : |x| ≤ b} {by_ : |y| ≤ b} {e : 0 < ε}
    (h : box e bx = box e by_) : x ≤ y + ε := by
  rw [← div_le_div_iff_of_pos_right e,add_div,div_self e.ne']
  apply (Int.lt_floor_add_one _).le.trans
  rw [show ⌊x / ε⌋ = ⌊y / ε⌋ from congrArg Subtype.val h]
  gcongr
  exact Int.floor_le _

variable (z : Scenery)

abbrev R := set ((z.n : ℝ)^2) z.tix

abbrev Lot := {a : z.Col | commonPrice a < (z.n : ℝ)^2}

instance : Finite (Lot z) :=
  (baskets ..).to_subtype

/-- Widths, two band endpoints, benchmarks, columns and order. -/
abbrev Code := (z.Lane → R z) × (R z × R z) × (R z × R z) ×
  (z.Pad → Lot z) × Fin (z.n^2+1)

structure Bid where
  f : Flyer z
  bound : f.Box
  i : z.Item
  print : f.Print i.sku 0
  e : |i.e| ≤ (z.n : ℝ)^2
  h : |i.h| ≤ (z.n : ℝ)^2

variable {z}

def code (x : Bid z) : Code z :=
  (fun a => box z.tix_pos (x.bound.width a),
   (box z.tix_pos x.bound.a, box z.tix_pos x.bound.b),
   (box z.tix_pos x.e, box z.tix_pos x.h),
   fun j => ⟨x.f.A j, x.bound.price j⟩,
   ⟨x.f.s.m z.n, Nat.lt_succ_of_le (by exact_mod_cast x.bound.order)⟩)

/-- The winner's item covers the whole code cell. -/
theorem cover {x y : Bid z} (h : code y = code x) :
    x.f.Print y.i.sku z.tix ∧ x.i.e ≤ y.i.e + z.tix ∧ y.i.h ≤ x.i.h + z.tix := by
  simp only [code,Prod.mk.injEq,Fin.mk.injEq] at h
  obtain ⟨w,⟨a,b⟩,⟨en,ht⟩,cols,m⟩ := h
  refine ⟨⟨fun i => ?_,?_⟩,approx en.symm,approx ht⟩
  · exact ((y.print.width i).trans_eq (add_zero _)).trans (approx (congrFun w i))
  obtain ⟨d,s,ok,u,l,stripes⟩ := y.print.tag
  rw [← m, ← show y.f.A = x.f.A from
    funext fun j => congrArg Subtype.val (congrFun cols j)]
  refine ⟨d,s,ok,?_,?_,stripes⟩
  · exact (u.trans_eq (add_zero _)).trans (approx a)
  · linarith [approx b.symm]

def program (z : Scenery) (b : ℕ) : Program where
  toScenery := z
  bits := b
  U := Set.range (@code z)
  item c := c.property.choose.i

theorem works (z : Scenery) (b : ℕ) : (program z b).Retail := by
  intro f h i pf e t
  let x : Bid z := ⟨f,h,i,pf,e,t⟩
  let c : Set.range (@code z) := ⟨code x,x,rfl⟩
  exact ⟨c,cover (x := x) c.property.choose_spec⟩

end Placard

open NSA

theorem choreography [Spectrum.WAPI] :
    Choreography (fun z => ★(z.Retail)) := by
  intro z _
  std_named [b := runbits]
  exact ⟨Placard.program z b,rfl,rfl,Placard.works z b⟩

end OAI.NumberTheory.EllipticRank.Casting
