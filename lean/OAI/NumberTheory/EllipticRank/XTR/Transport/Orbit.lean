module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Potential

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical ledgerD V O)

open ScaleSeq

namespace Plateau
variable {v} {tokens : V.Sector → Prop} (p : Plateau v tokens)

def s := (p.h,p.l)

/-- Through-flow of the base state. -/
def F := v.flow p.h p.l

theorem zh : p.zone p.h := p.moveH (.mono .read (by decide))
theorem zl : p.zone p.l := p.moveL (.mono .read (by decide))

theorem th : v.Tight p.h := p.tight p.zh
theorem tl : v.Tight p.l := p.tight p.zl

theorem width : 1/2 ≤ v.mass p.h - v.mass p.l := by
  have a := p.cheapH
  have b := p.cheapL
  unfold high at a; unfold low at b
  linarith only [a,b,p.nn p.zh,p.nn p.zl]

theorem flow_big : 1/2 ≤ p.F :=
  p.width.trans (v.flow_ge p.th p.tl)

/-- Parallel moves (operate separately from each endpoint, with shared tokens). -/
structure Near (d : ℕ) (x : V.Sector × V.Sector) : Prop where
  fst : Move tokens p.h d x.1
  snd : Move tokens p.l d x.2

theorem idle (d) : p.Near d p.s :=
  ⟨.mono .read (Nat.zero_le d), .mono .read (Nat.zero_le d)⟩

variable {p} {x y : V.Sector × V.Sector} {d e : ℕ}

theorem Near.mono (a : p.Near d x) (k : d ≤ e) : p.Near e x :=
  ⟨a.fst.mono k, a.snd.mono k⟩

theorem Near.inf (a : p.Near d x) (b : p.Near d y) : p.Near (d+1) (x ⊓ y) :=
  ⟨a.fst.inf b.fst, a.snd.inf b.snd⟩
theorem Near.sup (a : p.Near d x) (b : p.Near d y) : p.Near (d+1) (x ⊔ y) :=
  ⟨a.fst.sup b.fst, a.snd.sup b.snd⟩
theorem Near.mix (a : p.Near d x) (b : p.Near d y) : p.Near d (x.1,y.2) :=
  ⟨a.fst,b.snd⟩

theorem Near.R (a : p.Near d x) (k : d ≤ 5 := by decide) : p.Near 5 x := a.mono k
theorem Near.z₁ (a : p.Near 5 x) : p.zone x.1 := p.moveH a.fst
theorem Near.z₂ (a : p.Near 5 x) : p.zone x.2 := p.moveL a.snd
theorem Near.t₁ (a : p.Near 5 x) : v.Tight x.1 := p.tight a.z₁
theorem Near.t₂ (a : p.Near 5 x) : v.Tight x.2 := p.tight a.z₂

variable (p)
structure Label (d : ℕ) (a : V.Sector) : Prop where
  diag : p.Near d (a,a)
  zero : p.charge a = 0
  tight : v.Tight a

variable {a b : V.Sector}
theorem label (d) (h : tokens a) : p.Label d a := by
  have w : p.Near 0 (a,a) := ⟨.token h,.token h⟩
  exact ⟨w.mono (Nat.zero_le d),p.free h,w.R.t₁⟩
variable {p}

theorem Label.inf (u : p.Label d a) (w : p.Label d b) (k : d < 5 := by decide) :
    p.Label (d+1) (a ⊓ b) := by
  have m := u.diag.inf w.diag
  have i : p.zone (a ⊓ b) := (m.R k).z₁
  have j : p.zone (a ⊔ b) := ((u.diag.sup w.diag).R k).z₁
  refine ⟨m,le_antisymm ?_ (p.nn i),p.tight i⟩
  have h := p.submod (a := a) (b := b)
    (u.diag.R k.le).z₁ (w.diag.R k.le).z₁ i j
  linarith only [h,u.zero,w.zero,p.nn j]

end Plateau
end OAI.NumberTheory.RankCircuits.XTR.Vertical
