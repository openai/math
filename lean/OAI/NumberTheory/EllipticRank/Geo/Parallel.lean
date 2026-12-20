module

public import OAI.NumberTheory.EllipticRank.Geo.Band

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

theorem Switch.natural (S T : Switch p) (g : Gates p)
    (src : ∀ z x v, g z x v ≠ 0 → (S.src x ↔ T.src z))
    (dst : ∀ z x v, g z x v ≠ 0 → (S.dst x ↔ T.dst z))
    (along : ∀ z x v, S.src x → T.src z → g (T.toFun z) (S.toFun x) v = g z x v) :
    p.stock.pre g S.op = p.stock.post T.op g := by
  funext z x v
  rw [S.pre,T.post]
  split_ifs with hx hz hz
  · have e := along _ x v hx (T.map_target' hz)
    rwa [T.right_inv' hz] at e
  · by_contra h
    exact hz ((dst _ _ _ h).mp (S.map_source' hx))
  · symm
    by_contra h
    exact hx ((src _ _ _ h).mpr (T.map_target' hz))
  · rfl

namespace Recipe
open Band

variable {f : Step p} {a : Block} {i j w : ℕ} {x z : Slot p} {y : Flash p}

private theorem advance (co : a.Compat f.a)
    (e : FitsBand f.s a j w) (d : FitsBand f.t a j w)
    (hx : ribbon f.s a i w x) (hz : ribbon f.t a i w z) (k : Path f x y z) :
    Path f (go a i j x) y (go a i j z) where
  valid := k.valid
  src := (Slot.resident_change ..).mpr k.src
  dst := (Slot.resident_change ..).mpr k.dst
  wipe := by
    have eq : key a i j x = key a i j z := by rw [key,key,co.read k.wipe]
    rw [(goes e hx).1,(goes d hz).1,eq]
    unfold Block.wipe
    rw [co.symm.swap,co.symm.swap]
    exact congrArg _ k.wipe

private theorem share (co : a.Compat f.a)
    (r : Recipe p) (i w) {v} (h : r.table f z x v ≠ 0) :
    ribbon f.s a i w x ↔ ribbon f.t a i w z := by
  obtain ⟨_,rfl,k,-⟩ := edge h
  simp [ribbon,Seat,scene,k.src.1.false,k.dst.1.false,k.src.2,k.dst.2,co.read k.wipe]

/-- A band change in a compatible block intertwines across the step. -/
theorem parallel (co : a.Compat f.a)
    (h : FitsBand f.s a i w) (e : FitsBand f.s a j w)
    (g : FitsBand f.t a i w) (d : FitsBand f.t a j w)
    (r : Recipe p) :
    p.stock.pre (r.table f) (ferry h e).op =
      p.stock.post (ferry g d).op (r.table f) := by
  apply Switch.natural _ _ _ (fun _ _ _ => share co r i w) (fun _ _ _ => share co r j w)
  rintro z x (_ | y) hx hz
  · rfl
  change ribbon f.s a i w x at hx
  change ribbon f.t a i w z at hz
  have eq : Path f (go a i j x) y (go a i j z) ↔ Path f x y z := by
    refine ⟨fun k => ?_, advance co e d hx hz⟩
    have b := advance co h g (maps e hx) (maps d hz) k
    rwa [back e hx,back d hz] at b
  change r.table f (go a i j z) (go a i j x) (.inr y) = _
  simp only [inr,eq,jump,(goes e hx).1,(goes d hz).1,co.symm.apart]
  simp [go]

end Recipe
end OAI.NumberTheory.EllipticRank.Geo
