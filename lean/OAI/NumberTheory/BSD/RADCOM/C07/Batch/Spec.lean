module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Palette
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.PlaceDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Exact specialization of expression kernels, after firing

Given a palette on an integral pencil (i.e. a generic palette there),
and a palette on the reduced pencil. Suppose their expression values
correspond by specialization. After adjoining plus events, that property
still holds (on the narrower domain). The proof uses the blend relation:
both of its bounds transfer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Arr Pen
variable {T : Tower} {W : Coh}

/-- Reduction on bundles, as an additive functor. -/
abbrev ν (v : W.Place) (h : ℝ) : W.C.Map W.C := (v.tape h).tensorLeft

variable {v : W.Place} {h : ℝ} {F : Pen T W.C}

abbrev Turn.gen (p : Turn T W.C) := p.push W.η
abbrev Turn.red (p : Turn T W.C) (v : W.Place) (h : ℝ) := p.push (ν v h)

@[simp] theorem Turn.red_d (p : Turn T W.C) : (p.red v h).d = p.d := rfl
@[simp] theorem Turn.gen_d (p : Turn T W.C) : p.gen.d = p.d := rfl

namespace Turn.Valid

variable {p : Turn T W.C}

theorem gen (k : p.Valid F) : p.gen.Valid F.gen := k.push _

theorem red (k : p.Valid F) (v : W.Place) (h : ℝ) :
    (p.red v h).Valid (F.red v h) := k.push (ν v h)

variable {u : HMat ℕ}

theorem gen_row (k : p.Valid F) (hu : u ∈ F.dom) :
    p.gen.row F.gen u = W.η.arr (p.row F u) := k.row_push _ hu

theorem gen_col (k : p.Valid F) (hu : u ∈ F.dom) :
    p.gen.col F.gen u = W.η.arr (p.col F u) := k.col_push _ hu

theorem red_row (k : p.Valid F) (hu : u ∈ F.dom) :
    (p.red v h).row (F.red v h) u = v.redArr h (p.row F u) := k.row_push (ν v h) hu

theorem red_col (k : p.Valid F) (hu : u ∈ F.dom) :
    (p.red v h).col (F.red v h) u = v.redArr h (p.col F u) := k.col_push (ν v h) hu

variable [W.Strict] {X Y Z : HMat ℕ → W.G.Cut} {X' Y' Z' : HMat ℕ → W.C.Cut}

/-- Blend uniquely determines specialization. -/
theorem spec_blend (k : p.Valid F) (hb : F.Bun) (hv : v.Extended) (hh : 0 ≤ h)
    (hf : F.Ex) (hr : (F.red v h).Ex)
    (hx : F.gen.FlatCut X) (hy : F.gen.FlatCut Y)
    (hx' : (p.red v h).Safe (F.red v h) X')
    (hy' : (p.red v h).Safe (F.red v h) Y')
    (sx : ∀ u ∈ F.dom, v.spec h (F.obj u) (X u) = X' u)
    (sy : ∀ u ∈ F.dom, v.spec h (F.obj u) (Y u) = Y' u)
    (hg : p.gen.Blend F.gen X Y Z)
    (hl : (p.red v h).Blend (F.red v h) X' Y' Z')
    (hu : u-p.d ∈ F.dom) :
    v.spec h (F.obj u) (Z u) = Z' u := by
  have a := k.undo hf hu
  have b := k.add hf a
  have dx {w} (hw : w ∈ F.dom) : v.Dom (F.obj w) (X w) := hv.dom ⟨hb hw, hx.le hw⟩
  have dy {w} (hw : w ∈ F.dom) : v.Dom (F.obj w) (Y w) := hv.dom ⟨hb hw, hy.le hw⟩
  obtain ⟨zx, zr⟩ := le_inf_iff.mp (hg.row hu)
  obtain ⟨yz, zc⟩ := sup_le_iff.mp (hg.col hu)
  rw [Turn.gen_d] at zr zc
  have dz : v.Dom (F.obj u) (Z u) := hv.dom ⟨hb a, zx.trans (hx.le a)⟩
  apply le_antisymm
  · rw [(k.red v h).row_eq hr hx' hy' hl hu]
    apply le_inf
    · rw [← sx u a]
      exact dz.mono hh (dx a) zx
    · rw [Turn.red_d, ← sy _ b, ← map_le_iff_le_comap]
      · rw [k.red_row a]
        apply dz.map_spec hh (dy b) (k.row_on a)
        rw [← k.gen_row a]
        exact (map_mono _ zr).trans (by rw [map_comap]; exact inf_le_right)
      · rw [((k.red v h).row_on a).src]
        exact dz.spec_le hh
  · rw [(k.red v h).col_eq hr hx' hy' hl hu]
    apply sup_le
    · rw [← sy u a]
      exact (dy a).mono hh dz yz
    · rw [Turn.red_d, ← sx _ hu, k.red_col hu]
      apply (dx hu).map_spec hh dz
      · simpa using k.col_on hu
      · rw [← k.gen_col hu]
        exact zc

end Turn.Valid

namespace Palette

variable {α ι : Type*} {P : Palette W.G α} {Q : Palette W.C α}

/-- Exact specialization for all positive expressions. -/
def Spec (P : Palette W.G α) (Q : Palette W.C α) (F : Pen T W.C) (v : W.Place) (h : ℝ) : Prop :=
  ∀ (e : PosExpr α), ∀ u ∈ F.dom,
    v.spec h (F.obj u) (P.read F.gen e u) = Q.read (F.red v h) e u

variable {J : Finset ι} {p : ι → Turn T W.C}

local notation "Fg" => F.gen
local notation "Fr" => F.red v h
local notation "pg" => fun i => Turn.gen (p i)
local notation "pr" => fun i => Turn.red (p i) v h

theorem Spec.empty (k : P.Spec Q F v h) :
    (P.fire Fg ∅ pg).Spec (Q.fire Fr ∅ pr) F v h := by
  intro e u hu
  rw [read_empty, read_empty]
  exact k _ _ hu

variable [W.Strict]

private theorem step [DecidableEq ι] {i}
    (hb : F.Bun) (hv : v.Extended) (hh : 0 ≤ h)
    (hf : F.Ex) (kt : Turns F (insert i J) p)
    (a : P.Step Fg J pg i) (b : Q.Step Fr J pr i)
    (k : (P.fire Fg J pg).Spec (Q.fire Fr J pr) (F.over (paid F J p)) v h) :
    (P.fire Fg (insert i J) pg).Spec (Q.fire Fr (insert i J) pr)
      (F.over (paid F (insert i J) p)) v h := by
  intro e u hu
  rw [paid_insert a.fresh] at hu
  have old := kt.sub (Finset.subset_insert ..)
  have kv := (kt.valid i (Finset.mem_insert_self ..)).over (old.subset hf)
  let e₀ := e.bind (setProbe i .bot)
  let e₁ := e.bind (setProbe i .top)
  have z := kv.spec_blend (fun _ hw => hb (old.subset hf hw)) hv hh
    (old.ex hf) b.overEx
    (a.safe e₀).flat (a.safe e₁).flat (b.safe e₀) (b.safe e₁)
    (k e₀) (k e₁) (a.blend e) (b.blend e) hu
  exact z

theorem Spec.fire (k : P.Spec Q F v h)
    (hb : F.Bun) (hv : v.Extended) (hh : 0 ≤ h)
    (hf : F.Ex) (hg : (Fg).Ex) (hr : (Fr).Ex) (kt : Turns F J p)
    (lg : P.Laws Fg) (lr : Q.Laws Fr) (rg : P.Ready Fg J pg) (rr : Q.Ready Fr J pr) :
    (P.fire Fg J pg).Spec (Q.fire Fr J pr) (F.over (paid F J p)) v h := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [paid, fee_empty, pay_zero, over_self]
    exact k.empty
  | @insert i J hi ih =>
    have tg : Turns Fg (insert i J) pg := kt.push W.η
    have tr : Turns Fr (insert i J) pr := kt.push (ν v h)
    have sub := Finset.subset_insert i J
    exact step hb hv hh hf kt
      ⟨hg, tg, rg, hi, lg.fire hg (tg.sub sub) (rg.sub sub)⟩
      ⟨hr, tr, rr, hi, lr.fire hr (tr.sub sub) (rr.sub sub)⟩
      (ih (kt.sub sub) (rg.sub sub) (rr.sub sub))

end Palette
end OAI.NumberTheory.BSD.RADCOM.Trials
