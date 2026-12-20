module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Agg
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Rect
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Exchange
public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Scalars

/-!
# Axial endomorphism codes, and exchange from rectangles
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.XY
namespace Sharp

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG

variable {Ω : Type*} {C : Ω → Sheet} {D : Sheet}
variable [∀ ω, (C ω).Linear KB] [D.Linear KB]
variable {X : (ω : Ω) → (C ω).Ob} {W : D.Ob}
variable {gr : GrAssign X W}
variable [∀ ω, (C ω).Length] [D.Length]
variable {Λ : Type} [Fintype Λ] {sel : Selector W.End Λ} {T : Λ → BMat}
variable {ops : (ω : Ω) → GaugeOp (X ω) (Fin 2)}
variable (h : Sharp gr ops sel T)
variable {b : ℕ} (hb : Long T b)
open scoped Classical

def U (i : Fin 2) (c : Γ) (n : ℕ) : Set (Γ → W.End) :=
  {x | Agg sel (h.ax i c n) x}

variable [GaugeOp.SecService] [D.Ranked] [D.Ab]
include hb

lemma code_U (i c) {n} (hn : b ≤ n) : Code n (h.U i c n) where
  ext hx hy _ hc := Agg.ext (h.ax_sep hb i c hn hc) hx hy
  onto hc x := by
    refine Agg.fill x ?_
    intro t y hy
    exact (h.ax_perfect hb i c hn t).op_fill
      (h.ax_sep hb i c hn hc t) (by rw [axD, sub_add_cancel, hc]) y hy
  zero := Agg.zero
  add := Agg.add
  mul := Agg.right

lemma transfer_U (p : W.End) (hc : sel.Commutes p) (hk : gr.Keeps p) (i c) :
    Transfers b (h.U i c) (h.U i c) (fun _ => p) := by
  intro S hs x hx y
  have code := h.code_U hb i c hs
  exact code.intertwine code _ (fun f hf => Agg.const hf p hc
    (fun _ _ => hk.grSec ops ..)) rfl hx y

lemma high_U [CodeFacts] (i c) : High ecBase b (h.U i c) where
  code := h.code_U hb i c
  mult {d n f g} hd hf hg := by
    refine Agg.scale hf g ?_
    intro t R inst
    exact h.valid.mul_grSec ops (ax_twist (h.symm t) ..) (hb.ax_pos hd ..).pos
      (ax_twist (h.symm t) ..) (hb.ax_pos (by omega) ..).pos (by
        rw [show axL (T t) i c (d+n) - axL (T t) i c d = n • theta by
          rw [axL, axL, add_smul]; abel]
        exact hg) _ _ R

lemma rectangle {R S : Finset Γ} (hr : b ≤ R.card) (hs : b ≤ S.card)
    (data : Tor2 → W.End) :
    ∃ f : Tor2 → W.End,
      (∀ y, (fun x => f ![x,y]) ∈ h.U 0 y R.card) ∧
      (∀ x, (fun y => f ![x,y]) ∈ h.U 1 x S.card) ∧
      ∀ x ∈ R, ∀ y ∈ S, f ![x,y] = data ![x,y] := by
  let d : Size := ![R.card,S.card]
  have hd : ∀ i, b ≤ d i := by intro i; fin_cases i; exact hr; exact hs
  have ex : ∃ f, Agg sel (h.plane d) f ∧ ∀ z ∈ boxSites R S, f z = data z := by
    refine Agg.fill data ?_
    intro t g hg
    obtain ⟨sep,c⟩ := h.plane_box hb hd (R := R) (S := S) rfl rfl t
    exact (h.plane_perfect hb hd t).op_fill sep c g hg
  obtain ⟨f,hf,he⟩ := ex
  refine ⟨f,fun y t z => ?_,fun x t z => ?_,fun x hx y hy => he _ (pair_box hx hy)⟩
  · have p := h.plane_ax hb hd (hf t z) 0 y
    simp only [hor] at p
    exact p
  · have p := h.plane_ax hb hd (hf t z) 1 x
    simp only [vert] at p
    exact p

lemma grid [CodeFacts] : XY.Grid ecBase b (h.U 0) (h.U 1) where
  row := h.high_U hb 0
  col := h.high_U hb 1
  exchange R hr s hs t S hc u hu v := by
    have col (x) := h.code_U hb 1 x hc
    refine (col s).intertwine (col t) (fun y => coeff (h.U 0 y R.card) R s t) ?_ rfl hu v
    intro w hw
    obtain ⟨f,row,hcol,he⟩ :=
      h.rectangle hb hr hc (fun z => if z 0 = s then w (z 1) else 0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he
    have hit := (col s).ext (hcol s) hw (D := S) rfl
      (fun y hy => (he s hs y hy).trans (ite_eq_left rfl))
    have miss (x) (hx : x ∈ R) (ne : x ≠ s) :=
      (col x).ext (hcol x) (col x).zero (D := S) rfl
        (fun y hy => (he x hx y hy).trans (ite_eq_right ne))
    refine Set.mem_of_eq_of_mem ?_ (hcol t)
    funext y
    exact (congrArg (_ * ·) (congrFun hit y)).symm.trans
      ((h.code_U hb 0 y hr).by_site (row y) rfl s
        (fun x hx ne => congrFun (miss x hx ne) y) t).symm

end Sharp
end OAI.NumberTheory.BSD.RADCOM.C11.XY
