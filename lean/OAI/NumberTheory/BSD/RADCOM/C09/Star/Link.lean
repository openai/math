module
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Ready
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Sky
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Weaver
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {W : Coh} [W.Strict] {G : QGroup} {a : ℕ}

structure Normal (L : Weaver W G) (R : Rotor W G) : Prop where
  normal (c w) : (L.tape c w).Normal R

/-- Main interface. With a link `h` one can use
`have := h.ready; have := h.shaded`. -/
structure Link (L : Weaver W G) (R : Rotor W G) (S : Sky G a) : Prop
    extends L.Normal R where
  ready : L.Ready
  shaded : L.Shaded
  regular : S.regular = R.price.Regular
  reg (c w) {P} (h : S.regular P) :
    W.Reg (L.tape c w).obj ((L.tape c w).ker P)
  price (c w) {P} (h : S.regular P) :
    S.price w P = -W.deg (L.tape c w).obj ((L.tape c w).ker P)
  layer (c w) {P Q} (hP : S.regular P) (hQ : S.regular Q) (h : P ≤ Q) :
    S.layer w P Q =
      (W.slope (W.cell (L.tape c w).obj ((L.tape c w).ker Q) ((L.tape c w).ker P))).μ
  len_sec {ι : Type} [Finite ι] (c : L.Cloth ι)
      {E : Edges ι (Profile G)} (h : E.Lsc) :
    len (c.sec E) = S.raw E c.width
  deletion {ι : Type} [Finite ι] (c : L.Cloth ι)
      {E : Edges ι (Profile G)} (h : E.Lsc) (F H : ι → Profile G) :
    len (c.sec E ⊓ c.kernels F ⊓ c.shades H) =
      S.raw E (fun i => c.width i - (F i).mass - (H i).mass)
  tendsto_raw {ι : Type} [Finite ι] {E : ℕ → Edges ι (Profile G)}
      {F : Edges ι (Profile G)} (he : ∀ n, (E n).Lsc)
      (hm : ∀ i j, Monotone (fun n => E n i j))
      (hl : ∀ i j z, Tendsto (fun n => E n i j z) atTop (𝓝 (F i j z)))
      {w : ℕ → ι → ℝ} {v : ι → ℝ} (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => S.raw (E n) (w n)) atTop (𝓝 (S.raw F v))

end OAI.NumberTheory.BSD.RADCOM.C09.Weaver
