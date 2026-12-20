module
public import OAI.NumberTheory.BSD.C10.Reactor.Vertical
public import OAI.NumberTheory.BSD.C10.Loss.WOn

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Carrier.Profile
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage MeasureTheory

variable {L M : Stage} [L.Tensor] [M.Tensor] {P : Carrier L M} [M.Full] (π : P.Profile)

abbrev WOn (I : Idx) [Nonempty I] (E : L.Obj) :=
  C10.WOn (π.W I E)

abbrev spectrum (I : Idx) [Nonempty I] (E : L.Obj) :=
  C10.spectrum (π.W I E)

variable [P.Good] [M.TensorFlat] [M.TensorVol] [L.Full]

structure Good : Prop extends π.Vertical where
  W_braid (I J : Idx) [Nonempty I] [Nonempty J] (e : I ≃ J)
      {E T : L.Obj} (f : E ≅ₒ T) (y : QCol J)
      (t : ℝ) (p : Penalty (P.cube I E).Cut) (hp : ∀ u ∈ p, (π.D I E).reg u) :
    π.W J T y t (p.push (P.braid I J e f).cut) =
      π.W I E (y.submatrix e id) t p
  WOn_braid (I J : Idx) [Nonempty I] [Nonempty J] (e : I ≃ J)
      {E T : L.Obj} (f : E ≅ₒ T) (y : QCol J)
      {a b} (hle : a ≤ b) (ha : (π.D I E).reg a) (hb : (π.D I E).reg b)
      (t : ℝ) (p : Penalty (P.cube I E).Cut) (hp : ∀ u ∈ p, (π.D I E).reg u) :
    π.WOn J T y ((P.braid I J e f).cut a) ((P.braid I J e f).cut b)
        t (p.push (P.braid I J e f).cut) =
      π.WOn I E (y.submatrix e id) a b t p
  spectrum_braid (I J : Idx) [Nonempty I] [Nonempty J] (e : I ≃ J)
      {E T : L.Obj} (f : E ≅ₒ T) (y : QCol J)
      {a b} (hle : a ≤ b) (ha : (π.D I E).reg a) (hb : (π.D I E).reg b) :
    π.spectrum J T y ((P.braid I J e f).cut a) ((P.braid I J e f).cut b) =
      π.spectrum I E (y.submatrix e id) a b
  WOn_mapIso (I : Idx) [Nonempty I]
      {E T : L.Obj} (f : E ≅ₒ T) (x : QCol I)
      {a b} (hle : a ≤ b) (ha : (π.D I E).reg a) (hb : (π.D I E).reg b)
      (t : ℝ) (p : Penalty (P.cube I E).Cut) (hp : ∀ u ∈ p, (π.D I E).reg u) :
    π.WOn I T x ((P.mapIso I f).cut a) ((P.mapIso I f).cut b)
        t (p.push (P.mapIso I f).cut) =
      π.WOn I E x a b t p
  spectrum_mapIso (I : Idx) [Nonempty I]
      {E T : L.Obj} (f : E ≅ₒ T) (x : QCol I)
      {a b} (hle : a ≤ b) (ha : (π.D I E).reg a) (hb : (π.D I E).reg b) :
    π.spectrum I T x ((P.mapIso I f).cut a) ((P.mapIso I f).cut b) =
      π.spectrum I E x a b
  spectrum_pi (I : Idx) [Nonempty I] {ι : Type} [Fintype ι]
      (E : ι → L.Obj) (x : QCol I)
      {a b : ∀ i, (P.cube I (E i)).Cut} (hle : a ≤ b)
      (ha : ∀ i, (π.D I (E i)).reg (a i)) (hb : ∀ i, (π.D I (E i)).reg (b i)) :
    π.spectrum I (L.pi E) x (P.cup I E a) (P.cup I E b) =
      ∑ i, π.spectrum I (E i) x (a i) (b i)
  spectrum_whole (I : Idx) [Nonempty I] (E : L.Obj) (x : QCol I) :
    π.spectrum I E x ⊥ ⊤ = (1 : Law).amp E.vol
  spectrum_block (I J : Idx) [Nonempty I] [Nonempty J]
      (E T : L.Obj) (x : QCol I) (y : QCol J)
      {a b c d} (hab : a ≤ b) (hcd : c ≤ d)
      (ha : (π.D I E).reg a) (hb : (π.D I E).reg b)
      (hc : (π.D J T).reg c) (hd : (π.D J T).reg d) :
    π.spectrum (I.sum J) (E ⊗ₒ T) (Matrix.fromRows x y)
        ((P.blk I J E T).corner a b c d) ((P.blk I J E T).box b d) =
      π.spectrum I E x a b * π.spectrum J T y c d
  spectrum_boost (I : Idx) [Nonempty I] (E T : L.Obj) (x : QCol I)
      {a b c d} (hab : a ≤ b) (hcd : c ≤ d)
      (ha : (π.D I E).reg a) (hb : (π.D I E).reg b) :
    π.spectrum I (E ⊗ₒ T) x ((P.bst I E T).corner a b c d) ((P.bst I E T).box b d) =
      (π.spectrum I E x a b).amp (len d - len c)
  WOn_block (I J : Idx) [Nonempty I] [Nonempty J]
      (E T : L.Obj) (x : QCol I) (y : QCol J)
      {a b c d} (hab : a ≤ b) (hcd : c ≤ d)
      (ha : (π.D I E).reg a) (hb : (π.D I E).reg b)
      (hc : (π.D J T).reg c) (hd : (π.D J T).reg d)
      (t : ℝ) (p : Penalty (P.cube I E).Cut) (hp : ∀ u ∈ p, (π.D I E).reg u)
      (hp' : ∀ u ∈ p, u ∈ Set.Icc a b) :
    π.WOn (I.sum J) (E ⊗ₒ T) (Matrix.fromRows x y)
        ((P.blk I J E T).corner a b c d) ((P.blk I J E T).box b d) t
        (p.push (fun u => (P.blk I J E T).corner u b c d)) =
      ∫ s, π.WOn I E x a b (t + s) p ∂(π.spectrum J T y c d).μ

end OAI.NumberTheory.BSD.C10.Carrier.Profile
