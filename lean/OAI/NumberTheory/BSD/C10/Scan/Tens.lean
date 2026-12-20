module

public import OAI.NumberTheory.BSD.C10.Scan.Mold
public import OAI.NumberTheory.BSD.Cat.Neutral.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C08.Sections.Conv

/-!
# Tensor of molds

Imposing both molds, i.e. tensor of the cuts and addition of shifts.
Core operations for binary tensor, and definition of the finite tensor.
Key input is tilted convolution in intervals.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.C10.Mold

variable {G : PhaseGroup} {D : Deck G} {X Y : D.A.N.Obj}
  (M : Mold D X) (N : Mold D Y)

def tens : Mold D (X ⊗ₒ Y) := ⟨M.cut ⊗ₛ N.cut, M.shift + N.shift⟩

@[simp] theorem tens_cut : (M.tens N).cut = M.cut ⊗ₛ N.cut := rfl
@[simp] theorem tens_shift : (M.tens N).shift = M.shift + N.shift := rfl

theorem len_tens : len (M.tens N).cut = len M.cut * len N.cut := Cut.len_tens ..

theorem Good.tens {M : Mold D X} {N : Mold D Y} (h : M.Good) (k : N.Good) :
    (M.tens N).Good := h.code.tens k.code

theorem Good.tr_tens {M : Mold D X} {N : Mold D Y} (h : M.Good) (k : N.Good) (z) :
    (M.tens N).tr z = (M.tr z).tens (N.tr z) :=
  Mold.ext (D.tr_tens h.code k.code z) (mul_add ..)

theorem via_tens {X' Y' : D.A.N.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (M.tens N).via (f ⊗ₕ g) = (M.via f).tens (N.via g) :=
  Mold.ext (Hom.map_tens (D.A.nG.map f) (D.A.nG.map g) M.cut N.cut) rfl

theorem via_braid :
    (M.tens N).via (X.braid Y).hom = N.tens M :=
  Mold.ext (map_braid_tens M.cut N.cut) (add_comm ..)

theorem via_assoc {Z} (P : Mold D Z) :
    ((M.tens N).tens P).via (X.assoc Y Z).hom = M.tens (N.tens P) :=
  Mold.ext (map_assoc_tens M.cut N.cut P.cut) (add_assoc ..)

theorem via_unitLeft :
    ((blank D _).tens M).via X.unitLeft.hom = M :=
  Mold.ext (map_unitLeft_tens M.cut) (zero_add _)

theorem via_unitRight :
    (M.tens (blank D _)).via X.unitRight.hom = M :=
  Mold.ext (map_unitRight_tens M.cut) (add_zero _)

@[simp] theorem blank_tens_blank (D : Deck G) (X Y : D.A.N.Obj) :
    (blank D X).tens (blank D Y) = blank D (X ⊗ₒ Y) :=
  Mold.ext Cut.top_tens_top (zero_add _)

section Cyl
variable (Y : D.A.N.Obj)

/-- Tensor with a blank mold. -/
def cyl : Mold D (X ⊗ₒ Y) := M.tens (blank D Y)

@[simp] theorem cyl_cut : (M.cyl Y).cut = M.cut ⊗ₛ ⊤ := rfl
@[simp] theorem cyl_shift : (M.cyl Y).shift = M.shift := add_zero _

theorem len_cyl : len (M.cyl Y).cut = len M.cut * Y.vol := Cut.len_tens_top ..

@[simp] theorem blank_cyl (D : Deck G) (X Y : D.A.N.Obj) :
    (blank D X).cyl Y = blank D (X ⊗ₒ Y) :=
  blank_tens_blank ..

theorem Good.cyl {M : Mold D X} (h : M.Good) (Y) : (M.cyl Y).Good := h.tens (good_blank ..)

theorem Good.tr_cyl {M : Mold D X} (h : M.Good) (Y) (z) :
    (M.cyl Y).tr z = (M.tr z).cyl Y := by
  rw [Mold.cyl, h.tr_tens (good_blank ..), tr_blank]
  rfl

end Cyl

section Tensor

variable {ι : Type} [Fintype ι] {X : ι → D.A.N.Obj} (M : ∀ i, Mold D (X i))

/-- Tensor of molds. -/
def tensor : Mold D (Obj.tensor X) :=
  ⟨Cut.tensor (fun i => (M i).cut), ∑ i, (M i).shift⟩

@[simp] theorem tensor_cut :
    (tensor M).cut = Cut.tensor (fun i => (M i).cut) := rfl

@[simp] theorem tensor_shift :
    (tensor M).shift = ∑ i, (M i).shift := rfl

end Tensor

/-- Input from slope theory, including translated convolution on rectangles. -/
class Laws : Prop where
  good_tens {G : PhaseGroup} {D : Deck G} {X Y : D.A.N.Obj} {U V} :
    (D.A.nb X).Good U → (D.A.nb Y).Good V → (D.A.nb (X ⊗ₒ Y)).Good (U ⊗ₛ V)
  d_tens {G : PhaseGroup} {D : Deck G} {X Y : D.A.N.Obj}
    (M : Mold D X) (N : Mold D Y) {U V} :
    (D.A.nb X).Good U → (D.A.nb Y).Good V →
    (M.tens N).d (U ⊗ₛ V) = M.d U * len V + len U * N.d V
  law_mass {G : PhaseGroup} {D : Deck G} {X : D.A.N.Obj}
    (M : Mold D X) (h : (D.A.nb X).Good M.cut) (p) :
    (M.law p).mass = len M.cut
  law_call {G : PhaseGroup} {D : Deck G} {X : D.A.N.Obj}
    (M : Mold D X) (h : (D.A.nb X).Good M.cut) (p) (t) :
    (M.law p).call t = M.W (-t) p
  law_mean {G : PhaseGroup} {D : Deck G} {X : D.A.N.Obj}
    (M : Mold D X) (h : (D.A.nb X).Good M.cut) :
    (M.law 0).mean = M.d M.cut
  law_tens {G : PhaseGroup} {D : Deck G} {X Y : D.A.N.Obj}
    (M : Mold D X) (N : Mold D Y) (h : (D.A.nb X).Good M.cut) (k : (D.A.nb Y).Good N.cut)
    (p : Penalty X.Cut) (q : Penalty Y.Cut) :
    (M.tens N).law (p.push (· ⊗ₛ ⊤) + q.push (⊤ ⊗ₛ ·)) = M.law p * N.law q

export Laws (good_tens d_tens law_mass law_call law_mean law_tens)

variable [Laws] (h : (D.A.nb X).Good M.cut) (k : (D.A.nb Y).Good N.cut)

include h in
theorem W_eq (t p) : M.W t p = (M.law p).call (-t) := by rw [M.law_call h, neg_neg]

include h in
theorem mom_eq : M.mom = (M.law 0).absMean := by
  rw [Law.absMean_eq, Law.put_eq, M.law_mean h, M.law_call h, neg_zero, mom]
  ring

section

include h k

theorem W_tens (t) (p : Penalty X.Cut) (q : Penalty Y.Cut) :
    (M.tens N).W t (p.push (· ⊗ₛ ⊤) + q.push (⊤ ⊗ₛ ·)) =
      (M.law p * N.law q).call (-t) := by
  rw [(M.tens N).W_eq (good_tens h k), M.law_tens N h k]

theorem W_tens_left (t) (p : Penalty X.Cut) :
    |(M.tens N).W t (p.push (· ⊗ₛ ⊤)) - M.W t p * len N.cut| ≤ len M.cut * N.mom := by
  have e := M.W_tens N h k t p 0
  rw [Penalty.zero_push, add_zero] at e
  rw [e, M.W_eq h, N.mom_eq k, ← M.law_mass h p, ← N.law_mass k 0, mul_comm (M.law p),
    mul_comm _ (N.law 0).mass, mul_comm _ (N.law 0).absMean]
  exact Law.abs_sub_call_mul_le ..

theorem W_tens_right (t) (q : Penalty Y.Cut) :
    |(M.tens N).W t (q.push (⊤ ⊗ₛ ·)) - len M.cut * N.W t q| ≤ M.mom * len N.cut := by
  have e := M.W_tens N h k t 0 q
  rw [Penalty.zero_push, zero_add] at e
  rw [e, N.W_eq k, M.mom_eq h, ← M.law_mass h 0, ← N.law_mass k q]
  exact Law.abs_sub_call_mul_le ..

theorem mom_tens_le :
    (M.tens N).mom ≤ M.mom * len N.cut + len M.cut * N.mom := by
  have e := M.law_tens N h k 0 0
  rw [Penalty.zero_push, Penalty.zero_push, zero_add] at e
  rw [(M.tens N).mom_eq (good_tens h k), e, M.mom_eq h, N.mom_eq k,
    ← N.law_mass k 0, ← M.law_mass h 0]
  exact Law.absMean_mul_le ..

end

theorem d_cyl (Y) {U} (hU : (D.A.nb X).Good U) :
    (M.cyl Y).d (U ⊗ₛ ⊤) = M.d U * Y.vol := by
  have hn := D.A.nb_neutral Y
  rw [cyl, d_tens _ _ hU (D.A.nb Y).good_top, d_blank,
    AC.Bundle.price_top, hn.mass_zero, mul_zero, add_zero]
  rfl

include h

theorem W_cyl (Y) (t) (p : Penalty X.Cut) :
    (M.cyl Y).W t (p.push (· ⊗ₛ ⊤)) = M.W t p * Y.vol := by
  have e := M.W_tens_left _ h (good_blank D Y).good t p
  rw [mom_blank, mul_zero, abs_nonpos_iff, sub_eq_zero] at e
  exact e

theorem mom_cyl (Y) : (M.cyl Y).mom = M.mom * Y.vol := by
  have e := M.W_cyl h Y 0 0
  rw [Penalty.zero_push] at e
  rw [mom, mom, e, cyl_cut, M.d_cyl Y h, sub_mul, mul_assoc]

end OAI.NumberTheory.BSD.C10.Mold
