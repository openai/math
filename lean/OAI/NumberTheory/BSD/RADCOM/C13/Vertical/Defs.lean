module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Phase
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Output
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedPenDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13
open Sheet

/-- Vertical system. -/
structure Vertical (T : Tower) (D : Coh) where
  pen : Box → ℝ → Pen T D.C
  cmp : Box → ℝ → HMat ℕ → D.G.Arr
  res : Box → Box → ℝ → HMat ℕ → D.G.Arr
  rad : Box → Nat.Primes → ℝ → ℝ → HMat ℕ → D.G.Arr
  cross : Nat.Primes → ℝ → Box → Box → ℝ → HMat ℕ → D.C.Arr

namespace Vertical

variable {T : Tower} {W D : Coh} {P : GoodSet} {G : QGroup}

section
variable [W.Here] [W.RRegular P] [D.Here] (i : W.Map D) (v : PhaseV T W P G)
    (o : Renew.Output W D P G T)

/-- Original pencil with neutral rank-one unrestricted factor. -/
abbrev model (B : Box) (w : ℝ) : Pen T D.G :=
  ((v.vertical B w).gen.push i.g).prod o.J.gen

/-- Renewed RF, at zero unrestricted width. -/
abbrev base (A : HMat ℕ) : D.C.RF :=
  (o.renew 0 (v.phase A)).fam

variable [D.C.Linear KB]

/-- Specifications for a vertical pencil. -/
structure Valid (V : Vertical T D) (y : Finset ℕ) (x : ℕ) : Prop where
  mixed (B w) : (V.pen B w).IsMixed y {x} 0
  bun (B w) : (V.pen B w).Bun
  grid (B w) {A u : HMat ℕ} : A.DP y → u.Width {x} →
    (V.pen B w).obj (A+u) = (o.renew u (v.phase A)).fam.S B (w + u.diagonal x)
  cmp_iso (B w) : (model i v o B w).Iso (V.pen B w).gen (V.cmp B w)
  cmp_id (B w) {A u : HMat ℕ} : A.DP y → u.Width {x} →
    V.cmp B w (A+u) = ((V.pen B w).gen.obj (A+u)).id
  profile {A : HMat ℕ} (ha : A.DP y) {B : Box} {f}
      (hf : (v.phase A).Test f) (hb : f ≤ B.profile) (w : ℝ) :
    ∃ q, ((V.pen B w).slice {x} A).Hom (o.pen (v.phase A) B f w) q ∧
      ∀ ⦃u : HMat ℕ⦄, u.Width {x} → (q u).Epi ∧
        (D.η.arr (q u)).ker =
          i.g.cut ((v.phase A).slotKer B w f) * (D.η.ob (o.J.obj u)).full
  rad_hom (B p u w) : (V.pen B u).gen.Hom (V.pen B w).gen (V.rad B p u w)
  rad_eq (B p u w) {A : HMat ℕ} : A.DP y →
    V.rad B p u w A = D.η.arr (((base v o A).slot B).rad p u w)
  res_hom (B C w) : (V.pen B w).gen.Hom (V.pen C w).gen (V.res B C w)
  res_eq (B C w) {A : HMat ℕ} : A.DP y →
    V.res B C w A = D.η.arr ((base v o A).res B C w)
  cross_hom {p : Nat.Primes} {d : ℝ} {B C} :
    p ∈ P → 0 ≤ d → Box.Cross p d B C → ∀ w,
      ((V.pen B w).red (D.place p) d).Hom ((V.pen C w).red (D.place p) d) (V.cross p d B C w)
  cross_eq {p : Nat.Primes} {d : ℝ} {B C} :
    p ∈ P → 0 ≤ d → Box.Cross p d B C → ∀ w {A : HMat ℕ}, A.DP y →
      V.cross p d B C w A = (base v o A).cross p d B C w

end

class Service : Prop where
  exists_vertical {T : Tower} [T.Laws]
    {W D : Coh} [W.Coords] [W.TorComplete] [W.Scaled]
    [D.Coords] [D.TorComplete] [D.Scaled]
    {P : GoodSet} [W.RRegular P] [D.RRegular P]
    (i : W.Strong D) [i.Coords] {G : QGroup}
    {old : PhaseRF W P G → Prop} {new : PhaseRF D P G → Prop}
    {v : PhaseV T W P G} {o : Renew.Output W D P G T}
    {y : Finset ℕ} {x : ℕ} :
      x ∉ y → v.Actions y → v.Masks y →
      (∀ ⦃A : HMat ℕ⦄, A.DP y → old (v.phase A)) →
      (∀ ⦃F⦄, new F → F.fam.IsRF P) →
      o.Valid i.toMap old new x → ∃ V : Vertical T D, V.Valid i.toMap v o y x

end Vertical
end OAI.NumberTheory.BSD.RADCOM.C13
