module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Op
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AccurateArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroAPI

/-!
# Row operations on sensor slots

We package the use of `Accurate` with equations that hold over the p-adic
integers as `Says` (and `Writes` in degree zero). Row operations are
available on every arch-listening slot, where they are represented
by the Betti-sectored matrix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {x y z : Wrd I} {S : Sense R p I}
variable {ps qs : List (Cut (STw p I))}

namespace Sense
variable {K K' : WKey I → Prop} {d d' : STw p I}

abbrev Saying (p : Nat.Primes) (x y : Wrd I) :=
  (I → GQ) → Matrix y.ι x.ι ℤ_[p]

def Says (S : Sense R p I) (K : WKey I → Prop)
    (f : Sat (S.slot x ps) (S.slot y ps) d) (M : Saying p x y) : Prop :=
  S.Shows K f (fun g => (M g).map (PadicInt.toZModPow S.n))

def Writes (S : Sense R p I) (K : WKey I → Prop)
    (f : S.slot x ps ⟶ S.slot y ps) (M : Saying p x y) : Prop :=
  S.Says K (Sat.ofNat f) M

variable {M M' : Saying p x y}
variable {T : (I → GQ) → Prop}

namespace Says

variable {f g : Sat (S.slot x ps) (S.slot y ps) d}

lemma eq (h : S.Says K f M) (h' : S.Says K g M') (acc : S.Accurate K ps T)
    (k : ∀ a, T a → M a = M' a) : f = g :=
  acc.eq h h' (fun a t => congrArg (Matrix.map · _) (k a t))

lemma eval {a : WOp x y} (ha : a.Heard S ps) (k : ∀ m ∈ a.keys, K m) :
    S.Says K (a.eval S ps) (a.mat p) :=
  ha.shows k

lemma mono (h : S.Says K f M) (k : ∀ m, K m → K' m) :
    S.Says K' f M :=
  Shows.mono h k

lemma relax (h : S.Says K f M) (l : d ≤ d') :
    S.Says K (f.relax l) M :=
  Shows.relax h _

lemma writes (h : S.Says K f M) (l : d ≤ 0) :
    S.Writes K (f.relax l).nat M := by
  rw [Writes,Sat.ofNat_nat]
  exact h.relax _

lemma zero : S.Says K (0 : Sat (S.slot x ps) (S.slot y ps) d) 0 := by
  simp only [Says,Pi.zero_apply, Matrix.map_zero, map_zero]
  exact Shows.zero

lemma id : S.Says K (Sat.id (S.slot x ps)) 1 := by
  simp only [Says, Pi.one_apply, Matrix.map_one, map_zero, map_one]
  exact Shows.id

lemma add (h : S.Says K f M) (k : S.Says K g M') :
    S.Says K (f+g) (M+M') := by
  simp only [Says, Pi.add_apply, Matrix.map_add _ (map_add (PadicInt.toZModPow (p:=p) S.n))]
  exact Shows.add h k

lemma zsmul (h : S.Says K f M) (n : ℤ) :
    S.Says K (n • f) (n • M) := by
  simp only [Says,Pi.smul_apply,Matrix.map_smul _ _ (map_zsmul (PadicInt.toZModPow (p:=p) S.n) n)]
  exact Shows.zsmul h _

lemma comp {N : Saying p y z} {g : Sat (S.slot y ps) (S.slot z ps) d'}
    (h : S.Says K f M) (k : S.Says K g N) :
    S.Says K (f.comp g) (fun u => N u * M u) := by
  simp only [Says, Matrix.map_mul]
  exact Shows.comp h k

end Says
namespace Writes

variable {f g : S.slot x ps ⟶ S.slot y ps}

lemma eq (h : S.Writes K f M) (k : S.Writes K g M') (acc : S.Accurate K ps T)
    (m : ∀ a, T a → M a = M' a) : f = g := by
  simpa using congrArg Sat.nat (Says.eq h k acc m)

lemma ink (h : S.Writes K f M) : S.Says K (Sat.ofNat f) M := h

lemma id : S.Writes K (𝟙 (S.slot x ps)) 1 := by
  rw [Writes,Sat.ofNat_id]
  exact Says.id

lemma zero : S.Writes K (0 : S.slot x ps ⟶ S.slot y ps) 0 := by
  unfold Writes
  convert Says.zero
  ext1; simp

lemma add (h : S.Writes K f M) (k : S.Writes K g M') :
    S.Writes K (f+g) (M+M') := by
  unfold Writes
  convert h.ink.add k.ink
  ext1; simp

lemma zsmul (h : S.Writes K f M) (n : ℤ) :
    S.Writes K (n • f) (n • M) := by
  unfold Writes
  convert h.ink.zsmul n
  ext1; simp

lemma comp {N : Saying p y z} {g : S.slot y ps ⟶ S.slot z ps}
    (h : S.Writes K f M) (k : S.Writes K g N) :
    S.Writes K (f ≫ g) (fun u => N u * M u) := by
  rw [Writes, Sat.ofNat_comp]
  exact (h.ink.comp k.ink).relax _

lemma sum {α : Type*} {M : α → Saying p x y}
    {f : α → (S.slot x ps ⟶ S.slot y ps)}
    (h : ∀ i, S.Writes K (f i) (M i)) (t : Finset α) :
    S.Writes K (∑ i ∈ t, f i) (fun u => ∑ i ∈ t, M i u) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma mono (h : S.Writes K f M) (k : ∀ m, K m → K' m) :
    S.Writes K' f M :=
  h.ink.mono k

end Writes
end Sense

namespace WOp

/-- Cached as a morphism in degree zero. -/
def still (a : WOp x y) (S : Sense R p I) (ps)
    (h : a.cost ≤ 0) : S.slot x ps ⟶ S.slot y ps :=
  ((a.eval S ps).relax (map_nonpos (STw.ofTT p) h)).nat

lemma Heard.writes {a : WOp x y} (ha : a.Heard S ps) (h : a.cost ≤ 0)
    {K : WKey I → Prop} (k : ∀ m ∈ a.keys, K m) :
    S.Writes K (a.still S ps h) (a.mat p) :=
  (Sense.Says.eval ha k).writes _

@[reassoc]
lemma Heard.res_hom {a : WOp x y} (ha : a.Heard S ps) (h : a.cost ≤ 0)
    (e : S.Restr ps qs) :
    S.res x e ≫ a.still S qs h = a.still S ps h ≫ S.res y e := by
  ext1
  funext u
  exact ha.res_eval e u u (by simpa using add_le_add_left (map_nonpos (STw.ofTT p) h) u)

variable {j : I}

omit [Finite I] [LinearOrder I]

lemma rowAt_avail (h : x.axes ⊆ {j}) (i : x.ι) (c : Cut ℝ) :
    (rowAt x j i c).Avail :=
  (bettiOut_avail h c).comp (uniform_avail (.base ..))

lemma colAt_avail (h : x.axes ⊆ {j}) (i : x.ι) (c : Cut ℝ) :
    (colAt x j i c).Avail :=
  (uniform_avail (.base ..)).comp (bettiIn_avail h c)

end WOp

namespace Sense

abbrev HearBand (S : Sense R p I) (ps : List (Cut (STw p I))) (j : I) :=
  S.Listens ps (.pin j (.infinite ()) 0)

variable {j : I}

lemma HearBand.acc (h : S.HearBand ps j) :
    S.Accurate (WKey.InArch {j}) ps (fun _ => True) :=
  S.accurate_arch (fun i hi => by obtain rfl : i = j := hi; exact h)

lemma HearBand.heard_row (h : S.HearBand ps j) (hx : x.axes ⊆ {j}) (i) (c) :
    (WOp.rowAt x j i c).Heard S ps :=
  (WOp.single_rowAt _ _ _ _).heard ((WOp.rowAt_avail hx i c).ready S) h

lemma HearBand.heard_col (h : S.HearBand ps j) (hx : x.axes ⊆ {j}) (i) (c) :
    (WOp.colAt x j i c).Heard S ps :=
  (WOp.single_colAt _ _ _ _).heard ((WOp.colAt_avail hx i c).ready S) h

lemma HearBand.row_raw (h : S.HearBand ps j) (hx : x.axes ⊆ {j}) (i) (c) :
    S.Writes (WKey.InArch {j}) ((WOp.rowAt x j i c).still S ps (by simp))
      ((WOp.rowAt x j i c).mat p) :=
  (h.heard_row hx i c).writes _ (by simp [WOp.rowAt])

abbrev prismR (S : Sense R p I) (ps) (x : Wrd I) (j : I) (i : x.ι) : S.slot x ps ⟶ S.slot 1 ps :=
  (WOp.rowAt x j i 0).still S ps (by simp)

abbrev prismC (S : Sense R p I) (ps) (x : Wrd I) (j : I) (i : x.ι) :
    S.slot 1 ps ⟶ S.slot x ps :=
  (WOp.colAt x j i 0).still S ps (by simp)

namespace HearBand
variable (h : S.HearBand ps j) (hx : x.axes ⊆ {j})
include h hx

lemma row (i) :
    S.Writes (WKey.InArch {j}) (S.prismR ps x j i)
      ((WOp.rowAt x j i 0).mat p) :=
  h.row_raw hx i 0

lemma col (i) :
    S.Writes (WKey.InArch {j}) (S.prismC ps x j i)
      ((WOp.colAt x j i 0).mat p) :=
  (h.heard_col hx i 0).writes _ (by simp [WOp.colAt])

lemma row_eq (i) (c) :
    S.prismR ps x j i = (WOp.rowAt x j i c).still S ps (by simp) :=
  (h.row hx i).eq (h.row_raw hx i c) h.acc (by simp [WOp.mat_rowAt])

@[reassoc]
lemma col_row (i k) :
    S.prismC ps x j k ≫ S.prismR ps x j i = if i = k then 𝟙 _ else 0 := by
  have w := (h.col hx k).comp (h.row hx i)
  split_ifs with he
  · exact w.eq .id h.acc (by simp [WOp.mat_row_col,he])
  · exact w.eq .zero h.acc (by simp [WOp.mat_row_col,he])

lemma total :
    ∑ i, S.prismR ps x j i ≫ S.prismC ps x j i = 𝟙 _ :=
  (Writes.sum (fun i => (h.row hx i).comp (h.col hx i)) _).eq .id h.acc
    (fun _ _ => WOp.mat_col_row ..)

@[reassoc]
lemma res_row (i) (e : S.Restr ps qs) :
    S.res x e ≫ S.prismR qs x j i = S.prismR ps x j i ≫ S.res 1 e :=
  (h.heard_row hx i 0).res_hom _ e

@[reassoc]
lemma res_col (i) (e : S.Restr ps qs) :
    S.res 1 e ≫ S.prismC qs x j i = S.prismC ps x j i ≫ S.res x e :=
  (h.heard_col hx i 0).res_hom _ e

lemma coeff_row (hy : y.axes ⊆ {j}) (f : Matrix y.ι x.ι ℤ)
    (hk : x.coeff.IsKEquivariant y.coeff f)
    (hf : (WAtom.coeff x y f).op.Ready S) (k : y.ι) :
    (WAtom.coeff x y f).op.still S ps (by simp) ≫ S.prismR ps y j k =
      ∑ i, f k i • S.prismR ps x j i := by
  have heard : (WAtom.coeff x y f).op.Heard S ps := ⟨hf, by simp⟩
  exact ((heard.writes _ (K := WKey.InArch {j}) (by simp)).comp (h.row hy k)).eq
    (Writes.sum (fun i => (h.row hx i).zsmul (f k i)) _) h.acc
    (fun a _ => WOp.mat_row_coeff _ _ _ _ _ _ hk _)

end HearBand
end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
