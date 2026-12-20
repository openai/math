module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Padded
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Diag
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal

open Sheet

variable {T : Tower} {C D : Sheet}
local notation "R" => WallDom.rat

/-- The axes from which we transfer, and to which. -/
structure Pairable (l r : Finset ℕ) : Prop where
  disj : Disjoint l r
  card : l.card = r.card
  color ⦃i j⦄ : i ∈ l → j ∈ r → color i = color j

/-- Laws of a marker action on `s`, on a wall system on `p`. -/
structure Acts [C.Linear KB] (p s : Finset ℕ) (W : WallRep C ℤ)
    (m : MarkMap T C) : Prop where
  laws : W.MarkLaws (R p) (R s).Valid m
  linear : W.MarkLinear (R p) m
  cover : W.MarkCover (R p) (R s).Valid m

section Coupling

/-- Tensor a system on the left. -/
def tensor [C.Tensor] (S : C.Ob) (W : WallRep C ℤ) : WallRep C ℤ where
  X A := S * W.X A
  d p A := S.id * W.d p A

/-- Spectator together with marker on the main block, and on the main plus
trailing blocks. Compatible with splitting off the trailing block. -/
structure Spectator [C.Length] [C.Tensor] [C.Linear KB] (r t : Finset ℕ) (Y : TensorWalls C)
    (S : C.Ob) (m n : MarkMap T C) : Prop where
  rk : S.rk = 1
  short : Acts r r (tensor S (Y.wall r)) m
  long : Acts (r ∪ t) r (tensor S (Y.wall (r ∪ t))) n
  split {A B H u} :
    (R r).Valid A → (R t).Valid B → (R r).Valid H → u ∈ T.H H →
    S.id * Y.mul r t (A + H) B ⊚ m H A u * (Y.X t B).id =
      n H (A + B) u ⊚ S.id * Y.mul r t A B

/-- Existence in a rank ultrapower. -/
def HasSpectator [UPTheory] [C.Length] [C.Tensor] [C.Rectangle]
    [C.ProductLength] [C.Ab] [C.Biexact] [C.Linear KB] (T : Tower)
    (r t : Finset ℕ) (Y : TensorWalls C) : Prop :=
  ∃ U : Ultrafilter (ℕ × ℕ), FreeUl U ∧
  ∃ S m n, Spectator (T := T) r t (Y.map (UP.diag U C)) S m n

class First [UPTheory] : Prop where
  transfer {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab]
    [C.Tensor] [C.Rectangle] [C.ProductLength] [C.Biexact]
    [C.Linear KB] [C.Compatible KB]
    {l r t : Finset ℕ} {Y : TensorWalls C} {pool : Set ℕ}
    {U : Ultrafilter ℕ} {W : C05.Padded T (UP U (fun _ => C))} :
    Pairable l r → Disjoint l t → Disjoint r t → ↑(r ∪ t) ⊆ pool → Y.IsStd pool false →
    W.IsExtension l (r ∪ t) (Y.map (UP.diag U C)) → HasSpectator T r t Y

end Coupling

section Narrow

def eps (i : ℕ) : ℝ := (i + (1:ℝ))⁻¹

theorem eps_pos (i) : 0 < eps i := by unfold eps; positivity
theorem eps_rat (i) : RatReal (eps i) := by simp [eps]

def thin (l : Finset ℕ) (i : ℕ) : HMat ℕ := eps i • HMat.diagId l

def scale (l : Finset ℕ) (i : ℕ) : ℝ := (eps i ^ l.card)⁻¹

theorem scale_pos (l i) : 0 < scale l i := inv_pos.mpr (pow_pos (eps_pos i) _)

variable [C.Length] [D.Length]

/-- Limit at widths narrow on the left. -/
def narrow [UPTheory] (U : Ultrafilter ℕ) (l : Finset ℕ) (W : ℕ → WallRep C ℤ) :
    WallRep (UP U (fun _ => C)) ℤ where
  X A := UP.ob U (fun i => (W i).X (thin l i + A))
  d p A := UP.arr U (fun i => (W i).d p (thin l i + A))

/-- Translated standard system. `b` is the offset **added** to the width
in computing lengths. -/
structure Shifted (N : WallRep D ℤ) (p : Finset ℕ) (c : ℝ) (b : HMat ℕ) : Prop where
  laws : N.Laws (R p)
  cover : N.Cover (R p)
  rk {A} : (R p).Valid A → (N.X A).rk = c * ((b + A).restr p).detP

variable [UPTheory]

/-- The compatibility needed between a functor and a rank
ultrapower of that functor. -/
structure Lift (U : Ultrafilter ℕ) (F : C.Map D)
    (G : (UP U (fun _ => C)).Map (UP U (fun _ => D))) : Prop where
  fits {X} : UP.Fits U X → UP.Fits U (fun i => F.ob (X i))
  ob {X} : UP.Fits U X → G.ob (UP.ob U X) = UP.ob U (fun i => F.ob (X i))
  arr {f} : UP.FitsArr U f → G.arr (UP.arr U f) = UP.arr U (fun i => F.arr (f i))

/-- Marker on a rank ultrapower obtained by diagonal transfer to block `r`.
It preserves through-packet kernels: here stated more generally as
preserving images of arbitrary translated systems, after applying
any rank-compatible exact functor. -/
structure Transfer [C.Ab] [C.Linear KB] (U : Ultrafilter ℕ)
    (l r : Finset ℕ) (W : ℕ → WallRep C ℤ) (m : ℕ → MarkMap T C)
    (n : MarkMap T (UP U (fun _ => C))) : Prop where
  acts : Acts r r (narrow U l W) n
  preserves {D : Sheet} [D.Length] [D.Ranked] [D.Ab]
    (F : C.Map D) [F.Total] [F.PP]
    (G : (UP U (fun _ => C)).Map (UP U (fun _ => D))) [G.Total]
    (lift : Lift U F G)
    {b : HMat ℕ} (hb : (R r).Valid b) {c : ℝ} (hc : 0 ≤ c)
    {N : ℕ → WallRep D ℤ} (std : ∀ i, Shifted (N i) (l ∪ r) (scale l i * c) b)
    {f : ℕ → HMat ℕ → D.Arr}
    (hom : ∀ i, (N i).Hom (R (l ∪ r))
      ⟨fun A => F.ob ((W i).X A), fun p A => F.arr ((W i).d p A)⟩ (f i))
    (kept : ∀ i ⦃A H u⦄, (R r).Valid A → (R l).Valid H → u ∈ T.H H →
      (F.arr (m i H (thin l i + A) u)).map (f i (thin l i + A)).im ≤
        (f i (thin l i + A + H)).im)
    {A H u} :
    (R r).Valid A → (R r).Valid H → u ∈ T.H H →
    (G.arr (n H A u)).map (UP.cut U (fun i => (f i (thin l i + A)).im)) ≤
      UP.cut U (fun i => (f i (thin l i + (A + H))).im)

end Narrow

/-- Final diagonal transfer to the rank ultrapower, preserving images of
translated systems. -/
class Second [UPTheory] : Prop where
  transfer {T : Tower} [T.Laws] {C : Sheet} [C.Length] [C.Ranked] [C.Ab] [C.Linear KB]
    (U : Ultrafilter ℕ) [FreeUl U] {l r : Finset ℕ}
    {W : ℕ → WallRep C ℤ} {m : ℕ → MarkMap T C} :
    Pairable l r → (∀ i, (W i).IsRat (l ∪ r) (scale l i)) →
    (∀ i, Acts (l ∪ r) l (W i) (m i)) → ∃ n, Transfer U l r W m n

end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal
