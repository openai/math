module
public import OAI.NumberTheory.EllipticRank.SAM.Price
public import OAI.NumberTheory.EllipticRank.SAM.Turn

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Zig

abbrev Tile (U I : NSA.Obj.{0}) := U ×ᵢ (I ×ᵢ I)
abbrev Key (J : NSA.Obj.{0}) := J ×ᵢ (Bit ×ᵢ Bit)

namespace Std
variable {U I J : Type}

def turn (p : U → Equiv.Perm I) : Equiv.Perm (U × I × I) where
  toFun x := (x.1,x.2.1,p x.1 x.2.2)
  invFun x := (x.1,x.2.1,(p x.1).symm x.2.2)
  left_inv x := by simp
  right_inv x := by simp

def move (p : U → Equiv.Perm I) (c : J → Equiv.Perm U) (k : J × Bool × Bool) :
    Equiv.Perm (U × I × I) :=
  if k.2.1 then turn p
  else if k.2.2 then (Equiv.refl U).prodCongr (.prodComm ..)
  else (c k.1).prodCongr (.refl _)

end Std

variable {U I J : NSA.Obj.{0}}

/-- Cloud U indexes old permutations p. New net on tile (cloud and
two ground locations): move in cloud expander, swap ground locations,
or use old permutation on last location. -/
@[internal] def move (p : Net I U) (c : Net U J) : Net (Tile U I) (Key J) :=
  ★(Std.move p c)

@[internal] def point (u : U) (i j : I) : Tile U I := ipair u (ipair i j)

variable [Testable U] [Nonempty U] [Testable I] [Nonempty I] [Testable J] [Nonempty J]

variable (F : Tile U I → V.Flag)

def air := ravg fun i => ravg fun j => variance fun u => F (point u i j)
def land := ravg fun u => ravg fun i => variance fun j => F (point u i j)

def swap := ravg fun u => ravg fun i =>
  gap (fun j => F (point u j i)) (fun j => F (point u i j))
def turn (p : Net I U) := ravg fun u => ravg fun i => ravg fun j =>
  (F (point u i j)).d (F (point u i (p u j))) ^ 2
def sky (c : Net U J) := ravg fun i => ravg fun j => edge c fun u => F (point u i j)

theorem split (l : Legal F) :
    variance F ≤ 12 * land F + 64 * swap F + 2 * air F := by
  apply (variance_pair F).trans
  apply add_le_add
  · unfold land swap; focus_sum; intro u
    let g (z : I ×ᵢ I) := F (ipair u z)
    apply le_trans (mul_le_mul_of_nonneg_left (variance_pair g) (by norm_num))
    focus_sum; intro i
    have h := variance_slack (fun j => F (point u j i)) (fun j => F (point u i j))
      (a:=1/2) (by norm_num)
    unfold g point at *
    linarith only [h]
  · rw [ravg_pair _]; exact le_rfl

variable (p : Net I U) (c : Net U J) (l : Legal F)

-- sky reorder
theorem sky_eq (l : Legal F) : sky F c =
    ravg fun s => ravg fun u => ravg fun i => ravg fun j =>
      (F (point u i j)).d (F (point (c s u) i j)) ^ 2 := by
  unfold sky edge
  -- blocks (i,j) (s,u)
  rw [ravg_blocks _]

include l

theorem cost : 4 * edge (move p c) F = sky F c + swap F + 2 * turn F p := by
  unfold edge swap turn gap
  rw [sky_eq F c l,ravg_pair _]
  focus_sum; intro s
  rw [ravg_pair _,ravg_bit _,ravg_bit _,ravg_bit _]
  have trip (g : HPerm (Tile U I)) :
      ravg (fun z => (F z).d (F (g z)) ^ 2) =
        ravg fun u => ravg fun i => ravg fun j =>
          (F (point u i j)).d (F (g (point u i j))) ^ 2 := by
    rw [ravg_pair _]; congr; funext; rw [ravg_pair _]; rfl
  rw [trip, trip, trip, trip]
  focus_sum; intro u; focus_sum; intro i; focus_sum; intro j
  have A : move p c (ipair s (ipair (std false) (std false))) (point u i j) =
      point (c s u) i j := by standardize; rfl
  have B : move p c (ipair s (ipair (std false) (std true))) (point u i j) =
      point u j i := by standardize; rfl
  have C (b) : move p c (ipair s (ipair (std true) b)) (point u i j) =
      point u i (p u j) := by standardize; rfl
  rw [A,B,C,C,Flag.d_comm (F (point u j i))]
  ring

/-- To move last location independently of cloud value, change cloud
then change back. -/
theorem leak :
    ravg (fun u => ravg fun i => edge p (fun j => F (point u i j))) ≤
      6 * air F + 4 * turn F p := by
  unfold edge air variance turn
  rw [ravg_first _,ravg_blocks (fun i j v u =>
    (F (point v i j)).d (F (point u i j)) ^ 2)]
  focus_sum; intro v
  rw [ravg_swap _,ravg_swap (fun u i => ravg fun j =>
    (F (point v i j)).d (F (point u i j)) ^ 2)]
  focus_sum; intro i
  let f u j := F (point u i j)
  let g u j := f u (p v j)
  change ravg (fun u => gap (f u) (g u)) ≤
    6 * ravg (fun u => gap (f v) (f u)) + 4 * gap (f v) (g v)
  focus_sum; intro u
  rw [gap_comm (f v)]
  exact gap_shift (p v) (f u) (f v) (by legal) (by legal)

/-- Decompose variance via cloud variance (using cloud expansion),
swap cost and variance on last-location slices. On the slices charge any
expansion defect too. -/
theorem bound {d : G.R} (ex : Expands d V c) (b : ∀ z, (F z).Within 0 1) :
    variance F ≤ₐ[d]
      12 * ravg (fun u => ravg fun i => price p (fun j => F (point u i j))) +
      4000000 * edge (move p c) F := by
  have a : air F ≤ₐ[d] 100 * sky F c := by
    unfold air sky
    focus_sum; intro; focus_sum; intro
    exact ex _ (by legal) (fun _ => b _)
  have s : 0 ≤ swap F := by
    unfold swap; focus_sum; intro; focus_sum; intro; exact gap_nonneg _ _
  have t : 0 ≤ turn F p := by
    unfold turn; focus_sum; intro; focus_sum; intro; focus_sum; intro; exact sq_nonneg _
  have u : 0 ≤ sky F c := by
    unfold sky; focus_sum; intro; focus_sum; intro; exact edge_nonneg _ _
  have eq :
      ravg (fun u => ravg fun i => price p (fun j => F (point u i j))) =
        land F - 100 * ravg (fun u => ravg fun i => edge p (fun j => F (point u i j))) := by
    unfold price land; focus_sum; intro; focus_sum; intro; rfl
  rw [eq]
  trop only [a,s,t,u,leak F p l, cost F p c l, split F l]

end Zig
end OAI.NumberTheory.EllipticRank.SAM
