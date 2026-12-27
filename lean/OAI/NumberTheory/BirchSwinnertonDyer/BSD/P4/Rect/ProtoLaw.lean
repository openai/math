module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Eaves.EavesTest

/-!

# Rows of the horizontal prototype

At positive grade j, test by rows annihilating lower pole grades.
These separate, and read both ordinary projections and change maps.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Log

open Stem

variable {C : Context} {S T : Stem C} {P : Pool C} {s : Set ℝ}
variable {V Y : Primary} {p : Nat.Primes} {k : ℕ}

lemma Stem.row_high (S : Stem C) (P : Pool C) (Y : Primary) (p : Nat.Primes)
    (l : Y.height < k) (u) : S.row P Y p k u = 0 := by
  unfold row listen
  exact Finset.sum_eq_zero (fun i _ => by
    rw [down_lt (lt_of_le_of_lt (high i) l), Proj.Hom.toFinite,
      Functor.map_zero, Knot.map_zero₁])

lemma Stem.row_zero (S : Stem C) (P : Pool C) (Y : Primary) (p : Nat.Primes) (k : ℕ) :
    S.row P Y p k 0 = 0 := by simp [row,listen]

namespace FreshZone

variable (z : FreshZone P s) (a : S.Alive s)
include z a

lemma row_ext {A : Raw (C.R.F p)} {f g : A ⟶ (S.prototype P Y).toFinite p}
    (e : ∀ k, 0 < k → k ≤ Y.height → ∀ u, Y.Silent p (k-1) u →
      f ≫ S.row P Y p k u = g ≫ S.row P Y p k u) :
    f = g :=
  sub_eq_zero.mp (Eaves.test z a (fun k l b u h => by
    rw [Preadditive.sub_comp,e k l b u h, sub_self]))

lemma row_extQ {A : Raw C.R.AQ} {f g : A ⟶ S.prototype P Y} (p : Nat.Primes)
    (e : ∀ k, 0 < k → k ≤ Y.height → ∀ u, Y.Silent p (k-1) u →
      f.toFinite p ≫ S.row P Y p k u = g.toFinite p ≫ S.row P Y p k u) :
    f = g := by
  have := Raw.faithful_baseChange _ (C.R.af_injective p)
  exact (Raw.baseChange (C.R.af p)).map_injective (z.row_ext a e)

variable {u : Module.Dual ℚ_[p] (Y.dR p)}

section
variable {n : ℕ} {M : Raw C.R.AQ} {H : Knot (S.q n) (P.D Y).rational M}

/-- Row formula for projection in arbitrary knot coordinates. -/
lemma shot_leads (h : Y.height ≤ n) (hk : 0 < k) (hu : Y.Silent p (k-1) u) :
    (S.shot P Y H).toFinite p ≫ S.row P Y p k u =
    (H.push _).map (Knot.waist _ _) ((S.down n k).toFinite p) ((P.jetD Y p).row u) := by
  rw [shot,row,Eaves.pour_listen z a H _ hk (Eaves.muted_row P hu)
    (fun i l => (not_lt_of_ge ((high i).trans h) l).elim)]
  have e : Proj.Hom.toFinite (𝟙 (P.D Y).rational) p = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [e,Category.id_comp]

lemma shot_row {j : Pool.Native C Y (S.q n) M} (r : P.Reads j H)
    (h : Y.height ≤ n) (hk : 0 < k) (l : k ≤ n) (hu : Y.Silent p (k-1) u) :
    (S.shot P Y H).toFinite p ≫ S.row P Y p k u =
      j p u ≫ (S.res l).toFinite p := by
  rw [z.shot_leads a h hk hu,down_eq l, ← r.read,
    Eaves.post (Pool.simple_unit_finite C p),Category.id_comp]
end

lemma link_row (b : T.Alive s) (f : S.Links T)
    (hf : ∀ j, 0 < j → j ≤ Y.height → (f j).over (C.inBlockQ s))
    (ef : ∀ j (l : k ≤ j), j ≤ Y.height → f j ≫ T.res l = S.res l ≫ f k)
    (u : Module.Dual ℚ_[p] (Y.dR p)) :
    (S.link T P Y f).toFinite p ≫ T.row P Y p k u =
      S.row P Y p k u ≫ (f k).toFinite p :=
  Eaves.link_listen z a b f hf ef ((P.jetD_over Y p).row u)

lemma hand_row (g : V ⟶ Y) (hk : 0 < k) (hu : Y.Silent p (k-1) u) :
    (S.hand P g).toFinite p ≫ S.row P Y p k u =
      S.row P V p k ((Primary.dRMap p g).dualMap u) := by
  rw [hand,row,row,Eaves.tread_listen z a ((Pool.shows_mapD C g).over P)
    (P.follows_mapD g) hk (Eaves.muted_row P hu)]
  apply congrArg (S.listen P V p k)
  apply (P.jetD V p).col_ext
  intro v
  rw [P.jetD_mapD_assoc, Columns.col_row, Columns.col_row]
  rfl

end FreshZone
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
