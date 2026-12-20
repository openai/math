module
public import OAI.NumberTheory.EllipticRank.SAM.Gossip

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

open scoped Clock
open Classical

-- cf Flags/Score d₁
theorem d_sq_bracket {X Y : V.Flag} {a : ℝˢ} (m : G.Mod a)
    (l : X ≤ Y.shift a m) (r : Y ≤ X.shift a m) :
    X.d Y ^ 2 ≤ G.res a ^ 2 * V.dim := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [x.d_sq y, ← F.sum_mass]
  focus_sum
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|e
  · rw [← e]; simp
  apply mul_le_mul_of_nonneg_right _ e.le
  have p := (x.le_iff (y.shift _ m)).mp l i e
  have q := (y.le_iff (x.shift _ m)).mp r i e
  simp only [Frame.Code.val_shift] at p q
  rw [Frame.Code.res_eq,Frame.Code.res_eq]
  rw [sq_le_sq]; rtrop only [x.mod i, y.mod i,m,p,q]

theorem d_sq_unit {X Y : V.Flag} (x : X.Within 0 1) (y : Y.Within 0 1) :
    X.d Y ^ 2 ≤ V.dim := by
  have h {X Y : V.Flag} (x : X.Within 0 1) (y : Y.Within 0 1) : X ≤ Y.shift 1 := by
    intro t; rw [Flag.cut_shift]
    rcases lt_or_ge 1 t with l|l
    · rw [x.high l]; exact bot_le
    · rw [y.low (sub_nonpos.mpr l)]; exact le_top
  simpa using d_sq_bracket G.mod_one (h x y) (h y x)

abbrev Holds (g : V ⟶ₕ V) (X : V.Flag) := ∀ t, g.image (X.cut t) ≤ X.cut t

@[internal] def tick (m k : ℕˢ) : ℝˢ := ★((k:ℝ)/m)
abbrev Rung (M : ℕˢ) := HFin (M+1)
@[internal] def rung (M k : ℕˢ) : Rung M := ★(⟨min k M,by omega⟩)

variable {M : ℕˢ}
instance : Nonempty (HFin (M+1)) := ⟨rung M 0⟩

/-- Mark cuts U k for scores k/m, using through k=m. -/
structure Marks (m : ℕˢ) (U : ℕˢ → V.Sub) : Prop where
  pos : 0 < m
  lic : Legal U
  mono : Antitone U
  zero : U 0 = ⊤

namespace Marks
variable {m : ℕˢ} {U : ℕˢ → V.Sub} (mu : Marks m U)
include mu

@[internal] def stepAt (m : ℕˢ) (j : Rung M) := min (hval j) m

theorem mod (j : Rung M) : G.Mod (tick m (stepAt m j)) := by
  have mp := mu.pos
  have : 0 ≤ tick m (stepAt m j) ∧ tick m (stepAt m j) ≤ 1 := by
    standardize with mp; exact ⟨by positivity, (div_le_one (by positivity)).mpr
      (by exact_mod_cast min_le_right _ _)⟩
  trop

variable (M) [G.Small (Rung M)]

theorem span : (⋁ₕ j : Rung M, U (stepAt m j)) = ⊤ := by
  apply top_unique; apply le_trans _ (Sub.le_join _ (rung M 0))
  rw [show stepAt m (rung M 0) = 0 by standardize; simp, mu.zero]

def flag : V.Flag :=
  have := mu.lic
  Flag.span _ _ (mod mu) (span M mu)

omit mu in
@[legal] theorem legal_flag : Legal (@flag G kx C) := by unfold flag; legal

/-- Presentation by marked scores. -/
structure Shows (m : ℕˢ) (U : ℕˢ → V.Sub) (X : V.Flag) : Prop extends Marks m U where
  cut_le {t S} : X.cut t ≤ S ↔ ∀ k ≤ m, t ≤ tick m k → U k ≤ S

theorem shows (le : m ≤ M) : Shows m U (mu.flag M) where
  toMarks := mu
  cut_le := by
    intro t S; rw [flag,Flag.cut_span_le]; constructor
    · intro h k km
      have e : stepAt m (rung M k) = k := by standardize with km le; dsimp; omega
      simpa only [e] using h (rung M k)
    · exact fun h j => h _ (min_le_right ..)

omit mu
variable {X : V.Flag} (s : Shows m U X)
include s

theorem Shows.within : X.Within 0 1 where
  low h := top_unique <| s.zero ▸ s.cut_le.mp le_rfl 0 s.pos.le
    (h.trans (by standardize; simp))
  high h := bot_unique <| s.cut_le.mpr fun k km l =>
    ((h.trans_le l).not_ge (by
      have p := s.pos; standardize with p km
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast km))).elim

theorem Shows.holds {g : V ⟶ₕ V} (h : ∀ k, g.image (U k) ≤ U k) : Holds g X := by
  intro t; rw [Hom.image_le,s.cut_le]
  intro k km l; rw [←Hom.image_le]
  exact (h k).trans (s.cut_le.mp le_rfl k km l)

theorem Shows.witness {a : ℝˢ} (l : a ≤ 1) :
    ∃ k ≤ m, a ≤ tick m k ∧ X.cut a ≤ U k := by
  obtain ⟨k,km,h,min⟩ : ∃ k ≤ m, a ≤ tick m k ∧ ∀ j, a ≤ tick m j → k ≤ j := by
    have p := s.pos
    standardize with p l
    have endp : a ≤ (m:ℝ)/m := by rwa [div_self (by positivity)]
    have ex : ∃ k : ℕ, a ≤ (k:ℝ)/m := ⟨_,endp⟩
    exact ⟨Nat.find ex,Nat.find_min' ex endp,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
  exact ⟨k,km,h,s.cut_le.mpr fun _ _ b => s.mono (min _ b)⟩

/-- Discretize flag on marks. -/
theorem Shows.round {F : V.Flag} (f : F.Within 0 1)
    (h : ∀ k, U k = F.cut (tick m k)) :
    X.d F ^ 2 ≤ G.res (m:ℝˢ)⁻¹ ^ 2 * V.dim := by
  have p := s.pos
  have lower : (1 : ℝˢ) ≤ m := by standardize with p; exact_mod_cast p
  apply d_sq_bracket (by trop)
  · intro t; rw [Flag.cut_shift,s.cut_le]
    intro k km l; rw [h]; apply F.antitone; exact (sub_le_self _ (by trop)).trans l
  · intro t; rw [Flag.cut_shift]
    rcases lt_or_ge 1 t with l|l
    · rw [f.high l]; exact bot_le
    rcases lt_or_ge t 0 with t0|t0
    · rw [s.within.low (by trop)]; exact le_top
    obtain ⟨k,km,b,w⟩ : ∃ k ≤ m, t - (m:ℝˢ)⁻¹ ≤ tick m k ∧ tick m k ≤ t := by
      standardize with l t0 p
      refine ⟨⌊t * m⌋₊, ?_, ?_, (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))⟩
      · apply Nat.floor_le_of_le; exact mul_le_of_le_one_left (by positivity) l
      · rw [le_div_iff₀ (by positivity), sub_mul, inv_mul_cancel₀ (by positivity)]
        exact (Nat.sub_one_lt_floor _).le
    exact (F.antitone w).trans ((h k) ▸ s.cut_le.mp le_rfl k km b)

omit s

/-- Monotone splitting slots -/
@[internal] def left (m k j : ℕˢ) := max (k-m) (min k (min m j))
@[internal] def right (m k j : ℕˢ) := k - left m k j

variable {Y Z : V.Flag} {A B : ℕˢ → V.Sub}

/-- Recipe for midpoint marks: join of meet contributions. Slots
indexed up to M parametrize splits of k (on-grid) and split monotonically in k,
important in unrolling. -/
theorem Shows.merge (x : Shows m A X) (y : Shows m B Y)
    (z : Shows (2*m) U Z) (d : m ≤ M)
    (h : ∀ k, U k = ⋁ₕ j : Rung M, (A (left m k (hval j)) ⊓ B (right m k (hval j)))) :
    Z = X.mid Y := by
  have sum (a b) : tick (2*m) (a+b) = (tick m a + tick m b)/2 := by
    standardize; push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring
  ext1 t; rw [Flag.mid,Flag.cut_scale (by norm_num)]
  apply le_antisymm
  · rw [z.cut_le]
    intro k km l; rw [h]
    have := x.lic; have := y.lic
    refine Sub.join_le ?_
    intro j
    generalize hval j = r
    obtain ⟨a,b,c⟩ : left m k r ≤ m ∧ right m k r ≤ m ∧ left m k r + right m k r = k := by
      standardize with km; change k ≤ 2*m at km; rw [two_mul] at km; omega
    refine (inf_le_inf (x.cut_le.mp le_rfl _ a le_rfl)
      (y.cut_le.mp le_rfl _ b le_rfl)).trans (Flag.le_cut_add ?_)
    rw [div_le_iff₀ (by norm_num),mul_one_div,←sum,c]; exact l
  · rw [Flag.cut_add_le]
    intro a b l
    rcases lt_or_ge 1 a with e|e
    · simp [x.within.high e]
    rcases lt_or_ge 1 b with f|f
    · simp [y.within.high f]
    obtain ⟨i,u,a1,a2⟩ := x.witness e
    obtain ⟨j,v,b1,b2⟩ := y.witness f
    have w : i+j ≤ 2*m := by rw [two_mul]; exact add_le_add u v
    rw [div_le_iff₀ (by norm_num)] at l
    have r : t ≤ tick (2*m) (i+j) := by rw [sum]; linarith only [a1,b1,l]
    refine le_trans (inf_le_inf a2 b2) (le_trans ?_ (z.cut_le.mp le_rfl _ w r))
    rw [h]; refine le_trans ?_ (Sub.le_join _ (rung M i))
    obtain ⟨g,k⟩ : left m (i+j) (hval (rung M i)) = i ∧ right m (i+j) (hval (rung M i)) = j := by
      standardize with u v d; dsimp; omega
    rw [g,k]

end Marks
end OAI.NumberTheory.EllipticRank.SAM
