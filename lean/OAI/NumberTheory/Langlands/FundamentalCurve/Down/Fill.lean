module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cloth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Weak
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Steps

/-! The filling theorem for alignment: extending models through all widths.
Uses the weak-arrow method. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED
open scoped Ac

variable [Division] {d : Type} [Fintype d] {G : Ac.{0}} [Abel G] {J : Type}
    {S : Atelier G J} {A : Diagram d G}

/-- Local patch compatible with given base model. -/
def Laced (x : S.M (A 0)) (p : Set J) (r : Patch A) : Prop :=
  ∀ (f : Mor (A 0) (A 0)), r.has f → S.Weak p x x f

namespace Fill

/-- Models accessible by pencil steps up or down. -/
inductive Made (x : S.M (A 0)) : ∀ W, S.M (A W) → Prop where
  | zero : Made x 0 x
  | up {W} (u) {y : S.M (A W)} {z} (hy : Made x W y)
      (step : S.Qu S.tr (S.plus y y) z (pquo A W u)) : Made x (W + twice u) z
  | dn {W} (u) {y : S.M (A (W + twice u))} {z} (hy : Made x (W + twice u) y)
      (step : S.Sub S.tr z (S.plus y y) (pinc A W u)) : Made x W z

variable {x : S.M (A 0)} {p : Set J} {r : Patch A} {W V : Width d}

private theorem epic (r : Patch A) (W u) : (pquo A W u).Epic := by
  rw [← sub_add_cancel W (twice u)]
  exact (r.short _ _).epic

private theorem exists_made (r : Patch A) (x : S.M (A 0)) (W) :
    ∃ y, Made x W y := by
  refine twice_steps (P := fun V => ∃ y, Made x V y) (V := 0) ⟨_,.zero⟩ ?_ ?_ W
  · rintro W u ⟨y,h⟩
    exact ⟨_,.up u h (S.qu_span _ _ (epic r W u))⟩
  · rintro W u ⟨y,h⟩
    exact ⟨_,.dn u h (S.sub_span _ _ (r.short W u).monic)⟩

theorem weak (hr : Laced x p r) {y : S.M (A W)} {z : S.M (A V)}
    (hy : Made x W y) (hz : Made x V z)
    {f : Mor (A W) (A V)} (hf : r.has f) :
    S.Weak p y z f := by
  induction hy with
  | @up W u _ _ _ step ih =>
    apply step.weak
    rw [pquo, bip.desc_seq]
    exact (ih (r.seq (r.neg (r.has_i₁ ..)) hf)).desc (ih (r.seq (r.has_i₀ ..) hf))
  | @dn W u _ _ _ step ih =>
    obtain ⟨a,b,ha,hb,e⟩ := r.retract W u
    rw [← Mor.aid_seq f, ← e, Mor.seq_assoc, bip.desc_seq]
    exact ((ih (r.seq ha hf)).desc (ih (r.seq hb hf))).pre step.good
  | zero =>
    induction hz with
    | zero => exact hr _ hf
    | @up V u _ _ _ step ih =>
      obtain ⟨a,b,ha,hb,e⟩ := r.split V u
      rw [← Mor.seq_aid f, ← e, ← Mor.seq_assoc, bip.seq_lift]
      exact ((ih (r.seq hf ha)).lift (ih (r.seq hf hb))).seq (.ofSound step.good)
    | dn u _ step ih =>
      apply step.weak
      rw [pinc, bip.seq_lift]
      exact (ih (r.seq hf (r.has_i₀ ..))).lift (ih (r.seq hf (r.has_i₁ ..)))

variable {cover : Set (Set J)}
    (c : S.Clears cover) (loc : ∀ p ∈ cover, ∃ r : Patch A, Laced x p r)
    (r₀ : Patch A) {m : ∀ W, S.M (A W)} (hm : ∀ W, Made x W (m W))

include c loc hm

private theorem sec (f : Division.Arrow W V) :
    S.Sound (m W) (m V) (A.map f) := by
  refine c fun p hp => ?_
  obtain ⟨r,h⟩ := loc p hp
  exact weak h (hm W) (hm V) (r.sec f)

include r₀

private theorem sub (W u) :
    S.Sub S.tr (m W) (S.plus (m _) (m _)) (pinc A W u) := by
  refine c.sub ((sec c loc hm _).lift (sec c loc hm _)) (r₀.short W u).monic ?_
  intro p hp
  obtain ⟨r,h⟩ := loc p hp
  obtain ⟨a,b,ha,hb,e⟩ := r.retract W u
  exact ⟨_,e,(weak h (hm _) (hm _) ha).desc (weak h (hm _) (hm _) hb)⟩

private theorem qu (W u) :
    S.Qu S.tr (S.plus (m W) (m W)) (m _) (pquo A W u) := by
  refine c.qu ((sec c loc hm _).neg.desc (sec c loc hm _)) (epic r₀ W u) ?_
  intro p hp
  obtain ⟨r,h⟩ := loc p hp
  obtain ⟨a,b,ha,hb,e⟩ := r.split W u
  exact ⟨_,e,(weak h (hm _) (hm _) ha).lift (weak h (hm _) (hm _) hb)⟩

private theorem balance {K} (i : Invariant A K) (j W u) :
    2 * S.d j (m (W + twice u)) (K _) =
      S.d j (m W) (K _) + S.d j (m (W + twice u + twice u)) (K _) := by
  have im := (i.stable r₀).pquo_push (W + twice u) u
  have H := c.push (qu c loc r₀ hm _ _).good im (by
    intro p hp
    obtain ⟨r,h⟩ := loc p hp
    obtain ⟨a,b,ha,hb,e⟩ := r.split (W + twice u) u
    exact ⟨_,e,(weak h (hm _) (hm _) ha).lift (weak h (hm _) (hm _) hb),
      (i.stable r).lift ha hb⟩) j
  rw [S.d_plus, ← (r₀.short W u).exact.range, ← Mor.push_pull,
      (i.stable r₀).pinc_pull, ((sub c loc r₀ hm _ _).all j).push] at H
  rw [two_mul,H,add_comm]

end Fill

/-- Fill the generic family's models, compatibly locally as well. -/
theorem fill {cover : Set (Set J)} (c : S.Clears cover) (r₀ : Patch A)
    (x : S.M (A 0)) (loc : ∀ p ∈ cover, ∃ r : Patch A, Laced x p r) :
    ∃ F : Cloth S A, F.m 0 = x ∧ ∀ W, Fill.Made x W (F.m W) := by
  classical
  choose n hn using Fill.exists_made r₀ x
  let m := Function.update n 0 x
  have e : m 0 = x := Function.update_self ..
  have hm (W) : Fill.Made x W (m W) := by
    by_cases h : W = 0
    · subst W; rw [e]; exact .zero
    · rw [show m W = n W from Function.update_of_ne h ..]
      exact hn _
  exact ⟨⟨r₀,m, Fill.sec c loc hm, Fill.sub c loc r₀ hm, Fill.qu c loc r₀ hm,
    Fill.balance c loc r₀ hm⟩,e,hm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
