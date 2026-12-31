module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Warp

/-! Inferring a cut from overlapping monomial windows -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {σ : Type*} {b : BaseGeo X}

namespace Reel
variable (r : Reel b σ) (p : σ)


def glint (y x) :=
  (wall_band (r.weight_wall p (x*y)) x).compl_right.both

lemma glint_wall (y x) : (r.wall p).allows (r.glint p y x) :=
  fun U k => Compat.both_keeps _ (r.weight_wall p _ U k) (k.2.2 x).compl

lemma glint_cohere (y) :
    Cohere (fun x : {x : ℝ // 0 ≤ x} => r.glint p y x) :=
  fun _ _ => wall_compat (r.glint_wall _ _ _) (r.glint_wall _ _ _)

def tilt (y) := (r.glint_cohere p y).join

lemma tilt_wall (y) : (r.wall p).allows (r.tilt p y) :=
  fun _ k => (r.glint_cohere p y).join_keeps fun _ => r.glint_wall p _ _ _ k

lemma tilt_keeps {K} (h : ∀ t, (r.weight p t).Keeps K)
    (k : ∀ x, (b.band.pre x).Keeps K) (y) : (r.tilt p y).Keeps K :=
  (r.glint_cohere p y).join_keeps fun _ => Compat.both_keeps _ (h _) (k _).compl

lemma tilt_le (y) : r.tilt p y ≤ r.v.pre p y := by
  refine (wall_vert (r.tilt_wall _ _) y).le_iff.mpr (iSup_le fun x => ?_)
  refine le_trans ?_ (r.low_vertical p x.property (z:=0) (by rw [add_zero]))
  unfold Spool.pre
  simp only [(r.h.line p).bot_of r.h.lo.ge,dim_bot,inf_top_eq]
  exact le_rfl

lemma le_tilt {x y} (l : x + r.h.span.hi / b.freq.lo < y) :
    r.v.pre p x ≤ r.tilt p y := by
  refine (wall_vert (r.tilt_wall p y) x).symm.le_iff.mpr ?_
  rcases le_or_gt x 0 with nn|pos
  · exact (r.v.pkt_bot p nn).le.trans bot_le
  let g := b.freq.lo*(y-x)-r.h.span.hi
  have h : 0 < g := sub_pos.mpr ((div_lt_iff₀' b.positive).mp
    (lt_sub_iff_add_lt'.mpr l))
  refine b.band.narrow (div_pos h pos) (fun _ => (r.v.band ..).symm.1) (fun t k q => ?_)
  let z : {x : ℝ // 0 ≤ x} := ⟨_,b.positive.le.trans k.1⟩
  refine le_trans (le_inf ?_ (inf_le_left.trans (b.band.bin_lo t)))
    ((r.glint_cohere p y).le_join z).1
  have s := div_nonneg (r.h.lo.ge.trans r.h.span.ok) b.positive.le
  have e : t.hi * x + r.h.span.hi < t.lo * y := by
    have f := (lt_div_iff₀ pos).mp q
    unfold g Strip.width at f
    linarith only [f,mul_le_mul_of_nonneg_right k.1
      (show 0 ≤ y-x by linarith only [s,l])]
  refine le_trans ?_ (r.head_weight p pos.le e)
  rw [head_lit,r.h.pkt_top _ le_rfl,inf_top_eq]
  exact le_inf inf_le_right (inf_le_left.trans (b.band.bin_hi t))

def shade (x y) :=
  (r.v.pre p x).lit ⊔ (r.v.pre p y).dim

omit [Measured C] [LengthComplete C] in
private lemma half {a : Shutter X} {U K}
    (h : a.Keeps K) (u : U ≤ K ⊔ a.dim) :
    a.castOn U ≤ K := by
  rw [Shutter.cast_eq]
  refine (inf_le_inf le_rfl (sup_le u le_sup_right)).trans ?_
  rw [← Shutter.cast_eq]
  exact h

lemma peel {n : ℕ} (lo hi : Fin (n+1) → ℝ)
    (l : lo 0 ≤ 0) (g : r.v.span.hi ≤ hi (Fin.last n))
    (gap : ∀ j : Fin n, lo j.succ + r.h.span.hi / b.freq.lo < hi j.castSucc)
    {U K} (k : ∀ y, (r.tilt p y).Keeps K) (u : ∀ j, U ≤ K ⊔ r.shade p (lo j) (hi j)) :
    U ≤ K := by
  have step (j : Fin (n+1)) : U ≤ K ⊔ (r.v.pre p (hi j)).dim := by
    induction j using Fin.induction with
    | zero =>
      have h : (r.v.pre p (lo 0)).lit = ⊥ := r.v.pkt_bot p l
      simpa only [shade,h,bot_sup_eq] using u 0
    | succ j ih =>
      let t := hi j.castSucc
      apply (le_cast_sup (r.tilt p t) U).trans
      refine sup_le (le_sup_of_le_left (half (k _) (ih.trans
        (sup_le_sup le_rfl (r.tilt_le p t).2)))) (half ?_ ((u j.succ).trans ?_))
      · exact ((k _).sup (wall_vert (r.tilt_wall _ _) _).2).compl
      · exact sup_le (le_sup_left.trans le_sup_left)
          (sup_le ((r.le_tilt p (gap j)).1.trans le_sup_right)
            (le_sup_right.trans le_sup_left))
  simpa [Spool.pre,(r.v.line p).top_of g] using step (Fin.last n)

end Reel

namespace Warp
variable {ι : Type*} [Finite ι] (w : Warp b σ ι)

lemma peel (p : σ) {n : ℕ} (lo hi : ι → Fin (n+1) → ℝ)
    (l : ∀ i, lo i 0 ≤ 0) (g : ∀ i, (w.pair i).v.span.hi ≤ hi i (Fin.last n))
    (gap : ∀ i (j : Fin n), lo i j.succ + (w.pair i).h.span.hi / b.freq.lo < hi i j.castSucc)
    {U K} (k : ∀ i y, ((w.pair i).tilt p y).Keeps K)
    (u : ∀ j : ι → Fin (n+1), U ≤ K ⊔ ⨆ i, (w.pair i).shade p (lo i (j i)) (hi i (j i))) :
    U ≤ K := by
  classical
  suffices ∀ (s : Finset ι),
      (∀ j : ι → Fin (n+1), U ≤ K ⊔ ⨆ i ∈ s, (w.pair i).shade p (lo i (j i)) (hi i (j i))) →
      U ≤ K by
    let e := Fintype.ofFinite ι
    exact this Finset.univ (by simpa)
  intro s
  induction s using Finset.induction_on with
  | empty => intro e; simpa using e (fun _ => 0)
  | @insert i s h ih =>
    intro e
    refine ih (fun j => (w.pair i).peel p (lo i) (hi i) (l i) (g i) (gap i) ?_ ?_)
    · intro y
      refine (k i y).sup (keeps_iSup fun m => keeps_iSup fun hm => ?_)
      have c x : ((w.pair i).tilt p y).Compat ((w.pair m).v.pre p x) := w.across (ne_of_mem_of_not_mem hm h).symm
        (Reel.wall_panel ((w.pair i).tilt_wall p y))
        (fun _ t => t.1 _ _)
      exact (c _).1.sup (c _).2
    · intro a
      refine (e (Function.update j i a)).trans
        (sup_le (le_sup_left.trans le_sup_left) (iSup₂_le fun m hm => ?_))
      rcases Finset.mem_insert.mp hm with rfl | m'
      · rw [Function.update_self]; exact le_sup_right
      rw [Function.update_of_ne (ne_of_mem_of_not_mem m' h)]
      exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le m m' le_rfl))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Warp
