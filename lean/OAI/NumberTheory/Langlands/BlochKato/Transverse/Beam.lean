module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Glass

/-! Forward slab lengths. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}


local notation "e+" => ENNReal.ofReal

private lemma packs_bound {f : ℝ → ℝ≥0∞} {s d t : ℝ} (hs : 0 < s) (tr : Trail s f 0 d)
    (p : Packs 0 f) (ht : 0 ≤ t) :
    s * (f t).toReal ≤ t*d := by
  have eq : e+ s * peak 0 f = e+ d := by
    refine tendsto_nhds_unique
      (ENNReal.Tendsto.const_mul p.tendsto (.inr ENNReal.ofReal_ne_top))
      ((tr.enn_limit hs).congr (fun _ => ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, ← mul_div_assoc,mul_one]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht (tr.nonneg hs)),
    ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul ht, ← eq,
    mul_left_comm (e+ t)]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_toReal_le.trans (by simpa using p.upper t))

variable {s : ℝ} {Y : ℝ → F}
namespace Shadow

variable {o : Shadow F} {C : FlagChain F.Generic n} {i : Fin n}

local notation "U" => F.rep (C.lo i)
local notation "X" => o.space C i
local notation "R" => o.view s Y C i
local notation "r" => C.mass i
local notation "H" => F.triangle o.p s

lemma view_le (K t : ℝ) :
    R K t ≤ o.fragmentAt Y C i t :=
  sup_le_sup (inf_le_inf le_rfl (F.triangle_le ..)) le_rfl

lemma view_rolls (h : F.Rolls o.p s Y) (K) : F.Rolls o.p s (R K) :=
  (h.inf ((F.rolls_triangle ..).roll K)).sup (.const _)

lemma view_pole [F.Sound] [AxisAPI] [BasicAPI] (K t) :
    R K t ≤ H (t-K) X := by
  have inc : o.M.tip (C.hi i) ≤ X :=
    (o.M.sect_tip _).ge.trans (sect_mono le_rfl bot_le le_rfl)
  refine sup_le (inf_le_right.trans (F.triangle_mono _ _ _ inc)) ?_
  let a := max (t-K) 0
  calc
    U = F.monoCut o.p a 0 U := (F.basic.cut_rep ..).symm
    _ ≤ _ := ((F.monoCut _ _ _).monotone (o.M.sect_lower (C.le i))).trans
      (F.monoCut_le_triangle _ _ (le_max_right ..) le_rfl (by simp) _)

variable (b : Berth o.g o.p (o.space C i) (o.fragmentAt Y C i) s (C.mass i) (o.step s Y C i))
  (h : F.Rolls o.p s Y)

include b

local notation "q" => o.through s Y C i
local notation "f" => o.shine s Y C i
local notation "c" => o.call s Y C i

lemma through_finite (K a t) : q K a t ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (o.g.mono_left ((view_le _ _).trans (b.sub t)))
  rcases le_total (t+a) 0 with ht|ht
  · rw [F.triangle_nonpos _ _ ht,o.g.self]; simp
  rw [b.film.triangle b.pos ht]; simp

include h

private lemma packing (K a) :
    Packs 0 (fun u => o.g (R K (u-a)) (H u X)) := by
  have sub t : roll (R K) a t ≤ X := (view_le _ _).trans (b.sub _)
  refine ⟨fun hu => ?_,fun hu hv => ?_⟩
  · rw [F.triangle_nonpos _ _ hu]; exact o.g.zero (sub _)
  · rw [sub_zero]
    exact b.film.gain_add b.pos ((view_rolls h _).roll _) sub hu hv

lemma slab_trail (K a) : Trail s (q K a) 0 (f K a) := by
  obtain ⟨d,tr⟩ := Trail.packs b.pos (packing b h K a)
    ((b.call a).shift (-a)) (Eventually.of_forall fun t => by
      dsimp only; rw [← sub_eq_add_neg,sub_add_cancel]; exact o.g.mono_left (view_le _ _))
  have raw : Trail s (q K a) 0 d := by
    simpa only [through,zero_mul,add_zero,add_sub_cancel_right] using! tr.shift a
  have eq : f K a = d := by
    have := raw.limit
    simp only [zero_mul,zero_div,sub_zero] at this
    exact this.limUnder_eq
  exact eq.symm ▸ raw

lemma shine_nonneg (K a) : 0 ≤ f K a :=
  (slab_trail b h K a).nonneg b.pos

lemma shine_le (K a) : f K a ≤ c a :=
  (slab_trail b h K a).mono b.pos (b.call a)
    (Eventually.of_forall fun _ => o.g.mono_left (view_le _ _))

lemma raw_bound (K) {a t} (ht : |a| < t) :
    ‖s/t * (q K a t).toReal‖ ≤ 2 * c a := by
  have lo := (abs_lt.mp ht).1
  have ht0 := (abs_nonneg a).trans_lt ht
  have tr : Trail s (fun u => o.g (R K (u-a)) (H u X)) 0 (f K a) := by
    simpa only [through,zero_mul,add_zero, ← sub_eq_add_neg,sub_add_cancel] using
      (slab_trail b h K a).shift (-a)
  have bd := packs_bound b.pos tr (packing b h K a) (t:=t+a) (by linarith only [lo])
  rw [add_sub_cancel_right] at bd
  have hs := b.pos
  rw [Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,div_le_iff₀ ht0,
    mul_right_comm (2 : ℝ)]
  exact bd.trans (mul_le_mul (by linarith only [(abs_lt.mp ht).2]) (shine_le b h K a)
    (shine_nonneg b h K a) (by positivity))

lemma signed_anti (K) : Antitone (o.signed s Y C i K) := by
  intro a d le
  suffices f K d + r*a ≤ f K a + r*d by
    unfold signed; linarith only [this]
  have ar x : Trail s (fun t => o.g X (H (t+x) X)) r (r*x) := by
    simpa using (b.film.intrinsic b.pos).shift x
  refine ((slab_trail b h _ _).add (ar _)).mono b.pos ((slab_trail b h _ _).add (ar _))
    (Eventually.of_forall fun t => ?_)
  dsimp only [through]
  refine (add_le_add (o.g.triangle _ (H (t+a) X) _) le_rfl).trans_eq ?_
  rw [add_assoc,add_comm _ (o.g X _),
    o.g.add (F.triangle_le ..) (F.triangle_anti _ _ (by gcongr) _)]

/-- Chopping error compares to the displacement payoff for the whole upper prefix. -/
lemma chop {K d u} (le : d ≤ K)
    (tail : Trail s (fun t => o.g (Y t ⊓ o.M.tip (C.hi i)) (H (t-d) (o.M.tip (C.hi i)))) 0 u)
    (a) : c a ≤ f K a + u := by
  refine (b.call a).mono b.pos (((slab_trail b h K a).add tail).cast (add_zero _) rfl)
    (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [add_comm (q K a t)]
  refine (o.g.triangle _ (R K t) _).trans (add_le_add ?_ le_rfl)
  unfold view fragmentAt fragment
  refine (o.g.sup_diag_le ..).trans ?_
  rw [inf_comm (Y t) (F.triangle ..),o.g.trim_inf inf_le_left]
  exact o.g.anti_right (F.triangle_anti _ _ (sub_le_sub_left le t) _)
