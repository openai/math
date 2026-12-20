module
public import OAI.NumberTheory.HeckeWeil.EN.Inflate

/-!
# Grading through a short exact sequence

Instead of section coordinates, here we just require quasi-additive
maps in an exact sequence `A → B → C` as in `ShortExact`. Grade by
projection and restriction.

Length preservation: on fixed cap interval we have a **tag** in `B`
(think: kernel of map from `B`-dual to `A`-dual), which by rate additivity
we can equivalently get from inflation of top in `C` (`kernel`).
Hence `gap tag x` measures projection length (deficit from top),
and `gap x tag` measures restriction length (excess over bottom).
Pass to closure.

Contraction: sort with tag (read projection on meet side and restriction
on join side; send cap endpoints away).
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent.ENProof

open Filter AR

variable {s : Scale} {G : Geo s} {A B C : Reg s}

variable [EA G] [EmAPI] [ProjLaw G] {i : Value A B} {p : Value B C}

lemma restrict_inflate (he : ShortExact i p) (a) (y : Em G C) :
    restrict i (pull a p y) = anchor a := by
  rw [← pull_eq_restrict he.monoMap (pull_lower he.onto.quasi ..),
    pull_pull he.monoMap.quasi he.onto.quasi, pull_eq_anchor he.tiny]

lemma project_preimage (he : ShortExact i p) (b) (y : Em G A) :
    project p (push b i y) = anchor b := by
  rw [← push_eq_project he.onto (push_upper he.monoMap.quasi ..),
    ← push_comp he.onto.quasi he.monoMap.quasi]
  exact le_antisymm (push_upper he.tiny.quasi ..)
    ((le_push_iff he.tiny.quasi le_rfl _).mpr (tiny_emit he.tiny (emBot _) (emTop _)))

lemma peel (he : ShortExact i p) {a} {x : Em G B} (hx : anchor a ≤ x) :
    pull a p (project p x) ≤ x := (pull_le_iff he.onto.quasi hx _).mpr (emit_project he.onto _)

lemma kernel (he : ShortExact i p) {a b} (h : a ≤ b) :
    push b i (anchor a : Em G A) = pull a p (anchor b) := by
  symm
  refine eq_of_len ?_ ?_
  · rw [← project_preimage he b (anchor a)]
    exact peel he (push_lower he.monoMap.quasi h le_rfl)
  · have k := charge_restrict (G := G) he.monoMap (anchor a) (b := b) le_rfl
    rw [gap_of_ge (push_upper he.monoMap.quasi ..), restrict_anchor he.monoMap,
      gap_of_ge (anchor_mono h)] at k
    have l := len_inflate (G := G) he.onto (anchor_mono h)
    simp only [len_anchor, Em.rate_eq, he.rate_eq] at k l
    linarith

lemma graded_len (he : ShortExact i p) (x : Em G B) :
    len (project p x) + len (restrict i x) = len x := by
  refine closure_minimal ?_
    (isClosed_eq ((continuous_len.comp (continuous_project he.onto)).add
      (continuous_len.comp (continuous_restrict he.monoMap))) continuous_len) (BT.tight x)
  rintro y ⟨a, b, h⟩
  change len (project p y) + len (restrict i y) = len y
  obtain ⟨c, hab, hc⟩ : ∃ c, a ≤ c ∧ InCap a c y :=
    ⟨max a b, le_max_left .., h.1, h.2.trans (anchor_mono (le_max_right ..))⟩
  have k := charge_restrict he.monoMap (anchor a) hc.2
  have l := charge_project he.onto hc.1 (anchor c)
  rw [kernel he hab, gap_eq, gap_of_ge (low_restrict he.monoMap hc.1)] at k
  rw [gap_eq, inf_comm, gap_of_ge (project_cap he.onto hc).2] at l
  have m := len_inflate (G := G) he.onto (anchor_mono hab)
  simp only [len_anchor, Em.rate_eq, he.rate_eq] at k l m
  linarith

lemma graded_gap (he : ShortExact i p) (x y : Em G B) :
    gap (project p x) (project p y) + gap (restrict i x) (restrict i y) ≤ gap x y := by
  have h := len_mono (le_inf (restrict_mono he.monoMap (inf_le_left (a := x) (b := y)))
    (restrict_mono he.monoMap inf_le_right))
  rw [gap_eq, ← project_inf he.onto, gap_eq, gap_eq]
  linarith [graded_len he x, graded_len he (x ⊓ y)]

lemma graded_dist (he : ShortExact i p) (x y : Em G B) :
    dist (project p x) (project p y) ^ 2 + dist (restrict i x) (restrict i y) ^ 2 ≤
      dist x y ^ 2 := by
  refine le_of_tendsto ((((tendsto_cap (project p x)).dist (tendsto_cap (project p y))).pow 2).add
    ((((tendsto_cup (restrict i x)).comp tendsto_neg_atTop_atBot).dist
      ((tendsto_cup (restrict i y)).comp tendsto_neg_atTop_atBot)).pow 2)) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  dsimp only [Function.comp_apply]
  let k := pull (-t) p (anchor t : Em G C)
  have hk : project p k = anchor t := by
    rw [show k = _ from (kernel he (neg_le_self ht)).symm, project_preimage he]
  rw [← hk, ← restrict_inflate he (-t) (anchor t),
    ← project_inf he.onto, ← project_inf he.onto, ← restrict_sup he.monoMap,
    ← restrict_sup he.monoMap]
  apply (add_le_add (pow_le_pow_left₀ dist_nonneg (dist_project he.onto ..) 2)
    (pow_le_pow_left₀ dist_nonneg (dist_restrict he.monoMap ..) 2)).trans
  simpa using dist_sq_sort x k y k

lemma descend (he : ShortExact i p) {a} {x : Em G B} (hx : anchor a ≤ x) :
    pull a p (project p x) = x ↔ restrict i x ≤ anchor a := by
  refine ⟨fun h => by rw [← h, restrict_inflate he], fun h => ?_⟩
  refine eq_of_len (peel he hx) ?_
  rw [← graded_len he (pull a p _), project_pull he.onto, sup_eq_left.mpr (low_project he.onto hx),
    restrict_inflate he, ← graded_len he x]
  exact add_le_add le_rfl (len_mono h)

lemma descend_iff (he : ShortExact i p) {a} {x : Em G B} (hx : anchor a ≤ x) :
    pull a i x = anchor a ↔ ∃ y : Em G C, anchor a ≤ y ∧ pull a p y = x := by
  rw [pull_eq_restrict he.monoMap hx]
  exact ⟨fun h => ⟨_, low_project he.onto hx, (descend he hx).mpr h.le⟩,
    fun ⟨_, _, k⟩ => k ▸ restrict_inflate he ..⟩

lemma project_inflate (he : ShortExact i p) {D E F : Reg s} {j : Value D E} {q : Value E F}
    (h' : ShortExact j q)
    {r : Value D A} (hr : Onto r) {s' : Value E B} (hs : Onto s')
    {t : Value F C} (ht : Onto t)
    (hi : i ∘ₑ r = s' ∘ₑ j) (hp : p ∘ₑ s' = t ∘ₑ q)
    {a} {x : Em G B} (hx : anchor a ≤ x) :
    project q (pull a s' x) = pull a t (project p x) := by
  symm
  refine eq_of_len (pull_project he.onto h'.onto hs.quasi ht.quasi hp ..) ?_
  have k := graded_len h' (pull a s' x)
  rw [restrict_pull he.monoMap h'.monoMap hs.quasi hr.quasi hi] at k
  have l := len_inflate hr (low_restrict he.monoMap hx)
  have m := len_inflate hs hx
  have n := len_inflate ht (low_project he.onto hx)
  simp only [len_anchor, Em.rate_eq, he.rate_eq, h'.rate_eq] at l m n
  linarith [graded_len he x]

end OAI.NumberTheory.HeckeWeil.Ent.ENProof
