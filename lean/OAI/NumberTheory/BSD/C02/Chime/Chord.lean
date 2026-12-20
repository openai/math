module

public import OAI.NumberTheory.BSD.C02.Chime.Tone

/-!
# Profile estimate, nondegenerate form

A chord is a bare reading: beginning with held taps on signals,
add signals (meet of readings) or use alternatives (join).
We take initial readings to be envelopes of a common finite tile C and
a single pair from S. We bound the cost to acquire a tap on the resulting
signal by the integral of the shortfall.

We induct on the number of unresolved comparisons in S modulo C.
If all resolved, chord profiles are just tile envelopes and we can
reduce directly to unary increments.
Otherwise take one unresolved a vs b.
* Form two barriers G,H: take the tile S∪C, add ±m(a−b) to everything,
  for m very large. With G high or H high according to
  which of a,b is higher, the two extended common tiles C∪G and C∪H each
  resolve the comparison.
* Split every initial signal into two parts, one also held on G one on H,
  at very small price by Tone. (The overlap of the two barriers above
  any tap occurs only in a thin zone tending almost everywhere to nothing.)
* This gives a splitting of the chord itself (two chords, one over C∪G
  and one over C∪H). Ambiguity in splitting at a join node is harmless:
  the discrepancy is held on both barriers, hence free for all taps.
* The two chords pay disjointly: at every momentum, at least one barrier
  covers the requested tap. Hence induction gives the tap on both parts
  at summed cost at most that claimed (plus splitting price, taken to zero).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero OAI.NumberTheory.ExtendedRiemannHypothesis Filter Chip Momentum MeasureTheory
open scoped Classical RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C02.Chime.Tone

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {S C G H : Tile E} {a b : Pair E}

abbrev note (C) (a : Pair E) := roof (insert a C)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma seat (ha : a ∈ S) (C) : insert a C ⊆ S ∪ C :=
  Finset.insert_subset (Finset.mem_union_left _ ha) Finset.subset_union_right

lemma note_union (hg : G.Nonempty) (C a) : note (C ∪ G) a = note C a ⊔ roof G := by
  rw [note, ← Finset.insert_union, roof_union (by simp) hg]

def rank (S C : Tile E) : ℕ :=
  ((S ×ˢ S).filter fun (a,b) => ¬note C a ≤ note C b).card

lemma resolve (ha : a ∈ S) (hb : b ∈ S) (h : ¬note C a ≤ note C b)
    (hg : G.Nonempty) (k : line a ≤ line b ⊔ roof G) :
    rank S (C ∪ G) < rank S C := by
  apply Finset.card_lt_card
  constructor
  · rintro ⟨x,y⟩
    simp only [Finset.mem_filter,note_union hg]
    exact And.imp id (mt (fun e => sup_le_sup_right e _))
  intro e
  apply (Finset.mem_filter.mp (@e (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h⟩))).2
  simp only [note_union hg]
  apply sup_le _ le_sup_right
  intro q
  refine (roof_le (by simp)).mpr ?_
  rw [Finset.forall_mem_insert]
  exact ⟨(k q).trans (max_le_max_right _ (line_le (by simp) q)),
    fun _ hx => (line_le (Finset.mem_insert_of_mem hx) q).trans (le_max_left ..)⟩


def sorted (S C : Tile E) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, note C a ≤ note C b ∨ note C b ≤ note C a

def slide (a b : Pair E) (m : ℝ) (x : Pair E) : Pair E :=
  ⟨x.site + m • (a.site - b.site), x.score + m * (a.score - b.score)⟩

lemma roof_slide (hs : S.Nonempty) (a b : Pair E) (m q) :
    roof (S.image (slide a b m)) q = roof S q + m * (line a q - line b q) := by
  apply eq_of_forall_ge_iff
  intro c
  rw [← le_sub_iff_add_le,roof_le (hs.image _),roof_le hs,Finset.forall_mem_image]
  simp only [slide,line,inner_add_left,real_inner_smul_left,inner_sub_left]
  exact forall_congr' fun _ => forall_congr' fun _ => by constructor <;> intro <;> cash

lemma Clear.slide (h : Clear S) (a b : Pair E) (m) :
    Clear (S.image (Tone.slide a b m)) := by
  intro _ hx _ hy e
  obtain ⟨x,hx',rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
  rw [h hx' hy' (add_right_cancel e)]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma Clear.union (h : Clear S) (k : Clear C)
    (he : ∀ x ∈ S, ∀ y ∈ C, x.score ≠ y.score) :
    Clear (S ∪ C) := by
  intro x hx y hy e
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy

  · exact h hx hy e
  · exact (he _ hx _ hy e).elim
  · exact (he _ hy _ hx e.symm).elim
  · exact k hx hy e

lemma slide_high (h : b.score < a.score) (S : Tile E) :
    ∀ᶠ m in atTop, ∀ x ∈ S, ∀ y ∈ S.image (slide a b m), x.score < y.score := by
  simp only [Finset.forall_mem_image,slide,eventually_all_finset]
  intro x _ y _
  exact ((tendsto_id.atTop_mul_const (sub_pos.mpr h)).eventually
    (eventually_gt_atTop (x.score-y.score))).mono fun _ => sub_lt_iff_lt_add'.mp

lemma slide_low (h : b.score < a.score) (S : Tile E) :
    ∀ᶠ m in atTop, ∀ x ∈ S, ∀ y ∈ S.image (slide b a m), y.score < x.score := by
  filter_upwards [slide_high h S]
  intro m
  simp only [Finset.forall_mem_image,slide]
  intro k x hx y hy
  have := @k _ hy _ hx
  cash


lemma select (hc : Clear (S ∪ C)) (hs : ¬sorted S C) :
    ∃ a ∈ S, ∃ b ∈ S, b.score < a.score ∧
      ¬note C a ≤ note C b ∧ ¬note C b ≤ note C a := by
  unfold sorted at hs
  push Not at hs
  obtain ⟨a,ha,b,hb,h,k⟩ := hs
  rcases lt_trichotomy a.score b.score with e|e|e
  · exact ⟨_,hb,_,ha,e,k,h⟩
  · obtain rfl := hc (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) e
    exact (h le_rfl).elim
  · exact ⟨_,ha,_,hb,e,h,k⟩

variable {K : Type} [Field K] {D : Frame E K}

section
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma line_ne (h : b.score < a.score) (t) :
    ∀ᵐ q ∂ν E t, line a q ≠ line b q := by
  have p (c : ℝ) {x y z} (hx : line a x = line b x)
      (hy : line a y = line b y) (hz : line a z = line b z) :
      line a (c • (x-y) + z) = line b (c • (x-y) + z) := by
    simp only [line,inner_add_right,real_inner_smul_right,inner_sub_right] at *
    cash
  let w : AffineSubspace ℝ E := ⟨{q | line a q = line b q}, p⟩

  rw [ae_iff]
  simp only [not_not, ne_eq]
  refine ac_ν E t (volume.addHaar_affineSubspace w ?_)
  intro e
  have : (0:E) ∈ w := by rw [e]; exact Set.mem_univ _
  apply h.ne'
  simpa using (show line a 0 = line b 0 from this)

/-- Binary barriers for a splitting, with a cap δ on each leaf's price. -/
structure Bars (D : Frame E K) (S C G H : Tile E) (δ : ℝ) : Prop where
  g : G.Nonempty
  h : H.Nonempty
  clear : Clear (S ∪ C ∪ G ∪ H)
  cover (x) : x ∈ S ∪ C → line x ≤ roof G ⊔ roof H
  low (x) : x ∈ S → roof H 0 ≤ note C x 0
  fee (x) : x ∈ S → D.bill (roof G ⊓ roof H) (note C x) ≤ δ

lemma barriers (D : Frame E K) (hc : Clear (S ∪ C)) (hs : ¬sorted S C)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ G H, Bars D S C G H δ ∧ rank S (C ∪ G) < rank S C ∧ rank S (C ∪ H) < rank S C := by
  obtain ⟨a,ha,b,hb,h,k,l⟩ := select hc hs
  let T := S ∪ C
  let G (m) := T.image (slide a b m)
  let H (m) := T.image (slide b a m)
  have ta : a ∈ T := Finset.mem_union_left _ ha
  have tb : b ∈ T := Finset.mem_union_left _ hb
  have t : T.Nonempty := ⟨_,ta⟩

  have good : ∀ᶠ m in atTop, Clear (T ∪ G m ∪ H m) ∧
      ∀ x ∈ S, roof (H m) 0 ≤ note C x 0 := by
    filter_upwards [slide_high h T,slide_low h T] with m hg hh
    refine ⟨(hc.union (hc.slide ..) (fun _ hy _ hz => (hg _ hy _ hz).ne)).union
      (hc.slide ..) ?_,fun x hx => ?_⟩
    · intro y hy z hz
      exact Or.elim (Finset.mem_union.mp hy)
        (fun e => (hh _ e _ hz).ne') (fun e => ((hh _ ta _ hz).trans (hg _ ta _ e)).ne')
    · refine le_trans ?_ (line_le (Finset.mem_insert_self x C) 0)
      exact (roof_le (t.image _)).mpr fun y hy => by
        simpa using (hh _ (Finset.mem_union_left _ hx) y hy).le

  -- Fix one good m to dominate
  obtain ⟨n,⟨nc,nl⟩,nn⟩ := (good.and (eventually_ge_atTop 0)).exists
  have cheap : ∀ᶠ m in atTop, ∀ x ∈ S, D.bill (roof (G m) ⊓ roof (H m)) (note C x) ≤ δ := by
    rw [eventually_all_finset]; intro x hx
    have lim : Tendsto (fun m => D.bill (roof (G m) ⊓ roof (H m)) (note C x)) atTop
        (nhds (∫ _:E, (0:ℝ) ∂D.μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (shortfall (roof (H n)) (note C x)) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun _ => by
          simp only [note]
          fun_prop

      · filter_upwards [eventually_ge_atTop n] with m hm
        refine Eventually.of_forall fun q => ?_
        simp only [shortfall,Pi.inf_apply,G,H,roof_slide t,Real.norm_eq_abs]
        cash
      · exact (D.upgrade (A:=K) (nc.sub (Finset.union_subset_union_left
          ((seat hx C).trans Finset.subset_union_left))) (by simp)
          (t.image _) (nl _ hx)).1
      · filter_upwards [line_ne h D.t] with q hq
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_id.atTop_mul_const
          (abs_pos.mpr (sub_ne_zero.mpr hq))).eventually
            (eventually_ge_atTop (roof T q - note C x q))] with m hm
        simp only [shortfall,Pi.inf_apply,G,H,roof_slide t]
        change roof T q - note C x q ≤ m * |line a q - line b q| at hm
        cash
    rw [integral_zero] at lim
    exact lim.eventually (ge_mem_nhds hd)

  obtain ⟨m,⟨c,o⟩,w,m0⟩ := (good.and (cheap.and (eventually_ge_atTop 0))).exists
  refine ⟨G m,H m,⟨t.image _,t.image _,c,?_,o,w⟩,resolve ha hb k (t.image _) ?_,
    resolve hb ha l (t.image _) ?_⟩
  · intro x hx q
    refine (line_le hx q).trans ?_
    rw [Pi.sup_apply,roof_slide t,roof_slide t]; cash
  · intro q
    have := line_le ta q
    rw [Pi.sup_apply, roof_slide t]; cash
  · intro q
    have := line_le tb q
    rw [Pi.sup_apply, roof_slide t]; cash

end


inductive Chord (r : Stage D) (S C : Tile E) : ℕ → r.A → (E → ℝ) → Prop
  | leaf {a y} (ha : a ∈ S) (k : r.Hear (insert a C) y) : Chord r S C 1 y (note C a)
  | add {n m y z f g} (h : Chord r S C n y f) (k : Chord r S C m z g) :
    Chord r S C (n+m) (y+z) (f ⊓ g)
  | join {n m y f g} (h : Chord r S C n y f) (k : Chord r S C m y g) :
    Chord r S C (n+m) y (f ⊔ g)

namespace Chord

variable {r s : Stage D} {y : r.A} {f : E → ℝ} {n : ℕ}

lemma base (h : Chord r S C n y f) : r.Hear C y := by
  induction h with
  | leaf _ k => exact k.subset (Finset.subset_insert ..)
  | add _ _ i j => exact i.add j
  | join _ _ i => exact i

lemma push (h : Chord r S C n y f)
    (g : r.A →ₐ[K] s.A) (hg : ∀ {T z}, r.Hear T z → s.Hear T (g z))
    {S'} (hs : S ⊆ S') :
    Chord s S' C n (g y) f := by
  induction h with
  | leaf ha k => exact .leaf (hs ha) (hg k)
  | add _ _ i j => rw [map_add]; exact i.add j
  | join _ _ i j => exact i.join j


lemma up (h : Chord r S C n y f) {e} (g : Step r s e) :
    Chord s S C n (g.send y) f := h.push g.send g.up (by rfl)

lemma subtract (h : Chord r S C n y f) {z} (hz : r.Hear (S ∪ C) z) :
    Chord r S C n (y-z) f := by
  induction h with
  | leaf ha k => exact .leaf ha (k.sub (hz.subset (seat ha C)))
  | add h _ _ j => rw [add_sub_assoc]; exact h.add j
  | join _ _ i j => exact i.join j

lemma continuous (h : Chord r S C n y f) : Continuous f := by
  induction h with
  | leaf => exact roof_continuous _
  | add _ _ i j => exact i.inf j
  | join _ _ i j => exact i.sup j

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma normalize (h : Chord r S C n y f) (hc : Clear (S ∪ C)) (hs : sorted S C) :
    ∃ a ∈ S, r.Hear (insert a C) y ∧ f = note C a := by
  have one {a b z} (ha : a ∈ S) (hb : b ∈ S) (hl : note C a ≤ note C b)
      (h : r.Hear (insert b C) z) : r.Hear (insert a C) z :=
    (D.ask_le (hc.sub (Finset.union_subset (seat hb C) (seat ha C)))
      (by simp) (by simp) hl _).trans h
  induction h with
  | leaf ha k => exact ⟨_,ha,k,rfl⟩
  | add _ _ i j =>
    obtain ⟨a,ha,h,rfl⟩ := i
    obtain ⟨b,hb,k,rfl⟩ := j

    rcases hs _ ha _ hb with l|l
    · exact ⟨_,ha,h.add (one ha hb l k),inf_eq_left.mpr l⟩
    · exact ⟨_,hb,(one hb ha l h).add k,inf_eq_right.mpr l⟩
  | join _ _ i j =>
    obtain ⟨a,ha,h,rfl⟩ := i
    obtain ⟨b,hb,k,rfl⟩ := j
    rcases hs _ ha _ hb with l|l
    · exact ⟨_,hb,k,sup_eq_right.mpr l⟩
    · exact ⟨_,ha,h,sup_eq_left.mpr l⟩

variable {δ : ℝ}

lemma neutral (bars : Bars D S C G H δ)
    (g : r.Hear (C ∪ G) y) (h : r.Hear (C ∪ H) y) :
    r.Hear (S ∪ C ∪ (G ∪ H)) y := by
  let F := S ∪ C ∪ (G ∪ H)
  have c : Clear F := by simpa only [F, ← Finset.union_assoc] using bars.clear
  have n' : F.Nonempty := bars.g.inl.inr
  refine (D.ask_le (c.sub (Finset.union_subset Finset.subset_union_right (by rfl)))
    bars.g.inl n' ?_ _).trans ((g.subset Finset.subset_union_right).union
      (h.subset Finset.subset_union_right))
  intro q
  refine (roof_le n').mpr fun x hx => ?_
  rcases Finset.mem_union.mp hx with hx|hx
  · rw [roof_union bars.g bars.h]
    exact bars.cover x hx q
  · exact line_le hx q


lemma split (h : Chord r S C n y f) (bars : Bars D S C G H δ)
    (L : r.A →ₐ[K] s.A) (l : ∀ {T z}, r.Hear T z → s.Hear T (L z)) :
    ∃ t, ∃ g : Step s t (n*δ), ∃ u v, g.send (L y) = u+v ∧
      Chord t S (C ∪ G) n u (f ⊔ roof G) ∧ Chord t S (C ∪ H) n v (f ⊔ roof H) := by
  induction h generalizing s with
  | leaf ha k =>
    rw [Nat.cast_one, one_mul, ← note_union bars.g, ← note_union bars.h]
    obtain ⟨t,g,u,v,e,c,d⟩ := Stage.split (l k) (bars.clear.sub (Finset.union_subset_union_left
      (Finset.union_subset_union_left (seat ha C)))) (by simp)
      bars.g bars.h (bars.low _ ha) (bars.fee _ ha)
    rw [Finset.insert_union] at c d
    exact ⟨_,g,_,_,e,.leaf ha c,.leaf ha d⟩
  | add _ _ i j =>
    obtain ⟨t,g,u,v,e,c,d⟩ := i L l
    obtain ⟨t',k,x,y,p,a,b⟩ := j (g.send.comp L) (fun h => g.up (l h))
    rw [Nat.cast_add,add_mul,sup_inf_right,sup_inf_right]
    refine ⟨_,g.trans k,_,_,?_,(c.up k).add a,(d.up k).add b⟩
    dsimp [Step.trans] at p ⊢
    rw [map_add,map_add,e,map_add,map_add,p,add_add_add_comm]

  | @join n m z f j _ _ i h =>
    obtain ⟨t,g,u,v,e,c,d⟩ := i L l
    obtain ⟨t',k,x,y,p,a,b⟩ := h (g.send.comp L) (fun h => g.up (l h))
    rw [Nat.cast_add,add_mul]

    have c' := c.up k
    have d' := d.up k
    have eq : k.send u + k.send v = x + y := by rw [← map_add,← e]; exact p
    have eu : k.send u - x = y - k.send v := sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm ..))
    have ev : k.send v - y = x - k.send u := by rw [← neg_sub _ x, ← neg_sub y _,eu]
    have hu := neutral bars (c'.base.sub a.base) (by rw [eu]; exact b.base.sub d'.base)
    have hv := neutral bars (by rw [ev]; exact a.base.sub c'.base) (d'.base.sub b.base)
    rw [Finset.union_assoc] at hu hv
    have cq := (c'.subtract (hu.subset (Finset.union_subset_union_right
      (Finset.union_subset_union_right Finset.subset_union_left))))
    have dq := (d'.subtract (hv.subset (Finset.union_subset_union_right
      (Finset.union_subset_union_right Finset.subset_union_right))))
    rw [sub_sub_cancel] at cq dq
    refine ⟨_,g.trans k,_,_,p,?_,?_⟩
    · simpa only [sup_sup_sup_comm f _ j, sup_idem] using cq.join a
    · simpa only [sup_sup_sup_comm f _ j, sup_idem] using dq.join b


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma close {x z : D.R.Item r.A} (n : ℕ)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ z + coin (n*δ)) : x ≤ z := by
  apply asset_le
  intro t
  by_contra! e
  obtain ⟨a,ha,hx⟩ := EReal.exists_between_coe_real e
  obtain ⟨b,hb,hx⟩ := EReal.exists_between_coe_real hx
  have : a < b := EReal.coe_lt_coe_iff.mp hb
  let d := (b-a)/(n+1)
  have hd : 0 < d := div_pos (sub_pos.mpr this) (by positivity)
  apply hx.not_ge
  refine (run_le_run t (h d hd)).trans ?_
  rw [run_coin]
  refine (add_le_add ha.le le_rfl).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  cash

/-- Toll to acquire a tap, for a chord in general position. -/
theorem toll [Nontrivial E] (h : Chord r S C n y f) (hc : Clear (S ∪ C))
    (ha : a ∈ S) (hi : Integrable (shortfall (line a) f) D.μ) :
    D.ask {a} y ≤ r.x + coin (D.bill (line a) f) := by
  induction e : rank S C using Nat.strong_induction_on generalizing C r f with
  | h m ih =>
  by_cases hs : sorted S C
  · obtain ⟨b,hb,k,rfl⟩ := h.normalize hc hs

    have hl : roof {a} 0 ≤ note C b 0 := by
      rw [roof_singleton, ← sub_nonpos]
      exact (le_max_left _ _).trans (integrable_zero_here (f:=shortfall (line a) (note C b)) D.pos
        (((line_continuous _).sub (roof_continuous _)).max continuous_const) hi)
    have w := (D.upgrade (hc.sub (Finset.union_subset (seat hb C)
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ ha))))
      (by simp) (by simp) hl).2 y
    rw [roof_singleton] at w
    exact w.trans (add_le_add k le_rfl)
  refine close (r:=r) n fun δ hd => ?_
  obtain ⟨G,H,b,glt,hlt⟩ := barriers D hc hs hd
  obtain ⟨t,g,u,v,gy,c,d⟩ := h.split (s:=r) b (.id ..) (fun h => h)
  rw [e] at glt hlt
  have i (T) : Integrable (shortfall (line a) (f ⊔ roof T)) D.μ :=
    hi.mono' (((line_continuous _).sub (h.continuous.sup (roof_continuous _))).max
      continuous_const).aestronglyMeasurable (Eventually.of_forall fun _ => by
        simp only [shortfall,Pi.sup_apply,Real.norm_eq_abs]; cash)
  have gc : Clear (S ∪ (C ∪ G)) := by
    rw [← Finset.union_assoc]
    exact b.clear.sub Finset.subset_union_left
  have hc' : Clear (S ∪ (C ∪ H)) := by
    rw [← Finset.union_assoc]
    exact b.clear.sub (Finset.union_subset_union_left Finset.subset_union_left)
  have ug := ih _ glt c gc (i G) rfl
  have vh := ih _ hlt d hc' (i H) rfl


  rw [add_right_comm,add_assoc, ← map_add]
  apply g.down
  change g.send y = _ at gy
  rw [gy]
  refine (D.ask_add ..).trans ((add_le_add ug vh).trans ?_)
  rw [add_add_add_comm, ← map_add]
  refine add_le_add t.stock.clone (coin_mono ?_)
  unfold Frame.bill
  rw [← integral_add' (i G) (i H)]
  refine integral_mono ((i G).add (i H)) hi (fun q => ?_)
  have hq := b.cover _ (Finset.mem_union_left _ ha) q
  simp only [Pi.add_apply,Pi.sup_apply,shortfall] at hq ⊢
  cash

end Chord

end OAI.NumberTheory.BSD.C02.Chime.Tone
