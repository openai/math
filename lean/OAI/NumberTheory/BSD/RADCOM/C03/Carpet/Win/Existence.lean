module
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Trial
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Milestones

/-!
# Obtaining the winner

Lex-max recursion, followed by restriction to closures of voters.
This module uses the closedness principle; the latter is where
ultralimits enter.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Win

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S}

namespace Lex
variable (σ : Setup P)

def Feasible (i : Ticket P) (prev : ∀ j, j < i → ℝ) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ s : Finset (Ticket P),
    ∃ B : Ballot σ, B.tol ≤ ε ∧
      (∀ j ∈ s, ∀ h : j < i, prev j h ≤ B.score j + ε) ∧ v ≤ B.score i + ε

def options (i : Ticket P) (prev : ∀ j, j < i → ℝ) :=
  {v | Feasible σ i prev v}

def target : Ticket P → ℝ :=
  wellFounded_lt.fix fun i prev => sSup (options σ i prev)

def opts (i : Ticket P) := options σ i (fun j _ => target σ j)

lemma target_eq (i : Ticket P) : target σ i = sSup (opts σ i) :=
  wellFounded_lt.fix_eq ..

lemma le_target {i} {v} (h : v ∈ opts σ i) : v ≤ target σ i := by
  rw [target_eq]
  refine le_csSup ?_ h
  obtain ⟨C, hC⟩ := Ballot.score_bound σ i
  refine ⟨C + 1, fun x hx => ?_⟩
  obtain ⟨B, -, -, hx'⟩ := hx 1 one_pos ∅
  exact hx'.trans (add_le_add (hC B) le_rfl)

lemma approx (ε : ℝ) (hε : 0 < ε) (s : Finset (Ticket P))
    (ih : ∀ j ∈ s, target σ j ∈ opts σ j) :
    ∃ B : Ballot σ, B.tol ≤ ε ∧ ∀ j ∈ s, target σ j ≤ B.score j + ε := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨.trivial σ, hε.le, by simp⟩
  obtain ⟨B, ht, hall, hlast⟩ := ih _ (s.max'_mem hs) ε hε s
  refine ⟨B, ht, fun j hj => ?_⟩
  rcases (show j ≤ s.max' hs from s.le_max' j hj).eq_or_lt with rfl | hlt
  · exact hlast
  · exact hall j hj hlt

lemma feasible (i : Ticket P) : target σ i ∈ opts σ i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h0 : 0 ∈ opts σ i := by
      intro ε hε s
      obtain ⟨B, ht, hall⟩ := approx σ ε hε (s.filter (· < i))
        (fun j hj => ih j (Finset.mem_filter.mp hj).2)
      obtain ⟨V, ht', hbot, he⟩ := B.patch i (B.Q.reg_bot _)
      rw [Ballot.objective_bot] at hbot
      refine ⟨V, ht'.le.trans ht, ?_, by rw [hbot, zero_add]; exact hε.le⟩
      intro j hj hlt
      rw [he j hlt]
      exact hall j (Finset.mem_filter.mpr ⟨hj, hlt⟩)
    intro ε hε s
    obtain ⟨x, hx, hx'⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩
      (show target σ i - ε / 2 < sSup (opts σ i) by
        rw [target_eq]; exact sub_lt_self _ (half_pos hε))
    obtain ⟨B, ht, hall, hi⟩ := hx _ (half_pos hε) s
    exact ⟨B, ht.trans (half_le_self hε.le),
      fun j hj h => (hall j hj h).trans (add_le_add le_rfl (half_le_self hε.le)),
      by linarith only [hi, hx']⟩

lemma sharp [Closedness] : ∃ W : Ballot σ, W.Sharp := by
  obtain ⟨W, ht, hw⟩ := Closedness.realize σ (target σ)
    (fun ε hε s => approx σ ε hε s (fun i _ => feasible σ i))
  refine ⟨W, ht, fun i ε hε => ?_⟩
  by_contra! h
  have hm : W.score i + ε ∈ opts σ i := by
    intro δ hδ s
    obtain ⟨B, ht', he, hi⟩ := h δ hδ
    exact ⟨B, ht', fun j _ h => (hw j).trans ((he j h).trans (le_add_of_nonneg_right hδ.le)),
      hi.le.trans (le_add_of_nonneg_right hδ.le)⟩
  linarith only [le_target σ hm, hw i, hε]

end Lex

namespace Restrict

section
variable {L : Type*} [RankLat L] (u v x : L)

def bonus (s : ℝ) (u v x : L) :=
  2 * (len (x ⊓ u) + len (x ⊓ v)) - s * len x

lemma sort : len (x ⊓ u) + len (x ⊓ v) ≤ len (x ⊓ (u ⊓ v)) + len (x ⊓ (u ⊔ v)) := by
  have h := gap_sort x x u v
  rw [inf_idem, sup_idem] at h
  simp only [gap_eq] at h
  linarith only [h]

lemma dist_eq (y x : L) :
    dist y x = len y + len x - 2 * len (x ⊓ y) := by
  rw [dist_eq_d1, d1, gap_eq, gap_eq, inf_comm]
  ring

lemma penalty_inf :
    dist (u ⊓ v) x ≤ bonus 3 u v (u ⊓ v) - bonus 3 u v x := by
  rw [dist_eq, bonus, bonus, inf_of_le_left inf_le_left, inf_of_le_left inf_le_right]
  linarith only [sort u v x, show len (x ⊓ (u ⊔ v)) ≤ len x from len_mono inf_le_left]

lemma penalty_sup :
    dist (u ⊔ v) x ≤ bonus 1 u v (u ⊔ v) - bonus 1 u v x := by
  rw [dist_eq, bonus, bonus, inf_of_le_right (show u ≤ u ⊔ v from le_sup_left),
    inf_of_le_right (show v ≤ u ⊔ v from le_sup_right)]
  linarith only [sort u v x, len_val u v,
    show len (x ⊓ (u ⊓ v)) ≤ len (u ⊓ v) from len_mono inf_le_right]

end

variable {σ : Setup P} (W : Ballot σ)
variable (h : W.Sharp) {A B C : S.Obj}

def locus (A) := closure (Set.range (@W.vote A))

lemma vote_mem (r : Request P A) : W.vote r ∈ locus W A :=
  subset_closure (Set.mem_range_self _)

variable {W}
include h

lemma force (s : ℝ) (u v : Ref P A) (x : W.Q.Cut A) (hx : W.Q.Reg x)
    (penalty : ∀ y, dist x y ≤ bonus s (W.read u) (W.read v) x - bonus s (W.read u) (W.read v) y) :
    x ∈ locus W A := by
  rw [locus, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := (W.Q.full A).bdd
  obtain ⟨t, ht, hlarge⟩ : ∃ t : ℝ, 0 < t ∧ M + W.Q.rk A ^ 2 - W.Q.deg x < t * ε := by
    obtain ⟨t, ht⟩ := exists_gt (max 0 ((M + W.Q.rk A ^ 2 - W.Q.deg x) / ε))
    exact ⟨t, (le_max_left ..).trans_lt ht,
      (div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt ht)⟩
  let r : Request P A := .mk u v (t * 2) (by positivity) (t * s) 1 one_pos
  let y := W.vote r
  refine ⟨y, Set.mem_range_self _, (mul_lt_mul_iff_right₀ ht).mp ?_⟩
  have score (z) : W.objective r z =
      W.Q.deg z + t * bonus s (W.read u) (W.read v) z + len z ^ 2 := by
    simp only [Ballot.objective, Ballot.tint, Tint.val, Tint.map, r, Request.refs,
      Request.strike, Request.beta, bonus]
    ring
  have opt : W.objective r x ≤ W.objective r y := h.optimal r hx
  rw [score, score] at opt
  have hdist := mul_le_mul_of_nonneg_left (penalty y) ht.le
  have hrank := pow_le_pow_left₀ (len_nonneg y) (W.Q.len_le_rk y) 2
  have hd : W.Q.deg y ≤ M := hM (W.reg_vote r)
  linarith only [opt, hdist, hrank, hd, hlarge, sq_nonneg (len x)]

lemma force_inf (u v : Ref P A) : W.read u ⊓ W.read v ∈ locus W A :=
  force h 3 u v _ (W.Q.reg_inf (W.reg_read u) (W.reg_read v)) (penalty_inf _ _)

lemma force_sup (u v : Ref P A) : W.read u ⊔ W.read v ∈ locus W A :=
  force h 1 u v _ (W.Q.reg_sup (W.reg_read u) (W.reg_read v)) (penalty_sup _ _)

lemma read_mem (u : Ref P A) : W.read u ∈ locus W A := by
  simpa using force_inf h u u

omit h in
lemma closed : closure (locus W A) ⊆ locus W A :=
  closure_closure (s := _) |>.subset

lemma inf_mem ⦃x y⦄ (hx : x ∈ locus W A) (hy : y ∈ locus W A) : x ⊓ y ∈ locus W A := by
  apply closed
  refine map_mem_closure₂ continuous_inf hx hy ?_
  rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
  exact force_inf h (.gen r) (.gen s)

lemma sup_mem ⦃x y⦄ (hx : x ∈ locus W A) (hy : y ∈ locus W A) : x ⊔ y ∈ locus W A := by
  apply closed
  refine map_mem_closure₂ continuous_sup hx hy ?_
  rintro _ ⟨r, rfl⟩ _ ⟨s, rfl⟩
  exact force_sup h (.gen r) (.gen s)

lemma cut_mem (x) : W.e.cut x ∈ locus W A :=
  closed (map_mem_closure (W.e.isometry A).continuous (σ.input.dense A x)
    (fun z hz => read_mem h (.old z hz)))

lemma bot_mem : ⊥ ∈ locus W A := by rw [← W.e.bot]; exact cut_mem h _
lemma top_mem : ⊤ ∈ locus W A := by rw [← W.e.top]; exact cut_mem h _

lemma right_mem {x} (hx : x ∈ locus W A) (B) : W.Q.right x B ∈ locus W (A * B) := by
  refine closed (map_mem_closure (W.Q.scales_right A B).lipschitz.continuous hx ?_)
  rintro _ ⟨r, rfl⟩
  exact read_mem h (.cyl r B)

lemma comap_mem (f : S.Hom A B) {y} (hy : y ∈ locus W B) : W.Q.comap f y ∈ locus W A := by
  refine closed (map_mem_closure (W.Q.lipschitz_comap f).continuous hy ?_)
  rintro _ ⟨r, rfl⟩
  exact read_mem h (.pre f r)

lemma map_mem (f : S.Hom A B) {x} (hx : x ∈ locus W A) : W.Q.map f x ∈ locus W B := by
  rw [← W.Q.image_via_graph, ← W.e.graph]
  exact comap_mem h _ (sup_mem h (comap_mem h _ (bot_mem h))
    (inf_mem h (cut_mem h _) (comap_mem h _ hx)))

def dat : CarpetData S where
  Cut A := ↥(locus W A)
  rankLat A := by
    let L := ↥(locus W A)
    let : ValLat L :=
      { Subtype.lattice (sup_mem h) (inf_mem h) with
        len := fun x => len x.val
        len_mono := fun _ _ e => len_mono e
        len_val := fun x y => len_val x.val y.val }
    let : BoundedOrder L :=
      { bot := ⟨_, bot_mem h⟩
        bot_le := fun x => show ⊥ ≤ x.val from bot_le
        top := ⟨_, top_mem h⟩
        le_top := fun x => show x.val ≤ ⊤ from le_top }
    let : CompleteSpace L := isClosed_closure.isComplete.completeSpace_coe
    exact RankLat.of L (show len (⊥ : W.Q.Cut A) = 0 from len_bot_eq)
      (fun x y => dist_eq_d1 x.val y.val)

def val (x : (dat h).Cut A) : W.Q.Cut A := x.1

def seed : Builder.Seed S.toPreadd (dat h).Cut where
  map f x := ⟨_, map_mem h f x.2⟩
  comap f y := ⟨_, comap_mem h f y.2⟩
  gc f x y := W.Q.gc f x.1 y.1
  map_id x := Subtype.ext (W.Q.map_id x.1)
  map_comp f g x := Subtype.ext (W.Q.map_comp f g x.1)
  map_zero A B x := Subtype.ext (W.Q.map_zero A B x.1)
  map_sub f g x := W.Q.map_sub f g x.1

lemma iso (A) : Isometry (val (A := A) h) :=
  .of_dist_eq fun _ _ => rfl

lemma full (A) : ((W.Q.D A).comap (val h)).Full where
  sup {x y} hx hy := W.Q.reg_sup (x := x.1) (y := y.1) hx hy
  inf {x y} hx hy := W.Q.reg_inf (x := x.1) (y := y.1) hx hy
  bot := W.Q.reg_bot A
  deg_bot := W.Q.deg_bot A
  supermod {x y} hx hy := W.Q.supermod (x := x.1) (y := y.1) hx hy
  closed := by
    have hc : Continuous (val (A := A) h) :=
      (iso h A).continuous
    exact (W.Q.full A).closed.preimage (hc.prodMap continuous_id)
  bdd := by
    obtain ⟨c, hc⟩ := (W.Q.full A).bdd
    exact ⟨c, fun _ hx => hc hx⟩
  top := W.Q.reg_top A

def shrink : Carpet S where
  toCarpetData := dat h
  toSeed := seed h
  right x B := ⟨_, right_mem h x.2 B⟩
  D A := (W.Q.D A).comap (val h)
  full := full h
  rank_nullity f x y := W.Q.rank_nullity f x.1 y.1
  rk_one := W.Q.rk_one
  len_right x B := W.Q.len_right x.1 B
  right_top A B := Subtype.ext (W.Q.right_top A B)
  right_sup x y B := Subtype.ext (W.Q.right_sup x.1 y.1 B)
  right_one x := Subtype.ext (W.Q.right_one x.1)
  right_mul x B C := Subtype.ext (W.Q.right_mul x.1 B C)
  right_map f x C := Subtype.ext (W.Q.right_map f x.1 C)
  map_whisker_right_le x g := W.Q.map_whisker_right_le x.1 g

def emb : P.Emb (shrink h) where
  cut x := ⟨_, cut_mem h x⟩
  top A := Subtype.ext (W.e.top A)
  sup x y := Subtype.ext (W.e.sup x y)
  len_cut x := W.e.len_cut x
  map f x := Subtype.ext (W.e.map f x)
  right x B := Subtype.ext (W.e.right x B)

lemma split {i : S.Hom A C} {j : S.Hom B C} (hs : W.Q.Split i j) :
    (shrink h).Split i j where
  reg x y := hs.reg x.1 y.1
  deg {x y} := hs.deg (x := x.1) (y := y.1)

lemma move {f : S.Hom A B} {k} (hm : W.Q.Move f k) :
    (shrink h).Move f k where
  reg x := hm.reg x.1
  lip {x y} := hm.lip (x := x.1) (y := y.1)

lemma band (hn : σ.N A) : (shrink h).Band A W.tol where
  upper {x} := (W.band hn).upper (x := x.1)
  lower {x} := (W.band hn).lower (x := x.1)

def ballot : Ballot σ where
  Q := shrink h
  e := emb h
  tol := W.tol
  tol_nonneg := W.tol_nonneg
  tol_le := W.tol_le
  sym := ⟨fun _ _ _ => split h (W.sym.split_ctx ..),
    fun _ _ _ => move h (W.sym.braid_ctx ..)⟩
  total A := W.total A
  glide g := ⟨g.iso, g.nonneg, fun H => move h ((W.glide g).move_whisker H)⟩
  band hn := band h hn
  orth x y := W.orth x.1 y
  reg_strip {_ _ x x'} := W.reg_strip (x := x.1) (x' := x'.1)
  bound_strip {_ _ x x'} := W.bound_strip (x := x.1) (x' := x'.1)
  twist_strip {_ _ _ _} g {_ x x'} := W.twist_strip g (x := x.1) (x' := x'.1)
  vote r := ⟨_, vote_mem W r⟩
  reg_vote r := W.reg_vote r

lemma read_eq (u : Ref P A) : val h ((ballot h).read u) = W.read u := by
  cases u <;> rfl

lemma score_eq (i) : (ballot h).score i = W.score i := by
  simp only [Ballot.score, Ballot.objective, Ballot.tint, Tint.val, Tint.map,
    ← read_eq h]
  rfl

lemma winner : (ballot h).Winner where
  zero := h.zero
  sharp i ε he := by
    simp only [score_eq]
    exact h.sharp i ε he
  dense A x := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨_, ⟨r, rfl⟩, hr⟩ := Metric.mem_closure_iff.mp x.2 ε he
    exact ⟨_, Set.mem_range_self r, hr⟩

end Restrict

public theorem existence [Closedness] : Existence := by
  constructor
  intro S' P' σ
  obtain ⟨W, h⟩ := Lex.sharp σ
  exact ⟨_, Restrict.winner h⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet.Win
