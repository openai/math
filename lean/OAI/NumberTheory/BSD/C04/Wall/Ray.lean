module

public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.C04.Wall.Koszul
import OAI.NumberTheory.BSD.C04.Herm.RankOne
import OAI.NumberTheory.BSD.C04.Wall.Bidiag

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.GOp
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {I : Type*} [AddCommGroup I] {C : Stage} {X : I → C.Obj}

/-- Cover at target for positive bottom volume. -/
def PosCover (a b : GOp X X) : Prop :=
  ∀ i, 0 < (X (i - a.deg - b.deg)).vol → a.Cover b i

theorem PosCover.symm {a b : GOp X X} (h : a.PosCover b) : b.PosCover a :=
  fun i hi => (h i (by rwa [sub_right_comm])).symm

theorem PosCover.cover {a b : GOp X X} (h : a.PosCover b) (i) (hi : 0 < (X i).vol) :
    a.Cover b (i + a.deg + b.deg) :=
  h _ (by rwa [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right])

theorem PosCover.mul_right {a b c : GOp X X} (h : a.PosCover b) (h' : a.PosCover c)
    (hc : Commute a b)
    (hv : ∀ i, 0 < (X i).vol → 0 < (X (i + c.deg)).vol) :
    a.PosCover (b*c) := by
  intro i hi
  rw [deg_mul, add_comm c.deg, sub_add_eq_sub_sub] at hi
  have hi' := hv _ hi
  rw [sub_add_cancel] at hi'
  exact (h i hi').mul_right (h' (i - b.deg) (by rwa [sub_right_comm i])) hc (sub_add_cancel ..)

theorem PosCover.pow_right {a b : GOp X X} (h : a.PosCover b) (hc : Commute a b)
    (hv : ∀ i, 0 < (X i).vol → 0 < (X (i + b.deg)).vol) (n : ℕ) :
    a.PosCover (b^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun i _ => cover_one_right a i
  | succ n ih => rw [pow_succ]; exact ih.mul_right h (hc.pow_right n) hv

variable {R : Type*} [Field R] [LinearOrder R] [Algebra R ℝ]

/-- Volume formula: along each line, a multiple of a positive part. -/
def Grows (δ : R →+ I) (X : I → C.Obj) : Prop :=
  ∀ i, ∃ (r : R) (c : ℝ), ∀ t, (X (i + δ t)).vol = c * algebraMap R ℝ (max (r+t) 0)

/-- One-ray hypotheses for a pair of labels. -/
structure Ray (δ : R →+ I) (a b : Thick R → GOp X X) : Prop where
  grows : Grows δ X
  deg_left (s) : (a s).deg = δ s.val
  deg_right (t) : (b t).deg = δ t.val
  commute (s t) : Commute (a s) (b t)
  commute_left (s t) : Commute (a s) (a t)
  commute_right (s t) : Commute (b s) (b t)
  cover (s t) : (a s).PosCover (b t)

variable {δ : R →+ I} {a b : Thick R → GOp X X}

theorem Ray.symm (h : Ray δ a b) : Ray δ b a :=
  ⟨h.grows, h.deg_right, h.deg_left, fun s t => (h.commute t s).symm,
    h.commute_right, h.commute_left, fun s t => (h.cover t s).symm⟩

variable [StarRing R] [TrivialStar R] [StarOrderedRing R]

local notation "ρ" => algebraMap R ℝ

namespace Grows

private theorem emb_mono : StrictMono ρ :=
  Herm.algebraMap_strictMono_of_trivial R ℝ

omit [TrivialStar R] in
theorem line (h : Grows δ X) (i) :
    ∃ (r : R) (c : ℝ), 0 ≤ c ∧ ∀ t, (X (i + δ t)).vol = c * ρ (max (r+t) 0) := by
  obtain ⟨r,c,H⟩ := h i
  refine ⟨r,c,?_,H⟩
  have := (X (i + δ (1-r))).vol_nonneg
  rwa [H, add_sub_cancel, max_eq_left zero_le_one, map_one, mul_one] at this

theorem monotone (h : Grows δ X) (i) : Monotone fun t => (X (i + δ t)).vol := by
  obtain ⟨r,c,hc,H⟩ := h.line i
  intro s t hst
  dsimp only
  rw [H, H]
  exact mul_le_mul_of_nonneg_left (emb_mono.monotone
    (max_le_max_right _ (add_le_add_right hst _))) hc

theorem vol_le (h : Grows δ X) (i) {s : R} (hs : 0 ≤ s) : (X i).vol ≤ (X (i + δ s)).vol := by
  simpa only [map_zero, add_zero] using h.monotone i hs

omit [TrivialStar R] in
/-- On a line not everywhere zero, positive volumes can be arbitrarily small. -/
theorem exists_small (h : Grows δ X) (i)
    (hn : ¬ ∀ t, (X (i + δ t)).vol = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 < (X (i + δ t)).vol ∧ (X (i + δ t)).vol < ε := by
  obtain ⟨r,c,hc,H⟩ := h.line i
  rcases hc.eq_or_lt with e | hc
  · exact (hn fun t => by rw [H, ← e, zero_mul]).elim
  obtain ⟨q, hq, hqe⟩ := exists_rat_btwn (div_pos hε hc)
  refine ⟨q - r, ?_⟩
  have hq' : (0 : R) ≤ q := Rat.cast_nonneg.mpr (Rat.cast_nonneg.mp hq.le)
  rw [H, add_sub_cancel, max_eq_left hq', map_ratCast]
  exact ⟨mul_pos hc hq, (lt_div_iff₀' hc).mp hqe⟩

/-- Going sufficiently many steps backwards gives volume zero. -/
theorem exists_nsmul (h : Grows δ X) (i) {s : R} (hs : 0 < s) :
    ∃ n : ℕ, (X (i - n • δ s)).vol = 0 := by
  obtain ⟨r,c,H⟩ := h i
  obtain ⟨n, hn⟩ := exists_nat_gt (ρ r / ρ s)
  have hns : r < n • s := by
    apply emb_mono.lt_iff_lt.mp
    rw [map_nsmul, nsmul_eq_mul]
    exact (div_lt_iff₀ ((map_zero _).symm.trans_lt (emb_mono hs))).mp hn
  refine ⟨n, ?_⟩
  rw [← map_nsmul, sub_eq_add_neg, ← map_neg, H, ← sub_eq_add_neg,
    max_eq_right (sub_nonpos.mpr hns.le), map_zero, mul_zero]

omit [TrivialStar R] in
theorem pos_affine (h : Grows δ X) {i} (hi : 0 < (X i).vol) :
    ∃ c : ℝ, ∀ t : R, 0 ≤ t → (X (i + δ t)).vol = (X i).vol + c * ρ t := by
  obtain ⟨r,c,H⟩ := h i
  have h₀ := H 0
  rw [map_zero, add_zero, add_zero] at h₀
  have hr : 0 < r := by
    by_contra! hr
    rw [max_eq_right hr, map_zero, mul_zero] at h₀
    exact hi.ne' h₀
  exact ⟨c, fun t ht => by
    rw [H, max_eq_left (add_nonneg hr.le ht), map_add, mul_add, h₀, max_eq_left hr.le]⟩

end Grows

variable {f g : GOp X X} {s t : R}

omit [TrivialStar R] in
theorem PosCover.nullity_pos (hc : f.PosCover g) (hv : Grows δ X)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : f.deg = δ s) (hg : g.deg = δ t)
    {i} (hi : 0 < (X i).vol) :
    f.nullity g i = (X i).vol := by
  obtain ⟨c,h⟩ := hv.pos_affine hi
  rw [(hc.cover i hi).nullity_eq, hf, hg, h _ hs, h _ ht, add_assoc i, ← map_add,
    h _ (add_nonneg hs ht), map_add, mul_add]
  abel

namespace Ray

/-- Monicity of one thickness: use cover with the other label,
choosing thickness so bottom volume is tiny but positive. -/
theorem mono [C.Strict] (h : Ray δ a b) (s) : (a s).Mono := by
  apply mono_iff.mpr
  intro i
  symm
  refine eq_of_len bot_le ?_
  rw [Cut.len_bot]
  by_contra! hker
  have hi := hker.trans_le (Cut.len_le_vol _)
  have hn : ¬ ∀ t, (X (i + δ t)).vol = 0 :=
    fun he => hi.ne' (by simpa only [map_zero, add_zero] using he 0)
  obtain ⟨t, ht, ht'⟩ := h.grows.exists_small i hn hker

  have ht0 : t < 0 := lt_of_not_ge fun h0 =>
    not_lt_of_ge ((Cut.len_le_vol _).trans (h.grows.vol_le i h0)) ht'
  let u : Thick R := ⟨-t, neg_nonneg.mpr ht0.le⟩
  have e : i - (b u).deg = i + δ t := by
    rw [h.deg_right, show u.val = -t from rfl, map_neg, sub_neg_eq_add]
  have hk := len_ker_le_nullity (a s) (b u) i
  rw [e, (h.cover s u).nullity_pos h.grows s.prop u.prop
    (h.deg_left s) (h.deg_right u) ht] at hk
  exact not_lt_of_ge hk ht'

variable [C.Strict]

/-- Even for an auxiliary pencil (e.g. marker pencil), estimate
the boundary kernel length. Embed into such a kernel at higher
grades; at positive bottom volume the length is computed from cover. -/
theorem nullity_bound (h : Ray δ a b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : f.deg = δ s) (hg : g.deg = δ t)
    (cf : ∀ u, Commute f (a u)) (cg : ∀ u, Commute g (a u))
    (cov : f.PosCover g) (i) :
    f.nullity g i ≤ (X i).vol := by
  rcases (X i).vol_nonneg.eq_or_lt with hi | hi
  · rw [← hi]
    by_cases hn : ∀ t, (X (i + δ t)).vol = 0
    · exact (nullity_le f g i).trans_eq (by rw [hf, hg, hn, hn, add_zero])
    by_contra! hp
    obtain ⟨r, hr, hr'⟩ := h.grows.exists_small i hn hp
    have hr0 : 0 < r := by
      by_contra! he
      have hle := h.grows.monotone i he
      dsimp only at hle
      rw [map_zero, add_zero, ← hi] at hle
      exact not_lt_of_ge hle hr
    rw [← cov.nullity_pos h.grows hs ht hf hg hr] at hr'
    let u : Thick R := ⟨r,hr0.le⟩
    have hsh := nullity_le_shift (cf u) (cg u) (h.mono u) i
    rw [h.deg_left] at hsh
    exact not_lt_of_ge hsh hr'
  · exact (cov.nullity_pos h.grows hs ht hf hg hi).le

theorem lex (h : Ray δ a b) (s t) : (a s).Lex (b t) :=
  ((h.mono s).joint _).lex_of_nullity_le (h.commute s t)
    (h.nullity_bound s.prop t.prop (h.deg_left s) (h.deg_right t)
      (h.commute_left s) (fun u => (h.commute u t).symm) (h.cover s t))

/-- Monicity for pencil members via the nullity bound for a high power
of the other member. -/
theorem pencil_mono (h : Ray δ a b)
    (hs : 0 ≤ s) (ht : 0 < t) (hf : f.deg = δ s) (hg : g.deg = δ t)
    (cf : ∀ u, Commute f (a u)) (cg : ∀ u, Commute g (a u))
    (hc : Commute f g) (cov : f.PosCover g) : f.Mono := by
  apply mono_iff.mpr
  intro i
  symm
  refine eq_of_len bot_le ?_
  obtain ⟨n, hn⟩ := h.grows.exists_nsmul i ht
  have hv : ∀ j, 0 < (X j).vol → 0 < (X (j + g.deg)).vol :=
    fun j hj => by rw [hg]; exact hj.trans_le (h.grows.vol_le j ht.le)
  have hd : (g^n).deg = δ (n • t) := by rw [deg_pow, hg, map_nsmul]
  refine (len_ker_le_nullity f (g^n) i).trans ((h.nullity_bound hs (nsmul_nonneg ht.le n)
    hf hd cf (fun u => (cg u).pow_left n) (cov.pow_right hc hv n) _).trans_eq ?_)
  rw [hd, map_nsmul, hn, Cut.len_bot]

theorem pencil (h : Ray δ a b)
    (ht : 0 < t) (hf : f.deg = δ t) (hg : g.deg = δ t)
    (cf : ∀ u, Commute f (a u)) (cg : ∀ u, Commute g (a u))
    (hc : Commute f g) (cov : f.PosCover g) :
    f.Mono ∧ g.Mono ∧ f.Lex g := by
  have hm := h.pencil_mono ht.le ht hf hg cf cg hc cov
  exact ⟨hm, h.pencil_mono ht.le ht hg hf cg cf hc.symm cov.symm,
    (hm.joint _).lex_of_nullity_le hc (h.nullity_bound ht.le ht.le hf hg cf cg cov)⟩

end Ray
end OAI.NumberTheory.BSD.GOp

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {I : Type*} [AddCommGroup I] {C : Stage} {X : I → C.Obj}

theorem GOp.PosCover.cover_of_constant [C.Strict] {a b : GOp X X}
    (h : a.PosCover b)
    (ha : ∀ i, (X (i + a.deg)).vol = (X i).vol)
    (hb : ∀ i, (X (i + b.deg)).vol = (X i).vol)
    (i) : a.Cover b i := by
  rcases (X i).vol_nonneg.eq_or_lt with he | hi
  · exact eq_of_len le_top (by rw [len_top, ← he]; exact Cut.len_nonneg _)
  apply h
  rw [← hb, sub_add_cancel, ← ha, sub_add_cancel]
  exact hi

namespace WallAct
variable {ι R : Type*} {a b : Wall ι}

/-- To verify the one-ray hypotheses for walls. -/
theorem ray [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra R ℝ]
    {w : WallPos ι R →+ I} (D : WallAct w X) {δ : R →+ I}
    (ha : ∀ s, (D.single a s).deg = δ s.val)
    (hb : ∀ s, (D.single b s).deg = δ s.val)
    (hv : GOp.Grows δ X)
    (hc : ∀ s t, (D.single a s).PosCover (D.single b t)) :
    GOp.Ray δ (D.single a) (D.single b) :=
  ⟨hv, ha, hb, fun _ _ => D.single_commute ..,
    fun _ _ => D.single_commute .., fun _ _ => D.single_commute .., hc⟩

variable [AddCommGroup R] [Preorder R] [IsOrderedAddMonoid R]
  {w : WallPos ι R →+ I} (D : WallAct w X)

set_option maxSynthPendingDepth 2

theorem _root_.OAI.NumberTheory.BSD.WallPos.exists_add {p q : WallPos ι R} (h : p ≤ q) : ∃ r, q = p+r :=
  ⟨⟨q.val - p.val, sub_nonneg.mpr h⟩, Subtype.ext (add_sub_cancel ..).symm⟩

theorem range_antitone (i) : Antitone fun p => (D p).range i := by
  intro p q h
  obtain ⟨r,rfl⟩ := WallPos.exists_add h
  dsimp only
  rw [D.add]
  exact GOp.range_comp_le ..

theorem ker_monotone (i) : Monotone fun p => (D p).ker i := by
  intro p q h
  obtain ⟨r,rfl⟩ := WallPos.exists_add h
  dsimp only
  rw [D.add']
  exact GOp.ker_le_comp ..

theorem range_single_antitone (a i) : Antitone fun s => (D.single a s).range i :=
  fun _ _ h => D.range_antitone i (Finsupp.single_mono h)

theorem ker_single_monotone (a i) : Monotone fun s => (D.single a s).ker i :=
  fun _ _ h => D.ker_monotone i (Finsupp.single_mono h)

/-- The constant-volume analogue of the one-ray lemma. -/
theorem lex_of_constant [C.Strict]
    (hd : ∀ s, (D.single a s).deg = (D.single b s).deg)
    (hv : ∀ s i, (X (i + (D.single a s).deg)).vol = (X i).vol)
    (hc : ∀ s t, (D.single a s).PosCover (D.single b t)) (s t) :
    (D.single a s).Lex (D.single b t) := by
  have cov (s t) := (hc s t).cover_of_constant (hv s) (fun i => by rw [← hd, hv])
  refine GOp.Joint.lex_of_constant ?_ (D.single_commute ..) (cov s t) (hv s)
  intro i
  have h := GOp.lex_of_constant (D.single_commute ..) (hd (s+t)) (cov _ _) (hv _)
  apply le_bot_iff.mp
  rw [← h.joint i]
  have hs : s ≤ s+t := show s.val ≤ s.val + t.val from le_add_of_nonneg_right t.prop
  have ht : t ≤ s+t := show t.val ≤ s.val + t.val from le_add_of_nonneg_left s.prop
  exact inf_le_inf (D.ker_single_monotone a i hs) (D.ker_single_monotone b i ht)

end WallAct
end OAI.NumberTheory.BSD

/-! ## Matrix widths -/

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {ι R : Type*} [Finite ι] [Field R] [LinearOrder R] [Algebra R ℝ]
  [StarRing R] [TrivialStar R] [StarOrderedRing R] {C : Stage}

namespace GOp

local notation "ρ" => algebraMap R ℝ

/-- Exact volume formula along each line. The factor is allowed
to differ from line to line (useful for axial systems). -/
def DeltaLine (X : Herm ι R → C.Obj) (v : Col ι) : Prop :=
  ∀ A, ∃ c : ℝ, ∀ t : R, (X (A + t • v.sq R)).vol =
    c * ρ (A + t • v.sq R).delta

namespace DeltaLine

variable {X : Herm ι R → C.Obj} {v : Col ι} {A B : Herm ι R}
variable (h : DeltaLine X v)
include h

omit [StarOrderedRing R] in
theorem pd (hX : 0 < (X A).vol) : A.PD := by
  obtain ⟨c,hc⟩ := h A
  by_contra k
  have := hc 0
  rw [zero_smul, add_zero, Herm.delta_of_not k, map_zero, mul_zero] at this
  exact hX.ne' this

theorem grows :
    Grows (LinearMap.toSpanSingleton R _ (v.sq R)).toAddMonoidHom X := by
  intro A
  obtain ⟨c,hc⟩ := h A
  obtain ⟨r,d,-,hd⟩ := A.exists_delta_add_outer (v.vec_ne_zero R)
  refine ⟨r,c * ρ d, fun t => (hc t).trans ?_⟩
  rw [v.sq_eq R, hd, map_mul, mul_assoc]

theorem affine (hp : A.PD) :
    ∃ c : ℝ, ∀ t : R, (X (A + t • v.sq R)).vol =
      c * ρ (max (A.span (v.vec R) + t) 0) := by
  obtain ⟨c,hc⟩ := h A
  refine ⟨c * ρ (A.delta / A.span (v.vec R)), fun t => (hc t).trans ?_⟩
  rw [v.sq_eq R, hp.delta_add_outer (v.vec_ne_zero R), map_mul, mul_assoc]

theorem vol_sub_span (hp : A.PD) :
    (X (A - A.span (v.vec R) • v.sq R)).vol = 0 := by
  obtain ⟨c,hc⟩ := h.affine hp
  rw [sub_eq_add_neg, ← neg_smul, hc, add_neg_cancel, max_self, map_zero, mul_zero]

theorem vol_split {s t : R} (hp : A.PD) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : A.span (v.vec R) = s+t) :
    (X (A - t • v.sq R)).vol + (X (A - s • v.sq R)).vol = (X A).vol := by
  obtain ⟨c,hc⟩ := h.affine hp
  have h₀ := hc 0
  rw [zero_smul, add_zero, add_zero] at h₀
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, hc, hc, h₀, he,
    add_neg_cancel_right, show s+t + -s = t by rw [add_comm s, add_neg_cancel_right],
    max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), map_add, mul_add]

theorem vol_add_n_span (hp : A.PD) (n : ℕ) :
    (X (A + n • (A.span (v.vec R) • v.sq R))).vol = (n+1 : ℝ) * (X A).vol := by
  obtain ⟨c,hc⟩ := h.affine hp
  have h₀ := hc 0
  rw [zero_smul, add_zero, add_zero] at h₀
  have ha := (hp.span_pos (v.vec_ne_zero R)).le
  rw [← smul_assoc, hc, h₀, max_eq_left (add_nonneg ha (nsmul_nonneg ha n)),
    max_eq_left ha, map_add, map_nsmul, nsmul_eq_mul]
  ring

variable [C.Strict] {f g : GOp X X}

/-- Direct sum decomposition at equality of the spans, via the boundary. -/
theorem boundary_bijective (hl : f.Lex g) {s t : R} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hf : f.deg = s • v.sq R) (hg : g.deg = t • v.sq R)
    (hp : A.PD) (he : A.span (v.vec R) = s+t) :
    Function.Bijective (f.boundary g (A - g.deg) (A - f.deg) A) := by
  apply hl.boundary_bijective _ _ (sub_add_cancel ..) (h.vol_sub_span hp)
  · rw [hf, hg]
    exact h.vol_split hp hs ht he
  · rw [he, add_smul, hf, hg]
    abel
  · rw [he, add_smul, hf, hg, sub_add_eq_sub_sub, sub_add_cancel]

/-- Monomial isomorphism out of the width of span one unit. -/
theorem monomials_bijective (hl : f.Lex g) (hp : A.PD)
    (hf : f.deg = A.span (v.vec R) • v.sq R) (hg : g.deg = f.deg)
    (n : ℕ) (he : A + n • f.deg = B) :
    Function.Bijective (f.monomials g n A B) := by
  have hz : (X (A - f.deg)).vol = 0 := by rw [hf, h.vol_sub_span hp]
  have hg' : A - f.deg + g.deg = A := by rw [hg, sub_add_cancel]
  refine ⟨hl.monomials_injective (sub_add_cancel ..) hg' he hz,
    hl.monomials_surjective (sub_add_cancel ..) hg' he ?_⟩
  rw [hz, mul_zero, sub_zero, ← he, hf, h.vol_add_n_span hp]

end DeltaLine
end GOp

variable {a b : Wall ι}

theorem WallAct.ray_of_deltaLine {X : Herm ι R → C.Obj} (D : WallAct WallPos.weight X)
    (hv : GOp.DeltaLine X a.col)
    (h : a.Alt b) (hc : ∀ A, D.CoverAt a b A) :
    GOp.Ray (LinearMap.toSpanSingleton R _ (a.sq R)).toAddMonoidHom
      (D.single a) (D.single b) := by
  apply D.ray
  · intro s
    rw [D.deg_single, WallPos.weight_single]
    rfl
  · intro s
    rw [D.deg_single, WallPos.weight_single, h.sq R]
    rfl
  · rw [← a.sq_col R]
    exact hv.grows
  · intro s t A hA
    apply hc
    rw [D.deg_single, WallPos.weight_single, D.deg_single, WallPos.weight_single,
      ← h.sq R, ← sub_add_eq_sub_sub, ← add_smul] at hA
    exact hv.pd hA

namespace WallSys

variable {c : ℝ} (W : WallSys ι R C c)

theorem vol_one : (W.obj 1).vol = c := by
  rw [W.vol, Herm.delta_one, map_one, mul_one]

include W in
theorem factor_nonneg : 0 ≤ c :=
  (W.obj 1).vol_nonneg.trans_eq W.vol_one

theorem vol_of_not {A : Herm ι R} (h : ¬ A.PD) : (W.obj A).vol = 0 := by
  rw [W.vol, Herm.delta_of_not h, map_zero, mul_zero]

theorem deltaLine (v) : GOp.DeltaLine W.obj v :=
  fun _ => ⟨c, fun _ => W.vol _⟩

theorem ray (h : a.Alt b) :
    GOp.Ray (LinearMap.toSpanSingleton R _ (a.sq R)).toAddMonoidHom
      (W.D.single a) (W.D.single b) :=
  W.D.ray_of_deltaLine (W.deltaLine _) h (W.cover h)

variable [C.Strict]

theorem lex (h : a.Alt b) (s t) :
    (W.D.single a s).Lex (W.D.single b t) :=
  (W.ray h).lex s t

theorem mono_single (a : Wall ι) (s) : (W.D.single a s).Mono := by
  obtain ⟨b, h⟩ := a.exists_alt
  exact (W.ray h).mono s

theorem mono (p) : (W.D p).Mono := by
  induction p using WallPos.induction with
  | zero => rw [W.D.zero]; exact GOp.iso_one.1
  | single => exact W.mono_single ..
  | add _ _ h k => rw [W.D.add]; exact h.comp k

end WallSys
end OAI.NumberTheory.BSD
