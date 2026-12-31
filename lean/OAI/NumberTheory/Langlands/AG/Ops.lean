module

public import OAI.NumberTheory.Langlands.AG.HeightBasic
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QC.Sec.Functions
import OAI.NumberTheory.Langlands.AG.QC.Spec
import Mathlib.Tactic.Module

/-! # Verdancy: addition, minimum, positive scaling -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.VHeight

open Langlands
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {t : Parameter G} {u : Parameter H}
variable {h h' : VHeight t}

lemma regular_scalar (t : Parameter G) : Regular (scalar t) where
  ext {A B} e x hx _ := by
    change _ = B.val (B.ι (t.val (X.map e.r x)))
    rw [← t.map, e.comm, e.val (A.ι_eq_zero.not.mpr hx)]
    rfl
  unit {A} _ _ h := A.val_isUnit h

lemma ByList.singleton (s : (QC.unit X).Sec)
    (H : ∀ (A : ValEnv k) (x : X A.R) (hx), s.eval x ≠ (0:A.R) ∧
      h A ⟨x, hx⟩ = A.val (A.ι (s.eval x))) : ByList h :=
  ⟨Unit, inferInstance, fun _ => s, fun A x hx =>
    ⟨fun _ _ => (H A x hx).2.le, (), H A x hx⟩⟩

lemma byList_scalar (t : Parameter G) : ByList (scalar t) :=
  .singleton t.sec fun _ _ h => ⟨h, rfl⟩

lemma byList_zero : ByList (0 : VHeight t) :=
  .singleton 1 fun A _ _ => ⟨one_ne_zero (α := A.R), (A.val_isUnit isUnit_one).symm⟩

lemma ByList.pull {f : X ⟶ Y} {h : VHeight u} (b : ByList h) (a : t.Away u f) :
    ByList (pull a h) := by
  obtain ⟨ι, _, s, w⟩ := b
  exact ⟨ι, ‹_›, fun i => (s i).pull f, fun A x hx => w A _ (a.ne A hx)⟩

lemma ByList.add (b : ByList h) (c : ByList h') : ByList (h+h') := by
  obtain ⟨ι, _, s, w⟩ := b
  obtain ⟨κ, _, r, v⟩ := c
  refine ⟨ι × κ, inferInstance, fun i => s i.1 * r i.2, fun A x hx => ?_⟩
  have e (a b : A.R) (ha : a ≠ 0) (hb : b ≠ 0) :
      A.val (A.ι (a*b)) = A.val (A.ι a) + A.val (A.ι b) := by
    rw [A.ι_mul]
    exact A.val_mul (A.ι_eq_zero.not.mpr ha) (A.ι_eq_zero.not.mpr hb)
  obtain ⟨l, i, hi, ei⟩ := w A x hx
  obtain ⟨m, j, hj, ej⟩ := v A x hx
  refine ⟨fun ⟨i', j'⟩ h => ?_, (i, j), mul_ne_zero hi hj,
    (congrArg₂ (·+·) ei ej).trans (e _ _ hi hj).symm⟩
  obtain ⟨a, b⟩ := (mul_ne_zero_iff (M₀ := A.R)).mp h
  exact (add_le_add (l i' a) (m j' b)).trans (e _ _ a b).ge

lemma ByList.inf (b : ByList h) (c : ByList h') : ByList (h ⊓ h') := by
  obtain ⟨ι, _, s, w⟩ := b
  obtain ⟨κ, _, r, v⟩ := c
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim s r, fun A x hx => ?_⟩
  obtain ⟨l, i, hi, ei⟩ := w A x hx
  obtain ⟨m, j, hj, ej⟩ := v A x hx
  constructor
  · rintro (i|j) ne
    · exact inf_le_of_left_le (l i ne)
    · exact inf_le_of_right_le (m j ne)
  · rcases le_total (h A ⟨x, hx⟩) (h' A ⟨x, hx⟩) with e|e
    · exact ⟨.inl i, hi, (inf_eq_left.mpr e).trans ei⟩
    · exact ⟨.inr j, hj, (inf_eq_right.mpr e).trans ej⟩

lemma ByList.nsmul (b : ByList h) (n : ℕ) : ByList (n • h) := by
  induction n with
  | zero => rw [zero_smul]; exact byList_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add b

lemma ByList.listed (b : ByList h) : Listed h :=
  ⟨1, 0, Nat.one_pos, by simpa using b⟩

lemma Listed.common (b : Listed h) (c : Listed h') :
    ∃ n m : ℕ, n > 0 ∧ ByList (n • h + m • scalar t) ∧ ByList (n • h' + m • scalar t) := by
  obtain ⟨n, m, hn, b⟩ := b
  obtain ⟨n', m', hn', c⟩ := c
  refine ⟨n*n', m*n'+m'*n, Nat.mul_pos hn hn', ?_, ?_⟩
  · convert (b.nsmul n').add ((byList_scalar _).nsmul (m'*n)) using 1
    module
  · convert (c.nsmul n).add ((byList_scalar _).nsmul (m*n')) using 1
    module

lemma Listed.add (b : Listed h) (c : Listed h') : Listed (h+h') := by
  obtain ⟨n, m, hn, b, c⟩ := b.common c
  refine ⟨n, m+m, hn, ?_⟩
  convert b.add c using 1
  module

lemma Listed.inf (b : Listed h) (c : Listed h') : Listed (h ⊓ h') := by
  obtain ⟨n, m, hn, b, c⟩ := b.common c
  refine ⟨n, m, hn, ?_⟩
  convert b.inf c using 1
  funext A x
  change n • (h A x ⊓ h' A x) + m • scalar t A x =
    (n • h A x + m • scalar t A x) ⊓ (n • h' A x + m • scalar t A x)
  have hm : Monotone (fun r : ℝ => n • r + m • scalar t A x) :=
    fun _ _ e => add_le_add_left (nsmul_le_nsmul_right e n) _
  exact hm.map_min


lemma Listed.over (b : Listed h) (f : Y ⟶ X) : Listed (h.over f) := by
  obtain ⟨n, m, hn, b⟩ := b
  exact ⟨n, m, hn, b.pull (t.over_away f)⟩

lemma Listed.verdant (b : Listed h) (r : h.Regular) : h.Verdant :=
  ⟨r, fun p => ⟨_, 𝟙 X, CompStable.id _, ⟨p, ptMap_id p⟩, b.over _⟩⟩

lemma Verdant.common_loc (b : h.Verdant) (c : h'.Verdant) (p : X.Pt) :
    ∃ (Y : Space k) (f : Y ⟶ X), Etale f ∧ p ∈ Set.range (ptMap f) ∧
      Listed (h.over f) ∧ Listed (h'.over f) := by
  obtain ⟨U, f, hf, ⟨x, hx⟩, bx⟩ := b.loc p
  obtain ⟨V, g, hg, ⟨y, hy⟩, cy⟩ := c.loc p
  obtain ⟨z, hz, _⟩ := (pb.isPullback f g).exists_pt x y (hx.trans hy.symm)
  refine ⟨_, pb.fst f g ≫ f, (hg.pb_fst f).comp hf,
    ⟨z, by rw [ptMap_comp, hz, hx]⟩, bx.over _, ?_⟩
  rw [pb.condition]
  exact cy.over _

lemma Verdant.add (b : h.Verdant) (c : h'.Verdant) : Verdant (h+h') where
  regular := b.regular.add c.regular
  loc p := by
    obtain ⟨Y, f, e, hit, b, c⟩ := b.common_loc c p
    exact ⟨_, _, e, hit, b.add c⟩

lemma Verdant.inf (b : h.Verdant) (c : h'.Verdant) : Verdant (h⊓h') where
  regular := b.regular.inf c.regular
  loc p := by
    obtain ⟨Y, f, e, hit, b, c⟩ := b.common_loc c p
    exact ⟨_, _, e, hit, b.inf c⟩

lemma verdant_zero : Verdant (0 : VHeight t) :=
  byList_zero.listed.verdant regular_zero

lemma verdant_scalar (t : Parameter G) : Verdant (scalar t) :=
  (byList_scalar t).listed.verdant (regular_scalar t)

lemma verdant_neg_scalar (t : Parameter G) : Verdant (-scalar t) := by
  refine Listed.verdant ⟨1, 1, Nat.one_pos, by simpa using (byList_zero (t := t))⟩ ?_
  simpa using (regular_scalar t).smul (-1)

lemma Verdant.nsmul (b : h.Verdant) (n : ℕ) : Verdant (n • h) := by
  induction n with
  | zero => rw [zero_smul]; exact verdant_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add b

lemma Listed.of_nsmul {n : ℕ} (hn : n > 0) (b : Listed (n • h)) : Listed h := by
  obtain ⟨a, m, ha, b⟩ := b
  exact ⟨a*n, m, Nat.mul_pos ha hn, by rwa [mul_smul]⟩

lemma Verdant.smul_rat (b : h.Verdant) {r : ℚ} (hr : 0 ≤ r) :
    Verdant (r • h) := by
  have rr : r • h = (r : ℝ) • h := by rw [Rat.cast_smul_eq_qsmul]
  have hz : (r.num.toNat : ℚ) = r.den * r := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr),
      mul_comm, Rat.mul_den_eq_num]
  have c : Verdant (r.den • r • h) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, ← hz, Nat.cast_smul_eq_nsmul]
    exact b.nsmul _
  refine ⟨by rw [rr]; exact b.regular.smul _, fun p => ?_⟩
  obtain ⟨Y, f, e, hit, w⟩ := c.loc p
  exact ⟨_, _, e, hit, .of_nsmul r.den_pos w⟩

lemma Verdant.over (b : h.Verdant) (f : Y ⟶ X) : Verdant (h.over f) where
  regular := b.regular.pull _
  loc p := by
    obtain ⟨U, g, e, ⟨q, eq⟩, w⟩ := b.loc (ptMap f p)
    obtain ⟨z, _, hz⟩ := (pb.isPullback g f).exists_pt q p eq
    refine ⟨_, _, e.pb_snd f, ⟨z, hz⟩, ?_⟩
    change Listed (h.over (pb.snd g f ≫ f))
    rw [← pb.condition]
    exact w.over _


variable {R : CommAlgCat.{0} k} {f : X ⟶ Y}

lemma _root_.OAI.NumberTheory.Langlands.AG.Parameter.Away.val_dvd (a : t.Away u f) (x : X R) :
    ∃ n : ℕ, u.val (f.app x) ∣ t.val x ^ n := by
  have h := a (X.map (toAway (t.val x)) x) (by rw [← t.map]; exact isUnit_toAway _)
  rw [f.naturality, ← u.map, toAway_apply] at h
  exact (IsLocalization.Away.algebraMap_isUnit_iff _).mp h

private lemma val_pow' (A : ValEnv k) (x : A.K) (hx : x ≠ 0) (n : ℕ) :
    A.val (x^n) = n • A.val x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, A.val_mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]

section
variable {P : GD (Spec R)} {s : Parameter P} {g : Spec R ⟶ Y}

lemma byList_gap (a : s.Away u g) :
    ∃ n : ℕ, ByList (n • scalar s - pull a (scalar u)) := by
  obtain ⟨n, r, e⟩ := a.val_dvd (𝟙 R)
  refine ⟨n, .singleton (QC.specSec r) fun A x hx => ?_⟩
  change R ⟶ A.R at x
  have sx : s.val x ^ n = u.val (g.app x) * x r := by
    have h := congrArg x.hom e
    rw [map_pow, map_mul] at h
    change x (s.val (𝟙 R)) ^ n = x (u.val (g.app (𝟙 R))) * _ at h
    erw [s.map, u.map, ← g.naturality] at h
    exact h
  have ns := pow_ne_zero n hx
  rw [sx] at ns
  obtain ⟨b, c⟩ := mul_ne_zero_iff.mp ns
  refine ⟨c, ?_⟩
  change n • A.val (A.ι (s.val x)) - A.val (A.ι (u.val (g.app x))) = A.val (A.ι (x r))
  rw [← val_pow' A _ (A.ι_eq_zero.not.mpr hx), ← map_pow, sx, A.ι_mul,
    A.val_mul (A.ι_eq_zero.not.mpr b) (A.ι_eq_zero.not.mpr c), add_sub_cancel_left]

lemma Listed.pull_spec {z : VHeight u} (b : Listed z) (a : s.Away u g) :
    Listed (pull a z) := by
  obtain ⟨n, m, hn, b⟩ := b
  obtain ⟨i, c⟩ := byList_gap a
  refine ⟨n, m*i, hn, ?_⟩
  convert (b.pull a).add (c.nsmul m) using 1
  rw [map_add, map_nsmul, map_nsmul]
  module

end

/-- Verdancy pulls along arbitrary Away base change on spaces admitting
scheme étale charts. The atlas is needed here to adjust shifting parameters
when they are not literal pullbacks. -/
lemma Verdant.pull_of_atlas {z : VHeight u} (b : z.Verdant) (a : t.Away u f)
    (atlas : ∀ p : X.Pt, ∃ (B : CommAlgCat.{0} k) (i : Spec B ⟶ X),
      Etale i ∧ p ∈ Set.range (ptMap i)) : Verdant (pull a z) where
  regular := b.regular.pull a
  loc p := by
    obtain ⟨B, i, hi, q, rfl⟩ := atlas p
    have w := b.over (i ≫ f)
    obtain ⟨U, j, hj, ⟨r, rfl⟩, c⟩ := w.loc q
    have := hj.representable.scheme
    obtain ⟨C, x, hx, l, rfl⟩ := IsScheme.exists_chart r
    let g := ofPoint x ≫ j ≫ i
    have e : OpenImm (ofPoint x) := hx
    refine ⟨_, g, e.etale.comp (hj.comp hi),
      ⟨(ptSpec C).symm l, by simp [g, ptMap_comp, ptMap_ofPoint]⟩, ?_⟩
    have a' : (t.over g).Away (u.over (g ≫ f)) (𝟙 _) :=
      fun _ x => a (g.app x)
    exact (c.over (ofPoint x)).pull_spec a'

end OAI.NumberTheory.Langlands.AG.VHeight
