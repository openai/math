module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.HyperBase
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Signed
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Sat
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pebble.Pebbles

/-!
# Signed input to saturation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable {t : Bar P S B} {X : Twist P S → Submodule R E}

lemma sat_null (hok : t.bed.OK) (mono : MonotoneOn X {d | t.Null d})
    (meet : ∀ d, t.Null d → ∀ i a b, 0 ≤ a → 0 ≤ b → a ⊓ b = 0 →
      X (d + mark i a) ⊓ X (d + mark i b) ≤ X d)
    {d} (hd : t.Null d) : t.sat X d = X d := by
  refine le_antisymm ?_ (le_sat fun _ h he => mono hd he.1 h)
  refine hok.liftWide (fun e => t.Null e → t.sat X e ≤ X e) ?_ d Set.univ
    (fun _ => 0) (by simpa using hok.debts d) ?_ hd
  · intro e i a b ha hb hab ih jh _ he
    apply le_trans _ (meet e he i _ _ ha hb hab)
    exact le_inf ((sat_mono <| le_add_of_nonneg_right <| mark_nonneg.mpr ha).trans
      (ih (he.add (t.null_mark i _)))) ((sat_mono <| le_add_of_nonneg_right <|
      mark_nonneg.mpr hb).trans (jh (he.add (t.null_mark i _))))
  · exact fun _ _ _ hw he => sat_le le_rfl ⟨he, fun i => hw i (Set.mem_univ _)⟩

end Bar

namespace Signed

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {P : Packets K} {E : Point} {c : Catalog (Profile K) (Pole K)}

abbrev bar (S : Signed P E) := P.bar S.t.w

namespace OK

open RR

variable {S : Signed P E} (h : S.OK c)

include h

/-- Signed meet with increment basepoint. -/
lemma meet_add {d x y} (hd : P.Null d) (hx : P.Null x) (hy : P.Null y)
    (m : x.1 ⊓ y.1 ≤ 0) (s : ∀ r z, min (x.2 r z) (y.2 r z) ≤ 0) :
    S.W (d+x) ⊓ S.W (d+y) ≤ S.W d := by
  refine h.meet (hd.add hx) (hd.add hy) hd ?_ (fun r z => ?_)
  · change (d.1 + _) ⊓ (d.1 + _) ≤ _
    rwa [← add_inf,add_le_iff_nonpos_right]
  · change (d.2 r z + _) ⊓ (d.2 r z + _) ≤ _
    rw [← add_inf,add_le_iff_nonpos_right]
    exact s r z

lemma meet_mark {d} (hd : P.Null d) (i) {a b : Pole K} (hab : a ⊓ b = 0) :
    S.W (d + mark i a) ⊓ S.W (d + mark i b) ≤ S.W d := by
  refine h.meet_add hd (P.null_mark _ _) (P.null_mark _ _) (fun j => ?_) ?_
  · rcases eq_or_ne i j with rfl|ne
    · simpa using hab.le
    · simp [ne]
  · simp

lemma sat (hb : 0 ≤ S.t.w) {d} (hd : P.Null d) : S.bar.sat S.W d = S.W d :=
  Bar.sat_null (P.bar_ok _ hb).bed (fun _ hd _ he => h.mono hd he)
    (fun _ hn i _ _ _ _ => h.meet_mark hn i) hd

private def bead (d) (n : P.Null d) : Pebble E S.A :=
  ⟨S.W d, h.stone n, by rw [h.length n]; exact ENNReal.ofReal_ne_top⟩

private lemma bead_rk [Clear E S.A] (d) (n : P.Null d) :
    rk (h.bead d n) = (S.weight d).vol := by
  rw [Pebble.rk_eq, bead]
  dsimp
  rw [h.length n]
  exact ENNReal.toReal_ofReal (Weight.coeff_nn ..)

lemma zero_of_width {d} (n : P.Null d) (i) (hw : S.bed.w d i ≤ 0) :
    S.W d = ⊥ := by
  have := h.clear
  refine congrArg Pebble.sub (show h.bead d n = ⊥ from ?_)
  symm
  refine eq_of_le_of_rk_ge bot_le ?_
  rw [h.bead_rk, Weight.vol_one _ i, weight_w, max_eq_right hw, zero_mul]
  exact rk_nn _

lemma cover (hb : 0 ≤ S.t.w) (i) {d} (hd : S.bar.High d) {a b : Pole K}
    (ha : 0 ≤ a) (hc : 0 ≤ b) (hab : a ⊓ b = 0) :
    Bar.Cover S.W (mark i a) (mark i b) d := by
  have := h.clear
  let w := S.bed.w d i
  let k := (S.weight d).coeff {i}
  have v (x) (hx : 0 ≤ x) (n) :
      rk (h.bead (d + mark i x) n) = (w + S.bed.pole x) * k := by
    have ww : 0 ≤ S.bed.w (d + mark i x) i :=
      (hd.mark (P.bar_ok _ hb) hx).2 i
    rw [h.bead_rk, Weight.vol_one _ i, weight_w, max_eq_left ww,
        Bed.w_add, Bed.shift_mark, Finsupp.single_eq_same]
    refine congrArg _ (Weight.coeff_congr _ (Eq.refl S.t.c) (Eq.refl S.t.b) (fun j hj => ?_))
    rw [weight_w, weight_w, Bed.w_add, Bed.shift_mark, Finsupp.single_eq_of_ne]
    · simp
    · simpa using hj
  have n (x) : P.Null (d + mark i x) := hd.1.add (P.null_mark _ x)
  let A := h.bead _ (n a)
  let B := h.bead _ (n b)
  let C := h.bead _ (n (a+b))
  let D := h.bead d hd.1
  have l : A ⊓ B ≤ D := h.meet_mark hd.1 i hab
  unfold Bar.Cover
  rw [add_assoc, ← map_add]
  change C ≤ A ⊔ B
  apply ge_of_eq
  refine eq_of_le_of_rk_ge (sup_le ?_ ?_) ?_
  · apply h.mono (n a) (n (a+b))
    rw [map_add, ← add_assoc]
    exact le_add_of_nonneg_right (mark_nonneg.mpr hc)
  · apply h.mono (n b) (n (a+b))
    rw [add_comm a b, map_add, ← add_assoc]
    exact le_add_of_nonneg_right (mark_nonneg.mpr ha)
  · have r : rk D = w * k := by
      have q : 0 ≤ S.bed.w d i := hd.2 i
      unfold D w k
      erw [h.bead_rk, Weight.vol_one _ i, weight_w, max_eq_left q]
    suffices rk A + rk B = rk C + rk D by
      rw [← rk_sup_add_rk_inf] at this
      linarith [rk_strictMono.monotone l]
    rw [v a ha, v b hc, v _ (add_nonneg ha hc), r, map_add]
    ring

lemma source (hb : 0 ≤ S.t.w) : S.bar.Source S.W where
  ok := P.bar_ok _ hb
  mono := fun _ hd _ he => h.mono hd.1 he.1
  unary i _ _ _ _ hab _ hd := h.meet_mark hd.1 i hab
  crt i _ _ ha hc hab _ hd := h.cover hb i hd ha hc hab
  zero i _ hd q := h.zero_of_width hd.1 i q.le
  cross r _ _ _ _ np _ hd :=
    h.meet_add hd.1 (P.null_mark _ _) ((P.null_stitch _ _).mpr np) (by simp) (by simp)
  arms r p q a _ hd := by
    refine h.meet_add hd.1 ((P.null_stitch _ _).mpr a.np) ((P.null_stitch _ _).mpr a.nq)
      (by simp) (fun s z => ?_)
    by_cases eq : s = r
    · subst s
      suffices min (p z) (q z) ≤ 0 from by simpa
      by_contra! lt
      obtain ⟨u,v⟩ := lt_min_iff.mp lt
      have d : p.Apart 1 q := a.sep
      apply not_le.mpr (zero_lt_one' ℝ)
      simpa using d u.ne' v.ne'
    · simp [eq]

lemma J_sat {d} (hd : P.Null d) {i j} (ne : i ≠ j) {p : Seam K} (hp : 0 ≤ p) :
    S.J i j p.Grip d ≤ S.bar.sat S.W (d - seam i j p) :=
  Bar.le_sat fun _ l he => h.through hd he.1 ne hp l

end OK
end Signed
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
