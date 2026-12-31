module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.EntryDay
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Codec

/-!
# The Dawn comparison in a Fabric

Blinded page digit z₀ pairs against a page-bill class A. Here blindness
means A dies when raised to Hill (this will follow by shaving).

Raise A to Valley, and let y be the sun digit, at Sky. By hypothesis
(the infinity cut) y agrees with z₀ modulo the complementary twist in
Dome.

Conclusion (`pairs_sky`): y pairs against raised A on the square with
base Valley, left middle Hill, top Sky.
Proof:
* Also consider the small square
  (start minus infinity fee, start, Sky), which is Light.
* Thus y pairs against some class for this small square. Compare,
  across Dome, against the page pairing. Agreement of z₀ and y modulo
  complement implies this class is raised A.
* Because of blindness, A raised to Valley dies when raised across the
  infinity fee. Thus it pairs against some section on the desired
  square. But raising to the Light square shows this section is y.

Used also across suffixes: two such pairs on suffix-related desks match
after rising when their bases match, by the same Light uniqueness.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

open Studio Wing

/-! ### Pairing preliminaries -/

namespace Wing

variable {R : Type} [Ring R]

section
variable {X A B Z : DC R}
-- Variant of Cross.paid.
lemma Cross.paid_at (S : Cross X A B Z) {h : X.H 1}
    (ha : S.l.H 1 h = 0) (hb : S.r.H 1 h = 0) :
    ∃ z, S.Butterfly h z := by
  obtain ⟨x, hp, hd, rfl⟩ := X.exists_cls h
  obtain ⟨a, ap, ad⟩ := A.exists_primitive 0 (j := 1) rfl
    (S.l.homog hp) (S.l.cycle hd) ((S.l.H_cls 1 hd).symm.trans ha)
  obtain ⟨b, bp, bd⟩ := B.exists_primitive 0 (j := 1) rfl
    (S.r.homog hp) (S.r.cycle hd) ((S.r.H_cls 1 hd).symm.trans hb)
  refine ⟨_, ?_, a, -b, x, hd, rfl, ad, by rw [map_neg, bd], rfl⟩
  rw [map_neg, map_add, map_neg, S.u.homog ap, S.v.homog bp]

end

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {x a z : D} {h : (F.slot ∅ x).H 1}

lemma pairs_of_paid (g : Box x a (z - (a-x)) z)
    (ha : (F.up ∅ g.xa).H 1 h = 0) (hb : (F.up ∅ g.xb).H 1 h = 0) :
    ∃ s, Pairs F x a z h s := by
  obtain ⟨y, k⟩ := (g.cross F ∅).paid_at ha hb
  obtain ⟨s, rfl⟩ := res_surj F _ y k.cycle
  exact ⟨s, g, k⟩

lemma up_H_self (F : Fabric R D) (K) (i : ℤ) (c : (F.slot K x).H i) :
    (F.up K (le_refl x)).H i c = c := by
  obtain ⟨_, -, h, rfl⟩ := (F.slot K x).exists_cls c
  rw [DC.Hom.H_cls _ _ h, Fabric.up_self]

lemma up_H_up_H (F : Fabric R D) (K) (i : ℤ) (l : x ≤ a) (m : a ≤ z)
    (c : (F.slot K x).H i) :
    (F.up K m).H i ((F.up K l).H i c) = (F.up K (l.trans m)).H i c := by
  obtain ⟨_, -, h, rfl⟩ := (F.slot K x).exists_cls c
  rw [DC.Hom.H_cls _ _ h, DC.Hom.H_cls _ _ ((F.up K l).cycle h),
    DC.Hom.H_cls _ _ h, Fabric.up_up]

lemma Pairs.top {s : F.W z} (p : Pairs F x a z h s) {z' : D} (l : z ≤ z') :
    Pairs F x a z' h (Submodule.inclusion (F.W_mono l) s) := by
  have g : Box x a (z - (a-x)) z := p.choose
  have q := p.up g.xa (g.az.trans l) le_rfl le_rfl (sub_le_sub_right l _) l
  rwa [up_H_self] at q

end Wing

namespace Desk

open Scale
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open scoped Classical
local notation "∞ₚ" => Place.infinite (K := ℚ) default

variable (d : Desk K) {I : Batch}
  {k : ℕ → ℕ} {u : HB I}

def Dome (x : ℕ) (k : ℕ → ℕ) (u : HB I) : HD I K :=
  d.Page I x k + mark x (d.Gleam u)

/-! ### Geometry -/

lemma page_le_Dome (x : ℕ) (k : ℕ → ℕ) (hu : 0 ≤ u) :
    d.Page I x k ≤ d.Dome x k u :=
  le_add_of_nonneg_right (mark_nonneg.mpr (HP.tag_nonneg _ hu))

lemma sky_le_Dome (x : ℕ) (hk : swift k) (u : HB I) :
    d.Sky x u ≤ d.Dome x k u :=
  add_le_add (d.start_le_Pad x (d.neat_stripe I hk).1) le_rfl

lemma draw_Dome (x : ℕ) (hk : swift k) {f : RowSeq I ℝ} (a : Draw u f) :
    Draw (d.Dome x k u) (fun n i => rect (d.dome x (k n) (f n i))) := by
  simp only [dome, map_add, rect_single]
  exact (d.draw_Page I x hk).add ((d.draw_Gleam a).mark x)

lemma Dome_fee (x : ℕ) (k : ℕ → ℕ) (u : HB I) :
    d.Dome x k u - d.start I x =
      mark x (d.spool (d.stripe I k) + d.Gleam u) := by
  rw [Dome, Page, map_add, add_sub_right_comm, Pad_fee]

namespace Valid

variable {d} {A : Aura K} {f : RowSeq I ℝ}

lemma tableau_Dome (h : d.Valid) (e : A.b = d.b)
    (x : ℕ) (hk : swift k) (hu : 0 ≤ u) (a : Draw u f) :
    A.Tableau (d.Dome x k u)
      (fun n i => rect (d.dome x (k n) (f n i))) where
  rect := by simp [Dome, Page, Pad_rect]
  high := high_grow_mark (h.tableau_Page I e x hk).high x (by rwa [Gleam, HP.width_tag])
  draw := d.draw_Dome x hk a

lemma tableau_rim (h : d.Valid) (e : A.b = d.b)
    (x : ℕ) (hk : swift k) (a : Draw u f) :
    A.Tableau (d.Dome x k u - mark x (Glow K u))
      (fun n i => rect (d.dome x (k n) (f n i) - Finsupp.single x (glow K (f n i)))) where
  rect := by simp [Dome, Page, Pad_rect]
  high := by
    rw [Dome, add_sub_assoc, ← map_sub]
    exact high_grow_mark (h.tableau_Page I e x hk).high x (by simp [Gleam, Glow])
  draw := by
    simp only [map_sub, rect_single]
    exact (d.draw_Dome x hk a).sub ((draw_Glow K a).mark x)

lemma Gleam_Glow (h : d.Valid) (hu : 0 ≤ u) :
    d.Gleam u ⊓ Glow K u = 0 := by
  apply (((d.draw_Gleam (draw u)).inf (draw_Glow K (draw u))).eq draw_zero).mpr
  exact ((draw_zero.le (draw u)).mp hu).mono fun _ b i => h.gleam_glow (b i) (b i)

end Valid

lemma neat_Glow (g : ∞ₚ ∈ d.S) (hu : 0 ≤ u) : d.Neat (Glow K u) :=
  ⟨Glow_nonneg K hu, u, by
    rw [← Glow_window K d.S g]
    exact le_add_of_nonneg_right (HP.stamp_nonneg _ hu)⟩

lemma Valid.Valley_le_leaf {d : Desk K} (h : d.Valid) (x : ℕ) (u : HB I) :
    d.Valley x u ≤ d.leaf x (Glow K u) :=
  sub_le_sub_right (h.hill_le_start I x) _

/-! ### The small Light square -/

variable {d} {R : Type} [Ring R] {F : Fabric R (HD I K)}

namespace Framed

lemma vanish_sky (h : d.Framed F) (x : ℕ) (u : HB I) (i : ℤ) :
    (F.slot ∅ (d.Sky x u - mark x (Glow K u))).Van i := by
  obtain ⟨P, t⟩ := h.aligned
  apply acyclic (x := x) t _ _ _ i
  · rw [Sky, add_sub_assoc, ← map_sub]
    exact high_grow_mark (h.start_high I P x) x (by simp [Gleam, Glow])
  · simp [sky_rect]
  · simp [Bed.w_sub, sky_width, Bed.shift_mark, Glow]

lemma light_sky (h : d.Framed F) (x : ℕ) (hu : 0 ≤ u) :
    Light F (d.leaf x (Glow K u)) (d.start I x) (d.Sky x u) := by
  refine ⟨h.pos, ?_, h.van_start .., ?_, h.van_start .., ?_⟩
  · rw [leaf_fee, sky_fee]
    exact h.aligned.choose_spec.covered x ((inf_comm ..).trans (h.Gleam_Glow hu))
  all_goals rw [leaf_fee]; exact h.vanish_sky ..

lemma crt_dome (h : d.Framed F) (g : ∞ₚ ∈ d.S) (x : ℕ)
    (hk : swift k) (hu : 0 ≤ u) :
    F.CRT (d.start I x - d.leaf x (Glow K u))
      (d.Dome x k u - d.start I x) := by
  rw [leaf_fee, Dome_fee]
  apply h.aligned.choose_spec.covered
  rw [inf_comm]
  exact add_touching (d.spool_inf (d.neat_stripe I hk).1 (d.neat_Glow g hu)) (h.Gleam_Glow hu)

lemma pairs_sky_eq (h : d.Framed F) {x : ℕ} (hu : 0 ≤ u)
    {a : (F.slot ∅ (d.Valley x u)).H 1} {y : F.W (d.Sky x u)}
    (p : Pairs F (d.Valley x u) (d.Hill I x) (d.Sky x u) a y) :
    (h.light_sky x hu).code ((F.up ∅ (h.Valley_le_leaf x u)).H 1 a) = y := by
  apply (h.light_sky x hu).code_eq.mpr
  exact p.up (d.leaf_le_start x (Glow_nonneg K hu)) (d.start_le_sky x hu)
    (h.Valley_le_leaf x u) (h.hill_le_start I x)
    (by rw [leaf_fee, valley_fee]) le_rfl

lemma of_sky_eq (h : d.Framed F) {x : ℕ} (hu : 0 ≤ u)
    {a : (F.slot ∅ (d.Valley x u)).H 1} {y : F.W (d.Sky x u)}
    (zero : (F.up ∅ (d.valley_le_hill x hu)).H 1 a = 0)
    (eq : (h.light_sky x hu).code ((F.up ∅ (h.Valley_le_leaf x u)).H 1 a) = y) :
    Pairs F (d.Valley x u) (d.Hill I x) (d.Sky x u) a y := by
  have b := box (d.valley_le_hill x hu) (h.hill_le_sky x hu)
  have v : (F.slot ∅ (d.Sky x u - (d.Hill I x - d.Valley x u))).Van 1 := by
    rw [valley_fee]
    exact h.vanish_sky ..
  obtain ⟨_, p⟩ := pairs_of_paid b zero (v.elim ..)
  rwa [← eq, h.pairs_sky_eq hu p]

set_option backward.isDefEq.respectTransparency.types false in
theorem pairs_sky (h : d.Framed F) (g : ∞ₚ ∈ d.S) {x : ℕ}
    (hk : swift k) (hu : 0 ≤ u) (l : d.bill I x k ≤ d.Valley x u)
    {p : F.W (d.Page I x k)} {y : F.W (d.Sky x u)}
    (zero : (F.up ∅ (l.trans (d.valley_le_hill x hu))).H 1
      (d.codec F x (d.stripe I k) p) = 0)
    (matchup : (p : F.A) - y ∈ F.W (d.Dome x k u - mark x (Glow K u))) :
    Pairs F (d.Valley x u) (d.Hill I x) (d.Sky x u)
      ((F.up ∅ l).H 1 (d.codec F x (d.stripe I k) p)) y := by
  apply h.of_sky_eq hu
  · rwa [up_H_up_H]
  rw [up_H_up_H]
  let s := h.light_sky x hu
  have a := (h.pairs (d.neat_stripe I hk) p).top (d.page_le_Dome x k hu)
  have b := a.compare (s.decode_spec y) (l.trans (h.Valley_le_leaf x u))
    (d.sky_le_Dome x hk u) (h.crt_dome g x hk hu) h.pos (h.van_start x 0)
  rw [leaf_fee, Submodule.coe_inclusion] at b
  exact s.code.eq_symm_apply.mp (b.mpr matchup)

/-! ### Suffix comparison -/

theorem suffix_sky {d' : Desk K} {x : ℕ} {t j : ℝ}
    (h : d'.Framed F) (s : d.Suffix x j d')
    (ht : 0 ≤ HB.const I (t+j))
    {a : (F.slot ∅ (d.Valley x (HB.const I t))).H 1}
    {y : F.W (d.Sky x (HB.const I t))}
    {y' : F.W (d'.Sky x (HB.const I (t+j)))}
    (p : Pairs F (d.Valley x (HB.const I t)) (d.Hill I x)
      (d.Sky x (HB.const I t)) a y)
    (p' : Pairs F (d'.Valley x (HB.const I (t+j))) (d'.Hill I x)
      (d'.Sky x (HB.const I (t+j))) ((F.up ∅ (s.valley I t).ge).H 1 a) y') :
    Submodule.inclusion (F.W_mono (s.sky_le I t)) y = y' := by
  have le : d.Sky x (HB.const I t) - (d.Hill I x - d.Valley x (HB.const I t)) ≤
      d'.Sky x (HB.const I (t+j)) - (d'.Hill I x - d'.Valley x (HB.const I (t+j))) := by
    rw [s.sky, s.hill, s.valley, add_sub_right_comm (d.Hill ..), add_sub_add_right_eq_sub]
  have q := p.up (d'.valley_le_hill x ht) (h.hill_le_sky x ht)
    (s.valley I t).ge (s.hill_le I) le (s.sky_le I t)
  exact (h.pairs_sky_eq ht q).symm.trans (h.pairs_sky_eq ht p')

end Framed
end Desk

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait
