module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.SkinnyGeo

/-!
# Skinny probes and constant-depth tests

Write dry for vanishing on repricing. Vanishing on all tests implies
dry at all positive constant depths; and in any crossing, vanishing on one
side at a large enough positive depth implies vanishing on the other side.
By SkinnyGeo the final restriction at the probe is injective; to reverse
the forward motion in the test one can pay a small constant.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Filter Studio Scale Fabric
open scoped Classical Studio.Slices Studio.RowGrowth

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {I : Batch}
variable {R : Type} [Ring R] {F X : Fabric R (HD I K)} {p : Panel K}
  {S : Finset (Place ℚ)} {J : Finset ℕ} {z x : ℕ} {k : Set (HD I K)}
  {E : HS I K} {t : Roll F MonoT} {B : Type} {d e d' e' : ℝ}

def Dry (w : Wharf F B S x k) (d e : ℝ) : Prop :=
  ∀ i, (F.up k (port_le_float S x d e)).H 1 (w i) = 0

lemma Dry.mono {w : Wharf F B S x k} (h : Dry w d e) (hd : d' ≤ d) (he : e' ≤ e) :
    Dry w d' e' := by
  have hf : float S x d e ≤ (float S x d' e' : HD I K) :=
    ((draw_float ..).le (draw_float ..)).mpr
      (Eventually.of_forall fun _ _ => slipway_le S x hd he)
  have hc : (F.up k hf).comp (F.up k (port_le_float ..)) = F.up k (port_le_float ..) := by
    ext u; exact F.up_up k (port_le_float ..) hf u
  intro i
  rw [← hc, DC.Hom.comp_H, LinearMap.comp_apply, h, map_zero]

private lemma cut_up {a b c : HD I K} (h : a ≤ b) (y : (F.slot k a).H 1) :
    (F.cut k c b).H 1 ((F.up k h).H 1 y) = (F.up _ h).H 1 ((F.cut k c a).H 1 y) := by
  have eq : (F.cut k c b).comp (F.up k h) = (F.up _ h).comp (F.cut k c a) := by
    ext u; exact F.res_up (Set.subset_insert c k) h u
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, eq, DC.Hom.comp_H, LinearMap.comp_apply]

private lemma pay (h : Slim p.P E 1) (hz : x ≠ z) (hd : d' < d) (he : e' < e) :
    Envoy S x z E (tax S x) ∧ ∃ f ≤ tax S x, Envoy S x z E f ∧
      float S x d e + f ≤ float S x d' e' := by
  refine ⟨h.envoy hz (by row_growth []), ?_⟩
  let r := min (d-d') (e-e')
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  refine ⟨stock S x (HB.const I r),?_,h.envoy hz (by row_growth [] [hr]),?_⟩
  · exact mark_le_mark.mpr (HP.stamp_mono _ (by row_growth []))
  apply (((draw_float ..).add (draw_stock S x (HB.draw_const r))).le (draw_float ..)).mpr
  refine Eventually.of_forall fun _ _ => ?_
  unfold slipway
  rw [← ink_self, add_comm (-_) _, ← sub_eq_add_neg, ← neg_sub, neg_le_neg_iff, le_sub_iff_add_le, ← map_add, ← ink_add]
  exact tack_mono K x (ink_mono _ ((le_sub_iff_add_le').mp (min_le_left ..))
    ((le_sub_iff_add_le').mp (min_le_right ..)))

section
variable {w : Wharf F B S x k}
variable (g : t.Glides (Envoy S)) (h : Slim p.P E 1)
include g h

lemma Dry.test_eq_zero (hw : Dry w d e) (hz : x ≠ z) (hd : d' < d) (he : e' < e) :
    test S t x z k E d' e' w = 0 := by
  obtain ⟨a,f,b,l,u⟩ := pay (S := S) h hz hd he
  have c := F.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert (seam x z E) k))
  have eq : t.atom x z E (tax S x) c = (t.atom x z E f c).pay b :=
    congrArg (fun M => M ((), ()) ((), ())) (g.levelAt a l c le_rfl b)
  funext i
  simp only [test, eq, Op.pay_map, Pi.zero_apply]
  rw [← Op.pre _ (port_le_float ..) u, DC.Hom.comp_H, LinearMap.comp_apply, ← cut_up,
    hw, map_zero, map_zero]

private lemma absorb (hw : test S t x z k E d e w = 0)
    (hz : x ≠ z) (hd : d' < d) (he : e' < e)
    (inj : Function.Injective ((F.cut k (seam x z E) (float S x d' e')).H 1)) :
    Dry w d' e' := by
  obtain ⟨a,f,-,l,u⟩ := pay (S := S) h hz hd he
  have c := F.covers_subset (Set.singleton_subset_iff.mpr (Set.mem_insert (seam x z E) k))
  have eq := g.flipAtom a l.turn c (add_nonneg a.fee_nonneg l.fee_nonneg)
  intro i
  have m := congrArg (((t.atom _ _ _ f (Roll.cover_flip c)).map u).H 1) (congrFun hw i)
  simp only [test, Pi.zero_apply, map_zero] at m
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, ← Op.comp_map, eq, Op.pay_map, Op.id_map] at m
  apply inj
  rw [map_zero, cut_up]
  exact m
end

def Blank (S : Finset (Place ℚ)) (t : Roll F MonoT) (p : Panel K) (z : ℕ)
    (w : Wharf F B S x k) : Prop :=
  ∀ E, Trial p.P E → ∀ d e, 0 < d → 0 < e → test S t x z k E d e w = 0

def Twin (S : Finset (Place ℚ)) (t : Roll F MonoT) (t' : Roll X MonoT)
    (p : Panel K) (z : ℕ) (w : Wharf F B S x k) (w' : Wharf X B S x k) : Prop :=
  ∀ E, Trial p.P E → ∀ d e, 0 < d → 0 < e →
    (test S t x z k E d e w = 0 ↔ test S t' x z k E d e w' = 0)

variable {w : Wharf F B S x k} {t' : Roll X MonoT}

lemma Twin.blank (m : Twin S t t' p z w 0) : Blank S t p z w := by
  intro E h d e hd he
  apply (m E h d e hd he).mpr
  funext i; simp [test]

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  [PaletteAPI K] [ForestTheorem] (b : Bay p S J z) (s : Star (· ∈ J) x k)
include b s

theorem Blank.dry (m : Blank S t p z w) (hp : p.Use F)
    (g : t.Glides (Envoy S)) (d : ℝ) (he : 0 ≤ e) :
    Dry w d e := by
  have hz : x ≠ z := ne_of_mem_of_not_mem (by cases s <;> assumption) b.spare
  obtain ⟨E,h⟩ := PaletteAPI.slim (I := I) p.P (Nano.refl zero_le_one)
  obtain ⟨D,inj,hd⟩ := ((b.cut_injective hp s h).and (eventually_ge_atTop d)).exists
  obtain ⟨r,hD,h0⟩ := ((eventually_gt_atTop D).and (eventually_gt_atTop 0)).exists
  exact (absorb g h (m E h.trial r (e+1) h0 (by linarith)) hz hD (by linarith) (inj e he)).mono hd le_rfl

theorem Bay.sync (hp : p.Use X)
    (g : t.Glides (Envoy S)) (g' : t'.Glides (Envoy S)) :
    ∀ᶠ d in atTop, ∀ (w : Wharf F B S x k) w' (e l c : ℝ),
      0 ≤ e → d < l → e < c →
        Twin S t t' p z w w' → Dry w l c → Dry w' d e := by
  have hz : x ≠ z := ne_of_mem_of_not_mem (by cases s <;> assumption) b.spare
  obtain ⟨E,h⟩ := PaletteAPI.slim (I := I) p.P (Nano.refl zero_le_one)
  filter_upwards [b.cut_injective hp s h, eventually_ge_atTop (0:ℝ)] with d inj hd
  intro w w' e l c he hdl hec m hw
  obtain ⟨r, hdr, hrl⟩ := exists_between hdl
  obtain ⟨j, hej, hjc⟩ := exists_between hec
  apply absorb g' h _ hz hdr hej (inj e he)
  exact (m E h.trial r j (hd.trans_lt hdr) (he.trans_lt hej)).mp
    (hw.test_eq_zero g h hz hrl hjc)

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
