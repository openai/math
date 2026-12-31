module

public import OAI.NumberTheory.Langlands.ReedBill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Blocks

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Leg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pools
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.PrismStrip

/-!
# Transfer the apex and depth tests along pairing

The apex upper tests transfer directly as prefix-uniform cross bounds:
the ancestral version lives on the common step base and this version
requires only bills, not exact preservation of every prefix intersection.
The depth tests transfer via a depth triangle after thickening up to
equal mass (uses other tests for the same two boxes).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {X Y L M : Type}
  [Lattice X] [Ranked X] [BT X] {o : X}
  [Lattice Y] [Ranked Y] [BT Y] {e : Y}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {F : GField} {R : Prism L o} {S : Prism M e}
  {D : Reed F L} {E : Reed F M}
  {P : ScorePair L M} {r r' w : ℝ}

def prismCross (R : Prism L o) (D : Reed F L) (H : ℝ) (f g : Profile F.G) :=
  rk (R.strip 0 H (D.slot f) ⊓ R.strip 0 H (D.slot g)) - rk o

structure Transmits (R : Prism L o) (S : Prism M e)
    (D : Reed F L) (E : Reed F M) (P : ScorePair L M) (r r' w : ℝ) : Prop where
  source : D.Valid r w
  target : E.Valid r' w
  ratio : r' = P.ratio * r
  sync : D.Sync E P
  bills : P.Bills R.bill S.bill

omit [CutOK L] in
lemma lower_iff_strip (h : D.Valid r w) {f : Profile F.G} (hf : f.Step)
    (hm : f.mass ≤ w) (g : Profile F.G) {H : ℝ} (hH : 0 ≤ H) :
    H * (r * f.mass) ≤ prismCross R D H f g ↔
      R.strip 0 H (D.slot f) ≤ R.strip 0 H (D.slot g) := by
  have he : rk (R.strip 0 H (D.slot f)) = rk o + H * (r * f.mass) := by
    rw [R.rk_strip hH, h.slot_rank_step hf, min_eq_right hm, sub_zero, shift_zero]
  rw [prismCross, le_sub_iff_add_le', ← he]
  exact ⟨fun h => inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left h),
    fun h => by rw [inf_of_le_left h]⟩

namespace Transmits

variable (h : Transmits R S D E P r r' w)
include h

lemma cut {f : Profile F.G} (hf : f.Step) : P.cut (D.slot f) (E.slot f) :=
  h.sync.slot h.source h.target hf

variable [RankCC X] [RankCC Y]

lemma boundTest {ok : Profile F.G → Prop} {a b : Profile F.G} {B : ℝ}
    (hm : ∀ f, ok f → f.mass ≤ w) (ha : a.Step) (hb : b.Step)
    (ht : BoundTest r ok (prismCross R D) a b B) :
    BoundTest r' ok (prismCross S E) a b B := by
  intro f hf hok
  have hfa : f ≤ f + a := fun _ => le_add_of_nonneg_right (a.nonneg _)
  have hfb : f ≤ f + b := fun _ => le_add_of_nonneg_right (b.nonneg _)
  have hf' : f.mass ≤ w :=
    (Profile.mass_le_mass (hfa.trans (fun _ => le_add_of_nonneg_right
      (b.nonneg _)))).trans (hm _ hok)
  have tr := h.bills.crossBound_iff (h.cut hf) (h.cut (hf.add ha)) (h.cut (hf.add hb))
    (h.source.mono hf (hf.add ha) hfa) (h.source.mono hf (hf.add hb) hfb) (r * B)
  simp only [Prism.CrossBound, h.source.slot_rank_step hf, h.target.slot_rank_step hf,
    min_eq_right hf', ← mul_assoc P.ratio, ← h.ratio, add_assoc,
    ← sub_le_iff_le_add' (b := rk o), ← sub_le_iff_le_add' (b := rk e)] at tr
  exact tr.mp (ht _ hf hok)

omit h [RankCC X] [RankCC Y] in
private lemma color_step (x y : ℝ) (s : Set F.G) (u : ℝ) :
    (Profile.colored x y s u).Step :=
  Profile.step_bar _ _ .of_discrete _

omit h [RankCC X] [RankCC Y] in
private lemma color_smul (x y : ℝ) (s : Set F.G) (c : NNReal) {u : ℝ} (hu : 0 ≤ u) :
    c • Profile.colored x y s u = Profile.colored x y s (c * u) := by
  ext z
  simp only [Profile.smul_apply, Profile.colored, Profile.coe_bar, max_eq_left hu,
    max_eq_left (mul_nonneg c.coe_nonneg hu)]
  by_cases hz : z ∈ TimeGroup.rect x y s
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
  rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  simp

omit h [RankCC X] [RankCC Y] in
private lemma color_mono (x y : ℝ) (s : Set F.G) : Monotone (Profile.colored x y s) := by
  intro a b hab z
  simp only [Profile.colored, Profile.coe_bar]
  by_cases hz : z ∈ TimeGroup.rect x y s
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    exact max_le_max hab le_rfl
  rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

lemma matchTest {ok ok' : Profile F.G → Prop} {g : Profile F.G}
    {x y a b k : ℝ} {s : Set F.G} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : g.Step) (hm : ∀ f, ok f → f.mass ≤ w) (ho : ∀ f, ok' f → ok f)
    (hw : ∀ f, ok' (f + Profile.colored x y s a) → ok' (f + g) → 0 < a →
      ∀ u, 0 ≤ u → u ≤ b → ok (f + Profile.colored x y s u))
    (ht : ∀ u, 0 ≤ u → u ≤ b →
      MatchTest r ok (prismCross R D) (Profile.colored x y s u) g ((b - u) * k)) :
    MatchTest r' ok' (prismCross S E) (Profile.colored x y s a) g ((b - a) * k) := by
  intro f hf hfa hfg H hH hH'
  rw [lower_iff_strip h.target (hf.add (color_step ..)) (hm _ (ho _ hfa)) _ hH]
  rcases hH.eq_or_lt with he|hpos
  · rw [← he, S.strip_self, S.strip_self]
  have hb0 : f ≤ f + g := fun _ => le_add_of_nonneg_right (g.nonneg _)
  rcases ha.eq_or_lt with he|ha'
  · have h0 : Profile.colored x y s a = 0 := by
      ext z
      simp [← he, Profile.colored, Profile.coe_bar]
    rw [h0, add_zero]
    exact S.strip_mono _ _ (h.target.mono hf (hf.add hg) hb0)
  have hk := pos_of_mul_pos_right (hpos.trans_le hH') (sub_nonneg.mpr hab)
  have hb := ha'.trans_le hab
  have hd := mul_pos hb hk
  have hr : E.Through S f (Profile.colored x y s b) (E.slot (f + g)) (b*k) := by
    refine (h.sync.through h.source h.target h.bills (h.cut (hf.add hg))
      hf (color_step ..) hd).mp ?_
    refine Reed.through_of (h.source.mono hf (hf.add hg) hb0) hd ?_
    intro t ht' ht''
    rw [color_smul _ _ _ _ hb.le, Real.coe_toNNReal _
      (sub_nonneg.mpr ((div_lt_one hd).mpr ht'').le)]
    let u := (1 - t/(b*k))*b
    have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr ((div_lt_one hd).mpr ht'').le) hb.le
    have hu' : u ≤ b := mul_le_of_le_one_left hb.le (sub_le_self _ (div_nonneg ht'.le hd.le))
    have huok := hw f hfa hfg ha' u hu hu'
    exact (lower_iff_strip h.source (hf.add (color_step ..)) (hm _ huok) _ ht'.le).mp
      (ht u hu hu' _ hf huok (ho _ hfg) t ht'.le
        (le_of_eq (by unfold u; field_simp; ring)))
  refine hr.strip_le h.target hf (color_step ..) (hf.add (color_step ..)) H (fun _ => ?_)
  rw [color_smul _ _ _ _ hb.le]
  have hc : a ≤ (1-H/(b*k)).toNNReal * b :=
    calc
      a ≤ b-H/k := le_sub_comm.mpr ((div_le_iff₀ hk).mpr hH')
      _ = (1-H/(b*k))*b := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [Real.coe_toNNReal']; exact le_max_left ..) hb.le
  exact fun z => add_le_add_right (color_mono x y s hc z) _

variable {l : ℝ} {c : ℤ → F.G → F.G → ℝ}

lemma apex {ok ok' : Profile F.G → Prop}
    (hm : ∀ f, ok f → f.mass ≤ w) (ho : ∀ f, ok' f → ok f)
    (hw : ∀ f x z ℓ g g' a b, 0 < ℓ → 0 < a → a ≤ b →
      ok' (f + leg x ℓ g a) → ok' (f + leg z ℓ g' b) →
      ∀ u, 0 ≤ u → u ≤ b → ok (f + leg x ℓ g u))
    (ht : PairApex r l c ok (prismCross R D)) :
    PairApex r' l c ok' (prismCross S E) where
  aligned _ _ _ _ _ _ _ hl hs hj ha hb :=
    (h.boundTest hm (step_leg ..) (step_leg ..)
      (ht.aligned _ _ _ _ _ _ _ hl hs hj ha hb)).mono ho
  separated _ _ _ _ _ _ _ _ hl hs hl' hs' hd ha hb :=
    (h.boundTest hm (step_leg ..) (step_leg ..)
      (ht.separated _ _ _ _ _ _ _ _ hl hs hl' hs' hd ha hb)).mono ho
  depth _ _ _ _ _ _ _ hl hs hj ha hb :=
    h.matchTest ha hb (step_leg ..) hm ho
      (fun _ hx hy hpos => hw _ _ _ _ _ _ _ _ hl hpos hb hx hy)
      (fun _ => ht.depth _ _ _ _ _ _ _ hl hs hj)

omit h [RankCC X] [RankCC Y] in
private lemma broad_mass {x z ℓ u b : ℝ} (hl : 0 < ℓ) (hu : 0 ≤ u) (hle : u ≤ b)
    (f : Profile F.G) (g g' : F.G) :
    (f + leg x ℓ g u).mass ≤ (f + leg z ℓ g' b).mass := by
  apply le_trans (Profile.mass_le_mass (show f + leg x ℓ g u ≤ f + leg x ℓ g b from
    fun _ => add_le_add_right (leg_mono _ _ _ hle _) _))
  rw [Profile.mass_add, Profile.mass_add, mass_leg _ _ hl.le (hu.trans hle),
    mass_leg _ _ hl.le (hu.trans hle)]

lemma apex_full (ht : PairApex r l c (Fits w) (prismCross R D)) :
    PairApex r' l c (Fits w) (prismCross S E) :=
  h.apex (fun _ => id) (fun _ => id)
    (fun _ _ _ _ _ _ _ _ hl _ _ _ hz _ hu hu' => (broad_mass hl hu hu' _ _ _).trans hz) ht

lemma apex_thin {x₀ d m : ℝ} (hm : 0 < m)
    (ht : PairApex r l c (FitsThin w x₀ d m) (prismCross R D)) :
    PairApex r' l c (FitsThin w x₀ d (m/2)) (prismCross S E) := by
  refine h.apex (fun _ hf => hf.1.le) ?_ ?_ ht
  · exact fun _ hf => ⟨hf.1, fun z => ⟨(hf.2 z).1.trans (by linarith), (hf.2 z).2⟩⟩
  intro f x z ℓ g g' a b hl ha hb hx hz u hu hu'
  have hb' : b ≤ m/2 := by
    have hq := (hz.2 (Multiplicative.ofAdd (z+ℓ), g')).1
    rw [Profile.add_apply, leg_of_mem] at hq
    case hz => exact ⟨by simpa using hl, le_rfl⟩
    case hg => rfl
    case ha => exact ha.le.trans hb
    exact (le_add_of_nonneg_left (f.nonneg _)).trans hq
  refine ⟨(broad_mass hl hu hu' _ _ _).trans_lt hz.1, fun p => ?_⟩
  classical
  have := hx.2 p
  rw [Profile.add_apply, leg_apply, max_eq_left hu]
  rw [Profile.add_apply, leg_apply, max_eq_left ha.le] at this
  split
  next h =>
    rw [ite_eq_left h] at this
    exact ⟨by linarith [this.1], fun _ => this.2 (by linarith [f.nonneg_apply p])⟩
  next h =>
    rw [ite_eq_right h] at this
    exact ⟨by linarith [this.1], this.2⟩

omit h [RankCC X] [RankCC Y] in
private lemma pool_mass {G : Subgroup F.G} {A : Finset F.G}
    (hA : PoolReps G A) (x : ℝ) {ℓ a : ℝ} (hl : 0 < ℓ) (ha : 0 ≤ a) :
    (Profile.colored x (x + ℓ) (pools G A) a).mass =
      ℓ * (Nat.card G / Nat.card F.G) * (a * A.card) := by
  rw [Profile.mass_colored, add_sub_cancel_left, max_eq_left hl.le, max_eq_left ha,
    ← Nat.card_coe_set_eq, hA.card, Nat.cast_mul]
  ring

lemma blocks_full (ht : BlocksMatch r l c (Fits w) (prismCross R D)) :
    BlocksMatch r' l c (Fits w) (prismCross S E) := by
  intro G x ℓ A B j a b k hl hs hA hB hk ha hb hab
  let t := (b*B.card)/A.card
  have hp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA.1)
  have he (u : ℝ) : (b*B.card-u*A.card)*(Real.exp x*k) =
      (t-u)*(A.card*(Real.exp x*k)) := by unfold t; field_simp
  have hu (u : ℝ) : u ≤ t ↔ u*A.card ≤ b*B.card := le_div_iff₀ hp
  rw [he]
  refine h.matchTest ha ((hu _).mpr hab) (color_step ..) (fun _ => id) (fun _ => id) ?_ ?_
  · intro f _ hf _ u hu' hut
    refine le_trans ?_ hf
    rw [Profile.mass_add, Profile.mass_add, pool_mass hA _ hl hu', pool_mass hB _ hl hb]
    gcongr 2
    exact (hu _).mp hut
  · intro u hu' hut
    rw [← he]
    exact ht _ _ _ _ _ _ _ _ _ hl hs hA hB hk hu' hb ((hu _).mp hut)

end Transmits

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
