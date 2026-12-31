module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio.Near
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesIn
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra

@[expose] public section

noncomputable section

/-!
# Twisting and shifting models
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

variable {R : Arith} {W : Set R.Place}

def Suitable (W : Set R.Place) (v : R.Place) :=
  ∀ w ∈ W, w ≠ v → w.Coprime v

variable {v : R.Place} {x y : R.Bundle}

theorem pathBudget (hv : Suitable W v) {f t} (h : x.Budget y f (v.twist t)) :
    Bundle.InBounds W x y f := by
  have ne := v.twist_nonneg (le_max_left (0 : ℝ) t)
  have h' := h.mono (v.twist_mono (le_max_right 0 t))
  refine ⟨⟨_,ne,h'⟩,fun w hw => ?_⟩
  by_cases e : w = v
  · subst w; exact ⟨_,_,ne,h',Twist.split_path _⟩
  · exact ⟨_,_,ne,h',(hv w hw e).twist_split _⟩

/-- Twisting iso in bounded category: identity at generic fiber. -/
def untwist (hv : Suitable W v) (x : R.Bundle) (t : ℝ) :
    @IsoA (R.boundCat W) (x.twist (v.twist t)) x where
  hom := ⟨aid _, pathBudget hv (Bundle.from_twist ..)⟩
  inv := ⟨aid _, pathBudget hv (t := -t) (by rw [v.twist_neg]; exact Bundle.to_twist ..)⟩
  hom_inv := Subtype.ext (Mor.seq_aid _)
  inv_hom := Subtype.ext (Mor.seq_aid _)

theorem Near.addConst {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {x y : C} {i : IsoA x y} {F G a} (h : Near i F G a) (t : ℝ) :
    Near i (F.addConst t) (G.addConst t) a := by
  unfold Near
  rw [Mor.scoreCost_addConst_iff,Mor.scoreCost_addConst_iff,add_sub_cancel_right]
  exact h

variable [Compatible R]

class SlideHN (R : Arith) [Compatible R] : Prop where
  eq (x : R.Bundle) (D : R.Twist) :
    (x.twist D).hn = x.hn.addConst D.deg

variable [SlideHN R]

theorem twist_bounds (h : x.BoundedSlopes) (D : R.Twist) :
    (x.twist D).BoundedSlopes := by
  obtain ⟨a,b,l,u⟩ := Bundle.boundedSlopes_iff_bounded.mp h
  rw [Bundle.boundedSlopes_iff_bounded, SlideHN.eq]
  refine ⟨a + D.deg, b + D.deg, fun t => ?_, fun t => ?_⟩
  · simpa [Score.ge_addConst, sub_le_iff_le_add] using l (t - D.deg)
  · simpa [Score.ge_addConst, sub_le_iff_le_add] using u (t - D.deg)

/-- Any bounded-cost isomorphism preserves bounded slopes. In particular
a bounded local lattice in the sense of ambient charge (intermediate bundle
between opposite place twists) on a bundle with bounded slopes also has
bounded slopes. -/
theorem bounds_iso (hx : x.BoundedSlopes) (i : IsoA x.gen y.gen) {D E : R.Twist}
    (h : x.Budget y i.hom D) (k : y.Budget x i.inv E) :
    y.BoundedSlopes := by
  have c {x y : R.Bundle} {f F} (a : x.Budget y f F) :
      f.ScoreCost x.hn y.hn F.deg := by
    intro t
    erw [← Score.ge_addConst, ← SlideHN.eq]
    exact Bundle.Integral.hn a t
  have n : Near i x.hn y.hn (max D.deg E.deg) :=
    ⟨(c h).mono (le_max_left ..), (c k).mono (le_max_right ..)⟩
  rw [Bundle.boundedSlopes_iff_bounded] at *
  exact n.symm.bounded hx

def jump (v : R.Place) (n : ℕ) (t : ℝ) :=
  t / (shrink n : ℝ) / v.weight

theorem spun (v : R.Place) (x : R.Bundle) (n : ℕ) (t : ℝ) :
    hue (x.twist (v.twist (jump v n t))) (shrink n) =
      (hue x (shrink n)).addConst t := by
  have pos : 0 < (shrink n : ℝ) := by unfold shrink; positivity
  rw [hue,hue,SlideHN.eq,Place.deg_twist,jump,mul_div_cancel₀ _ v.weight_pos.ne']
  ext s
  rw [Score.ge_scale _ pos, Score.ge_addConst,Score.ge_addConst, Score.ge_scale _ pos,
    sub_div]

theorem Modelable.addConst {F : Badge x} (h : Modelable W F) (hv : Suitable W v) (t : ℝ) :
    Modelable W (F.addConst t) := by
  obtain ⟨m,a,e,k⟩ := h
  refine ⟨fun n => ⟨_, (untwist hv (m n).obj (jump v n t)).trans (m n).iso⟩, a, e,
    fun n => ⟨twist_bounds (k n).bounded _, ?_⟩⟩
  have iso : (R.bound W).gen.iso
      ((untwist hv (m n).obj (jump v n t)).trans (m n).iso) = (R.bound W).gen.iso (m n).iso :=
    IsoA.ext (Mor.aid_seq _)
  have h := (k n).near.addConst t
  erw [←spun v (m n).obj n t,←iso] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

/-!
# Modelable flags: uniform closure, scaling, transport
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith Filter
open scoped Ac _root_.Topology NNReal

variable {R : Arith} [Compatible R] {W : Set R.Place}
  {x y : R.Bundle} {F : Badge x} {G : Badge y}

theorem Models.mono {m : Facsimile W x} {n a b}
    (h : Models m n F a) (k : a ≤ b) : Models m n F b :=
  ⟨h.bounded,h.near.mono k⟩

theorem Modelable.carry (h : Modelable W F)
    (i : @IsoA (R.boundCat W) x y) (hi : Near ((R.bound W).gen.iso i) F G 0) :
    Modelable W G := by
  obtain ⟨m,a,ha,k⟩ := h
  exact ⟨fun n => ⟨_,(m n).iso.trans i⟩, a, ha,
    fun n => ⟨(k n).bounded, ((k n).near.trans hi).mono (le_of_eq (add_zero _))⟩⟩

-- diagonal infimum
private theorem diagonal (p : ℕ → ℝ → Prop)
    (all : ∀ n, ∃ t, 0 ≤ t ∧ p n t)
    (small : ∀ t > 0, ∀ᶠ n in atTop, p n t) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n, p n (e n) := by
  let S (n) := {t | 0 ≤ t ∧ p n t}
  have ex (n) : (S n).Nonempty := all n
  have low (n) : BddBelow (S n) := ⟨0,fun _ h => h.1⟩
  have some (n) := exists_lt_of_csInf_lt (ex n)
    (lt_add_of_pos_right _ (show 0 < (shrink n : ℝ) by unfold shrink; positivity))
  choose e he ke using some
  refine ⟨e,tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n =>
    h.trans_le (he n).1,fun t ht => ?_⟩, fun n => (he n).2⟩
  filter_upwards [small (t/2) (by positivity), shrink_limit.eventually (gt_mem_nhds
    (show 0 < t/2 by positivity))] with n pn sn
  have h := csInf_le (low n) (show t/2 ∈ S n from ⟨by positivity,pn⟩)
  change (shrink n : ℝ) < _ at sn
  linarith [ke n]

theorem Modelable.approx
    (h : ∀ t : ℝ, 0 < t → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 t) ∧
      ∀ n, ∃ m : Facsimile W x, Models m n F (a n)) :
    Modelable W F := by
  let p (n : ℕ) (d : ℝ) := ∃ m : Facsimile W x, Models m n F d
  have approx (t : ℝ) (ht : 0 < t) :
      ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 t) ∧ ∀ n d, a n ≤ d → p n d := by
    obtain ⟨a,ha,k⟩ := h t ht
    exact ⟨a,ha,fun n d hd => (k n).imp fun _ e => e.mono hd⟩
  obtain ⟨e,he,k⟩ := diagonal p (by
      obtain ⟨a,_,g⟩ := approx 1 zero_lt_one
      exact fun n => ⟨max (a n) 0,le_max_right ..,g n _ (le_max_left ..)⟩)
    (by
      intro t ht
      obtain ⟨a,ha,g⟩ := approx (t/2) (by positivity)
      exact (ha.eventually (gt_mem_nhds (half_lt_self ht))).mono (fun n hn => g n _ hn.le))
  choose m hm using k
  exact ⟨m,e,he,hm⟩

theorem Modelable.closed
    (h : ∀ t : ℝ, 0 < t → ∃ G : Badge x, Modelable W G ∧ Near (.refl _) G F t) :
    Modelable W F := by
  refine .approx fun t ht => ?_
  obtain ⟨G,⟨m,a,ha,k⟩,ne⟩ := h t ht
  exact ⟨fun n => a n + t, by simpa using ha.add_const t,
    fun n => ⟨m n, (k n).bounded, (k n).near.next ne⟩⟩

-- reparameterizing models
private theorem retime {a : ℝ} (ha : 0 < a) :
    ∃ m : ℕ → ℕ, ∃ b : ℕ → ℝ, Tendsto m atTop atTop ∧ Tendsto b atTop (𝓝 a) ∧
      (∀ n, a ≤ b n) ∧ (∀ n, b n * (shrink (m n) : ℝ) = (shrink n : ℝ)) := by
  let m (n : ℕ) := ⌊a*(n+1 : ℝ)⌋₊
  have h₁ (n : ℕ) : a*(n+1 : ℝ) ≤ (m n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have h₂ (n) : (m n : ℝ) ≤ a*(n+1 : ℝ) := Nat.floor_le (by positivity)
  let b (n) := ((m n : ℝ) + 1) / (n+1 : ℝ)
  have l (n) : a ≤ b n := (le_div_iff₀ (by positivity)).mpr (h₁ n)
  refine ⟨m,b, ?_, ?_, l, ?_⟩
  · refine tendsto_atTop.2 (fun k => ?_)
    obtain ⟨i,hi⟩ := exists_nat_gt (((k : ℝ) + 1)/a)
    filter_upwards [eventually_ge_atTop i] with n hn
    have e := (div_lt_iff₀ ha).mp (hi.trans_le (Nat.cast_le.mpr hn))
    exact_mod_cast (show (k : ℝ) ≤ m n by linarith [h₁ n])
  · have lim : Tendsto (fun n => a + (shrink n : ℝ)) atTop (𝓝 a) := by
      simpa using shrink_limit.const_add a
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim l fun n => ?_
    simp only [b,shrink,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    rw [add_div, one_div]
    gcongr
    exact (div_le_iff₀ (by positivity)).mpr (h₂ n)
  · intro n
    simp only [b,shrink,NNReal.coe_inv,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    field_simp

private theorem delta {a b d : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (h : Near (.refl _) F 0 d) :
    Near (.refl _) (F.scale b) (F.scale a) ((b-a)*d) := by
  have refl := Mor.aid_scoreCost (F.scale a)
  have h' := h.scale (sub_nonneg.mpr hb)
  rw [Score.zero_scale] at h'
  have e := Score.scale_add F ha (sub_nonneg.mpr hb)
  rw [add_sub_cancel] at e
  constructor
  · have k := refl.add_score h'.1
    rw [←e,add_zero,zero_add] at k
    exact k
  · have k := refl.add_score h'.2
    rw [←e,add_zero,zero_add] at k
    exact k

theorem Modelable.scale (h : Modelable W F) {a : ℝ} (ha : 0 < a) :
    Modelable W (F.scale a) := by
  obtain ⟨d,hd⟩ := bounded_iff.mp h.bounded
  obtain ⟨k,b,lk,lb,l,w⟩ := retime ha
  obtain ⟨m,e,le,t⟩ := h
  refine ⟨fun n => m (k n),fun n => b n * e (k n) + (b n - a)*d,
    ?_, fun n => ⟨(t _).bounded,?_⟩⟩
  · simpa using (lb.mul (le.comp lk)).add ((lb.sub_const a).mul_const d)
  · have pos := ha.le.trans (l n)
    have u := (t (k n)).near.scale pos
    erw [hue,Score.scale_scale _ (shrink _).coe_nonneg pos,w] at u
    exact u.next (delta ha.le (l n) hd)

theorem Good.scale {u : library W} (h : Good u) (c : ℝ≥0) :
    Modelable W (x := bundle u) (accent u c) := by
  rcases c.coe_nonneg.eq_or_lt with z|p
  · rw [accent, ←z, Score.scale_zero]; exact .zero h.1
  · exact h.2.scale p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
