module
public import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.NumberTheory.Langlands.BT.LimitExists

/-! Tight BT ultrapower used at both ends of a specialization. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Filter Topology MeasureTheory BT

universe u v w
variable {I : Type u} (U : Ultrafilter I)
variable (X : Type v) [Zero X] [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]

opaque Mist.space : Σ Z : BT.Space.{max u v}, Limit U (fun _ => X) Z := by
  have h : ∃ Z : BT.Space.{max u v}, Nonempty (Limit U (fun _ => X) Z) :=
    BT.exists_limit tendsto_const_nhds tendsto_const_nhds
  exact ⟨h.choose, h.choose_spec.some⟩

/-- Tight BT ultrapower. -/
abbrev Mist := (Mist.space U X).1.Pt

namespace Mist

def mist : Limit U (fun _ => X) (Mist U X) := (space U X).2

instance [CompleteSpace X] : CompleteSpace (Mist U X) := (mist U X).completeSpace

variable {U X}

/-- Weak limit, specified for bounded sequences. -/
def drop (U : Ultrafilter I) (x : I → X) : Mist U X :=
  Classical.epsilon ((mist U X).Rep x)

lemma rep_drop {x : I → X} (hx : Bounded U x) : (mist U X).Rep x (drop U x) :=
  Classical.epsilon_spec (((mist U X).rep_iff x).mpr hx)

/-- Strong representative. -/
def dew (p : Mist U X) : I → X := Classical.epsilon fun x => (mist U X).Strong x p

lemma dew_spec [CompleteSpace X] (p : Mist U X) : (mist U X).Strong (dew p) p :=
  Classical.epsilon_spec ((mist U X).strong_surj p)

lemma mass : BT.mass (Mist U X) = BT.mass X :=
  tendsto_nhds_unique (mist U X).tendsto_mass tendsto_const_nhds

lemma strong_drop {x : I → X} (hx : Tame U x) : (mist U X).Strong x (drop U x) :=
  ⟨rep_drop hx.bounded,hx⟩

def fog (U : Ultrafilter I) (p : X) : Mist U X := drop U (fun _ => p)

lemma fog_spec (U : Ultrafilter I) (p : X) :
    (mist U X).Strong (fun _ => p) (fog U p) := by
  apply strong_drop
  refine ⟨⟨_, .of_forall fun _ => le_refl (dist p 0)⟩, ?_⟩
  intro ε hε
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_tail₂ p 0).eventually (gt_mem_nhds hε))).exists
  exact ⟨t,ht,.of_forall fun _ => h⟩

variable {Y : Type*} [Zero Y] [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]
variable {Z : Type*} [Zero Z] [Lattice Z] [Ranked Z] [BT Z] [MetricSpace Z] [BTMetric Z]

def float₂ (f : X → Y → Z) (p : Mist U X) (q : Mist U Y) : Mist U Z :=
  drop U fun i => f (dew p i) (dew q i)

def Breeze₂ (f : X → Y → Z) : Prop :=
  ∀ x y x' y' s t, 0 ≤ s → 0 ≤ t →
    tail₂ (f x y) (f x' y') (s+t) ≤ tail₂ x x' s + tail₂ y y' t

variable {f : X → Y → Z} {x : I → X} {y : I → Y}

omit [Zero X] [Zero Y] [Zero Z] in
lemma Breeze₂.dist_le (h : Breeze₂ f) (a : X) (b : Y) (a' : X) (b' : Y) :
    dist (f a b) (f a' b') ≤ dist a a' + dist b b' := by
  simpa only [dist_eq_d₂, zero_add, tail₂_zero] using h a b a' b' 0 0 le_rfl le_rfl

lemma Breeze₂.tame (h : Breeze₂ f) (hx : Tame U x) (hy : Tame U y) :
    Tame U (fun i => f (x i) (y i)) where
  bounded := by
    obtain ⟨a,ha⟩ := hx.bounded
    obtain ⟨b,hb⟩ := hy.bounded
    use a+b+dist (f 0 0) 0
    filter_upwards [ha,hb] with i A B
    exact (dist_triangle _ (f 0 0) _).trans
      (add_le_add ((h.dist_le ..).trans (add_le_add A B)) le_rfl)
  tails ε hε := by
    have ht : 0 < ε/3 := by positivity
    obtain ⟨a,ha,ha'⟩ := hx.tails _ ht
    obtain ⟨b,hb,hb'⟩ := hy.tails _ ht
    obtain ⟨c,hc,hc'⟩ := (fog_spec U (f 0 0)).tame.tails _ ht
    refine ⟨a+b+c, add_nonneg (add_nonneg ha hb) hc, ?_⟩
    filter_upwards [ha',hb',hc'] with i A B C
    refine (tail₂_triangle _ (f 0 0) _ _ _).trans_lt ?_
    calc
      _ < ε/3 + ε/3 + ε/3 :=
        add_lt_add ((h _ _ _ _ _ _ ha hb).trans_lt (add_lt_add A B)) C
      _ = ε := by ring

lemma Breeze₂.strong [CompleteSpace X] [CompleteSpace Y]
    (h : Breeze₂ f) {p : Mist U X} {q : Mist U Y}
    (hx : (mist U X).Strong x p) (hy : (mist U Y).Strong y q) :
    (mist U Z).Strong (fun i => f (x i) (y i)) (float₂ f p q) := by
  have hx' := dew_spec p
  have hy' := dew_spec q
  apply (strong_drop (h.tame hx'.tame hy'.tame)).of_dist
  apply squeeze_zero (fun _ => dist_nonneg) (fun _ => h.dist_le ..)
  simpa using (hx'.tendsto_dist hx).add (hy'.tendsto_dist hy)

def float (f : X → Y) (p : Mist U X) : Mist U Y := drop U fun i => f (dew p i)

def Breeze (f : X → Y) : Prop :=
  ∀ a b t, 0 ≤ t → tail₂ (f a) (f b) t ≤ tail₂ a b t

lemma Breeze.strong [CompleteSpace X] {g : X → Y} (h : Breeze g)
    {p : Mist U X} (hx : (mist U X).Strong x p) :
    (mist U Y).Strong (fun i => g (x i)) (float g p) := by
  have b : Breeze₂ (fun a (_ : X) => g a) := by
    intro a c a' c' s t hs ht
    exact ((tail₂_antitone _ _ (le_add_of_nonneg_right ht)).trans (h a a' s hs)).trans
      (le_add_of_nonneg_right (tail₂_nonneg ..))
  exact b.strong hx hx

omit [Zero X] [MetricSpace X] [BTMetric X] [Zero Y] [MetricSpace Y] [BTMetric Y]
  [Zero Z] [MetricSpace Z] [BTMetric Z]

lemma breeze₂ (hl : ∀ b, Breeze fun a => f a b) (hr : ∀ a, Breeze (f a)) :
    Breeze₂ f :=
  fun a b a' b' s t hs ht =>
    (tail₂_triangle _ (f a' b) _ _ _).trans
      (add_le_add (hl b a a' s hs) (hr a' b b' t ht))

lemma breeze {g : X → Y}
    (h : ∀ a b t, gap (g a) (shift (g b) t) ≤ gap a (shift b t)) : Breeze g := by
  have S (a b t) : sqGap (g a) (shift (g b) t) ≤ sqGap a (shift b t) := by
    unfold sqGap
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply integral_mono ((BT.integrable_gap ..).mono_set Set.Ioi_subset_Ici_self)
      ((BT.integrable_gap ..).mono_set Set.Ioi_subset_Ici_self)
    intro t
    dsimp
    rw [shift_shift, shift_shift]; apply h
  intro a b t _
  exact Real.sqrt_le_sqrt (add_le_add (S ..) (S ..))

end Mist
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
