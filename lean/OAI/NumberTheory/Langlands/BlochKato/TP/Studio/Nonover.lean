module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Plank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale


open scoped Slices

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K]

/-- No shared positive point. -/
def Seam.Nonover (x y : Seam K) : Prop :=
  ∀ z, min (x z) (y z) ≤ 0

def HS.Nonover (x y : HS I K) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, (reps x n i).Nonover (reps y n i)

lemma Draw.nonover {x y : HS I K} {f g} (h : Draw x f) (k : Draw y g) :
    x.Nonover y ↔ ∀ᶠ n in uf.f, ∀ i, (f n i).Nonover (g n i) :=
  eventually_congr (by filter_upwards [h.eventually,k.eventually] with n hn kn; simp only [hn,kn])

namespace Slices

@[scoped ultra_rule] lemma reel_nonover {x y : HS I K} {f g} (h : Draw x f) (k : Draw y g) :
    (reel h).Nonover (reel k) ↔ ∀ᶠ n in uf.f, ∀ i, (f n i).Nonover (g n i) := h.nonover k

end Slices

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

namespace Packets

variable (P : Packets K)

private structure Extends (x y a b : Seam K) : Prop where
  xa : 0 ≤ a
  yb : 0 ≤ b
  na : x+a ∈ P.null
  nb : y+b ∈ P.null
  nonover : x.Nonover y → (x+a).Nonover (y+b)
  apart : x.Apart 1 y → (x+a).Apart 1 (y+b)

private lemma extend_pair (U : OpenNormalSubgroup K) :
    ∃ k C, ∀ (T : ℝ), 0 ≤ T → ∀ (x y : Seam K),
      x.Level U → y.Level U → x.InBox T → y.InBox T →
        ∃ a b, Paid U k C (Real.exp (T+1)) x a ∧ Paid U k C (Real.exp (T+1)) y b ∧
          P.Extends x y a b := by
  obtain ⟨k,C,-,h⟩ := P.pads U
  refine ⟨k,C,fun T hT x y hx hy bx by' => ?_⟩
  obtain ⟨E,sep,pad⟩ := h (Real.exp (T+1)) (Real.one_le_exp (by positivity))
  obtain ⟨a,ha,na,ea⟩ := pad false _ hx.neg
  obtain ⟨b,hb,nb,eb⟩ := pad true _ hy.neg
  have ab : a.Apart 1 b := fun z w hz hw => sep _ (ea z hz) _ (eb w hw)
  have ay : a.Apart 1 y := by
    intro z w hz hw
    have l := ha.far z hz
    rw [Real.log_exp] at l
    exact le_trans (by linarith [(le_abs_self _).trans (by' w hw)]) (le_abs_self _)
  have xb : x.Apart 1 b := by
    intro z w hz hw
    have l := hb.far w hw
    rw [Real.log_exp] at l
    exact le_trans (by linarith [(le_abs_self _).trans (bx z hz)]) (neg_le_abs _)
  rw [sub_neg_eq_add, add_comm] at na nb
  refine ⟨a,b,ha.of_neg,hb.of_neg,ha.nonneg,hb.nonneg,na,nb,?_,?_⟩
  · intro xy z
    have disj {r s : Seam K} (h : r.Apart 1 s) : r z = 0 ∨ s z = 0 := by
      by_contra! bad
      exact not_le_of_gt (show (0:ℝ) < 1 from zero_lt_one) (by simpa using h bad.1 bad.2)
    simp only [Seam.add_apply,min_le_iff]
    rcases disj ab with az | bz
    · rcases disj xb with xz | bz
      · simp [az,xz]
      · simpa [az,bz,min_le_iff] using xy z
    · rcases disj ay with az | yz
      · simpa [az,bz,min_le_iff] using xy z
      · simp [bz,yz]
  · intro xy z w hz hw
    by_cases az : a z = 0
    · have xz : x z ≠ 0 := by simpa [az] using hz
      by_cases bw : b w = 0
      · exact xy xz (by simpa [bw] using hw)
      exact xb xz bw
    · by_cases bw : b w = 0
      · exact ay az (by simpa [bw] using hw)
      exact ab az bw

lemma extend_disjoint {x y : Seam K} (hx : HasCompactSupport x) (hy : HasCompactSupport y) :
    ∃ p ∈ P.null, ∃ q ∈ P.null, x ≤ p ∧ y ≤ q ∧
      (x.Nonover y → p.Nonover q) ∧ (x.Apart 1 y → p.Apart 1 q) := by
  obtain ⟨U,lx⟩ := x.exists_level
  obtain ⟨V,ly⟩ := y.exists_level
  obtain ⟨t,tx⟩ := Seam.exists_box hx
  obtain ⟨s,sy⟩ := Seam.exists_box hy
  obtain ⟨_,_,h⟩ := P.extend_pair (U ⊓ V)
  obtain ⟨a,b,-,-,e⟩ := h (max (max t s) 0) (le_max_right ..) x y
    (lx.mono inf_le_left) (ly.mono inf_le_right)
    (tx.mono ((le_max_left ..).trans (le_max_left ..)))
    (sy.mono ((le_max_right ..).trans (le_max_left ..)))
  exact ⟨_, e.na, _, e.nb, le_add_of_nonneg_right e.xa,
    le_add_of_nonneg_right e.yb, e.nonover, e.apart⟩

lemma h_disjoint {x y : HS I K} (hx : x.Short) (hy : y.Short) :
    ∃ p ∈ P.hnull I, ∃ q ∈ P.hnull I, x ≤ p ∧ y ≤ q ∧
      (x.Nonover y → p.Nonover q) ∧ (x.Apart y → p.Apart q) := by
  obtain ⟨U,lx⟩ := x.exists_level
  obtain ⟨V,ly⟩ := y.exists_level
  obtain ⟨t,ct,tx⟩ := hx
  obtain ⟨s,cs,sy⟩ := hy
  let T n := max (max (t n) (s n)) 0
  let X n := Real.exp (T n + 1)
  have qp : RowQP (I := I) (fun n _ => X n) := by
    simp only [X,T,Real.exp_add, Real.exp_monotone.map_max]
    exact (((RowQP.uniform ct).max (.uniform cs)).max (.const _)).mul (.const _)
  obtain ⟨k,C,h⟩ := P.extend_pair (U ⊓ V)
  obtain ⟨ab,e⟩ := pick_rows
    (p := fun n i (ab : Seam K × Seam K) =>
      Paid (U ⊓ V) k C (X n) (reps x n i) ab.1 ∧
      Paid (U ⊓ V) k C (X n) (reps y n i) ab.2 ∧
      P.Extends (reps x n i) (reps y n i) ab.1 ab.2)
    (by
      ultra [lx,ly,tx,sy] with n lx ly tx sy i
      obtain ⟨a,b,ha⟩ := h (T n) (le_max_right ..) _ _
        ((lx i).mono inf_le_left) ((ly i).mono inf_le_right)
        ((tx i).mono ((le_max_left ..).trans (le_max_left ..)))
        ((sy i).mono ((le_max_right ..).trans (le_max_left ..)))
      exact ⟨(a,b),ha⟩)
  have fit {p : HS I K} {f}
      (h : ∀ᶠ n in uf.f, ∀ i, Paid (U ⊓ V) k C (X n) (reps p n i) (f n i)) :
      SeamFit f := by
    refine ⟨fun l => ?_, U ⊓ V, h.mono fun _ hn i => (hn i).level⟩
    apply (((qp.pow 17).mul (RowQP.const (C l))).mul ((draw p).light (l+k)).qp).of_abs_le
    filter_upwards [h] with n hn i
    rw [abs_of_nonneg (Seam.weight_nonneg ..)]
    exact (hn i).weight l
  refine ⟨x + HS.mk _ (fit (e.mono fun _ h i => (h i).1)), ?_,
    y + HS.mk _ (fit (e.mono fun _ h i => (h i).2.1)), ?_, ?_, ?_, ?_, ?_⟩
  · ultra [e] with n h i; exact (h i).2.2.na
  · ultra [e] with n h i; exact (h i).2.2.nb
  · ultra [e] with n h i; exact le_add_of_nonneg_right (h i).1.nonneg
  · ultra [e] with n h i; exact le_add_of_nonneg_right (h i).2.1.nonneg
  · intro xy; ultra [e,xy] with n h xy i; exact (h i).2.2.nonover (xy i)
  · intro xy; ultra [e,xy] with n h xy i; exact (h i).2.2.apart (xy i)

end Packets
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
