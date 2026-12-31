module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Header
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Laws
import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom

/-! # Pair intersection lengths -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter _root_.MeasureTheory
open scoped _root_.Topology

variable {p : Nat.Primes} {F : GField} {o : OrdFrame}

local notation "S" => AinfOrder p F

def printSeries (I : ℕ → ℝ → Ideal S) (i : ℕ) : ℝ :=
  ∫ u in slit p, Real.exp u * (boxReal p (S ⧸ I i u) / (i.factorial:ℝ)^2)

variable {m : Axes o} {U : Width o}
local notation "g" => o.digitScale.geom p (vec F m U)

lemma print_tendsto [API] {I} (hu : U.Pure p)
    (hv : o.digitScale.Valid (readInk (F:=F) m U I))
    (hp : Precise U I) :
    Tendsto (fun i => (Nat.card (m.ι i) / (o.M i:ℝ)) * printSeries I i) o.U.f
      (𝓝 ((g).gap (g).std (readInk m U I))) := by
  have := hu.vec F m
  have := vec_digitRate (F:=F) m U
  refine (Scale.tendsto_gap Scale.valid_std hv).congr' ?_
  filter_upwards [hp] with i hi
  change gapOn _ _ _ _ / _ = _
  rw [gapOn, ← integral_div,printSeries, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hup => ?_
  change Real.exp u * boxGap p (std ..) (ink ..) /
      ((i.factorial:ℝ)^2 * (o.M i:ℝ)) = _
  rw [ink_gap_std _ _ (hi u hup),Nat.card_eq_fintype_card]
  ring

variable {r s : Header p F} {H : ℝ}

lemma readInk_sup (I J : ℕ → ℝ → Ideal S) :
    readInk m U (I ⊔ J) = readInk m U I ⊔ readInk m U J :=
  funext fun _ => funext fun _ => First.ink_sup ..

lemma print_pair [API] (m : Axes o) (er : r.Good o) (es : s.Good o) (hh : 0 ≤ H)
    (hr : r.Exact U H) :
    Tendsto (fun i => (Nat.card (m.ι i) / (o.M i:ℝ)) * printSeries (r.I H ⊔ s.I H) i) o.U.f
      (𝓝 ((o.digitScale.geom p _).gap (o.digitScale.geom p _).std
        (r.ink m U H ⊔ s.ink m U H))) := by
  rw [Header.ink,Header.ink, ← readInk_sup]
  refine print_tendsto hr.1 ?_ ?_
  · have := hr.1.vec F m
    rw [readInk_sup]
    exact (slotV_valid _ _ _ _ er.step hh).sup (slotV_valid _ _ _ _ es.step hh)
  · exact hr.2.mono fun _ h u hu => Submodule.mem_sup_left (h u hu)

lemma printValid [API] [BoxBranchAPI] (ι : F →+* Cp p) (o : OrdFrame) :
    PrintValid ι o := by
  intro f g' hf hg H hh
  obtain ⟨U,hr⟩ := ((bar_good (o:=o) (ι:=ι) hf).larger hh).exists
  have ht := print_pair o.stdAxes (bar_good hf) (bar_good (ι:=ι) hg) hh hr
  have he (i) : (Nat.card (o.stdAxes.ι i) / (o.M i:ℝ)) = 1 := by
    change (Nat.card (Fin _) : ℝ) / _ = _
    rw [Nat.card_fin,div_self (by positivity)]
  simp_rw [he,one_mul] at ht
  change Tendsto (printRun ι f g' H) _ _ at ht
  unfold printLimit
  rw [ht.limUnder_eq]
  exact ht

namespace Disk.Works

variable [Fire] [BoxBranchAPI] {L : Disk o p}
    {a b : ℝ} (m : Axes o)

lemma overlap (hr : L.Works r) (hs : L.Works s) (hab : a ≤ b) {c : ℝ}
    (hc : Tendsto (printSeries (r.I (b-a) ⊔ s.I (b-a))) o.U.f (𝓝 c))
    (hr' : r.Exact U (b-a)) (hs' : s.Exact U (b-a)) :
    rk (L.entry r m U a b ⊓ L.entry s m U a b) = m.ρ * c :=
  ((hr.tag m hr' hab).sup (hs.tag m hs' hab)).rank.trans
    (tendsto_nhds_unique (print_pair m hr.good hs.good (sub_nonneg.mpr hab) hr') (m.tends.mul hc))

variable (W : Width o)

lemma dominate (hr : L.Works r) (hs : L.Works s) (hab : a ≤ b)
    (h : ∀ᶠ i in o.U.f, ∀ u ∈ slit p, s.I (b-a) i u ≤ r.I (b-a) i u) :
    L.entry r m W a b ≤ L.entry s m W a b := by
  have ha := sub_nonneg.mpr hab
  obtain ⟨U,hr',hs'⟩ := ((hr.good.larger ha).and (hs.good.larger ha)).exists
  rw [← hr.send m W hr' hab,← hs.send m W hs' hab]
  exact Mor.push_mono _ (((hr.tag m hr' hab).le_iff (hs.tag m hs' hab)).mpr
    (readInk_gap_zero _ _ h))

variable {ι : F →+* Cp p} {x y : Profile F.G}
  (hx : L.Works (bar ι x)) (hy : L.Works (bar ι y))
  (hab : a ≤ b)
include hx hy hab

lemma cross (h : Sees o ι x y (b-a)) :
    L.entry (bar ι x) m W a b ≤ L.entry (bar ι y) m W a b :=
  hx.dominate m W hy hab (h.mono fun _ e u _ => e u)

lemma print (hz : L.Works (bar ι (x ⊔ y))) (fit : L.Fits (bar ι (x ⊔ y)) m W a b) :
    rk (L.entry (bar ι x) m W a b ⊓ L.entry (bar ι y) m W a b) =
      m.ρ * printLimit ι o x y (b-a) := by
  have ha := sub_nonneg.mpr hab
  obtain ⟨U,h₁,h₂,h₃⟩ := ((hx.good.larger ha).and
    ((hy.good.larger ha).and (hz.good.larger ha))).exists
  have l₁ := hx.cross m U hz hab (sees_of_le _ _ le_sup_left _)
  have l₂ := hy.cross m U hz hab (sees_of_le _ _ le_sup_right _)
  have mono := hz.monic m h₃ hab fit
  rw [← hx.send m W h₁ hab,← hy.send m W h₂ hab, ← mono.push_inf l₁ l₂,
    (mono.mono (inf_le_left.trans l₁)).rk_push]
  exact hx.overlap m hy hab (printValid ι o hx.good.step hy.good.step ha) h₁ h₂

end Disk.Works
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
