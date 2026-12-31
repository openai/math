module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Zip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Wobble
public import OAI.NumberTheory.Langlands.DG.DMap.DMap
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.UltraCut
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase

/-! Fees and prices on both sides of a sample. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open CategoryTheory DG Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {A : DGCat.{0}} [Stable A]
  {X Y Z : A.Obj} {x y z : ∀ i, (C i).Obj}

structure Sun (F : A ⟶ K.cat) (P : Price A.triCat) (u : A.Obj → ℝ)
    (Q : BUP.Prices C) (v : ∀ i, (C i).Obj → ℝ) where
  sync : K.MatchesNow Q
  showPrice : F.Shows P (K.nowPrice Q sync.priced) 1
  fee : K.cat.Obj → ℝ
  charge : IsCharge (C := K.cat.triCat) fee
  pay i : IsCharge (C := (C i).triCat) (v i)
  shows X : fee (F.obj X) = u X
  tends (r : K.pre.Obj) : Tendsto (fun i => v i (r.1 i)) U.f (𝓝 (fee (K.ob r)))

namespace Sun

variable {F : A ⟶ K.cat} {P : Price A.triCat} {u : A.Obj → ℝ}
  {Q : BUP.Prices C} {v : ∀ i, (C i).Obj → ℝ}
  (s : Sun F P u Q v)

include s

lemma fee_tends (a : Zip F X x) :
    Tendsto (fun i => v i (x i)) U.f (𝓝 (u X)) := by
  rw [← s.shows, ← s.charge.iso a.dry]
  exact (s.tends a.keel).congr fun i => (s.pay i).iso (a.wet i)

lemma alarm (a : Zip F X x) {e : ℝ} (h : ∀ᶠ i in U.f, e ≤ |v i (x i)|) :
    e ≤ |u X| := ge_of_tendsto (s.fee_tends a).abs h

variable [U.CI] [BUP.Law]

lemma windows (a : Zip F X x) {l h : ℝ}
    (ok : ∀ᶠ i in U.f, (Q i).Icc l h (x i)) :
    P.Icc l h X := by
  refine ⟨s.showPrice.ge_iff.mp ?_, s.showPrice.low_iff.mp ?_⟩
  · have ge := (s.sync.ge l a.keel).mpr
      ((s.sync.aligned_now a.keel).ge_of_ge tendsto_const_nhds
        (ok.mono fun i t _ p => (Q i).high_iso (t.1 p) (a.wet i).symm))
    exact fun _ p => (K.nowPrice Q _).high_iso (ge p) a.dry
  · exact (K.nowPrice Q _).low_iso ((s.sync.low h a.keel).mpr
      ((s.sync.aligned_now a.keel).low_of_low tendsto_const_nhds
        (ok.mono fun i t => (Q i).low_iso t.2 (a.wet i).symm))) a.dry

/-- A uniform inequality through an open floor interval passes to
the sampled arrow. Floors in the sample may correspond to slowly
perturbed floors at rows; no pointwise convergence is required. -/
lemma echo {a : Zip F X x} {b : Zip F Y y} {f g}
    (h : a.Follows b f g) {l r e : ℝ}
    (week : ∀ᶠ i in U.f, ∀ j ∈ Set.Ioo l r, (Q i).readIm (v i) j (g i) ≤ e) :
    ∀ j ∈ Set.Ioo l r, P.readIm u j f ≤ e := by
  obtain ⟨t,d,w⟩ := h
  intro j hj
  rw [← Price.readIm_map (Q := K.nowPrice Q s.sync.priced) F.exact
      (fun g => ⟨s.showPrice.high g.1, s.showPrice.low g.2.1, g.2.2.map F.exact⟩)
      s.charge s.shows,
    ← Price.readIm_iso _ s.charge j a.dry b.dry d]
  obtain ⟨k, hk, lim⟩ :=
    (Confluence.sample_readIm s.sync s.pay s.charge s.tends j t).exists
  apply le_of_tendsto lim
  filter_upwards [w, week, hk.eventually (isOpen_Ioo.mem_nhds hj)] with i wi h ki
  rw [(Q i).readIm_iso (s.pay i) (k i) (a.wet i) (b.wet i) wi]
  exact h _ ki

end Sun
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
