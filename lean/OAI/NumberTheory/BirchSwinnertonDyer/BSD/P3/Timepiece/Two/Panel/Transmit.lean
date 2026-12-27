module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Crest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Uniform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Color

/-!
# Transmission on squares

Let a motion be refinable for J, an interval with slopes ≤1.
We prove the two transmission identities on matched squares:
* `spot_place`: place projection on either axis;
* `spot_band`: sharp signal scalar rule on x.

Indeed place transmission doesn't even use refinability, and
holds on each summand (`Shape` suffices). This is the remaining
ingredient ensuring the crest of each summand is protected. So
to obtain the band identity we now only have to use the uniform
theorem on thin-enough summands, and add.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped Topology NNReal Cut

open P4 Log Current Patch Patch.Space

namespace Panel

attribute [local irreducible] QSlot

variable {p : Nat.Primes} {σ : Bench p} (P P' : Panel σ)
  {m m' : ℝ≥0} {r} (f : P.Move P' r)
  {a b : σ.Tw} (h : Sq σ r m m' a b) {J : Slope}

abbrev showAt (a : σ.Tw) (u : End (P.slot m)) :
    Glint.Hom P.F P.F (P.slot m) (P.slot m) a a :=
  Glint.here P.F u.coeHom a

lemma spot_place (shape : Shape J r) (i s) :
    P.showAt a ((P.signal m i).place s) ≫ P.spot P' f h =
      P.spot P' f h ≫ P'.showAt b ((P'.signal m' i).place s) := by
  simp only [signal_place]
  exact place_event f h (P.live_exp m i) (P'.live_exp m' i)
    (P'.M.window_regular₂ p σ.n P'.B p σ.ne m' m') s shape

private lemma protected_crest (shape : Shape J r) (c) :
    P.Protected P' J (P.crest P' f h c) where
  lifts := P.crest_lifts P' f h c shape
  across := P.crest_seam P' f h c shape
  place i s z := Glint.run_naturality P.F P'.F (P.spot_place P' f h shape i s) c z

private lemma spot_split {ι : Type} [Fintype ι] {s : ι → MatchRel p σ.I}
    (inc : ∀ i a b, r a b → s i a b) (g : ∀ i, P.Move P' (s i)) :
    P.spot P' (∑ i, (g i).restrict (inc i)) h =
      ∑ i, P.spot P' (g i) (h.mono (inc i)) := by
  simp only [spot, spotAcross, Across.qslot_sum, Across.sum_app, Across.qslot_restrict,
    Across.restrict_app]

private lemma stream {L L' : End (P.slot m)} {R R' : End (P'.slot m')}
    (e : ∀ c z,
      P'.play m' R (P.crest P' f h c (P.play m L z)) =
        P'.play m' R' (P.crest P' f h c (P.play m L' z))) :
    P.showAt a L ≫ P.spot P' f h ≫ P'.showAt b R =
      P.showAt a L' ≫ P.spot P' f h ≫ P'.showAt b R' := by
  apply Glint.run_ext P.F P'.F
  intro c z
  simp only [showAt, Glint.run_pre, Glint.run_post]
  exact e c z

private lemma transmit (refine : Refinable J f)
    {L L' : End (P.slot m)} {R R' : End (P'.slot m')}
    {ε : ℝ} (he : 0 < ε)
    (law : ∀ K : Slope, K ≤ J → K.length ≤ ε →
      ∀ g : P.Box m →+ P'.Box m', P.Protected P' K g →
      ∀ z, P'.play m' R (g (P.play m L z)) = P'.play m' R' (g (P.play m L' z))) :
    P.showAt a L ≫ P.spot P' f h ≫ P'.showAt b R =
      P.showAt a L' ≫ P.spot P' f h ≫ P'.showAt b R' := by
  obtain ⟨ι,fi,K,s,inc,g,hk,hl,shape,rfl⟩ := refine.split ε he
  simp only [spot_split, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply stream
  intro c
  exact law _ (hk i) (hl i) _ (protected_crest P P' (g i) _ (shape i) c)

private lemma play_time (m) {U} (mu : MeasurableSet U) :
    P.play m ((P.signal m .fst).time U) = P.proj m (xband p U) :=
  P.tape_time m .fst mu

private lemma play_t (m x) :
    P.play m ((P.signal m .fst).t x) = (P.tape m .fst).t x :=
  rfl

lemma spot_band (sq : P.Squeeze P') (sb : P.SharpBlocks P') (refine : Refinable J f)
    {U V : Set ℝ} (mu : MeasurableSet U) (mv : MeasurableSet V)
    {x y : AInf p}
    (cond : ∀ θ ∈ J, ∀ a ∈ closure U, ∀ b ∈ closure V, ∀ k : ℤ,
      k * Phase.period p - b = -a + Real.log θ → y = (AInf.phi ^ k) x) :
    P.showAt a ((P.signal m .fst).time U * (P.signal m .fst).t x) ≫
      P.spot P' f h ≫ P'.showAt b ((P'.signal m' .fst).time V) =
    P.showAt a ((P.signal m .fst).time U) ≫
      P.spot P' f h ≫ P'.showAt b ((P'.signal m' .fst).t y * (P'.signal m' .fst).time V) := by
  refine Exists.elim (P.good_thin P' m m' sq sb refine.shape.hi mu mv cond) fun ε e =>
    transmit P P' f h refine e.1 ?_
  intro K s k g q z
  simp only [map_mul, play_time _ _ mu, play_time _ _ mv, play_t, Map.mul_apply]
  exact e.2 K s k g q z

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
