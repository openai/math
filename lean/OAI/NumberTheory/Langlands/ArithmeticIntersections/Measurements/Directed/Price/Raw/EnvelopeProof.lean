module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Raw.Direct
import OAI.NumberTheory.Langlands.Tensor.Calc
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Envelope theorem

Paper 1, scoring a window price on the generic sample and on each local sample.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Price.Raw

open Tensor (soft)

variable (hp : p.Raw good)
include hp

variable {L : Type} [Finite L]

private lemma one_site (z : H × ℝ) (s : L → ℝ) (f)
    (a : A.Good good) (b : B.Good good)
    (ha : A.On {z}) (hb : B.On {z})
    (hf : ∀ i, Runs A B (f i)) :
    p.score.val A B (.single z) s f = ⨆ i, p.score.cost A B (f i) + ↑(s i) := by
  let d : Pool H good A B :=
    { I := L
      x := fun i => ⟨Unit, .triv, fun _ => s i, fun _ => f i⟩
      w := {z}
      pos := Finset.singleton_nonempty _
      source := a
      target := b
      left := ha
      right := hb
      onW := fun _ _ _ _ _ => trivial
      ok := fun i => ⟨a, b, .const _, fun _ => hf _⟩ }
  have val : p.score.val A B (.single z) s f = d.total.val p.score := by
    refine hp.scored_base.pad d.ok_total (.single _ _) Sigma.fst ?_ (fun _ => rfl)
      (fun _ => rfl) (fun i hi => (hi ⟨⟨i, ()⟩, rfl⟩).elim)
    rintro u ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    rw [Format.single_eqAt]
    constructor
    · intro e hu
      have : i = j := e (Finset.mem_singleton.mp hu)
      subst j
      exact ⟨_, _, _, rfl, rfl, trivial⟩
    · exact fun h e => Format.direct_eqAt_tag _ d.pos _ d.onW _ _ _
        (Finset.mem_singleton.mpr e) h
  rw [val, hp.direct]
  have hz : p.width d.w = 0 := hp.width_singleton z
  rw [Tensor.soft_nonpos hz.le]
  refine iSup_congr fun i => (hp.constant (d.ok i) (c := s i) (fun _ => rfl)).trans ?_
  exact congrArg (· + _) (hp.score_unscored (d.ok i).forget).symm

private lemma instant_cost (f) {t c d}
    (a : A.Good good) (b : B.Good good) (ha : A.At t c) (hb : B.At t d) :
    p.score.cost A B f = p.score.size c d f := by
  have h₁ := hp.base.good_obj a
  have h₂ := hp.base.good_obj b
  have ok u : Allowed good (.leaf A.obj u c) (.leaf B.obj u d)
      (.triv (X := H × ℝ)) 0 (fun _ : Unit => f) :=
    Allowed.trivial _ (.leaf h₁) (.leaf h₂) (.instant .leaf .leaf _)
  have fuse : p.score.cost A B f =
      p.score.cost (.leaf A.obj t c) (.leaf B.obj t d) f := by
    simpa [Price.cost] using hp.scored_base.via (ok t) a b
      (.instant ha .leaf (.refl _)) (.instant .leaf hb (.refl _))
  rw [fuse]
  have tr :
      p.score.val (.leaf A.obj (0+t) c) (.leaf B.obj (0+t) d)
        ((Format.triv (X := H × ℝ)).map fun z => (z.1, z.2+t)) 0 (fun _ : Unit => f) =
          p.score.size c d f := hp.score_translate (x := (ok 0).job) (ok 0) t
  rw [zero_add, Subsingleton.elim (Format.map ..) Format.triv] at tr
  exact tr

private lemma sum_le {ι : Type} [Finite ι] {F : Format (H × ℝ) L} {s}
    (f : ι → L → Mor A.obj B.obj) (w)
    (a : A.Good good) (b : B.Good good) (hs : F.LocalSum s) (hf : ∀ i j, Runs A B (f i j))
    (ha : A.On w) (hb : B.On w) (hw : F.On w) :
    p.score.val A B F s (fun j => ∑ᶠ i, f i j) ≤
      soft (p.width w) (fun i => p.score.val A B F s (f i)) := by
  obtain ⟨v, hv, hsub, he⟩ : ∃ v : Finset (H × ℝ), v.Nonempty ∧ w ⊆ v ∧ p.width w = p.width v := by
    rcases Finset.eq_empty_or_nonempty w with rfl|h
    · exact ⟨{(0, 0)}, Finset.singleton_nonempty _, Finset.empty_subset _,
        hp.width_empty.trans (hp.width_singleton _).symm⟩
    · exact ⟨w, h, le_rfl, rfl⟩
  let d : Pool H good A B :=
    { I := ι
      x := fun i => ⟨_, F, s, f i⟩
      w := v
      pos := hv
      source := a
      target := b
      left := fun i => hsub (ha i)
      right := fun i => hsub (hb i)
      onW := fun _ => hw.mono hsub
      ok := fun _ => ⟨a, b, hs, hf _⟩ }
  let r := fun u : Σ _ : ι, L => some u.2
  have eq : (fun j => ∑ᶠ i, f i j) = eraseSum r d.total.f := by
    classical
    let := Fintype.ofFinite L
    let := Fintype.ofFinite ι
    funext j
    change _ = eraseSum r (fun u => f u.1 u.2) j
    simp [eraseSum, r, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  rw [he, eq]
  refine (hp.scored_base.erase d.ok_total r (.total ?_) hs ?_).trans_eq (hp.direct d)
  · intro i j _ _ z h
    by_cases hz : z ∈ v
    · obtain ⟨_, _, _, rfl, rfl, e⟩ := h hz
      exact e
    · exact hw.mono hsub hz _ _
  · intro i _ k h
    cases h
    exact le_rfl

private lemma law : p.score.Law good where
  good_unit := hp.good_unit
  good_tensor := hp.good_tensor
  unit := hp.scored_base.unit
  zero := hp.scored_base.zero
  neg a := hp.score_neg (x := a.job) a
  tensor := hp.scored_base.tensor
  seq := hp.scored_base.seq
  rewire := hp.scored_base.rewire
  fuse_input := hp.scored_base.fuse_input
  fuse_output := hp.scored_base.fuse_output
  feedback a := hp.score_feedback (x := a.job) a
  erase a G t _ hr ht := hp.score_erase (x := a.job) (y := ⟨_, G, t, _⟩) a hr rfl ht
  shift a := hp.score_shift (x := a.job) a
  single z s f := hp.one_site z s f .one .one
    (fun i => nomatch i) (fun i => nomatch i)
    (fun _ => .instant (t := 0) (c := 0) (d := 0) .one .one _)
  instant s f a b ha hb := by
    have h := hp.one_site (0, _) s f a b
      (fun i => Finset.mem_singleton.mpr (Prod.ext rfl (ha i).1))
      (fun i => Finset.mem_singleton.mpr (Prod.ext rfl (hb i).1))
      (fun _ => .instant ha hb _)
    exact h.trans (iSup_congr fun _ => congrArg (· + _) (hp.instant_cost _ a b ha hb))
  size_id := hp.score_size_id
  width_nonneg := hp.width_nonneg
  width_empty := hp.width_empty
  width_singleton := hp.width_singleton
  diag := hp.score_diag
  direct w hw _ _ _ hF a b ha hb h := hp.direct
    { I := _
      x := fun i => (h i).job
      w := w
      pos := hw
      source := a
      target := b
      left := ha
      right := hb
      onW := hF
      ok := h }
  sum_le := hp.sum_le
  translate a := hp.score_translate (x := a.job) a

theorem score_proof : p.ScoreLaw good where
  law := hp.law
  unscored := hp.score_unscored
  sector := by
    intro A B S L _ φ F s f h c
    let x : Job H A B := ⟨_, F.map φ, s, f⟩
    have hx : x.Ok good := ⟨h.source, h.target, h.scores.map φ, h.runs⟩
    simp only [Tensor.nat_mul_price]
    exact hp.sector_any hx F h.scores (fun z => ⟨φ z, fun _ _ he => he z rfl⟩) c

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
