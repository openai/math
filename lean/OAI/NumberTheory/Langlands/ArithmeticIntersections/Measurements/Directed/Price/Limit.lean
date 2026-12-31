module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BookLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
import OAI.NumberTheory.Langlands.Tensor.SoftContinuity

/-!
# Pass to a limit of prices on a fixed category

For use in extending to all admissible flags.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Filter
open scoped Ac Topology NNReal
open Tensor (Format)

namespace Price

variable {C : Ac.{0}} [Tensor C] {N : Type} {good : C → Prop}

/-- Pointwise convergence (fixed width). -/
structure Settles (good : C → Prop) (p : ℕ → Price C (RayStar N)) (l : Filter ℕ)
    (q : Price C (RayStar N)) : Prop where
  width : ∀ n, (p n).width = q.width
  val : ∀ {A B : Ports C} {L : Type} [Finite L] {F : Format (Book N) L} {s f},
    Allowed good A B F s f →
    Tendsto (fun n => (p n).val A B F s f) l (𝓝 (q.val A B F s f))

variable {p : ℕ → Price C (RayStar N)} {q : Price C (RayStar N)} {l : Filter ℕ}

namespace Settles
variable (h : Settles good p l q)

theorem cost (h : Settles good p l q) {A B : Ports C} (a : A.Good good)
    (b : B.Good good) {f} (hf : Runs A B f) :
    Tendsto (fun n => (p n).cost A B f) l (𝓝 (q.cost A B f)) :=
  h.val (.trivial _ a b hf)

theorem scalar (h : Settles good p l q) (f) :
    Tendsto (fun n => (p n).scalar f) l (𝓝 (q.scalar f)) :=
  h.cost .one .one (.forward fun i => nomatch i)

theorem size (h : Settles good p l q) {X Y : C} (a : good X) (b : good Y)
    (c d : ℝ≥0) (f : Mor X Y) :
    Tendsto (fun n => (p n).size c d f) l (𝓝 (q.size c d f)) :=
  h.cost (.leaf a) (.leaf b) (.instant .leaf .leaf _)

private theorem sup {I : Type} [Finite I] {f : I → WithBot ℝ} {g : ℕ → I → WithBot ℝ}
    (h : ∀ i, Tendsto (fun n => g n i) l (𝓝 (f i))) :
    Tendsto (fun n => ⨆ i, g n i) l (𝓝 (⨆ i, f i)) := by
  simp_rw [← Tensor.soft_nonpos (le_refl 0)]
  exact Tensor.tendsto_soft tendsto_const_nhds h

variable [l.NeBot]

private theorem unq {x y : WithBot ℝ} {f g : ℕ → WithBot ℝ}
    (a : Tendsto f l (𝓝 x)) (b : Tendsto g l (𝓝 y)) (e : ∀ n, f n = g n) :
    x = y := tendsto_nhds_unique (a.congr' (Eventually.of_forall e)) b

include h in
theorem law (hp : ∀ n, (p n).Law good) : q.Law good where
  good_unit := (hp 0).good_unit
  good_tensor := (hp 0).good_tensor
  unit := unq (h.scalar _) tendsto_const_nhds fun n => (hp n).unit
  zero a b s := unq (h.val (.zero a b s)) tendsto_const_nhds fun n => (hp n).zero a b s
  neg k := unq (h.val ⟨k.source,k.target,k.scores, fun i => (k.runs i).neg⟩) (h.val k)
    fun n => (hp n).neg k
  tensor a b := unq (h.val (a.tensor b)) ((h.val a).add (h.val b))
    fun n => (hp n).tensor a b
  seq a b := le_of_tendsto_of_tendsto' (h.val (a.seq b)) ((h.val a).add (h.val b))
    fun n => (hp n).seq a b
  rewire k a b := unq (h.val (k.rewire a b)) (h.val k) fun n => (hp n).rewire k a b
  fuse_input {A X B _ _ _ _ _ t c} k a := by
    have leader := (Runs.id A).tensor (Runs.instant (c := c) .leaf a (aid X.obj))
    rw [tMap_aid] at leader
    refine unq (h.val ?_) (h.val k) fun n => (hp n).fuse_input k a
    exact ⟨k.source.left.pair (.leaf ((hp 0).good_obj k.source.right)), k.target, k.scores,
      fun i => by simpa using leader.seq (k.runs i)⟩
  fuse_output {A B X _ _ _ _ _ t c} k a := by
    have sink := (Runs.id B).tensor (Runs.instant (d := c) a .leaf (aid X.obj))
    rw [tMap_aid] at sink
    refine unq (h.val ?_) (h.val k) fun n => (hp n).fuse_output k a
    exact ⟨k.source, k.target.left.pair (.leaf ((hp 0).good_obj k.target.right)), k.scores,
      fun i => by simpa using (k.runs i).seq sink⟩
  feedback k a b := le_of_tendsto_of_tendsto'
    (h.val ⟨k.source.left,k.target.left,k.scores,a⟩) (h.val k) fun n => (hp n).feedback k a b
  erase k _ _ r e s c m := le_of_tendsto_of_tendsto'
    (h.val ⟨k.source,k.target,s,Runs.eraseSum k.runs r⟩) ((h.val k).add tendsto_const_nhds)
    fun n => (hp n).erase k r e s c m
  shift k c := unq (h.val ⟨k.source,k.target,k.scores.add (.const c),k.runs⟩)
    ((h.val k).add tendsto_const_nhds) fun n => (hp n).shift k c
  single x s f := by
    refine unq (h.val ⟨.one,.one,.single .., fun _ => .forward fun i => nomatch i⟩)
      ?_ fun n => (hp n).single x s f
    exact sup fun _ => (h.scalar _).add tendsto_const_nhds
  instant s f a b c d := by
    refine unq (h.val ⟨a,b,.single ..,fun _ => .instant c d _⟩)
      ?_ fun n => (hp n).instant s f a b c d
    exact sup fun _ => (h.size ((hp 0).good_obj a) ((hp 0).good_obj b) _ _ _).add tendsto_const_nhds
  size_id a c := le_of_tendsto_of_tendsto' (h.size a a _ _ _) tendsto_const_nhds fun n =>
    (hp n).size_id a c
  width_nonneg w := by rw [← h.width 0]; exact (hp 0).width_nonneg w
  width_empty := by rw [← h.width 0]; exact (hp 0).width_empty
  width_singleton x := by rw [← h.width 0]; exact (hp 0).width_singleton x
  diag w hw := by
    refine unq (h.val ⟨.one,.one,.const _,fun _ => .id _⟩) tendsto_const_nhds fun n => ?_
    rw [← h.width n]; exact (hp n).diag w hw
  direct w hw _ _ _ k a b c d u := by
    refine unq (h.val ⟨a,b,.direct w hw k fun i => (u i).scores, fun z => (u z.1).runs _⟩)
      (Tensor.tendsto_soft tendsto_const_nhds fun i => h.val (u i)) fun n => ?_
    rw [← h.width n]
    exact (hp n).direct w hw k a b c d u
  sum_le f w a b s k c d u := by
    refine le_of_tendsto_of_tendsto'
      (h.val ⟨a,b,s,fun i => Runs.finsum fun j => k j i⟩)
      (Tensor.tendsto_soft tendsto_const_nhds fun j => h.val ⟨a,b,s,k j⟩)
      fun n => ?_
    rw [← h.width n]
    exact (hp n).sum_le f w a b s k c d u
  translate k t :=
    unq (h.val ⟨k.source,k.target,k.scores.map _,fun i =>
      (k.runs i).mapTime (fun _ _ e => add_le_add_left e _)⟩) (h.val k) fun n => (hp n).translate k t

include h in
theorem bookLaw (hp : ∀ n, (p n).BookLaw good) : q.BookLaw good where
  toLaw := law h fun n => (hp n).toLaw
  width_apt a s := by rw [← h.width 0]; exact (hp 0).width_apt a s
  width_pair x y := by rw [← h.width 0]; exact (hp 0).width_pair x y
  joint {A B} a b S L ι _ _ F g f w x z hw ht he hs hr hz := by
    have tend (y : Config A.pos B.pos S L) (sy : F.LocalSum y.score) (ry : y.Runs A B f) :
        Tendsto (fun n => (p n).placed A B F g f y) l (𝓝 (q.placed A B F g f y)) :=
      h.val ⟨a,b,sy.map _,ry⟩
    let := Fintype.ofFinite ι
    have sz : F.LocalSum z.score := by
      have eq : z.score = fun j => ∑ i, w i * (x i).score j := by
        rw [he,finsum_eq_sum_of_fintype]
        funext j
        simp [Config.score,Prod.snd_sum,Finset.sum_apply]
      rw [eq]
      exact .sum (fun i _ => (hs i).mul _)
    refine le_of_tendsto_of_tendsto' (tend z sz hz) ?_ fun n =>
      (hp n).joint a b F g f w x z hw ht he hs hr hz
    simp_rw [finsum_eq_sum_of_fintype]
    exact tendsto_finsetSum _ fun i _ =>
      ((Tensor.continuous_const_mul_price (hw i)).tendsto _).comp (tend (x i) (hs i) (hr i))

end Settles

theorem exists_settles (good : C → Prop) (p : ℕ → Price C (RayStar N)) (u : Ultrafilter ℕ)
    (hw : ∀ n, (p n).width = (p 0).width)
    (h : ∀ {A B : Ports C} {L : Type} [Finite L] {F : Format (Book N) L} {s f},
      Allowed good A B F s f →
      ∃ b : WithBot ℝ, ∀ᶠ n in (u : Filter ℕ), (p n).val A B F s f ≤ b) :
    ∃ q, Settles good p u q := by
  let q : Price C (RayStar N) :=
    { width := (p 0).width
      val := fun A B _ _ F s f => (u : Filter ℕ).limUnder fun n => (p n).val A B F s f }
  refine ⟨q,hw,?_⟩
  intro A B L _ F s f hf
  obtain ⟨b,hb⟩ := h hf
  let v := u.map (fun n => (p n).val A B F s f)
  have ev : Set.Icc ⊥ b ∈ (v : Filter (WithBot ℝ)) := hb.mono fun _ he => ⟨bot_le,he⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds v (le_principal_iff.mpr ev)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

end Price

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
