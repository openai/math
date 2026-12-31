module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Spinner
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Spool

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockSecant
import OAI.NumberTheory.Langlands.WireSys.ULSpec

/-! Read through all hierarchical placements. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open Pulse Filter Recording WireSys FundamentalCurve

variable {G J I : Type} {l : Filter G} {js : List J} {U : UFrame I} {s : I → J → G}

private lemma has_hier [DecidableEq J] [l.NeBot] (nd : js.Nodup) :
    ∃ (I : Type) (U : UFrame I) (s : I → J → G), Hier (fun _ => l) U.f s js := by
  induction js with
  | nil => exact ⟨_,⟨Ultrafilter.of l⟩,fun i _ => i, trivial⟩
  | cons j js ih =>
    obtain ⟨hj,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨I,U,s,hs⟩ := ih nd
    let V : UFrame G := ⟨Ultrafilter.of l⟩
    have h : (U.prod V).f ≤ U.f.curry l :=
      fun p hp => by
        change ∀ᶠ i in U.f, ∀ᶠ b in V.f, (i,b) ∈ p
        exact (eventually_curry_iff.mp hp).mono fun i hi => Ultrafilter.of_le _ hi
    exact ⟨_,_,_,(hs.fresh hj).lift (tendsto_id.mono_left h) (fun _ _ _ => rfl)⟩

private lemma apart {f : G → ℝ} (hf : Tendsto f l atTop)
    (hs : Hier (fun _ => l) U.f s js)
    {j k : J} (hj : j ∈ js) (hk : k ∈ js) (hne : j ≠ k) :
    Tendsto (fun i => |f (s i j) - f (s i k)|) U.f atTop := by
  induction js with
  | nil => simp at hj
  | cons a js ih =>
    have aux (k) (hk : k ∈ js) :
        Tendsto (fun i => |f (s i a) - f (s i k)|) U.f atTop := by
      refine tendsto_atTop.mpr fun t => ?_
      refine hs.1 (fun y b => t ≤ |f b - f (y k)|) (fun y => ?_) ?_
      · exact (tendsto_atTop.mp hf (t + f (y k))).mono fun _ h =>
          (le_sub_iff_add_le.mpr h).trans (le_abs_self _)
      · intro y y' h; rw [h k hk]
    rcases List.mem_cons.mp hj with rfl|hj' <;> rcases List.mem_cons.mp hk with rfl|hk
    · exact (hne rfl).elim
    · exact aux _ hk
    · simp_rw [abs_sub_comm (f (s _ j))]
      exact aux _ hj'
    · exact ih hs.2 hj' hk


variable {B : Base} {T : Tower B} {pos : G → T.Z}
    (hp : Tendsto (fun b => (pos b).1.toAdd) l atTop)
    (all : ∀ j, j ∈ js)
include hp all

private lemma escape (hs : Hier (fun _ => l) U.f s js) :
    T.Escapes (fun i => castAxis pos (s i)) U.f := by
  have abs (j) := tendsto_atTop_mono (fun _ => le_abs_self _)
    (hp.comp (hs.tendsto_coord _ (all j)))
  rintro (_|j) (_|k) h
  · exact (h rfl).elim
  · simpa [castAxis] using abs k
  · simpa [castAxis] using abs j
  · exact apart hp hs (all j) (all k) (fun e => h (congrArg some e))

variable [B.R.NeutralTensor] [T.ProductLaws]
    [RankQuotients.{0}] [T.SecantLaws] (L : T.Lock) [Finite J]

private def sampling (hs : Hier (fun _ => l) U.f s js)
    {Y} (Q : UL U (fun _ => L.unary) Y)
    (e : (L.prod (Option J)).Emb Y)
    (he : ∀ j {X} (z : L.unary.pred X),
      e (L.axis j z) = Q.cls fun i => L.shift (castAxis pos (s i) j) z) :
    Samplers l (L.shift ∘ pos) L.axis js :=
  ⟨⟨I,U,s,Y,Q,e, by
    intro X z; rw [he]
    exact congrArg _ (funext fun _ => L.unaryAct.act_one_app z),
    fun j => he (some j)⟩,hs⟩

theorem has_sampler [l.NeBot] (nd : js.Nodup) :
    Nonempty (Samplers l (L.shift ∘ pos) L.axis js) := by
  classical
  obtain ⟨I,U,s,hs⟩ := has_hier (l := l) nd
  obtain ⟨Y,⟨Q⟩⟩ := (bdd_const U L.unary).exists_ul
  obtain ⟨e,he,_⟩ := L.secant (escape hp all hs) Q
  exact ⟨sampling L hs Q e he⟩
variable {L} [L.CanFold]

theorem spool_of_forecast {X} {x : (J → G) → L.unary.Flag X}
    {a} (h : Forecast l (L.shift ∘ pos) L.axis js x a) :
    Spools l pos js x a := by
  intro I U s hs ε hε
  choose g hg using fun i => L.exists_places (castAxis pos (s i))
  obtain ⟨Y,⟨Q⟩⟩ := (bdd_const U L.unary).exists_ul
  obtain ⟨e,he,_⟩ := L.secant (escape hp all hs) Q
  have et : Q.liftSpec g = e.spec := by
    refine L.spec_ext _ _ fun j _ z => ?_
    rw [UL.liftSpec_sp, he]
    exact congrArg _ (funext fun i => hg i j z)
  have : Y.Complete := Q.complete_of_inputs
  have t := Q.tendsto_flag_dist
    (Q.rep_spec e g (fun z => by rw [← Emb.spec_sp, ← et]; rfl) a)
    (show Q.Rep (fun i => x (s i)) (e.flag a) from (h (sampling L hs Q e he)).1)
  rw [dist_self] at t
  filter_upwards [t.eventually (ge_mem_nhds hε)] with i hi using ⟨_,hg i,hi⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
