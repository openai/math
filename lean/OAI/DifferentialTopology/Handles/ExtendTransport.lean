module

public import OAI.DifferentialTopology.Handles.SeparatingTransport
public import OAI.DifferentialTopology.Handles.PathValues

namespace OAI

@[expose] public section

/-! Extension of path transport across a subset of small dimension. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X]
variable {U : Set X} {G : Type} [Group G] {H : (timeParameter → X) → G}

structure TransportExtensionDomain (U V : Set X) : Prop where
 subset : U ⊆ V
 endpointPaths : ∀ x ∈ V, ∃ p : timeParameter → X, ContinuousInto p V ∧ p 0 = x ∧ p 1 ∈ U
 pathReplacement :∀ p : timeParameter → X, ContinuousInto p V → p 0 ∈ U → p 1 ∈ U →
   ∃ d, ContinuousInto d U ∧ d 0 = p 0 ∧ d 1 = p 1 ∧ TransportEquivalent V d p

variable {V : Set X} {p : timeParameter → X}

def EndpointPaths (U V : Set X) (d : X → timeParameter → X) : Prop :=
   ∀ x ∈ V, ContinuousInto (d x) V ∧ d x 0 = x ∧ d x 1 ∈ U ∧ (x ∈ U → d x = fun _ => x)

structure ReplacementPath (U V : Set X) (d : X → timeParameter → X)
      (p q : timeParameter → X) : Prop where
  liesIn : ContinuousInto q U
  start : q 0 = d (p 0) 1
  finish : q 1 = d (p 1) 1
  transport_eq : ∀ {K : Type}[Group K] (F : (timeParameter → X) → K), IsPathTransport V F →
      F q = (F (d (p 0)))⁻¹ * F p * F (d (p 1))

lemma TransportExtensionDomain.exists_endpointPaths
    (t : TransportExtensionDomain U V) :∃ d, EndpointPaths U V d := by
 classical
 simp only[EndpointPaths]
 have u : ∀ x : X,∃ p : timeParameter → X,
    x ∈ V → ContinuousInto p V ∧ p 0 = x ∧ p 1 ∈ U ∧ (x ∈ U → p = fun _ => x) := by
  intro x
  by_cases a : x ∈ V
  · by_cases b : x ∈ U
    · exact ⟨fun _ => x, fun _ => ⟨.const a, rfl, b, fun _ => rfl⟩⟩
    obtain ⟨d, p, w, z⟩ := t.endpointPaths _ a
    exact ⟨d, fun _ => ⟨p, w, z, fun i => (b i).elim⟩⟩
  exact ⟨fun _ => x, fun i => (a i).elim⟩
 choose d h using u
 exact ⟨d, h⟩

variable {d : X → timeParameter → X}
lemma TransportExtensionDomain.exists_replacementPath (t : TransportExtensionDomain U V)
    (a : EndpointPaths U V d)
    (i : ContinuousInto p V) :∃ q, ReplacementPath U V d p q := by
 obtain ⟨l, j, e, _⟩ := a _ (i.mapsInto 0)
 obtain ⟨r, s, n, _⟩ := a _ (i.mapsInto 1)
 have w := l.precomp unitInterval.continuous_symm
 let x := p|>+d (p 1)
 have v := i.link r s.symm
 have y : (d (p 0) ∘ unitInterval.symm) 1 = x 0 := by simpa [x] using j
 have z := w.link v y
 obtain ⟨q, m, b, c, f⟩ := t.pathReplacement _ z (by simpa using! e) (by simpa using! n)
 refine ⟨q, m, by simpa using! b, by simpa using! c,?_⟩
 intro G _ H h
 rw [f H h, h.map_concat w v y, h.map_concat i r s.symm, h.map_reverse l, mul_assoc]

structure KillsAmbientTrivialLoops (U V : Set X) (H : (timeParameter → X) → G) : Prop where
 vanishes :∀ {p}, ContinuousInto p U → p 0 = p 1 → TrivialForAllTransports V p → H p = 1

variable {q : timeParameter → X}

lemma KillsAmbientTrivialLoops.eq_of_transportEquivalent (a : KillsAmbientTrivialLoops U V H)
    (h : IsPathTransport U H)
    (t : U ⊆ V) (i : ContinuousInto p U) (j : ContinuousInto q U) (l : p 0 = q 0) (r : p 1 = q 1)
    (m : TransportEquivalent V p q) : H p = H q := by
  have y := j.precomp unitInterval.continuous_symm
  have w := i.link y (by simpa using r)
  have e := a.vanishes w (by simpa using l) (fun K k => by
      rw[k.map_concat (i.mono t) (y.mono t) (by simpa using r), k.map_reverse (j.mono t), m K k, mul_inv_cancel])
  rwa [h.map_concat i y (by simpa using r), h.map_reverse j, mul_inv_eq_one] at e

variable {z : timeParameter → X}

lemma ReplacementPath.self (t : U ⊆ V) (a : EndpointPaths U V d)
   (i : ContinuousInto p U) : ReplacementPath U V d p p := by
 obtain ⟨_, _, _, l⟩ := a _ (t (i.mapsInto 0))
 obtain ⟨_, _, _, r⟩ := a _ (t (i.mapsInto 1))
 specialize l (i.mapsInto _)
 specialize r (i.mapsInto _)
 exact ⟨i, by rw[l], by rw [r], fun _ h => by
       rw [l, r, h.const _ (t (i.mapsInto 0)), h.const _ (t (i.mapsInto 1)), inv_one, one_mul, mul_one]⟩

lemma ReplacementPath.cons (t : KillsAmbientTrivialLoops U V H)
   (x : ContinuousInto p V)
   {b} (e : p = fun _ => b)
   (i : ReplacementPath U V d p q) :
   H q = 1 := by
   subst p
   exact t.vanishes i.liesIn (i.start.trans i.finish.symm) (fun F h => by
      rw [i.transport_eq F h, h.const b (x.mapsInto 0), mul_one, inv_mul_cancel])

lemma ReplacementPath.transport_eq_of_replacements (t : KillsAmbientTrivialLoops U V H)
    (h : IsPathTransport U H)
   (v : U ⊆ V)
   (i : ReplacementPath U V d p q) (j : ReplacementPath U V d p z) :
    H q = H z := t.eq_of_transportEquivalent h v i.liesIn j.liesIn (i.start.trans j.start.symm)
      (i.finish.trans j.finish.symm) (fun F b => (i.transport_eq F b).trans (j.transport_eq F b).symm)

lemma square_relation
  (t : KillsAmbientTrivialLoops U V H) (h : IsPathTransport U H) (v : U ⊆ V)
  {s : timeParameter×timeParameter → X} (i : ContinuousInto s V)
  {o m e f : timeParameter → X}
  (a : ReplacementPath U V d (fun t => s (t, 0)) o)
  (b : ReplacementPath U V d (fun t => s (1, t)) m)
  (c : ReplacementPath U V d (fun t => s (0, t)) e)
  (l : ReplacementPath U V d (fun t => s (t, 1)) f) :
   H o*H m = H e*H f := by
   have j : o 1 = m 0 := a.finish.trans b.start.symm
   have k : e 1 = f 0 := c.finish.trans l.start.symm
   rw[←h.map_concat a.liesIn b.liesIn j,←h.map_concat c.liesIn l.liesIn k]
   refine t.eq_of_transportEquivalent h v (a.liesIn.link b.liesIn j) (c.liesIn.link l.liesIn k)
      (by simpa using a.start.trans c.start.symm)
      (by simpa using b.finish.trans l.finish.symm) ?_
   intro K _ J w
   rw [w.map_concat (a.liesIn.mono v) (b.liesIn.mono v) j, w.map_concat (c.liesIn.mono v) (l.liesIn.mono v) k]
   rw [a.transport_eq J w, b.transport_eq J w, c.transport_eq J w, l.transport_eq J w]
   simp only [mul_assoc]
   rw[mul_inv_cancel_left, mul_inv_cancel_left]
   exact congrArg ((J (d (s (0, 0))))⁻¹ * ·) (by rw [←mul_assoc, w.squareLaw i, mul_assoc])

structure ExtendsTransport (U : Set X) (H J : (timeParameter → X) → G) : Prop where
 agreesOnPaths :∀ {p}, ContinuousInto p U → J p = H p

lemma TransportExtensionDomain.extend
 (t : TransportExtensionDomain U V) (h : IsPathTransport U H) (l : KillsAmbientTrivialLoops U V H) :
 ∃ J : (timeParameter → X) → G, IsPathTransport V J ∧ ExtendsTransport U H J := by
 classical
 obtain ⟨d, a⟩ := t.exists_endpointPaths
 have w :∀ p : timeParameter → X,∃ q, ContinuousInto p V → ReplacementPath U V d p q := by
    intro p; by_cases i : ContinuousInto p V
    · obtain ⟨q, m⟩ := t.exists_replacementPath a i
      exact ⟨q, fun _ => m⟩
    exact ⟨p, fun j => (i j).elim⟩
 choose x y using w
 refine ⟨H ∘ x, ⟨fun b c => show H (x _) = _ from (y _ (.const c)).cons l (.const c) rfl,?_⟩,
    ⟨fun i => (y _ (i.mono t.subset)).transport_eq_of_replacements l h t.subset (.self t.subset a i)⟩⟩
 intro s i
 refine square_relation l h t.subset i (y _ ?_) (y _ ?_) (y _ ?_) (y _ ?_)
 exact i.precomp (show Continuous (fun r => (r, 0)) by fun_prop)
 exact i.precomp (show Continuous (fun r => (1, r)) by fun_prop)
 exact i.precomp (show Continuous (fun r => (0, r)) by fun_prop)
 exact i.precomp (show Continuous (fun r => (r, 1)) by fun_prop)

end DifferentialTopology.Handles

end

end

end OAI
