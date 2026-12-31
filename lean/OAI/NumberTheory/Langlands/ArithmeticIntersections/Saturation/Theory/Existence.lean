module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Slots
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Saturate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation.Theory.Absorb

/-!
# The abstract EC theorem

A saturated assignment is merely an assignment of tokens in some model,
with a very large (positive) diagram. We cut that model down exactly to
the range of the assignment, using restrictions and absorption. Then
the EC property follows by the same absorption argument.
-/

@[expose] public section

noncomputable section

open Set Function Cardinal Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation

namespace Theory

variable {T : Theory} {A B C : T.Model}

/-- EC at a scale, requiring supplied tokens to be returned *strictly*.
(The application to arithmetic categories asks only for fixing up to iso.) -/
def EC (A : T.Model) (s : Scale) : Prop :=
  ∀ (B : T.Model) (i : T.Tok A → T.Tok B), #(T.Tok B) ≤ s.val → Hom i →
    ∀ Z : Set (T.Tok A), #Z < s.val.ord.cof →
      ∃ f, Hom f ∧ ∀ z ∈ Z, f (i z) = z

namespace Saturated

open Scale

variable {s : Scale} {M : T.Model} {x : s.Var → T.Tok M}
variable (sat : Saturated x) (ls : LS T 𝔠) (ultra : Ultracones T)
include sat ls ultra

/-- Absorb and factor through a submodel containing the range. -/
private theorem lift (hB : #(T.Tok B) ≤ s.val)
    {e : T.Tok A → T.Tok M} (he : Emb e) (hs : range x ⊆ range e)
    {I : Type} (hI : #I < s.val.ord.cof)
    {a : I → T.Tok A} (ha : ∀ i, e (a i) ∈ range x)
    {b : I → T.Tok B} (sh : Shares b (e ∘ a)) :
    ∃ f, Hom f ∧ (∀ t, e (f t) ∈ range x) ∧ ∀ i, f (b i) = a i := by
  choose v hv using ha
  obtain ⟨r, hr⟩ := idx_bound hI (level ∘ v)
  have w : Within x (range fun i => (b i, (e ∘ a) i)) := by
    refine ⟨r, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, hr i, hv i⟩
  obtain ⟨g, hg, hrg, eq⟩ := sat.absorb ls ultra sh.compatible w hB
  obtain ⟨f, hf, hg'⟩ := he.factor hg (fun t => hs (hrg t))
  exact ⟨f, hf, fun t => (hg' t).symm ▸ hrg t, fun i =>
    he.inj ((hg' _).trans (eq _ _ (mem_range_self i)))⟩

/-- Cut to range. First pass to a small-enough model that absorption applies. -/
private theorem cut (big : LS T s.val) (rest : Restrictions T) :
    ∃ (E : T.Model) (e : T.Tok E → T.Tok M), Emb e ∧
      range e = range x ∧ #(T.Tok E) ≤ s.val := by
  obtain ⟨D, j, hj, hD, hs⟩ := big M (range x) (mk_range_le.trans s.mk_var_le)
  have ret : Returning (j ⁻¹' range x) := by
    intro Z hZ hc
    have sz : #Z < s.val.ord.cof :=
      (mk_le_aleph0_iff.mpr hc).trans_lt (aleph0_lt_continuum.trans s.high)
    obtain ⟨f, hf, hr, he⟩ := sat.lift ls ultra hD hj hs sz (fun z => hZ z.2)
      (hj.hom.shares (Subtype.val : Z → _))
    exact ⟨f, hf, hr, fun z hz => he ⟨z, hz⟩⟩
  obtain ⟨E, k, hk, eq⟩ := rest _ _ ret
  refine ⟨E, _, hj.comp hk, ?_, (mk_le_of_injective hk.inj).trans hD⟩
  rw [Set.range_comp, eq, image_preimage_eq_of_subset hs]

/-- Any embedded model with image the range has EC. -/
private theorem ec {E : T.Model} {e : T.Tok E → T.Tok M}
    (he : Emb e) (hr : range e = range x) : EC E s := by
  have hs := subset_of_eq hr.symm
  have hxe (t) : e t ∈ range x := hr ▸ mem_range_self t
  choose y hy using fun v => hs (mem_range_self v)
  -- No atoms are lost by cutting down
  have sh : Shares x y := by
    intro D f hD hf I _ d v p
    have h : Shares d (e ∘ y ∘ v) := by
      have : e ∘ y ∘ v = f ∘ d := funext fun i => (hy (v i)).trans (p i).symm
      rw [this]
      exact hf.shares _
    have hI : #I < s.val.ord.cof := lt_trans (mk_lt_aleph0_iff.mpr inferInstance)
      (aleph0_lt_continuum.trans s.high)
    obtain ⟨g, hg, -, eq⟩ := sat.lift ls ultra (hD.trans s.continuum_lt.le)
      he hs hI (fun _ => hxe _) h
    exact ⟨g, hg, eq⟩
  intro B i hB hi Z hZ
  -- Find all needed parameters in a bounded part
  choose v hv using fun z : Z => hxe z
  obtain ⟨r, br⟩ := idx_bound hZ (level ∘ v)
  -- Saturation (only using its effect on old variables)
  have back : Shares (i ∘ (Subtype.val : Z → _)) (e ∘ Subtype.val) := by
    obtain ⟨tag, h⟩ := sat _ (sh.trans (hi.shares y)) r (fun _ => Classical.ofNonempty)
    have hv' : y ∘ v = Subtype.val :=
      funext fun z => he.inj ((hy (v z)).trans (hv z))
    rw [← show x ∘ v = e ∘ Subtype.val from funext hv, ← hv']
    exact h.reindex (fun z => .inl ⟨v z, br z⟩)
  obtain ⟨g, hg, -, eq⟩ := sat.lift ls ultra hB he hs hZ (fun _ => hxe _) back
  exact ⟨g, hg, fun z hz => eq ⟨z, hz⟩⟩

end Saturated

/-- Existence of an EC extension. -/
theorem exists_ec (s : Scale) (sig : SmallSignature T) (ultra : Ultracones T)
    (ls : LS T 𝔠) (big : LS T s.val) (rest : Restrictions T)
    (hA : #(T.Tok A) ≤ s.val) :
    ∃ E, #(T.Tok E) ≤ s.val ∧ EC E s ∧ ∃ i : T.Tok A → T.Tok E, Hom i := by
  obtain ⟨M, x, sat, f, hf, hr⟩ := exists_saturated ls sig ultra hA
  obtain ⟨E, e, he, eq, hE⟩ := sat.cut ls ultra big rest
  obtain ⟨i, hi, -⟩ := he.factor hf (eq.symm ▸ hr)
  exact ⟨E, hE, sat.ec ls ultra he eq, i, hi⟩

end Theory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Saturation
