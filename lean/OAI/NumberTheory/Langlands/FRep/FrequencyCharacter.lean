module

public import OAI.NumberTheory.Langlands.TranslatesDefs
public import OAI.NumberTheory.Langlands.FRep.FactorsBase
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FiniteTranslates.TranslatesBasic

/-!
# Class functions on mixed representations

Given a class function with a finite-dimensional right-translate representation,
if the representation can be filtered with semisimple gradeds and *disjoint*
composition factors across grades, the function itself is a linear combination
of characters of the simple factors.

We extend the function to a trace on the group algebra. It kills elements acting by
zero on our representation, so we can peel it apart at disjoint cuts of the filtration.
This shows that the trace in fact kills any element annihilating all simple factors.
Then apply simultaneous density.
-/

namespace OAI.NumberTheory.Langlands.FRep

open scoped MonoidAlgebra

variable {k G : Type} [Field k] [Group G] {X Y Z : FRep k G}

public inductive Separated : FRep k G → Prop where
  | pure {X : FRep k G} : X.Semisimple → Separated X
  | cut {X Y Z : FRep k G} : X.SES Y Z → (∀ i ∈ X.factors, i ∉ Z.factors) →
      Separated X → Separated Z → Separated Y

local notation "act" => fun (X : FRep k G) => X.ρ.asAlgebraHom

private theorem kill_iso {a : k[G]} (e : X.Iso Y)
    (h : act X a = 0) : act Y a = 0 := by
  obtain ⟨e⟩ := e
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective y
  change act Y a (e.toIntertwiningMap x) = 0
  rw [← Hom.comm_alg, h, LinearMap.zero_apply, map_zero]

private theorem kill_mul (ses : X.SES Y Z) {a b : k[G]}
    (ha : act X a = 0) (hb : act Z b = 0) : act Y (a * b) = 0 := by
  obtain ⟨i, p, h⟩ := ses
  rw [map_mul]
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ := (h.exact (act Y b y)).mp (by rw [p.comm_alg, hb]; rfl)
  rw [Module.End.mul_apply, ← hx, ← i.comm_alg, ha, LinearMap.zero_apply, map_zero]
  rfl

private theorem kill_pow {a : k[G]} (ha : ∀ i ∈ X.factors, act i.out a = 0) :
    ∃ n : ℕ, act X (a ^ n) = 0 := by
  induction X using ses_induction with
  | zero X h =>
    have := X.dim_eq_zero_iff.mp h
    exact ⟨0, Subsingleton.elim ..⟩
  | step X Y Z s hx ih =>
    rw [s.factors] at ha
    obtain ⟨n, hz⟩ := ih (fun i hi => ha i (Multiset.mem_add.mpr (.inr hi)))
    refine ⟨n + 1, ?_⟩
    rw [pow_succ']
    apply kill_mul s _ hz
    apply kill_iso X.out_cl
    exact ha (X.irr hx) (by simp [hx.factors])

private theorem kill_ss {a : k[G]} (hx : X.Semisimple)
    (ha : ∀ i ∈ X.factors, act i.out a = 0) : act X a = 0 := by
  revert ha
  refine hx.induction (P := fun X => (∀ i ∈ X.factors, act i.out a = 0) → act X a = 0) ?_ ?_ ?_
  · intro X Y e ih hy
    rw [← e.factors] at hy
    exact kill_iso e (ih hy)
  · intro
    exact Subsingleton.elim ..
  · intro X Y hx _ ih ha
    rw [factors_prod] at ha
    have hy := ih (fun i hi => ha i (Multiset.mem_add.mpr (.inr hi)))
    have hxx : act X a = 0 := kill_iso X.out_cl (ha (X.irr hx) (by simp [hx.factors]))
    apply LinearMap.ext
    intro y
    apply Prod.ext
    · change (X.fst Y) _ = 0
      rw [(X.fst Y).comm_alg, hxx]
      rfl
    · change (X.snd Y) _ = 0
      rw [(X.snd Y).comm_alg, hy]
      rfl

variable [IsAlgClosed k]

private noncomputable def allAct (s : Finset (Irr k G)) :
    k[G] →ₐ[k] (∀ i : s, Module.End k i.val.out) :=
  AlgHom.pi (fun i => act i.val.out)

private theorem onto_allAct (s : Finset (Irr k G)) :
    Function.Surjective (allAct s) := by
  have hn : Pairwise fun i j : s => ¬i.val.out.Iso j.val.out := by
    intro i j hij he
    apply hij
    ext
    simpa only [Irr.cl_out] using he.cl
  intro p
  obtain ⟨a, ha⟩ := density_simple_algClosed _ (fun i => i.val.simple_out) hn p
  exact ⟨a, funext ha⟩

private theorem projector (h : ∀ i ∈ X.factors, i ∉ Y.factors) :
    ∃ a : k[G], act X a = 1 ∧ act Y a = 0 := by
  classical
  let s := (X.factors + Y.factors).toFinset
  obtain ⟨a, ha⟩ := onto_allAct s (fun i => if i.val ∈ X.factors then 1 else 0)
  have hx (i) (hi : i ∈ X.factors) : act i.out a = 1 := by
    simpa only [ite_eq_left hi] using! congrFun ha ⟨i, by simp [s, hi]⟩
  have hy (i) (hi : i ∈ Y.factors) : act i.out a = 0 := by
    simpa only [ite_eq_right (show i ∉ X.factors from fun h' => h i h' hi)] using!
      congrFun ha ⟨i, by simp [s, hi]⟩
  obtain ⟨m, hm⟩ := kill_pow hy
  have h' (i) (hi : i ∈ X.factors) : act i.out (1 - a ^ m) = 0 := by
    rw [map_sub, map_pow, map_one, hx i hi, one_pow, sub_self]
  obtain ⟨n, hn⟩ := kill_pow h'
  refine ⟨1 - (1 - a ^ m) ^ n, ?_, ?_⟩
  · rw [map_sub, map_one, hn, sub_zero]
  · rw [map_sub, map_pow, map_sub, hm, map_one, sub_zero, one_pow, sub_self]

private theorem through (hx : Separated X) {a : k[G]}
    (ha : ∀ i ∈ X.factors, act i.out a = 0)
    (T : k[G] →ₗ[k] k) (hT : ∀ b c, T (b * c) = T (c * b))
    (hker : ∀ b, act X b = 0 → T b = 0) :
    T a = 0 := by
  induction hx generalizing T with
  | pure hx => exact hker a (kill_ss hx ha)
  | @cut X Y Z ses hd _ _ ihx ihz =>
    rw [ses.factors] at ha
    obtain ⟨e, hex, hez⟩ := projector hd
    -- Left part L_s = T(s e) sees only the subobject; T-L sees only the quotient.
    let L : k[G] →ₗ[k] k := T.comp (LinearMap.mulRight k e)
    have hL b (hb : act X b = 0) : L b = 0 := hker _ (kill_mul ses hb hez)
    have ins b c : L (b * c) = T ((b * e) * (c * e)) := by
      have : L (b * c - b * e * c) = 0 := hL _ (by
        rw [map_sub, map_mul, map_mul, map_mul, hex, mul_one, sub_self])
      rw [map_sub, sub_eq_zero] at this
      rw [this, ← mul_assoc]
      rfl
    have htr b c : L (b * c) = L (c * b) := by rw [ins, ins, hT]
    have lx : L a = 0 := ihx (fun i hi => ha i (Multiset.mem_add.mpr (.inl hi))) L htr hL
    have rx : (T - L) a = 0 := by
      apply ihz (fun i hi => ha i (Multiset.mem_add.mpr (.inr hi))) (T - L)
      · intro b c
        rw [LinearMap.sub_apply, LinearMap.sub_apply, hT, htr]
      · intro b hb
        change T b - T (b * e) = 0
        rw [hT, ← map_sub]
        have h : act X (1 - e) = 0 := by rw [map_sub, map_one, hex, sub_self]
        simpa only [sub_mul, one_mul] using hker _ (kill_mul ses h hb)
    simpa [lx] using rx

omit [IsAlgClosed k] in
private theorem trace_unique {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : Module.End k V →ₗ[k] k) (ht : ∀ a b, T (a * b) = T (b * a)) :
    ∃ c, ∀ a, T a = c * LinearMap.trace k V a := by
  cases subsingleton_or_nontrivial V
  · exact ⟨0, fun a => by rw [show a = 0 from Subsingleton.elim ..]; simp⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hv
  let P := f.smulRight v
  refine ⟨T P, ?_⟩
  have aux (g : Module.Dual k V) (x : V) :
      T (g.smulRight x) = T P * LinearMap.trace k V (g.smulRight x) := by
    have h₁ : g.smulRight x = f.smulRight x * g.smulRight v := by
      ext; simp [hf]
    have h₂ : g.smulRight v * f.smulRight x = g x • P := by
      ext; simp [P, smul_smul, mul_comm]
    rw [LinearMap.trace_smulRight, h₁, ht, h₂, map_smul, smul_eq_mul, mul_comm]
  intro a
  let b := Module.finBasis k V
  have h : a = ∑ i, (b.coord i).smulRight (a (b i)) := by
    ext y
    simpa [-Module.Basis.sum_repr] using congrArg a (b.sum_repr y).symm
  rw [h, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  exact fun i _ => aux _ _

private theorem chars (hx : Separated X)
    (T : k[G] →ₗ[k] k) (hT : ∀ b c, T (b * c) = T (c * b))
    (hker : ∀ b, act X b = 0 → T b = 0) :
    ∃ (s : Finset (Irr k G)) (C : Irr k G → k), (∀ i ∈ s, i ∈ X.factors) ∧
      ∀ g, T (MonoidAlgebra.of k G g) = ∑ i ∈ s, C i * i.out.char g := by
  classical
  let s := X.factors.toFinset
  let A := allAct s
  -- Factor T by an arbitrary linear splitting of the dense-action map.
  obtain ⟨r, hr⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (onto_allAct s))
  let L := T.comp r
  have id (a) : L (A a) = T a := by
    apply sub_eq_zero.mp
    change T _ - _ = _
    rw [← map_sub]
    apply through hx _ _ hT hker
    have h : A (r (A a) - a) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hr (A a))
    exact fun i hi => congrFun h ⟨i, Multiset.mem_toFinset.mpr hi⟩
  have ht b c : L (b * c) = L (c * b) := by
    obtain ⟨x, rfl⟩ := onto_allAct s b
    obtain ⟨y, rfl⟩ := onto_allAct s c
    rw [← map_mul, ← map_mul, id, id, hT]
  have one (i : s) : ∃ c, ∀ a,
      L (Pi.single i a) = c * LinearMap.trace k _ a := by
    refine trace_unique (L.comp (LinearMap.single k (fun j : s => Module.End k j.val.out) i)) ?_
    intro a b
    change L (Pi.single i _) = L (Pi.single i _)
    rw [Pi.single_mul, Pi.single_mul, ht]
  choose c hc using one
  let C i := if h : i ∈ s then c ⟨i, h⟩ else 0
  refine ⟨s, C, fun i hi => Multiset.mem_toFinset.mp hi, fun g => ?_⟩
  rw [← id, ← Finset.univ_sum_single (A _), map_sum]
  rw [← s.sum_attach (fun i => C i * i.out.char g)]
  apply Finset.sum_congr (by simp)
  intro i _
  rw [hc, show C i = c i from dite_eq_left i.property]
  change _ * LinearMap.trace k _ (act i.val.out _) = _
  rw [Representation.asAlgebraHom_of]
  rfl

public theorem Separated.chars {f : G → k} {h : FiniteTranslates f}
    (hx : (translateRep h).Separated)
    (hc : ∀ x y, f (x * y) = f (y * x)) :
    ∃ (s : Finset (Irr k G)) (C : Irr k G → k),
      (∀ i ∈ s, i ∈ (translateRep h).factors ∧ C i ≠ 0) ∧
      ∀ g, f g = ∑ i ∈ s, C i * i.out.char g := by
  classical
  let T : k[G] →ₗ[k] k :=
    h.ev 1 ∘ₗ (act (translateRep h)).toLinearMap.flip h.vec
  have ht g : T (MonoidAlgebra.of k G g) = f g := by
    change h.ev 1 (act (translateRep h) _ h.vec) = _
    rw [Representation.asAlgebraHom_of, h.ev_one_ρ_vec]
  have hT b c : T (b * c) = T (c * b) := by
    induction b using MonoidAlgebra.induction_on with
    | add _ _ h₁ h₂ => rw [add_mul, mul_add, map_add, map_add, h₁, h₂]
    | smul _ _ h₁ => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h₁]
    | of g =>
      induction c using MonoidAlgebra.induction_on with
      | add _ _ h₁ h₂ => rw [add_mul, mul_add, map_add, map_add, h₁, h₂]
      | smul _ _ h₁ => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h₁]
      | of g' => rw [← map_mul, ← map_mul, ht, ht, hc]
  have hk b (hb : act (translateRep h) b = 0) : T b = 0 := by
    change h.ev 1 (act (translateRep h) _ h.vec) = _
    rw [hb, LinearMap.zero_apply, map_zero]
  obtain ⟨s, C, hs, hC⟩ := FRep.chars hx T hT hk
  refine ⟨s.filter (C · ≠ 0), C, ?_, fun g => ?_⟩
  · exact fun i hi => ⟨hs i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
  rw [← ht, hC]
  exact (Finset.sum_filter_of_ne (by aesop)).symm

end OAI.NumberTheory.Langlands.FRep
