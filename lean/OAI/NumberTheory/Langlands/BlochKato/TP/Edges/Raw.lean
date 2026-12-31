module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Actor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Bills

/-!
# Intrinsics
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

open Wall Code

variable [Division] [TorsionData] [TorsionLaws]
variable {R : Type} [CommRing R] [Algebra K0 R] (w : Wall R)

open scoped Matrix

-- As in ED.Diagonal.gamma_diag_reindex.
private theorem perm_test {a : D} {d c}
    (hc : c ∈ gamma (Width.diag a - sumWidth d)) (σ : I ≃ I) :
    (fun x => c (x ∘ σ)) ∈ gamma (Width.diag (a ∘ σ.symm) - sumWidth d) := by
  let T : Matrix I I P := Matrix.of fun i j => if i = σ.symm j then 1 else 0
  have hT (x) : T *ᵥ x = x ∘ σ := by
    funext i
    simp [Matrix.mulVec, dotProduct, T, Equiv.eq_symm_apply]
  have hw : (Width.diag a - sumWidth d).pull T =
      Width.diag (a ∘ σ.symm) - sumWidth d := by
    refine Width.ext fun i j => ?_
    simp [Width.pull_val, Matrix.mul_apply, T, Width.diag_val, Matrix.diagonal_apply, sumWidth]
    rw [Fintype.sum_eq_single (σ.symm i)]
    · simp
    · intro x hx; simp [hx]
  simpa only [hw, hT] using gamma_pull hc T

private abbrev σ : I ≃ I := Equiv.swap 0 1

private theorem actor_swap [Division.Laws] {a : D} {f} (hf : f ∈ gamma (Width.diag a)) :
    (swap w).actor a f = w.actor (a ∘ σ.symm) (fun p => f (p ∘ σ)) := by
  refine diag_ind hf ?_ ?_
  · intro x _ y _ z _
    have e : (fun p => sep x y z (p ∘ σ)) = sep y x z := by
      funext p
      exact mul_left_comm _ _ _
    rw [e, actor_sep, actor_sep]
    exact mul_left_comm _ _ _
  · intro _ _ h k
    rw [map_add,h,k,← map_add]
    rfl

private theorem swap_subset [Division.Laws] [Phases] [InfiniteLaws]
    (A : Set R) (l : Bill) : w.cut A l ⊆ (swap w).cut A l := by
  rintro u ⟨hu,h⟩
  refine ⟨hu, fun t ht => ?_⟩
  obtain ⟨v,hv,r⟩ := h t ht
  refine ⟨v,hv,fun a c hc => ?_⟩
  rw [actor_swap w (along_test ht hc), actor_swap w (along_test (theta_mem _) hc)]
  have e (s) : (fun p => (along s * c) (p ∘ σ)) =
      along s * (fun p => c (p ∘ σ)) := by
    funext p
    change s (p 1 + p 0 + p 2) * _ = _
    rw [add_comm (p 1)]
    rfl
  rw [e,e]
  exact r _ _ (perm_test hc σ)

theorem map_actor [Division.Laws] (p : R →+ R)
    (hp : ∀ x ∈ ({w.x,w.y,w.z} : Set (Mark R)), ∀ d f, f ∈ unary d →
      ∀ r, p (x.eval d f * r) = x.eval d f * p r)
    {a : D} {f} (hf : f ∈ gamma (Width.diag a)) (r : R) :
    p (w.actor a f * r) = w.actor a f * p r := by
  refine diag_ind hf ?_ ?_
  · intro _ hx _ hy _ hz
    simp only [actor_sep,mul_assoc]
    rw [hp _ (by simp) _ _ hx,hp _ (by simp) _ _ hy,hp _ (by simp) _ _ hz]
  · intro _ _ h k
    simp [add_mul,h,k]

private theorem rel_mul {d e s s' t t' u v u' v'}
    (hs : s ∈ unary d) (ht : t' ∈ unary e)
    (h : w.Rel d s t u v) (k : w.Rel e s' t' u' v') :
    w.Rel (d+e) (s*s') (t*t') (u*u') (v*v') := by
  intro a c hc
  have hc' : along t' * c ∈ gamma (Width.diag a - sumWidth d) := by
    convert gamma_mul (along_mem ht) hc using 2
    unfold sumWidth
    rw [add_smul]
    abel
  have hc'' : along s * c ∈ gamma (Width.diag a - sumWidth e) := by
    convert gamma_mul (along_mem hs) hc using 2
    unfold sumWidth
    rw [add_smul]
    abel
  have aln (s t) : along (s*t) * c = along s * (along t * c) :=
    mul_assoc (along s) (along t) c
  rw [aln,aln, ←mul_assoc, h _ _ hc', mul_left_comm (along s) (along t'),
    mul_right_comm, k _ _ hc'', mul_left_comm (along s),mul_right_comm, mul_assoc]

@[elab_as_elim]
private theorem prod_ind [Phases] [InfiniteLaws] {d e : ℚ} (hd : 0 ≤ d) (he : 0 ≤ e)
    {p : (P → K0) → Prop} {f} (hf : f ∈ unary (d+e))
    (prod : ∀ x ∈ unary d, ∀ y ∈ unary e, p (x * y))
    (add : ∀ a b, p a → p b → p (a + b)) : p f := by
  rcases hd.eq_or_lt with rfl|hd
  · rw [zero_add] at hf
    simpa using prod _ unary_one _ hf
  rcases he.eq_or_lt with rfl|he
  · rw [add_zero] at hf
    simpa using prod _ hf _ unary_one
  rw [unary_mul_span hd he] at hf
  suffices ∀ k : K0, p (k • f) by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_,hx,_,hy,rfl⟩ := h
    intro k
    rw [← smul_mul_assoc]
    exact prod _ (Submodule.smul_mem _ _ hx) _ hy
  | zero =>
    intro k
    simpa using prod _ (Submodule.zero_mem _) _ (Submodule.zero_mem _)
  | add => simp [smul_add, *]
  | smul => simp [←mul_smul, *]

theorem raw [Division.Laws] [Phases] [InfiniteLaws] : RawLaws w where
  mul A B C p l m u hu v hv := by
    refine ⟨p _ hu.1 _ hv.1, ?_⟩
    rw [theta_add,total_add,Nat.cast_add]
    intro _ ht
    refine prod_ind (by positivity) (by positivity) ht ?_ ?_
    · intro x hx y hy
      obtain ⟨_,ha,h⟩ := hu.2 x hx
      obtain ⟨_,hb,k⟩ := hv.2 y hy
      exact ⟨_,p _ ha _ hb,rel_mul w (theta_mem _) hy h k⟩
    · rintro x y ⟨_,hx,h⟩ ⟨_,hy,k⟩
      refine ⟨_,C.add_mem hx hy,fun a c hc => ?_⟩
      rw [show along (x+y) = along x + along y from rfl,add_mul,map_add,add_mul,
        h _ _ hc,k _ _ hc,mul_add]
  perm A l := Set.Subset.antisymm (swap_subset (swap w) A l) (swap_subset w A l)
  map p hp _ _ _ h l := by
    refine w.mapsTo_cut p ?_ theta_mem h l
    intro _ _ _ hs ht _ _ r a c hc
    rw [← map_actor w p hp (along_test ht hc),← map_actor w p hp (along_test hs hc),r a c hc]
