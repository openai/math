module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.StatementsSACOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.BoundOps

/-! Bounds comparison and calculus on lists. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Ordinary

open Filter

def work (E : P2.Level) : FieldOfWork := ⟨E.toIntermediateField⟩

variable {I : Type} {s : I → Slot} {G : Bases s} {F K : FieldOfWork}
  {E : P2.Level} {L L' : ℕ → Type} {p : Pole} {u : Ultrafilter ℕ}
  {a : Lists G L}

lemma BoundedAt.field (h : BoundedAt u F G p a)
    (hm : ∀ᶠ n in u.toFilter, ∀ i m, a n i m ∈ K.K) :
    BoundedAt u K G p a := ⟨hm,h.2⟩

lemma BoundedAt.extend (h : BoundedAt u F G p a) (hK : F.K ≤ K.K) :
    BoundedAt u K G p a :=
  h.field (h.1.mono fun _ hm i m => hK (hm i m))

lemma BoundedAt.reindex (h : BoundedAt u F G p a) (r : ∀ n, L' n → L n) :
    BoundedAt u F G p (fun n i => a n (r n i)) := by
  obtain ⟨h,⟨s,hs⟩,hp⟩ := h
  exact ⟨h.mono fun _ h _ => h _, ⟨s,hs.mono fun _ h _ => h _⟩,
    fun v ε he => (hp v ε he).mono fun _ h _ => h _⟩

/-- Galois transform preserving a profile defined over K. -/
lemma BoundedAt.galois (h : BoundedAt u (work E) G p a)
    (hp : Over p K) (σ : Gal(Qbar/ℚ)) (hσ : ∀ x ∈ K.K, σ x = x) :

    BoundedAt u (work E) G p (fun n i m => σ (a n i m)) := by
  let τ := σ.toAlgHom.toRingHom
  let pre (v : Place Qbar) : Place Qbar := ⟨v.val.comp τ.injective, by
    change Arch (fun a => v.val (τ a)) ∨ ∃ p, Padic p (fun a => v.val (τ a))
    simp_rw [map_ratCast]
    exact v.prop⟩
  have he (v : Place Qbar) := hp (pre v) v (fun x => congrArg v.val (hσ x x.prop))
  have hb (v : Place Qbar) : base (pre v) = base v :=
    funext (fun _ => congrArg v.val (map_ratCast τ _))
  obtain ⟨hm,⟨s,hs⟩,hp⟩ := h
  refine ⟨hm.mono ?_, ⟨s,hs.mono fun _ h i m v hv =>
    h i m (pre v) ((hb v).symm ▸ hv)⟩, fun v ε hε => ?_⟩
  · intro n h i m
    let x : E := ⟨_,h i m⟩
    change σ x ∈ E.toIntermediateField
    rw [← P2.Level.coe_res]
    exact (E.res σ x).prop
  rw [← he v]
  exact hp (pre v) ε hε


open P2.Count

lemma bounded_iff (u : P2.Factorial) (d c) :
    BoundedAt u.u (work E) G p a ↔ BB (u.scale d c) E (poles p) a := by
  classical
  let f (v : BSD.Place ℚ) : ℚ → ℝ := v.abs
  have hf : Function.Injective f := fun _ _ e => BSD.Place.ext_abs (congrFun e)
  constructor
  · rintro ⟨hm,⟨s,hs⟩,hp⟩
    refine ⟨hm.mono fun _ h ⟨i,m⟩ => h i m, fun v ε he =>
      (hp (absolute v) ε he).mono fun _ h ⟨i,m⟩ => h i m, ?_⟩
    refine ⟨s.preimage f hf.injOn, hs.mono fun _ h ⟨i,m⟩ v hv =>
      h i m (absolute v) ?_⟩
    rw [base_absolute]
    rwa [Finset.mem_preimage] at hv
  · rintro ⟨hm,hp,⟨s,hs⟩⟩
    refine ⟨hm.mono fun _ h i m => h (i,m), ⟨s.image f, hs.mono ?_⟩, ?_⟩
    · intro n h i m v hv
      obtain ⟨v,rfl⟩ := absolute.surjective v
      rw [base_absolute] at hv
      exact h (i,m) v (mt (Finset.mem_image_of_mem f) hv)
    · intro v ε he
      obtain ⟨v,rfl⟩ := absolute.surjective v
      exact (hp v ε he).mono fun _ h i m => h (i,m)


open P2.Pole in
lemma bound_finite (σ : Scale) {s : Set Qbar} (hs : s.Finite)
    {x : ∀ n, L n → Qbar} (mem : ∀ n i, x n i ∈ E.toIntermediateField)
    (h : ∀ n i, x n i ∈ s) : Bound σ E 0 x where
  mem := .of_forall mem
  point v ε he := by
    obtain ⟨c,hc⟩ := (hs.image v.abs).bddAbove
    rw [zero_apply,zero_add]
    exact (σ.le_rad he c).mono fun n hc' i => (hc ⟨_,h n i,rfl⟩).trans hc'
  outside := by
    have hs' := hs.biUnion (fun a _ => (growth a).finite_baseSupport)
    refine ⟨hs'.toFinset, Eventually.of_forall fun n i v hv => (Fits.self _ v).trans ?_⟩
    rw [hs'.mem_toFinset] at hv
    have : growth (x n i) (.inl v) = 0 := of_not_not
      fun hn => hv (Set.mem_biUnion (h n i) (mem_baseSupport hn))
    rw [this,Real.exp_zero]


lemma bounded_combine {u : P2.Factorial} {ι : Type} [Fintype ι]
    (b : ι → E) {a : ι → Lists G L}
    (h : ∀ i, BoundedAt u.u (work E) G p (a i)) :
    BoundedAt u.u (work E) G p (fun n j m => ∑ i, b i * a i n j m) := by
  classical
  simp only [bounded_iff u 0 0] at *
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp; exact BB.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine BB.add (x := fun n j m => (b i : Qbar) * a i n j m) ?_ ih
    rw [← zero_add (poles p)]
    refine Bound.mul (x := fun _ _ => (b i : Qbar)) ?_ (h i)
    exact bound_finite _ (Set.finite_singleton (b i : Qbar))
      (fun _ _ => (b i).prop) (fun _ _ => rfl)

lemma BoundedAt.matrix {u : P2.Factorial} {d c}
    [∀ n, Fintype (Frame s G n)] {H : Bases s}
    (ha : BoundedAt u.u (work E) G p a)
    (M : ∀ n, Matrix (Frame s H n) (Frame s G n) Qbar)
    {S : Set Qbar} (hs : S.Finite) (mem : ∀ n i j, M n i j ∈ E.toIntermediateField)
    (h : ∀ n i j, M n i j ∈ S)
    (slow : Slow (u.scale d c) (fun n => Nat.card (Frame s G n))) :
    BoundedAt u.u (work E) H p (fun n i => (M n).mulVec (a n i)) := by
  rw [bounded_iff u d c] at ha ⊢
  rw [← zero_add (poles p)]
  simp only [Nat.card_eq_fintype_card] at slow
  refine MatBound.act (x := M) ?_ ha slow
  exact bound_finite _ hs (fun n _ => mem n ..) (fun n _ => h n ..)

end Ordinary
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
