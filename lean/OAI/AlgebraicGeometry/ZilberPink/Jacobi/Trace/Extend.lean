module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.AlgebraicFrame
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs
import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace.Graph

/-!
# Open extension of a geometric representation

The geometric group N is normal in a compact group A. We are given a
continuous representation r of N into D, over an embedded field.
Suppose the Zariski closure P is connected reductive with trivial
center. Moreover for each a in A, the twist by conjugation by a
is conjugate in GL.

Then r extends continuously into D to an open subgroup of A.

Indeed any such conjugator normalizes P. On identity component of
the normalizer, by `mul_fixedCentralizer` in OAI.NumberTheory.Transcendence the
conjugation is already given by an element of P, then automatically
of D (by field descent). Thus after finite-index restriction the
conjugation comes from a unique element of D. Conclude by Baire
that this gives the desired extension.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace

open OAI.NumberTheory.Transcendence Groups Matrix Filter _root_.Topology Set

variable {n : Type} [Fintype n] [DecidableEq n] {P : Subgroup (GL n ℂ)}
variable {D : Type} [Group D] [TopologicalSpace D]
variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
variable {N : Subgroup A} [N.Normal]

/-- Properties used of a field form D of P. `sat` captures
descent for intertwining conjugators. -/
public structure Adelic (j : D →* P) : Prop where
  inj : Function.Injective j
  pair {Z : Set (GL n ℂ × GL n ℂ)} : ZClosed Z →
    IsClosed {t : D × D | ((j t.1).val, (j t.2).val) ∈ Z}
  sat (p : P) (S : Set P) : (P : Set _) ⊆ zClosure (Subtype.val '' S) →
    (∀ x ∈ S, x ∈ range j ∧ p * x * p⁻¹ ∈ range j) → p ∈ range j

variable {j : D →* P}

section
variable {X : Type} [Group X]

omit [TopologicalSpace A] [IsTopologicalGroup A] in
@[expose] public def conjugators (r : N →* X) : Subgroup (A × X) where
  carrier := {w | ∀ x, SemiconjBy w.2 (r x) (r (MulAut.conjNormal w.1 x))}
  one_mem' := by
    intro x
    simp [SemiconjBy]
  mul_mem' := by
    intro a b ha hb x
    rw [Prod.fst_mul, map_mul, MulAut.mul_apply]
    exact (ha _).mul_left (hb _)
  inv_mem' := by
    intro a ha x
    rw [Prod.fst_inv, map_inv]
    exact SemiconjBy.inv_symm_left (by simpa using ha ((MulAut.conjNormal a.1)⁻¹ x))

lemma closed_conjugators [TopologicalSpace X] [T2Space X] [ContinuousMul X]
    (r : N →* X) (hr : Continuous r) :
    IsClosed (conjugators r : Set (A × X)) := by
  unfold conjugators
  change IsClosed {w : A × X | ∀ x, w.2 * r x = r (MulAut.conjNormal w.1 x) * w.2}
  rw [ofPred_forall]
  refine isClosed_iInter fun x => isClosed_eq (by fun_prop) ?_
  apply Continuous.mul _ continuous_snd
  apply hr.comp
  apply continuous_induced_rng.mpr
  change Continuous (fun w : A × X => w.1 * x.val * w.1⁻¹)
  fun_prop

end

abbrev normalizer (P : Subgroup (GL n ℂ)) := Subgroup.normalizer (P : Set (GL n ℂ))

omit [TopologicalSpace A] [IsTopologicalGroup A] in
lemma conj_normalizer (closed : ZClosed (P : Set (GL n ℂ))) (r : N →* P)
    (zd : (P : Set _) ⊆ zClosure (range (P.subtype.comp r)))
    {a u} (h : (a,u) ∈ conjugators (P.subtype.comp r)) :
    u ∈ normalizer P := by
  have sub {a u} (h : (a,u) ∈ conjugators (P.subtype.comp r)) :
      (P : Set _) ⊆ (MulAut.conj u) ⁻¹' (P : Set _) := by
    refine zd.trans (zClosure_minimal ?_ (closed.preimage (regular_mulAut_conj u)))
    rintro _ ⟨x,rfl⟩
    change u * _ * u⁻¹ ∈ P
    have e : u * _ = _ := h x
    rw [e,mul_inv_cancel_right]
    exact (r _).property
  refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨fun hx => sub h hx, fun hx => ?_⟩
  have g := sub (a := a⁻¹) (u := u⁻¹) ((conjugators _).inv_mem h) hx
  change u⁻¹ * (u*x*u⁻¹) * u⁻¹⁻¹ ∈ P at g
  simpa [mul_assoc] using g

omit [TopologicalSpace A] [IsTopologicalGroup A] in
lemma lift_comp (closed : ZClosed (P : Set (GL n ℂ))) (red : Reductive P)
    (d : Adelic j) (r : N →* D)
    (zd : (P : Set _) ⊆ zClosure (range (P.subtype.comp (j.comp r))))
    {a u} (h : (a,u) ∈ conjugators (P.subtype.comp (j.comp r)))
    (comp : u ∈ zIdentityComponent (normalizer P)) :
    ∃ g, (a,g) ∈ conjugators r := by
  obtain ⟨s,hs,t,ht,rfl⟩ := mul_fixedCentralizer closed.normalizer.zIdentityComponent
    (zConnected_zIdentityComponent _) red
    (Subgroup.le_normalizer.trans (le_normalizer_zIdentityComponent _)) comp
  have comm := Subgroup.mem_centralizer_iff.mp (zIdentityComponent_le _ hs).2
  have mt : t ∈ P := Subgroup.le_normalizer_iff_commutator_le_left.mp
    (zIdentityComponent_le (normalizer P)) ht
  let p : P := ⟨t,mt⟩
  have eq (x : N) : p * j (r x) = j (r (MulAut.conjNormal a x)) * p := by
    apply Subtype.ext
    change t * _ = _ * t
    apply mul_left_cancel (a := s)
    rw [← mul_assoc, ← mul_assoc, ← comm _ (j _).property, mul_assoc _ s]
    exact h x
  have ran : p ∈ range j := by
    apply d.sat p (range (j.comp r))
    · rw [← range_comp]
      exact zd
    · rintro _ ⟨x,rfl⟩
      refine ⟨⟨_,rfl⟩, ?_⟩
      rw [MonoidHom.comp_apply, eq, mul_inv_cancel_right]
      exact mem_range_self _
  obtain ⟨g,hg⟩ := ran
  refine ⟨g,fun x => d.inj ?_⟩
  rw [map_mul,map_mul]
  change j g * _ = _ * j g
  rw [hg]
  exact eq x

variable [T2Space D] [IsTopologicalGroup D] [SigmaCompactSpace D]
  [CompactSpace A] [T2Space A]

lemma extend_core (closed : ZClosed (P : Set (GL n ℂ))) (red : Reductive P)
    (center : Subgroup.center P = ⊥) (d : Adelic j)
    (r : N →* D) (hr : Continuous r)
    (zd : (P : Set _) ⊆ zClosure (range (P.subtype.comp (j.comp r))))
    (conj : ∀ a, ∃ u, (a,u) ∈ conjugators (P.subtype.comp (j.comp r))) :
    ∃ U : Subgroup A, IsOpen (U : Set A) ∧
      ∃ f : U →* D, Continuous f ∧ ∀ x : N, ∃ h : x.val ∈ U, f ⟨_,h⟩ = r x := by
  have uniq (g) (hg : (1,g) ∈ conjugators r) : g = 1 := by
    suffices j g ∈ Subgroup.center P by
      rw [center] at this
      apply d.inj
      rw [map_one]; exact this
    refine Subgroup.mem_center_iff.mpr fun p => Subtype.ext ?_
    have z : ZClosed {x | x * (j g).val = (j g).val * x} :=
      (regular_id.mul regular_const).zClosed_eq (regular_const.mul regular_id)
    refine zClosure_minimal ?_ z (zd p.property)
    rintro _ ⟨x,rfl⟩
    have hx : g * r x = r x * g := by simpa [SemiconjBy] using hg x
    exact congrArg Subtype.val (show j (r x) * j g = j g * j (r x) from by
      rw [← map_mul, ← map_mul, hx])
  choose u hu using conj
  let L := normalizer P
  let L0 := (zIdentityComponent L).subgroupOf L
  have : L0.FiniteIndex := (zOpen_zIdentityComponent L).finiteIndex
  let l (a : A) : L := ⟨_,conj_normalizer closed (j.comp r) zd (hu a)⟩
  let label (a) : L ⧸ L0 := QuotientGroup.mk (l a)
  have lift (a b) (eq : label a = label b) : ∃ g, (a⁻¹*b,g) ∈ conjugators r := by
    apply lift_comp closed red d r zd (u := (u a)⁻¹ * u b)
    · change (a,u a)⁻¹ * (b,u b) ∈ conjugators (P.subtype.comp (j.comp r))
      exact mul_mem (inv_mem (hu a)) (hu b)
    · change (l a)⁻¹ * (l b) ∈ L0
      exact QuotientGroup.eq.mp eq
  obtain ⟨U,hU,f,hf,e⟩ := graph_open _ (closed_conjugators r hr) uniq label lift
  refine ⟨_,hU,f,hf, fun x => e _ _ ?_⟩
  intro y
  change r x * r y = r (x*y*x⁻¹) * r x
  simp

variable {Γ : Type} [Group Γ]

/-- Given a geometrically defined representation, and conjugacy of
all its restrictions to Γ twisted by A (conditional even on their
centralizers being trivial), extend to an open subgroup. The hypothesis
`twists` asks for the conclusion of the frame criterion for each twist.
-/
public theorem open_extension (closed : ZClosed (P : Set (GL n ℂ))) (red : Reductive P)
    (conn : ZConnected (P : Set (GL n ℂ))) (center : Subgroup.center P = ⊥)
    (d : Adelic j)
    (r : N →* D) (hr : Continuous r)
    (loop : Γ →* N) (dense : DenseRange loop)
    (ref0 : Γ →* P) (agree : ∀ g, j (r (loop g)) = ref0 g)
    (zd : (P : Set _) ⊆ zClosure (range (P.subtype.comp ref0)))
    (twists : ∀ (a : A) (ρ : Γ →* P), (∀ g, ρ g = j (r (MulAut.conjNormal a (loop g)))) →
      Full ρ → ∃ u : GL n ℂ, ∀ g : Γ, (ρ g).val = u * (ref0 g).val * u⁻¹) :
    ∃ U : Subgroup A, IsOpen (U : Set A) ∧
      ∃ f : U →* D, Continuous f ∧ ∀ x : N, ∃ h : x.val ∈ U, f ⟨_,h⟩ = r x := by
  let w := P.subtype.comp (j.comp r)
  have denseW : (P : Set _) ⊆ zClosure (range w) := by
    refine zd.trans (zClosure_mono ?_)
    rintro _ ⟨g,rfl⟩
    exact ⟨_,congrArg Subtype.val (agree g)⟩
  refine extend_core closed red center d r hr denseW ?_
  intro a
  let c : N ≃* N := MulAut.conjNormal a
  have cc : Continuous c := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : N => a * x.val * a⁻¹)
    fun_prop
  let ρ := (j.comp r).comp (c.toMonoidHom.comp loop)
  -- Paired closure extends all relations between w(x), w(c x).
  have rule (Z : Set (GL n ℂ × GL n ℂ)) (z : ZClosed Z)
      (h : ∀ g, ((ref0 g).val,(ρ g).val) ∈ Z) :
      ∀ x, (w x,w (c x)) ∈ Z := by
    let T := {x | (w x,w (c x)) ∈ Z}
    have cl : IsClosed T := (d.pair z).preimage (hr.prodMk (hr.comp cc))
    have sub : range loop ⊆ T := by
      rintro _ ⟨g,rfl⟩
      have hg := h g
      rw [← agree] at hg
      exact hg
    exact fun x => closure_minimal sub cl (dense x)

  let Z := zClosure (range (P.subtype.comp ρ))
  have full : Full ρ := by
    apply full_of_dense conn center
    refine denseW.trans (zClosure_minimal ?_ zClosed_zClosure)
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := c.surjective x
    exact rule (Prod.snd ⁻¹' Z) (zClosed_zClosure.preimage regular_snd)
      (fun g => subset_zClosure ⟨g,rfl⟩) y
  obtain ⟨u,hu⟩ := twists a ρ (fun _ => rfl) full
  refine ⟨u,fun x => rule {t | u * t.1 = t.2 * u} ?_ ?_ x⟩
  · exact (regular_const.mul regular_fst).zClosed_eq (regular_snd.mul regular_const)
  · intro g
    change u * (ref0 g).val = (ρ g).val * u
    rw [hu,inv_mul_cancel_right]

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace
