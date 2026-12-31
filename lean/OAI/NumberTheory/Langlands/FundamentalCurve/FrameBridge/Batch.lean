module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Panel

/-!
# Flattening: batching the observations

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology


variable {I : Type} {U : UFrame I} {J : Type} {u : UFrame J}

structure BoundedLimit {X : Type*} [TopologicalSpace X] (U : UFrame I)
    (f : I → X) (x : X) : Prop where
  tendsto : Tendsto f U.f (𝓝 x)
  compact : IsCompact (closure (Set.range f))


theorem BoundedLimit.bind {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {f} {x : X} (h : BoundedLimit (u.bind fun _ => U) f x) :
    ∃ y : J → X, (∀ n, BoundedLimit U (fun i => f ⟨n,i⟩) (y n)) ∧ Tendsto y u.f (𝓝 x) := by
  have hp (n : J) : ∃ z, BoundedLimit U (fun i => f ⟨n,i⟩) z := by
    obtain ⟨z,-,hz⟩ := h.compact.ultrafilter_le_nhds (U.ultra.map (fun i => f ⟨n,i⟩))
      (le_principal_iff.mpr (show ∀ᶠ i in U.f, _ from
        .of_forall fun i => subset_closure (Set.mem_range_self _)))
    exact ⟨z,hz,h.compact.of_isClosed_subset isClosed_closure <| closure_mono (by
      rintro _ ⟨i,rfl⟩
      exact Set.mem_range_self _)⟩
  choose y hy using hp
  refine ⟨y,hy,fun s hs => ?_⟩
  obtain ⟨t,ht,tc,ts⟩ := exists_mem_nhds_isClosed_subset hs
  change ∀ᶠ n in u.f, y n ∈ s
  filter_upwards [u.eventually_bind.mp (h.tendsto.eventually ht)] with n hn
  exact ts (tc.mem_of_tendsto (hy n).tendsto hn)

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R S T : Arith} [R.NeutralTensor]
variable {L : PrimePlaces R} {m : PrimeMotion L G} {P : I → R.N}

def Observe.bind (O : J → Observe I m) : Observe (Σ _ : J, I) m where
  f n := (O n.1).f n.2
  mover n := (O n.1).mover n.2

def Rod.bind {Y d : Type} (D : J → Rod m P d Y) (send : Set Y → J → Set Y) :
    Rod m (fun n : (Σ _ : J, I) => P n.2) d Y where
  shift n := (D n.1).shift n.2
  X j n := (D n.1).X j n.2
  y j W E n := (D n.1).y j W (send E n.1) n.2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {M : Model q d V} {s : Scalar S} {τ : Scalar T}
variable {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
variable {Q' : T.B} {r' : Label (Q' ⊗ₒ Q') (Rotation V)} {F' : Test Q' d V}
variable {e : J → ℝ} {θ : J → Measure (Pair q d V)} {D : J → Rod m P d (Columns q d V)}
variable {σ : Selection u (columnsLaw ∘ θ)} {w : Passage (u.bind fun _ => U) (fun _ => R) T}
variable {p : Passage U (fun _ => R) S}

def Batch (M : Model q d V) (s : Scalar S) (τ : Scalar T)
    (r : Label (Q ⊗ₒ Q) (Rotation V)) (r' : Label (Q' ⊗ₒ Q') (Rotation V))
    (F : Test Q d V) (F' : Test Q' d V)
    (b : Bridge p (fun i => R.ofN (P i)) Q) (b' : Bridge w (fun n => R.ofN (P n.2)) Q')
    (D : J → Rod m P d (Columns q d V)) (e : J → ℝ)
    (σ : Selection u (columnsLaw ∘ θ)) : Prop :=
  ∀ (O : J → Observe I m) (z : J → TimeGroup G) t, Tendsto z u.f (𝓝 t) →
    ∀ a : ∀ n j, Sight (D n) b (O n) j,
      (∀ n j, Predicts M s r F (e n) 1 (θ n) j (z n) (a n j).a) →
    ∃ ν, BoxLimit σ ν ∧
      ∃ c : ∀ j, Sight (Rod.bind D σ.send) b' (Observe.bind O) j,
        (∀ j, Predicts M τ r' F' 0 1 ν j t (c j).a) ∧
        ∀ j k, (∀ n, (a n j).Same (a n k)) → (c j).Same (c k)

variable {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R}
variable {b' : Bridge w (fun n => R.ofN (P n.2)) Q'}

theorem Batch.fits [RegularSpace G]
    (h : Batch M s τ r r' F F' b b' D e σ)
    (hp : ∀ n, Fits M s r F b v (e n) 1 (D n) (θ n)) :
    ∃ ν, Fits M τ r' F' b' v 0 1 (Rod.bind D σ.send) ν := by
  choose a ha hk using fun n => (hp n).pin
  obtain ⟨ν,hν,c,hc,hk'⟩ := h _ _ 1 tendsto_const_nhds a ha
  refine ⟨ν, ⟨c,hc,fun j k => hk' j k fun n => hk n j k⟩, ?_⟩
  intro j z t ht hz
  obtain ⟨y,hy,hyt⟩ := BoundedLimit.bind ⟨ht,hz⟩
  choose a ha using fun n k => (hp n).move k (hy n).tendsto (hy n).compact
  obtain ⟨ν',hν',c',hc',-⟩ := h _ _ _ hyt a ha
  obtain rfl := hν.unique hν'
  exact ⟨c' j,hc' j⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
