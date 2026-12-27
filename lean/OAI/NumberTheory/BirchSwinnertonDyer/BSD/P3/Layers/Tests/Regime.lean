module
public import OAI.NumberTheory.BirchSwinnertonDyer.ModuleTop

/-!
# Compact difference arguments

We work with finite modules, or finite type modules over a compact Hausdorff noetherian ring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests

open Function

variable {R : Type*} [CommRing R]

inductive Regime (R : Type*) [CommRing R] where
  | finite
  | lattice [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [IsNoetherianRing R]

def Fits (r : Regime R) (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  match r with
  | .finite => Finite M
  | @Regime.lattice .. => Module.Finite R M


variable {G T : Type*} [AddCommGroup G] [Module R G] [AddCommGroup T] [Module R T] {r : Regime R}

namespace Fits

lemma fg (h : Fits r G) : Module.Finite R G := by
  cases r
  · change Finite G at h
    infer_instance
  · exact h

lemma sub (h : Fits r G) (f : T →ₗ[R] G) (hf : Injective f) : Fits r T := by
  cases r
  · have : Finite G := h
    exact Finite.of_injective _ hf
  · have := h.fg
    exact Module.Finite.of_injective f hf

lemma quotient (h : Fits r G) (f : G →ₗ[R] T) (hf : Surjective f) : Fits r T := by
  cases r
  · have : Finite G := h
    exact Finite.of_surjective _ hf
  · have := h.fg
    exact Module.Finite.of_surjective f hf

lemma pi {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, Fits r (M i)) : Fits r (∀ i, M i) := by
  cases r <;> simp only [Fits] at * <;> infer_instance

lemma subsingleton [Subsingleton G] : Fits r G := by
  cases r <;> simp only [Fits] <;> infer_instance


lemma ker (g : G →ₗ[R] T) (h : Fits r T) (hK : Fits r g.ker) : Fits r G := by
  have m := h.sub (LinearMap.range g).subtype Subtype.val_injective
  cases r
  · change Finite g.ker at hK
    change Finite (LinearMap.range g) at m
    choose s hs using fun t : LinearMap.range g => t.2
    refine Finite.of_surjective
      (fun p : g.ker × LinearMap.range g => p.1.val + s p.2) fun x => ?_
    exact ⟨(⟨x - s (g.rangeRestrict x), by rw [LinearMap.mem_ker, map_sub, hs]; exact sub_self _⟩,
      g.rangeRestrict x), sub_add_cancel _ _⟩
  · have := hK.fg
    have := m.fg
    apply Module.Finite.of_exact (f := g.ker.subtype) _ g.surjective_rangeRestrict
    intro x
    rw [Subtype.ext_iff]
    change g x = 0 ↔ _
    exact ⟨fun hx => ⟨⟨x,hx⟩, rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

end Fits


/-- Classes in Z modulo D. -/
abbrev Classes (Z D : Submodule R G) := Z ⧸ D.comap Z.subtype

abbrev castCl (Z D : Submodule R G) : Z →ₗ[R] Classes Z D := Submodule.mkQ _

variable {Z D Z' D' : Submodule R G}

lemma castCl_onto : Surjective (castCl Z D) := Submodule.mkQ_surjective _

lemma castCl_eq {x y : Z} :
    castCl Z D x = castCl Z D y ↔ x.val - y.val ∈ D :=
  Submodule.Quotient.eq _

def restrictCl (hz : Z' ≤ Z) (hd : D' ≤ D) : Classes Z' D' →ₗ[R] Classes Z D :=
  Submodule.mapQ _ _ (Submodule.inclusion hz) (fun _ h => hd h)

def FitsMod (r : Regime R) (Z D : Submodule R G) : Prop :=
  Fits r (Classes Z D)

lemma FitsMod.of_le (h : Z ≤ D) : FitsMod r Z D := by
  have : Subsingleton (Classes Z D) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x,rfl⟩ := castCl_onto x
    obtain ⟨y,rfl⟩ := castCl_onto y
    exact castCl_eq.mpr (h (sub_mem x.2 y.2))
  exact Fits.subsingleton

lemma FitsMod.sub (h : FitsMod r Z D) (hz : Z' ≤ Z) : FitsMod r Z' D := by
  refine Fits.sub h (restrictCl hz le_rfl) ?_
  intro x y
  obtain ⟨x,rfl⟩ := castCl_onto x
  obtain ⟨y,rfl⟩ := castCl_onto y
  change castCl Z D (Submodule.inclusion hz x) = castCl Z D (Submodule.inclusion hz y) → _
  rw [castCl_eq, castCl_eq]
  exact id


lemma FitsMod.step (h : FitsMod r Z' D') (hz : Z' ≤ Z) (hd : D' ≤ D)
    (hT : Fits r T) (b : Z →ₗ[R] T) (h0 : ∀ x : Z, x.val ∈ D → b x = 0)
    (hb : ∀ x : Z, b x = 0 → ∃ w ∈ Z', x.val - w ∈ D) :
    FitsMod r Z D := by
  let q : Classes Z D →ₗ[R] T := Submodule.liftQ _ b (fun x => h0 x)
  let s := restrictCl hz hd
  have hk : q.ker ≤ LinearMap.range s := by
    intro x hx
    obtain ⟨x,rfl⟩ := castCl_onto x
    obtain ⟨w,hw,e⟩ := hb x hx
    exact ⟨castCl Z' D' ⟨w,hw⟩,
      Eq.symm (show castCl Z D x = castCl Z D ⟨w,hz hw⟩ from castCl_eq.mpr e)⟩
  have hs := Fits.quotient h _ s.surjective_rangeRestrict
  exact Fits.ker q hT (hs.sub _ (Submodule.inclusion_injective hk))

lemma FitsMod.quotient (h : FitsMod r Z D) (b : Z →ₗ[R] T)
    (h0 : ∀ x : Z, x.val ∈ D → b x = 0) (hb : Surjective b) :
    Fits r T := by
  refine Fits.quotient h (Submodule.liftQ _ b (fun x => h0 x)) fun y => ?_
  obtain ⟨x,hx⟩ := hb y
  exact ⟨castCl Z D x, hx⟩


open Filter Topology

variable {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]

/-- Take limits of locally compatible approximate solutions. -/
lemma thread {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, CompactSpace (M i)] [∀ i, T2Space (M i)]
    (t : ∀ i j, i ≤ j → M j → M i) (ht : ∀ i j h, Continuous (t i j h))
    (x : ∀ i, ι → M i) (hx : ∀ i j (h : i ≤ j) k, j ≤ k → t i j h (x j k) = x i k) :
    ∃ y : ∀ i, M i, ∀ i j (h : i ≤ j), t i j h (y j) = y i := by
  let U := Ultrafilter.of (atTop : Filter ι)
  let y := fun i => (U.map (x i)).lim
  have hy (i) : Tendsto (x i) U (𝓝 (y i)) := Ultrafilter.le_nhds_lim _
  refine ⟨y, fun i j h => ?_⟩
  have tail : ∀ᶠ k in U, j ≤ k := Ultrafilter.of_le _ (eventually_ge_atTop j)
  exact tendsto_nhds_unique
    (((ht i j h).tendsto _ |>.comp (hy j)).congr' (tail.mono (hx i j h))) (hy i)


lemma affine_thread {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (fin : ∀ i, Fits r (M i))
    (s : ∀ i j, i ≤ j → M j →ₗ[R] M i)
    (x : ∀ i, ι → M i)
    (hx : ∀ i j (h : i ≤ j) k, j ≤ k → s i j h (x j k) + x i j = x i k) :
    ∃ y : ∀ i, M i, ∀ i j (h : i ≤ j), s i j h (y j) + x i j = y i := by
  let t i j h z := s i j h z + x i j
  cases r with
  | finite =>
    let top (i) : TopologicalSpace (M i) := ⊥
    have disc (i) : DiscreteTopology (M i) := ⟨rfl⟩
    have : ∀ i, Finite (M i) := fin
    exact thread t (fun _ _ _ => continuous_of_discreteTopology) x hx
  | lattice =>
    let top (i) := moduleTopology R (M i)
    have hmt (i) : IsModuleTopology R (M i) := ⟨rfl⟩
    have : ∀ i, Module.Finite R (M i) := fin
    have add (i) := _root_.IsModuleTopology.isTopologicalAddGroup R (M i)
    have hc (i) := Module.Finite.compactSpace R (M i)
    have ht (i) := IsModuleTopology.t2Space_of_compact R (M i)
    exact thread t (fun i j h =>
      (IsModuleTopology.continuous_of_linearMap (s i j h)).add continuous_const) x hx


lemma restrictCl_castCl (hz : Z' ≤ Z) (hd : D' ≤ D) (x : Z') :
    restrictCl hz hd (castCl Z' D' x) = castCl Z D (Submodule.inclusion hz x) := rfl

/-- Solve a difference problem.

We have approximate solutions f(i). Across i ≤ j they differ by a member of Z(i).
Find new solutions (each moved by a member of Z(i)) differing by members of D(i).
In class spaces Z(i)/D(i), this is an affine difference equation.
Any finite subset is solvable by restriction from a common upper bound;
thus compactness gives a solution. -/
lemma refine_family (Z D : ι → Submodule R G) (hz : Antitone Z) (hd : Antitone D)
    (fin : ∀ i, FitsMod r (Z i) (D i))
    (f : ι → G) (hf : ∀ i j, i ≤ j → f j - f i ∈ Z i) :
    ∃ g : ι → G, (∀ i j, i ≤ j → g j - g i ∈ D i) ∧ ∀ i, g i - f i ∈ Z i := by
  classical
  let u i j : Z i := if h : i ≤ j then ⟨_, hf i j h⟩ else 0
  have hu i j (h : i ≤ j) : (u i j).val = f j - f i := by simp [u, h]
  obtain ⟨y,hy⟩ := affine_thread fin (fun _ _ h => restrictCl (hz h) (hd h))
    (fun i j => castCl _ _ (u i j)) (by
      intro i j h k hk
      rw [restrictCl_castCl, ← map_add]
      congr 1
      refine Subtype.ext ?_
      change (u j k).val + (u i j).val = _
      rw [hu _ _ hk, hu _ _ h, hu _ _ (h.trans hk), sub_add_sub_cancel])
  choose v hv using fun i => castCl_onto (y i)
  refine ⟨fun i => (v i).val + f i, fun i j h => ?_, fun i => by simp⟩
  have e := hy i j h
  rw [← hv, ← hv, restrictCl_castCl, ← map_add, castCl_eq] at e
  change (v j).val + (u i j).val - (v i).val ∈ D i at e
  rw [hu _ _ h] at e
  convert e using 1
  dsimp only
  abel

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests
