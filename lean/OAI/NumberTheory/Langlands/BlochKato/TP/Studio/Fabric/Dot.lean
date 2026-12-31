module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Delta

/-!
# Singleton component
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Function Scale DC

variable {R : Type} [Ring R]

variable {I : Batch}
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {F G : Fabric R (HD I K)}
variable {s t : Set (HD I K)} {d e a r : HD I K} {i j : ℤ}

namespace Spin

variable (p : F.Spin) (q : G.Spin)

theorem act_delta {f : I.Mix} (hs : Spread f s) (ht : Spread f t)
    (hd : Laid f d) (he : Laid f e)
    (x : (F.slot t e).H i) (j : ℤ) :
    (p.act f s d).H j (F.delta s t d e i j x) =
      F.delta s t d e i j ((p.act f t e).H i x) := by
  by_cases h : F.Row s t d e ∧ i+1 = j
  · exact (h.1.nat h.2 h.1 _ (p.act f s e) _
      (fun y => (p.act_up _ hs hd he y).symm)
      (fun y => (p.act_res _ ht he y).symm) x).symm
  · simp [delta, h]

/-- Singleton component of slot cohomology, cut out by the
idempotent onto the first batch index. -/
def dot (s) (d) (i) : Submodule R ((F.slot s d).H i) :=
  LinearMap.eqLocus ((p.act I.e s d).H i) LinearMap.id

theorem mem_dot {x : (F.slot s d).H i} :
    x ∈ p.dot s d i ↔ (p.act I.e s d).H i x = x := Iff.rfl

theorem act_e_mem (x : (F.slot s d).H i) :
    (p.act I.e s d).H i x ∈ p.dot s d i := by
  rw [mem_dot, ← LinearMap.comp_apply, ← Hom.comp_H, ← p.act_mul .e .e .e .e, I.e_mul]

theorem act_τ_mem (hs : Spread I.τ s) (hd : Laid I.τ d)
    (x : (F.slot s d).H i) : (p.act I.τ s d).H i x ∈ p.dot s d i := by
  rw [mem_dot, ← LinearMap.comp_apply, ← Hom.comp_H, ← p.act_mul .e .e hs hd, I.e_τ]

theorem act_τ_of_mem (hs : Spread I.τ s) (hd : Laid I.τ d)
    {x : (F.slot s d).H i} (hx : x ∈ p.dot s d i) :
    (p.act I.τ s d).H i x = x := by
  rw [← p.mem_dot.mp hx, ← LinearMap.comp_apply, ← Hom.comp_H,
    ← p.act_mul hs hd .e .e, I.τ_e]

/-- Commutation with the singleton idempotent. -/
def Dots (f : (F.slot s d).H i →ₗ[R] (G.slot t e).H j) : Prop :=
  ∀ x, (q.act I.e t e).H j (f x) = f ((p.act I.e s d).H i x)

namespace Dots

variable {p q} {f : (F.slot s d).H i →ₗ[R] (G.slot t e).H j}

theorem maps (h : p.Dots q f) {x} (hx : x ∈ p.dot s d i) :
    f x ∈ q.dot t e j := by
  rw [mem_dot, h, p.mem_dot.mp hx]

theorem lift (h : p.Dots q f) {y} (hy : y ∈ q.dot t e j) (h0 : ∃ x, f x = y) :
    ∃ x ∈ p.dot s d i, f x = y := by
  obtain ⟨x,rfl⟩ := h0
  exact ⟨_, p.act_e_mem x, (h _).symm.trans (q.mem_dot.mp hy)⟩

def restrict (h : p.Dots q f) : p.dot s d i →ₗ[R] q.dot t e j :=
  f.restrict (fun _ hx => h.maps hx)

def equiv (h : p.Dots q f) (hf : Bijective f) :
    p.dot s d i ≃ₗ[R] q.dot t e j :=
  LinearEquiv.ofBijective h.restrict ⟨fun _ _ h => Subtype.ext (hf.1 (congrArg Subtype.val h)),
    fun y => by
      obtain ⟨x,hx,e⟩ := h.lift y.2 (hf.2 y)
      exact ⟨⟨x,hx⟩,Subtype.ext e⟩⟩

end Dots

theorem dots_to (h : F.To s d t e) (i) : p.Dots p (h.map.H i) :=
  square_H (p.act_to h .e .e .e .e) i

theorem dots_res (h : s ⊆ t) (d i) : p.Dots p ((F.res h d).H i) :=
  p.dots_to _ _

theorem dots_up (s) (h : d ≤ e) (i) : p.Dots p ((F.up s h).H i) :=
  p.dots_to _ _

theorem dots_delta (s t d e i j) : p.Dots p (F.delta s t d e i j) :=
  fun x => p.act_delta .e .e .e .e x j

end Spin

theorem Op.Stirs.dots {p : F.Spin} {q : G.Spin} {f : F.Op G s r}
    (h : f.Stirs p q I.e) (k : d+r ≤ e) (i) :
    p.Dots q ((f.map k).H i) :=
  h.H k .e .e i

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
