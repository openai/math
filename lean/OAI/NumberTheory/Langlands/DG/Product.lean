module

public import OAI.NumberTheory.Langlands.DG.Grading

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Gr

/-- Semisimple-integral part of an operator. -/
def semisimple {V : Type} [AddCommGroup V] [Module ℚ V] (w : V →ₗ[ℚ] V) : Submodule ℚ V :=
  Submodule.span ℚ {x | ∃ n : ℤ, w x = (n:ℚ) • x}

theorem semisimple_mem {V : Type} [AddCommGroup V] [Module ℚ V] {w : V →ₗ[ℚ] V}
    {x : V} (n : ℤ) (h : w x = (n:ℚ) • x) : x ∈ semisimple w :=
  Submodule.subset_span ⟨n,h⟩

theorem semi_ind {V : Type} [AddCommGroup V] [Module ℚ V] {w : V →ₗ[ℚ] V}
    (P : semisimple w → Prop)
    (hp : ∀ (n : ℤ) (x : semisimple w), w x = (n:ℚ) • x.val → P x)
    (ha : ∀ x y, P x → P y → P (x+y))
    (x : semisimple w) : P x := by
  suffices ∀ q : ℚ, P (q • x) by simpa using this 1
  obtain ⟨x,h⟩ := x
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,hx⟩ := hx
    intro q
    exact hp n _ (by simp [hx,smul_comm q])
  | zero =>
    intro q
    exact hp 0 _ (by simp)
  | add x y hx hy px py =>
    intro q
    change P (q • (⟨x,hx⟩ + ⟨y,hy⟩ : semisimple w))
    rw [smul_add]
    exact ha _ _ (px q) (py q)
  | smul r x hx px =>
    intro q
    simpa only [mul_smul] using! px (q*r)

def weigh {V : Type} [AddCommGroup V] [Module ℚ V] (w : V →ₗ[ℚ] V) : Gr where
  carrier := semisimple w
  wt := w.restrict (by
    intro x hx
    refine semi_ind (fun y => w y ∈ semisimple w) ?_ ?_ ⟨x,hx⟩
    · intro n x hx
      rw [hx]
      exact Submodule.smul_mem _ _ x.property
    · intro x y hx hy
      simpa using add_mem hx hy)
  ind P hp ha := semi_ind P (fun n x h => hp n x (Subtype.ext h)) ha

variable {ι : Type}

/-- Degreewise product. -/
def pi (G : ι → Gr) : Gr :=
  weigh (LinearMap.pi fun i => (G i).wt ∘ₗ LinearMap.proj i)

def proj {G : ι → Gr} (i) : pi G →ₗ[ℚ] G i :=
  LinearMap.proj i ∘ₗ (semisimple _).subtype

theorem pi_ext {G : ι → Gr} {x y : pi G} (h : ∀ i, proj i x = proj i y) : x = y :=
  Subtype.ext (funext h)

@[simp] theorem proj_wt {G : ι → Gr} (x : pi G) (i) : proj i ((pi G).wt x) = (G i).wt (proj i x) :=
  rfl

theorem deg_pi_iff {G : ι → Gr} {x : pi G} {n} :
    Deg n x ↔ ∀ i, Deg n (proj i x) := by
  constructor
  · intro h i
    rw [Deg,←proj_wt,h,map_smul]
  · intro h
    exact pi_ext fun i => by rw [proj_wt,h,map_smul]

def piMk {G : ι → Gr} (x : ∀ i, G i) (n : ℤ) (h : ∀ i, Deg n (x i)) : pi G :=
  ⟨x,semisimple_mem n (funext h)⟩

@[simp] theorem proj_piMk {G : ι → Gr} (x : ∀ i, G i) (n : ℤ) (h) (i) :
    proj i (piMk x n h) = x i := rfl

theorem deg_piMk {G : ι → Gr} (x : ∀ i, G i) (n : ℤ) (h) :
    Deg n (piMk x n h) :=
  deg_pi_iff.mpr h

def family {G : ι → Gr} {A : Gr} (f : ∀ i, A →ₗ[ℚ] G i) (n : ℤ) (h : ∀ i, OfDeg n (f i)) :
    A →ₗ[ℚ] pi G :=
  (LinearMap.pi f).codRestrict _ (by
    intro x
    induction x using Gr.induction with
    | pure m x hx => exact semisimple_mem (n+m) (funext fun i => h i hx)
    | add _ _ h k =>
      rw [map_add]
      exact add_mem h k)

@[simp] theorem proj_family {G : ι → Gr} {A : Gr} (f : ∀ i, A →ₗ[ℚ] G i) (n : ℤ) (h) (x) (i) :
    proj i (family f n h x) = f i x := rfl

end Gr

theorem Deg.proj {ι : Type} {G : ι → Gr} {n} {x : Gr.pi G} (hx : Deg n x) (i) :
    Deg n (Gr.proj i x) :=
  Gr.deg_pi_iff.mp hx i

namespace Ch

abbrev pi {ι : Type} (A : ι → Ch) : Ch where
  toGr := Gr.pi fun i => A i
  d := Gr.family (fun i => (A i).d ∘ₗ Gr.proj i) 1
    (fun i _ _ hx => by rw [add_comm]; exact (hx.proj i).d)
  d_deg hx := Gr.deg_pi_iff.mpr fun i => (hx.proj i).d
  dd _ := Gr.pi_ext fun i => (A i).dd _

@[simp] theorem proj_d {ι : Type} {A : ι → Ch} (x : pi A) (i) :
    Gr.proj i ((pi A).d x) = (A i).d (Gr.proj i x) :=
  rfl

end Ch
end OAI.NumberTheory.Langlands.DG
