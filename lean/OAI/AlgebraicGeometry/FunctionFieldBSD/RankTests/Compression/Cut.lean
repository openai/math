module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Observe

/-!
# Vacuum compression, abstract
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
variable {B : Type}

def post (f : M →ₗ[k] N) : (B → M) →ₗ[k] (B → N) :=
  LinearMap.pi fun b => f ∘ₗ LinearMap.proj b

def block [Fintype B] (t : B → B → M →ₗ[k] N) : (B → M) →ₗ[k] (B → N) :=
  LinearMap.pi fun a => ∑ b, t a b ∘ₗ LinearMap.proj b

lemma block_apply [Fintype B] (t : B → B → M →ₗ[k] N) (x a) :
    block t x a = ∑ b, t a b (x b) := by simp [block,LinearMap.sum_apply]

lemma post_apply (f : M →ₗ[k] N) (x : B → M) (a) : post f x a = f (x a) := rfl

variable (A Z : Type) [CommRing A] [CommRing Z] [Module A N] [Module Z M]

structure cuts (D : M →ₗ[k] N) (X Y : Submodule k M) (e : M →ₗ[k] M) (d : ℕ) where
  a : (Fin d → k) →ₗ[k] M
  b : N →ₗ[k] (Fin d → k)
  target : sees A (Y.map D) b
  source : ∃ n, ∃ p : M →ₗ[k] (Fin n → k),
    sees Z ((LinearMap.ker (D ∘ₗ Y.subtype)).map (e ∘ₗ Y.subtype)) p ∧ ∀ x, p (e (a x)) = 0
  landing : ∀ x, a x ∈ X
  cost : ∃ u : (Fin d → k) →ₗ[k] (Fin (finrank k Y - finrank k X) → k),
    ∀ x, a x = 0 → u x = 0 → x = 0


lemma cut [FiniteDimensional k M] [FiniteDimensional k N] [IsAlgClosed k]
    [Algebra k A] [Algebra k Z] [IsScalarTower k A N] [IsScalarTower k Z M]
    (D : M →ₗ[k] N) (X Y : Submodule k M) (e : M →ₗ[k] M) {d}
    (hd : finrank k (Y.map D) = d) :
    Nonempty (cuts A Z D X Y e d) := by
  obtain ⟨b,hb⟩ := observe A _ hd.le
  obtain ⟨p,hp⟩ := observe Z _ (Submodule.finrank_map_le (e ∘ₗ Y.subtype)
    (LinearMap.ker (D ∘ₗ Y.subtype)))
  let f := p ∘ₗ e ∘ₗ X.subtype
  have le : finrank k (Fin d → k) ≤
      finrank k ((LinearMap.ker f) × (Fin (finrank k Y - finrank k X) → k)) := by
    have h := (D ∘ₗ Y.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp,Y.range_subtype,hd] at h
    have := (LinearMap.range f).finrank_le
    rw [Module.finrank_pi,Fintype.card_fin] at this
    have := f.finrank_range_add_finrank_ker
    simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨g,hg⟩ := finrank_le_iff_exists_linearMap.mp le
  refine ⟨X.subtype ∘ₗ (LinearMap.ker f).subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ g,
    b, hb, ⟨_,p,hp,fun x => (g x).1.property⟩, fun x => (g x).1.val.property,
    LinearMap.snd _ _ _ ∘ₗ g, fun x l r => hg ?_⟩
  rw [map_zero]
  exact Prod.ext (Subtype.ext (Subtype.ext l)) r

variable {A Z} {D : M →ₗ[k] N} {X Y : Submodule k M} {e : M →ₗ[k] M} {d : ℕ}
variable (c : cuts A Z D X Y e d)
variable (t : (B → M) →ₗ[k] (B → M))

def cuts.op : (B → Fin d → k) →ₗ[k] (B → Fin d → k) :=
  post c.b ∘ₗ post D ∘ₗ t ∘ₗ post c.a

/-- Suffices to send the negative-weight space `X` to vacuum `Y`
after gauging; linkage survives on both sides. -/
lemma cuts.high [Fintype B] (inj : ∀ x ∈ X, e x = 0 → x = 0)
    (gauge : ∀ x, (∀ b, x b ∈ X) →
      ∃ y, (∀ b, y b ∈ Y) ∧ linked Z (post e x) (post e y) ∧
        linked A (post D (t x)) (post D y)) :
    finrank k (LinearMap.ker (c.op t)) ≤ Fintype.card B * (finrank k Y - finrank k X) := by
  obtain ⟨u,hu⟩ := c.cost
  have le := (post u ∘ₗ (LinearMap.ker (c.op t)).subtype).finrank_le_finrank_of_injective
  rw [Module.finrank_pi_fintype k (M := fun _ : B => (Fin (finrank k Y - finrank k X) → k))] at le
  refine le ?_ |>.trans (by simp)
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨w,hw⟩ zero
  obtain ⟨y,hy,l,r⟩ := gauge (post c.a w) (fun _ => c.landing _)

  have dy := (c.target _ _ r (fun b => congrFun (LinearMap.mem_ker.mp hw) b)
    (fun b => ⟨_,hy b,rfl⟩)).2
  obtain ⟨_,p,hp,h⟩ := c.source
  have ex := (hp _ _ l (fun _ => h _)
    (fun b => ⟨⟨_,hy b⟩,LinearMap.mem_ker.mpr (congrFun dy b),rfl⟩)).1
  exact Subtype.ext (funext fun b => hu _ (inj _ (c.landing _) (congrFun ex b)) (congrFun zero b))

lemma cuts.low {U : Type} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (I : Submodule k U) (f : U →ₗ[k] (B → N))
    (h : ∀ x, (∀ b, x b ∈ X) → post D (t x) ∈ I.map f) :
    finrank k (LinearMap.range (c.op t)) ≤ finrank k I := by
  refine le_trans ?_ (Submodule.finrank_map_le (post c.b ∘ₗ f) I)
  have : Module.Finite k ↥(I.map (post c.b ∘ₗ f)) := by infer_instance
  apply Submodule.finrank_mono
  rintro _ ⟨w,rfl⟩
  obtain ⟨y,hy,e⟩ := h (post c.a w) (fun _ => c.landing _)
  exact ⟨y,hy,congrArg (post c.b) e⟩

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
