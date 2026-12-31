module

public import OAI.NumberTheory.Langlands.AG.Wing.Fire
public import OAI.NumberTheory.Langlands.AG.GD.Invariance
public import OAI.NumberTheory.Langlands.AG.SchemeDefs

/-! # Linear change of cutters modulo a small parameter -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing.Fire
open QC

variable {k : Type} [CommRing k] {X T : Space k} {ι : Type}
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {u : Stem X ι} (F : Fire p u T)

/-- Across each arrow the target cutters can be read as linear combinations
of source cutters. The coefficients are functions of the arrow.

We allow an error of size `τ * d`, measuring error only where the source
cutters generate a principal ideal `(d)`. -/
def Ramp (G : GD T) : Prop :=
  ∃ τ : (unit T).Sec, τ.pull F.sp = 0 ∧
    ∀ [Fintype ι] (i : Option ι), ∃ m : Option ι → (unit G.arr).Sec,
    ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (a : G.arr A) (d : A),
      F.w.ideal.val (G.src.app a) = Ideal.span {d} →
      (τ.eval (G.src.app a) : A) * d ∣
        ((F.w.x i).eval (G.tgt.app a) : A) -
        ∑ j, ((m j).eval a : A) * ((F.w.x j).eval (G.src.app a) : A)

open _root_.CategoryTheory

variable {G : GD T}

lemma ramp_of_spec {R} (e : Spec R ≅ G.arr) (τ : (unit T).Sec) (ht : τ.pull F.sp = 0)
    (h : ∀ [Fintype ι] (i : Option ι), ∃ m : Option ι → R,
    ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (φ : R ⟶ A),
      let a := G.arr.map φ (e.hom.app (𝟙 R))
      ∀ d : A, F.w.ideal.val (G.src.app a) = Ideal.span {d} →
      (τ.eval (G.src.app a) : A) * d ∣
        ((F.w.x i).eval (G.tgt.app a) : A) -
        ∑ j, φ (m j) * ((F.w.x j).eval (G.src.app a) : A)) :
    F.Ramp G := by
  refine ⟨τ,ht,fun i => ?_⟩
  obtain ⟨m,hm⟩ := h i
  let s (j) : (unit (Spec R)).Sec :=
    ⟨fun x => ConcreteCategory.hom (x : R ⟶ _) (m j), by rintro _ _ x _ φ rfl; rfl⟩
  refine ⟨fun j => (s j).pull e.inv, ?_⟩
  intro A _ a d
  let φ : R ⟶ A := e.inv.app a
  have ha : G.arr.map φ (e.hom.app (𝟙 R)) = a := by
    erw [← e.hom.naturality]
    exact congrArg (·.app a) e.inv_hom_id
  have hh := hm φ d
  rw [ha] at hh
  exact hh

lemma ramp_of_keepsIdeal (h : G.KeepsIdeal F.w.ideal) (ha : IsAffine G.arr) : F.Ramp G := by
  obtain ⟨R,⟨e⟩⟩ := ha
  apply F.ramp_of_spec e 0 rfl
  intro _ i
  let r := e.hom.app (𝟙 R)
  have hm : ((F.w.x i).eval (G.tgt.app r) : R) ∈ F.w.ideal.val (G.src.app r) :=
    h.val r ▸ QIdeal.mem_span ..
  rw [Stem.ideal, QIdeal.val_span] at hm
  obtain ⟨m,hm⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hm
  simp only [smul_eq_mul] at hm
  refine ⟨m,?_⟩
  intro A _ φ a d _
  have n (f : G.arr ⟶ T) (j) :
      φ ((F.w.x j).eval (f.app r) : R) = (F.w.x j).eval (f.app a) :=
    ((F.w.x j).pull f).naturality φ rfl
  simp_rw [← n, ← map_mul]
  rw [← map_sum,hm,sub_self]
  exact dvd_zero _

end OAI.NumberTheory.Langlands.AG.Wing.Fire

