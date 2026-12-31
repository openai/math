module

public import OAI.NumberTheory.Langlands.AG.Wing.Fire.Ramp
public import OAI.NumberTheory.Langlands.AG.SurchargeTest

/-! # A matrix criterion implying surcharge -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open QC

variable {k : Type} [Field k] {X T : Space k} {ι : Type}
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

namespace Stem

variable (w : Stem T ι) {A : CommAlgCat.{0} k}

def eval (i : ι) (x : T A) : A := (w.x i).eval x

lemma mem_eval (x : T A) (i) : w.eval i x ∈ w.ideal.val x := QIdeal.mem_span ..

lemma ideal_le (x : T A) (I : Ideal A) :
    w.ideal.val x ≤ I ↔ ∀ i, w.eval i x ∈ I := by
  rw [ideal,QIdeal.val_span,Ideal.span_le,Set.range_subset_iff]
  rfl

variable [Fintype ι]

def TiltToward (x y : T A) : Prop :=
  ∀ d : A, w.ideal.val x ≤ Ideal.span {d} →
    ∃ t ∈ (w.ideal.val x).radical, ∀ i, ∃ m : ι → A,
      t * d ∣ w.eval i y - ∑ j, m j * w.eval j x

lemma tilt_le {x y : T A} (h : w.TiltToward x y) {d}
    (hd : w.ideal.val x ≤ Ideal.span {d}) : w.ideal.val y ≤ Ideal.span {d} := by
  rw [ideal_le]
  intro i
  obtain ⟨t,_,hh⟩ := h d hd
  obtain ⟨m,e⟩ := hh i

  obtain ⟨z,e⟩ := e
  rw [sub_eq_iff_eq_add] at e
  rw [e]
  exact Ideal.add_mem _
    (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _))
    (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hd (w.mem_eval x j)))

lemma tilt_eq {x y : T A} (h : w.TiltToward x y) (g : w.TiltToward y x)
    {d} (hd : w.ideal.val x = Ideal.span {d}) :
    w.ideal.val y = Ideal.span {d} := by
  have hl := w.tilt_le h hd.le
  apply le_antisymm hl
  rw [Ideal.span_singleton_le_iff_mem]
  obtain ⟨t,⟨n,hn⟩,k⟩ := g d hl
  let I := w.ideal.val y
  suffices step : ∀ j : ℕ, t^j*d ∈ I → d ∈ I from step n (Ideal.mul_mem_right _ I hn)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    let K : Ideal A := Submodule.comap ((t^j) • (LinearMap.id : A →ₗ[A] A)) I
    have kt : t*d ∈ K := show t^j*(t*d) ∈ I by rwa [← mul_assoc, ← pow_succ]

    have le : I ≤ K := fun _ he => Ideal.mul_mem_left _ _ he
    have : w.ideal.val x ≤ K := by
      rw [ideal_le]
      intro i
      obtain ⟨m,z,e⟩ := k i
      rw [sub_eq_iff_eq_add] at e
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ kt)
        (Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (le (w.mem_eval y j))))
    rw [hd,Ideal.span_singleton_le_iff_mem] at this
    exact ih this

end Stem

namespace Fire

open _root_.CategoryTheory

variable {u : Stem X ι} (F : Fire p u T) {G : GD T}

/-- Affine arrow test implying surcharge and ramp. -/
lemma stoop [Finite ι] [IdealTestAPI k p] {R} (e : Spec R ≅ G.arr)
    (τ : (unit T).Sec) (ht : τ.pull F.sp = 0)
    (hr : ∀ ⦃A : CommAlgCat.{0} k⦄ (x : T A),
      (τ.eval x : A) ∈ (F.w.ideal.val x).radical)
    (h : ∀ [Fintype ι] (i : Option ι), ∃ m : Option ι → R,
    ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (φ : R ⟶ A),
      let a := G.arr.map φ (e.hom.app (𝟙 R))
      ∀ d : A, F.w.ideal.val (G.src.app a) ≤ Ideal.span {d} →
      (τ.eval (G.src.app a) : A) * d ∣
        F.w.eval i (G.tgt.app a) -
        ∑ j, φ (m j) * F.w.eval j (G.src.app a)) :
    G.Surcharge F.w.ideal ∧ F.Ramp G := by
  refine ⟨?_,?_⟩

  · apply GD.surcharge_test p
    intro A _ _ a d hd
    let := Fintype.ofFinite ι
    have g (a : G.arr A) : F.w.TiltToward (G.src.app a) (G.tgt.app a) := by
      intro z hz
      refine ⟨_,hr _,fun i => ?_⟩
      let φ : R ⟶ A := e.inv.app a
      have ha : G.arr.map φ (e.hom.app (𝟙 R)) = a := by
        erw [← e.hom.naturality]
        exact congrArg (·.app a) e.inv_hom_id
      obtain ⟨m,hm⟩ := h i
      have f := hm φ z
      rw [ha] at f
      exact ⟨_,f hz⟩
    exact F.w.tilt_eq (g a) (by simpa using g (G.inv.app a)) hd
  · apply F.ramp_of_spec e τ ht
    intro _ i
    obtain ⟨m,hm⟩ := h i
    exact ⟨m,fun _ _ φ d hd => hm φ d hd.le⟩

end OAI.NumberTheory.Langlands.AG.Wing.Fire
