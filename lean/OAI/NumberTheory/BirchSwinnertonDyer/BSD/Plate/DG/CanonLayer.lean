module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.TruncH
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

/-!
# Canonical-like weights

Call a subcomplex canonical of height r when it contains τ≤r without adding
cohomology. This file proves a local enlargement lemma: given a canonical
subcomplex on A, and an inclusion f:A ↪ B with its conjugate disjoint in
positive degrees, for r ≥ 0 we can build a canonical, conjugation-invariant
subcomplex on B inducing the given one on A (as an intersection inside B).

The intended application is to stalk complexes:
A = holomorphic log forms, B = direct image of smooth forms on the interior.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate

namespace DG

open Function
variable {A B C : DG} {i j k m n : ℤ} {s : A.Sub} {t : B.Sub} {x : A} {y : B}

/-- Canonical truncation plus higher-degree acyclic part. -/
structure Sub.Canon (s : A.Sub) (i : ℤ) : Prop where
  tau_le : A.tau i ≤ s
  bound : s.dg.H.LE i

theorem tau_canon (A : DG) (i : ℤ) : (A.tau i).Canon i := ⟨le_rfl, (le_tau_dg ..).H⟩

namespace Sub.Canon

theorem injective (h : s.Canon i) : Injective s.ι.H := by
  refine Hom.injective_of_deg _ fun n a da e => ?_
  rcases lt_or_ge i n with hn|hn
  · exact h.bound hn da
  exact Sub.ι_H_ker_of_deg (fun _ dy _ => h.tau_le (dy.mem_tau_lt (by omega))) da e

theorem range (h : s.Canon i) : s.ι.H.range = A.H.tau i := by
  apply le_antisymm
  · rw [Hom.range_le]
    exact fun _ => Hom.mem_tau₀ _ (by rw [tau_eq_top.mpr h.bound]; exact Sub.mem_top)
  refine Sub.le_of_grades fun j a da ha => ?_
  rcases lt_or_ge i j with hj|hj
  · rw [da.eq_zero_of_tau ha hj]; exact Sub.zero_mem _
  · exact Sub.ι_H_range_of_deg (fun _ dx cx => h.tau_le (dx.mem_tau hj cx)) da

theorem restrict_qi (hs : s.Canon i) (ht : t.Canon i) {f : A.Hom B} (hf : f.QI)
    (e : ∀ x ∈ s, f x ∈ t) : (f.restrict s t e).QI := by
  let g := f.restrict s t e
  have sq (a) : f.H (s.ι.H a) = t.ι.H (g.H a) := by
    apply Hom.H_comm; intro; rfl
  refine ⟨fun _ _ e => hs.injective (hf.injective ?_), fun b => ?_⟩
  · rw [sq, sq]; exact congrArg _ e
  obtain ⟨x, hx⟩ := hf.surjective (t.ι.H b)
  have hr : x ∈ s.ι.H.range := by
    rw [hs.range, ← f.H.mem_tau_iff₀ hf.injective, hx, ← ht.range]
    exact ⟨b, rfl⟩
  obtain ⟨a, rfl⟩ := hr
  exact ⟨a, ht.injective ((sq a).symm.trans hx)⟩

theorem bot (ha : A.GE (i+1)) : (⊥ : A.Sub).Canon i := by
  rw [← tau_eq_bot ha]
  exact tau_canon ..

end Sub.Canon

/-- Enlargement by conjugate images plus canonical truncation. -/
def annex (f : A.Hom B) (c : B.Hom B) (s : A.Sub) (i : ℤ) : B.Sub :=
  B.tau i ⊔ (s.map f ⊔ (s.map f).map c)

namespace Annex

variable {f : A.Hom B} {c : B.Hom B}

theorem tau_le : B.tau i ≤ annex f c s i := le_sup_left

theorem mono {s' : A.Sub} (h : s ≤ s') (e : i ≤ j) :
    annex f c s i ≤ annex f c s' j :=
  sup_le_sup (B.tau_mono e) (sup_le_sup (Sub.map_mono h) (Sub.map_mono (Sub.map_mono h)))

theorem linear {R : Type} [CommRing R] [Module R A] [Module R B] [B.Linear R]
    [s.Linear R] (hf : f.Linear R) {σ : R →+* R} (hc : c.Semilinear σ) (surj : Surjective σ)
    (i : ℤ) : (annex f c s i).Linear R := by
  let : (s.map f).Linear R := Sub.linear_map hf
  let : ((s.map f).map c).Linear R := Sub.semilinear_map hc surj
  unfold annex; infer_instance

theorem mem : y ∈ annex f c s i ↔
    ∃ t ∈ B.tau i, ∃ a ∈ s, ∃ b ∈ s, t + (f a + c (f b)) = y := by
  simp [annex, Sub.mem_sup, Sub.mem_map]

theorem send (hx : x ∈ s) : f x ∈ annex f c s i :=
  mem.mpr ⟨0, Sub.zero_mem _, x, hx, 0, Sub.zero_mem _, by simp⟩

theorem conj_send (hx : x ∈ s) : c (f x) ∈ annex f c s i :=
  mem.mpr ⟨0, Sub.zero_mem _, 0, Sub.zero_mem _, x, hx, by simp⟩

theorem conj (hc : Involutive c) (hy : y ∈ annex f c s i) : c y ∈ annex f c s i := by
  obtain ⟨t, ht, a, ha, b, hb, rfl⟩ := mem.mp hy
  rw [map_add, map_add, hc, add_comm (c (f a))]
  exact mem.mpr ⟨_, c.mem_tau₀ ht, b, hb, a, ha, rfl⟩

theorem natural {A' B' : DG} (p : A.Hom A') (q : B.Hom B') {s' : A'.Sub}
    {f' : A'.Hom B'} {c' : B'.Hom B'} (hp : ∀ x ∈ s, p x ∈ s')
    (hf : ∀ x, q (f x) = f' (p x)) (hc : ∀ x, q (c x) = c' (q x))
    (hy : y ∈ annex f c s i) : q y ∈ annex f' c' s' i := by
  obtain ⟨t, ht, a, ha, b, hb, rfl⟩ := mem.mp hy
  rw [map_add, map_add, hc, hf, hf]
  exact mem.mpr ⟨_, q.mem_tau₀ ht, _, hp _ ha, _, hp _ hb, rfl⟩

/-- The high-degree images of f and cf are embedded and mutually disjoint. -/
def Separate (f : A.Hom B) (c : B.Hom B) (i : ℤ) : Prop :=
  ∀ ⦃j a b⦄, i < j → A.Deg j a → A.Deg j b → f a + c (f b) = 0 → a = 0 ∧ b = 0

namespace Separate

theorem mono (hs : Separate f c i) (h : i ≤ j) : Separate f c j :=
  fun _ _ _ k => hs (h.trans_lt k)

theorem tau (sep : Separate f c i) {a b : A} (h : f a + c (f b) ∈ B.tau i) :
    a ∈ A.tau i ∧ b ∈ A.tau i := by
  rw [mem_tau, mem_tau]
  rw [← forall_and]
  intro j
  rw [← forall_and]
  intro hj
  obtain ⟨h₁, h₂⟩ := h j hj
  rw [map_add, Hom.part_apply₀, Hom.part_apply₀, Hom.part_apply₀] at h₁
  rw [map_add, Hom.d_apply₀, Hom.d_apply₀, Hom.d_apply₀,
      map_add, Hom.part_apply₀, Hom.part_apply₀, Hom.part_apply₀] at h₂
  obtain ⟨x₁, y₁⟩ := sep hj (deg_part ..) (deg_part ..) h₁
  obtain ⟨x₂, y₂⟩ := sep hj (deg_part ..) (deg_part ..) h₂
  exact ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩

theorem comap (sep : Separate f c i) (h : A.tau i ≤ s) :
    (annex f c s i).comap f = s := by
  refine le_antisymm ?_ (fun _ hx => send hx)
  intro x hx
  obtain ⟨t, ht, a, ha, b, _, e⟩ := mem.mp (Sub.mem_comap.mp hx)
  have d : f (x-a) + c (f (-b)) = t := by
    rw [map_sub, map_neg, map_neg, ← e, add_comm (f a), ← add_assoc,
        add_sub_cancel_right, add_neg_cancel_right]
  have : x-a ∈ s := h (sep.tau (d.symm ▸ ht)).1
  simpa using s.add_mem this ha

theorem split {y : (annex f c s i).dg} (hj : i < j)
    (dy : (annex f c s i).dg.Deg j y) :
    ∃ a b : s.dg, s.dg.Deg j a ∧ s.dg.Deg j b ∧ f a + c (f b) = y := by
  obtain ⟨t, ht, a, ha, b, hb, e⟩ := mem.mp y.prop
  have q := (congrArg (B.part j) e).trans (Sub.dg_deg.mp dy).eq
  rw [map_add, (ht _ hj).1, zero_add, map_add, Hom.part_apply₀,
      Hom.part_apply₀, Hom.part_apply₀] at q
  exact ⟨s.dg.part j ⟨a, ha⟩, s.dg.part j ⟨b, hb⟩, deg_part .., deg_part .., q⟩

theorem canon (sep : Separate f c i) (h : s.Canon i) : (annex f c s i).Canon i := by
  refine ⟨tau_le, fun j hj => vanishes_H_iff.mpr (fun y dy cy => ?_)⟩
  obtain ⟨a, b, da, db, e⟩ := split hj dy
  have d := (congrArg B.d e).trans (Sub.dg_cycle.mp cy).eq
  rw [map_add, Hom.d_apply₀, Hom.d_apply₀, Hom.d_apply₀] at d
  obtain ⟨ca, cb⟩ := sep (by omega) (Sub.dg_deg.mp da).d (Sub.dg_deg.mp db).d d
  have ba := vanishes_H_iff.mp (h.bound hj) a da (Sub.dg_cycle.mpr ca)
  have bb := vanishes_H_iff.mp (h.bound hj) b db (Sub.dg_cycle.mpr cb)
  obtain ⟨a, rfl⟩ := ba
  obtain ⟨b, rfl⟩ := bb
  refine ⟨⟨f a + c (f b), Sub.add_mem _ (send a.prop) (conj_send b.prop)⟩, Sub.dg_ext ?_⟩
  change B.d (f a + c (f b)) = _
  rw [map_add, Hom.d_apply₀, Hom.d_apply₀, Hom.d_apply₀]
  exact e

end Separate

theorem good (inj : Injective f) (sep : Separate f c 0) (h : s.Canon i)
    (hneg : i < 0 → s = ⊥) : (annex f c s i).comap f = s ∧ (annex f c s i).Canon i := by
  rcases lt_or_ge i 0 with hi|hi
  · have e : annex f c s i = B.tau i := by simp [annex, hneg hi]
    rw [e]
    refine ⟨Sub.ext (fun _ => ⟨fun hx => h.tau_le ((f.mem_tau_iff₀ inj).mp hx), ?_⟩), tau_canon ..⟩
    rw [hneg hi, Sub.mem_bot]; rintro rfl; exact Sub.zero_mem _
  · exact ⟨(sep.mono hi).comap h.tau_le, (sep.mono hi).canon h⟩

end Annex

end DG
end BSD.Plate

/-!
# Layers between canonical steps
-/

namespace BSD.Plate

namespace DG

open Function
variable {A B C : DG} {i j k m n : ℤ} {s : A.Sub} {t : B.Sub} {x : A} {y : B}

theorem Hom.qi_layer {s₀ : A.Sub} {t₀ : B.Sub}
    (f : A.Hom B k) (hs : s₀ ≤ s) (ht : t₀ ≤ t)
    (h h₀)
    (q : (f.restrict s t h).QI) (q₀ : (f.restrict s₀ t₀ h₀).QI) :
    (f.layer s s₀ t t₀ h (fun x _ => h₀ x)).QI :=
  (Sub.ses_inclusion hs).triangle.qi_right (Sub.ses_inclusion ht).triangle
    _ _ _ (fun _ => rfl) (fun _ => (f.layer_π ..).symm) q₀ q

namespace Sub

variable {s₀ : A.Sub} (le : s₀ ≤ s)

theorem ι_H_incl (x) : s.ι.H ((inclusion le).H x) = s₀.ι.H x := by
  induction x using H_induction
  simp only [Hom.H_cl]
  rfl

include le

theorem Canon.ses (h : s₀.Canon i) :
    SES (inclusion le).H (s.π s₀).H := by
  have l := (ses_inclusion le).les
  have e : Injective (inclusion le).H :=
    fun _ _ e => h.injective (by rw [← ι_H_incl le, ← ι_H_incl le, e])
  refine ⟨e,l.middle,fun x => (l.right x).mp (e ?_)⟩
  rw [map_zero]
  exact (l.left _).mpr ⟨x,rfl⟩

theorem Canon.layer_single (h : s.Canon i) (h₀ : s₀.Canon (i-1)) :
    (s.layer s₀).H.Single i := by
  have e := h₀.ses le
  exact single_iff.mpr ⟨by
    rw [GE]
    intro j hj
    rw [vanishes_iff]
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [Hom.part_apply₀]
    apply (e.exact _).mpr
    have m : s.ι.H (s.dg.H.part j x) ∈ s₀.ι.H.range := by
      rw [h₀.range]
      exact (s.ι.H.deg₀ (deg_part ..)).mem_tau (by omega) (cycle_H ..)
    obtain ⟨y,d⟩ := m
    exact ⟨y,h.injective (by rwa [ι_H_incl le])⟩, h.bound.of_surjective _ e.surjective⟩

end Sub
end DG

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
