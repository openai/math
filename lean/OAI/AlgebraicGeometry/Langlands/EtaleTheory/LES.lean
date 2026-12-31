module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CxBasic
public import Mathlib.Algebra.Exact.Basic

/-! # Short and long exact sequences -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function

structure ShortExact {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    (f : M →+ N) (g : N →+ P) : Prop where
  inj : Injective f
  exact : Exact f g
  surj : Surjective g

namespace Cx

variable {A B C : Cx}

/-- Short exact sequence. -/
def SES (f : A.Hom B) (g : B.Hom C) : Prop :=
  ∀ i, ShortExact (f.f i) (g.f i)

namespace SES

variable {f : A.Hom B} {g : B.Hom C} (s : SES f g) {i : ℕ}

include s

lemma comp (x : A.X i) : g.f i (f.f i x) = 0 :=
  (s i).exact.apply_apply_eq_zero x

lemma cocycle_of {x : A.X i} (h : B.d i (f.f i x) = 0) : A.d i x = 0 :=
  (s _).inj (by rw [← f.comm, h, map_zero])

lemma exists_lift {z : C.X i} (hz : C.d i z = 0) :
    ∃ (y : B.X i) (x : A.cycles (i+1)), g.f i y = z ∧ f.f _ x = B.d i y := by
  obtain ⟨y, rfl⟩ := (s i).surj z
  rw [g.comm] at hz
  obtain ⟨x, hx⟩ := ((s _).exact _).mp hz
  exact ⟨y, ⟨x, s.cocycle_of (by rw [hx, d_d])⟩, rfl, hx⟩

lemma exists_value (z : C.cycles i) :
    ∃ c : A.H (i+1), ∀ (y : B.X i) (x : A.cycles (i+1)),
      g.f i y = z → f.f _ x = B.d i y → c = A.π _ x := by
  obtain ⟨y, x, hy, hx⟩ := s.exists_lift z.2
  refine ⟨A.π _ x, fun y' x' hy' hx' => ?_⟩
  obtain ⟨t, ht⟩ := ((s i).exact (y - y')).mp (by rw [map_sub, hy, hy', sub_self])
  have : x - x' = A.dCycles i t := by
    apply Subtype.ext
    change x.val - x'.val = A.d i t
    apply (s _).inj
    rw [map_sub, hx, hx', ← f.comm, ht, map_sub]
  rw [← sub_eq_zero, ← map_sub, this]
  exact A.cls_d _

def value (i : ℕ) : C.cycles i →+ A.H (i+1) :=
  .mk' (fun z => (s.exists_value z).choose) fun z z' => by
    obtain ⟨y, x, hy, hx⟩ := s.exists_lift z.2
    obtain ⟨y', x', hy', hx'⟩ := s.exists_lift z'.2
    rw [(s.exists_value z).choose_spec y x hy hx,
      (s.exists_value z').choose_spec y' x' hy' hx', ← map_add]
    apply (s.exists_value _).choose_spec (y + y')
    · rw [map_add, hy, hy']; rfl
    · change f.f _ (x.val + x'.val) = _
      rw [map_add, map_add, hx, hx']

lemma value_zero (z : C.cycles i) (y : B.X i) (hy : g.f i y = z)
    (h : B.d i y = 0) : s.value i z = 0 :=
  ((s.exists_value z).choose_spec y 0 hy ((map_zero _).trans h.symm)).trans (map_zero _)

/-- Connecting homomorphism. -/
def δ (i : ℕ) : C.H i →+ A.H (i+1) :=
  C.lift (s.value i) (by
    cases i with
    | zero => trivial
    | succ i =>
      intro z
      obtain ⟨y, rfl⟩ := (s i).surj z
      exact s.value_zero _ _ (g.comm i y).symm (B.d_d ..))

lemma δ_cls (z : C.X i) (hz) (y : B.X i) (x : A.X (i+1))
    (hy : g.f i y = z) (hx : f.f _ x = B.d i y) :
    s.δ i (C.cls z hz) = A.cls x (s.cocycle_of (by rw [hx, d_d])) :=
  (s.exists_value ⟨z, hz⟩).choose_spec y _ hy hx

lemma injective : Injective (f.H 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a
  induction a using Cx.induction with
  | cls x hx =>
    rw [Hom.H_cls]
    intro h
    obtain rfl : x = 0 := (s 0).inj ((B.eq_zero_of_cls h).trans (map_zero _).symm)
    exact A.cls_zero

lemma exact_right (i : ℕ) : Exact (g.H i) (s.δ i) := by
  intro c
  constructor
  · induction c using Cx.induction with
    | cls z hz =>
      intro h
      obtain ⟨y, x, hy, hx⟩ := s.exists_lift hz
      rw [s.δ_cls z hz y x hy hx] at h
      obtain ⟨t, ht⟩ := A.exact_of_cls h
      refine ⟨B.cls (y - f.f i t) (by rw [map_sub, f.comm, ht, hx, sub_self]), ?_⟩
      rw [Hom.H_cls]
      exact C.cls_congr (by rw [map_sub, s.comp, sub_zero, hy])
  · rintro ⟨b, rfl⟩
    induction b using Cx.induction with
    | cls y hy => exact s.value_zero ⟨_, g.cocycle hy⟩ y rfl hy

lemma exact_left (i : ℕ) : Exact (s.δ i) (f.H (i+1)) := by
  intro a
  constructor
  · induction a using Cx.induction with
    | cls x hx =>
      rw [Hom.H_cls]
      intro h
      obtain ⟨y, hy⟩ := B.exact_of_cls h
      refine ⟨C.cls (g.f i y) (by rw [g.comm, hy, s.comp]), ?_⟩
      exact s.δ_cls _ _ y x rfl hy.symm
  · rintro ⟨c, rfl⟩
    induction c using Cx.induction with
    | cls z hz =>
      obtain ⟨y, x, hy, hx⟩ := s.exists_lift hz
      rw [s.δ_cls z hz y x hy hx, Hom.H_cls]
      exact (B.cls_congr hx).trans (B.cls_d y)

lemma exact_middle (i : ℕ) : Exact (f.H i) (g.H i) := by
  intro b
  constructor
  · intro h
    obtain ⟨y, hy, rfl, hy'⟩ : ∃ y hy, b = B.cls y hy ∧ g.f i y = 0 := by
      induction b using Cx.induction with
      | cls y hy =>
        rw [Hom.H_cls] at h
        cases i with
        | zero => exact ⟨y, hy, rfl, C.eq_zero_of_cls h⟩
        | succ i =>
          obtain ⟨z, hz⟩ := C.exact_of_cls h
          obtain ⟨t, rfl⟩ := (s i).surj z
          refine ⟨y - B.d i t, by rw [map_sub, hy, d_d, sub_self], ?_, ?_⟩
          · rw [B.cls_sub y _ hy (B.d_d ..), cls_d, sub_zero]
          · rw [map_sub, ← g.comm, hz, sub_self]
    obtain ⟨x, rfl⟩ := ((s i).exact y).mp hy'
    exact ⟨A.cls x (s.cocycle_of hy), rfl⟩
  · rintro ⟨a, rfl⟩
    induction a using Cx.induction with
    | cls x hx =>
      rw [Hom.H_cls, Hom.H_cls]
      exact (C.cls_congr (s.comp x)).trans C.cls_zero

lemma naturality {A' B' C' : Cx} {f' : A'.Hom B'} {g' : B'.Hom C'}
    (s' : SES f' g') (u : A.Hom A') (v : B.Hom B') (w : C.Hom C')
    (hu : ∀ i x, f'.f i (u.f i x) = v.f i (f.f i x))
    (hv : ∀ i y, g'.f i (v.f i y) = w.f i (g.f i y)) (c : C.H i) :
    s'.δ i (w.H i c) = u.H _ (s.δ i c) := by
  induction c using Cx.induction with
  | cls z hz =>
    obtain ⟨y, x, hy, hx⟩ := s.exists_lift hz
    rw [s.δ_cls z hz y x hy hx, Hom.H_cls, Hom.H_cls]
    exact s'.δ_cls _ _ (v.f i y) _ (by rw [hv, hy]) (by rw [hu, hx, v.comm])

end SES

end Cx

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
