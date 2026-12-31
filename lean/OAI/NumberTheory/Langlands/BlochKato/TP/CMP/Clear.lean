module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Merfolk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.StarBed
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Switch

/-!
# Bounds and the critical window
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Clear

open Function

section
variable {R : Type} [Ring R] {A B C : DC R} {f : A ⟶d B} {g : B ⟶d C}

lemma h_zero_inj (s : DC.Short f g) (pb : B.Nonneg) (v : A.Van 0) :
    Injective (g.cycles 0) :=
  fun _ _ e => pb.inj (DC.inj_of_van (s.exact_H 0) v (by rw [g.H_mkH,g.H_mkH,e]))

lemma h_one_surj (s : DC.Short f g) (pc : C.Nonneg) (v : A.Van 1) :
    Surjective (g.cycles 0) := by
  intro x
  obtain ⟨b,h⟩ := DC.surj_of_van (s.exact_H_δ 0 1 rfl) v (C.mkH 0 x)
  obtain ⟨y,rfl⟩ := B.mkH_surjective 0 b
  exact ⟨y,pc.inj h⟩

lemma cochain_bij (f : A ⟶d B) (h : Bijective f.f) : Bijective (f.cycles 0) := by
  refine ⟨fun _ _ e => Subtype.ext (h.1 (congrArg Subtype.val e)), ?_⟩
  rintro ⟨y,e,k⟩
  obtain ⟨x,rfl⟩ := h.2 y
  exact ⟨⟨x,h.1 ((f.p_f 0 x).symm.trans e),h.1 (by rw [← f.d_f,map_zero]; exact k)⟩,rfl⟩
end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

variable (S)

/-- The reference nominal cycle. -/
def source (M : Coef) (k : Set (Paint K)) :
    S.nominal.val M →ₗ[S.E.R] ((S.F M).slot k 0).cycles 0 :=
  ((S.F M).rf _ 0).cycles 0 ∘ₗ ((S.F M).Wcycles 0).toLinearMap

lemma source_bij (M : Coef) {k} (n : k = ∅) :
    Bijective (source S M k) := by
  subst k
  exact (cochain_bij _ ((S.F M).rf_empty_bij 0)).comp ((S.F M).Wcycles 0).bijective

lemma free (U) : S.bed.Pays U 0 0 :=
  ⟨le_rfl,fun _ _ => S.P.allows_zero⟩

lemma wide_of {d : Paint K} (n : d.2 = 0) (w : ∀ i, 0 ≤ S.bed.w d i) :
    S.bed.Wide d :=
  ⟨0,n.symm ▸ free S _,fun i _ => by rw [Packets.bed_due,map_zero]; exact w i⟩

variable {S} (p : S.Primed)
include p

lemma spectator (M : Coef) {k paid u} (a : Arbor k paid u)
    {d : Paint K} {i : ℕ} (n : i ∉ u) (w : S.bed.w d i ≤ 0) :
    ((S.F M).slot k d).Van 0 := by
  obtain ⟨l,e,rfl,-,s⟩ := a
  refine (p.boost M).lower e {i} (by simpa using (mt (@s i) n)) ⟨0,⟨le_rfl,?_⟩,?_⟩ 0 (by simp)
  · intro r h
    have x : r.i = i := by simpa using h.1
    have y : r.j = i := by simpa using h.2
    exact (r.lt.ne (x.trans y.symm)).elim
  · simpa [Stage.bed]

lemma empty_cold (M : Coef) {d : Paint K} {i} (w : S.bed.w d i ≤ 0) :
    ((S.F M).slot ∅ d).Van 0 :=
  spectator p M (.nil (u:=∅)) (by simp) w

lemma base_wide : S.bed.Wide 0 :=
  wide_of S rfl (fun i => by rw [Bed.w_zero]; exact (p.pos i).le)

lemma white (M : Coef) {d} (w : S.bed.Wide d) :
    ((S.F M).slot ∅ d).Pure 0 := by
  apply ((p.loom M).pos.slot _ _).pure
  have h := (p.boost M).upper (l:=.nil) trivial ∅ (by simp) (d:=d) (by simpa using w)
  simpa using h

lemma critical (M : Coef) (i) {x} (n : 0 ≤ x) (wide : Pin.width x = S.b i)
    {k} (nil : k = ∅) :
    Bijective (((S.F M).cut k (tack K i x) 0).cycles 0) := by
  subst k
  have s := ((S.F M).monic_empty ((tack_nonneg K i).mpr n)).short 0
  have pos := (p.loom M).pos
  have z j : S.bed.w (0 - tack K i x) j = if i = j then 0 else S.b j := by
    rw [Bed.w_sub,Bed.w_zero,shift_tack,Finsupp.single_apply,wide]
    split
    · next e => rw [e]; exact sub_self _
    · exact sub_zero _
  refine ⟨h_zero_inj s (pos.slot _ _) (empty_cold p M (i:=i) (by simp only [z]; simp)),
    h_one_surj s (pos.slot _ _) (white p M (wide_of S ?_ ?_) 1 (by decide))⟩
  · simp [tack_eq]
  · intro j; rw [z]; exact ite_nonneg le_rfl (p.pos j).le

end Clear
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
