module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Factor.Reel

/-!
# The filtration of folded cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter SharedCat.FM
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}
variable {S : Series σ} {a b : Block I} {t : Stats C}
variable {ι : Type} [Fintype ι]
variable {m i j k : ℤ}

namespace Factor

variable {μ : Mass C}

lemma grade_zero (U V : Subobject X) (x) :
    ap (U.gradeπ V) x = 0 ↔ ap V.arrow x ∈ U := by
  rw [← mem_kernelSubobject, Subobject.kernel_gradeπ, mem_pull]

section
variable [Uncountable I] [S.Bond C] {D : Act σ Z}

lemma via {f : X ⟶ Y} {g : X ⟶ Z} (hf : A.Eqv B ∅ f) (hg : A.Eqv D ∅ g)
    (ex : S.Exact μ D) [Epi f] (ker : ∀ x, ap g x = 0 → ap f x = 0) :
    S.Exact μ B := by
  let U := imageSubobject g
  obtain ⟨p,e⟩ := through_image U g (fun x => (mem_imageSubobject ..).mpr ⟨_,rfl⟩)
  have : Epi p := by
    rw [FM.epi_iff_surjective]
    intro y
    obtain ⟨x,hx⟩ := (mem_imageSubobject ..).mp (arrow_mem U y)
    exact ⟨x, injective_ap U.arrow (by rw [← ap_comp, e, hx])⟩
  exact (ex.sub hg.image).descend (hg.image.arrow.cancel_right (by rw [e]; exact hg)) hf
    (fun x hx => ker x (by rw [← e, ap_comp, hx, map_zero])) (surjective_ap _)

/-- Increasing the image filtration one step. -/
lemma increase {U T : Subobject X} (u : A.Inv ∅ U) (t : A.Inv ∅ T) (le : U ≤ T)
    {f : X ⟶ Y} (hf : A.Eqv B ∅ f) (v : B.Valid ∅) (ih : S.Exact μ (B.sub (U.push f)))
    {g : (T : C) ⟶ Z} (hg : (A.sub T).Eqv D ∅ g) (ex : S.Exact μ D)
    (ker : ∀ x, ap g x = 0 → ap f (ap T.arrow x) ∈ U.push f) :
    S.Exact μ (B.sub (T.push f)) := by
  let V := U.push f
  let W := T.push f
  have l := u.push hf
  have r := t.push hf
  obtain ⟨p,e⟩ := through_image W (T.arrow ≫ f) (fun x =>
    (mem_push ..).mpr ⟨_, arrow_mem T x, by rw [ap_comp]⟩)
  have hp : (A.sub T).Eqv (B.sub W) ∅ p :=
    r.arrow.cancel_right (by rw [e]; exact t.arrow.comp hf)
  have : Epi p := by
    rw [FM.epi_iff_surjective]
    intro y
    obtain ⟨x,hx,k⟩ := (mem_push ..).mp (arrow_mem W y)
    obtain ⟨z,rfl⟩ := mem_iff.mp hx
    exact ⟨z, injective_ap W.arrow (by rw [← ap_comp, e, ap_comp, k])⟩
  refine Series.Exact.mid (l.short_grade r (Subobject.push_mono _ le)) (v.sub r) ih ?_
  refine via (hp.comp (l.gradeπ r)) hg ex fun x hx => ?_
  rw [ap_comp, grade_zero, ← ap_comp, e, ap_comp]
  exact ker x hx

end

namespace Reel

variable (F : Reel σ C b m)
local notation "P" => F.period

/-- A residue in one slot. Any family of cycles in the slot
has an equivariant map to an exact coefficient object, such that
vanishing in the latter implies the cycle is a boundary. -/
def Fine (S : Series σ) (μ : Mass C) (i : ℤ) : Prop :=
  ∀ ⦃Y : C⦄ ⦃B : Act σ Y⦄ (p : Y ⟶ F.X i), B.Eqv (F.A i) ∅ p →
    (∀ y, ap (F.d i (i+1)) (ap p y) = 0) →
    ∃ (Z : C) (D : Act σ Z) (g : Y ⟶ Z),
      B.Eqv D ∅ g ∧ S.Exact μ D ∧
      ∀ y, ap g y = 0 → ∃ x, ap (F.d (i-1) i) x = ap p y

def readCycle (i) : ((P).cyc : C) ⟶ F.X i := (P).ι ≫ F.slot i

lemma cv (i) : (P).onCyc.Eqv (F.A i) ∅ (F.readCycle i) :=
  ((P).inv.arrow.comp (F.slotv i)).empty

/-- Cycles supported through i. -/
def Cut (i : ℤ) (x : El ((P).cyc : C)) : Prop :=
  ∀ j : ℤ, i < j → ap (F.readCycle j) x = 0

lemma cut_cycle {x} (h : F.Cut i x) :
    ap (F.d i (i+1)) (ap (F.readCycle i) x) = 0 := by
  have zero : ap F.q (ap (P).ι x) = 0 :=
    (mem_kernelSubobject ..).mp (arrow_mem (P).cyc x)
  have e := F.slot_q (ap (P).ι x) i _ rfl
  have w := h (i+1) (by omega)
  rw [readCycle, ap_comp] at w ⊢
  erw [zero, w, map_zero, map_zero, zero_add] at e
  rw [eq_comm,neg_eq_zero] at e
  erw [← alt_alt (i+1) (ap (F.d _ _) _),e,map_zero]

lemma shave (hi : i < m) {x} (h : F.Cut (i+1) x)
    (y) (hy : ap (F.d i (i+1)) y = ap (F.readCycle (i+1)) x) :
    ∃ x', F.Cut i x' ∧ ap (P).π x' = ap (P).π x := by
  obtain ⟨z,hz⟩ := F.place hi (-alt (i+1) y)
  refine ⟨x - ap (P).edge z, ?_, ?_⟩
  · intro j hj
    rw [map_sub, sub_eq_zero]
    have e : ap (F.readCycle j) (ap (P).edge z) =
        ap (F.slot j) (ap F.q z) := by
      rw [readCycle, ap_comp, Period.ap_edge]
      rfl
    rcases lt_or_eq_of_le (show i+1 ≤ j by omega) with gt|rfl
    · rw [e, h j gt, F.slot_q _ (j-1) _ (by omega),
        hz.2 j (by omega), hz.2 (j-1) (by omega)]
      simp
    · rw [e, F.slot_q _ i _ rfl, hz.2 (i+1) (by omega), hz.1]
      simp [map_alt,hy]
  · rw [map_sub, ((P).ap_π ..).mpr ⟨_,rfl⟩, sub_zero]

variable [Uncountable I] [S.Bond C]

lemma filtered (fine : ∀ i ≤ m, F.Fine S μ i) (j : ℤ) :
    j ≤ m → ∀ T, (P).onCyc.Inv ∅ T → (∀ x, x ∈ T ↔ F.Cut j x) →
      S.Exact μ ((P).co.sub (T.push (P).π)) := by
  have p := (P).eqvπ.empty
  have v := (P).validCo.empty
  refine Series.up_induction 0 ?_ ?_ j
  · intro i hi _ T t h
    refine S.exact_of_zero _ (v.sub (t.push p)) (μ.ext.len_of_isZero ?_)
    rw [FM.isZero_iff]
    intro z
    obtain ⟨x,hx,e⟩ := (mem_push ..).mp (arrow_mem _ z)
    have : x = 0 := by
      apply injective_ap (P).ι
      rw [map_zero]
      refine F.ext fun j => ?_
      rw [map_zero]
      rcases le_or_gt j i with le|lt
      · exact F.low (by omega) _
      erw [← ap_comp]
      exact (h x).mp hx j lt
    apply injective_ap (T.push _).arrow
    rw [map_zero, ← e, this, map_zero]
  intro i ih hi T t h
  let U := T ⊓ kernelSubobject (F.readCycle (i+1))
  have u := t.inf (F.cv (i+1)).kernel
  have mem (x) : x ∈ U ↔ F.Cut i x := by
    unfold U
    rw [mem_inf, h, mem_kernelSubobject]
    constructor
    · rintro ⟨a,b⟩ j hj
      rcases lt_or_eq_of_le (show i+1 ≤ j by omega) with gt|rfl
      · exact a j gt
      · exact b
    · exact fun hx => ⟨fun j hj => hx _ (by omega), hx _ (by omega)⟩
  have cut (x) := (h _).mp (arrow_mem T x)
  obtain ⟨Z,D,f,hf,ex,boundary⟩ := fine _ hi _
    (t.arrow.comp (F.cv (i+1))) (fun x => by rw [ap_comp]; exact F.cut_cycle (cut x))
  refine increase u t inf_le_left p v (ih (by omega) U u mem) hf ex fun x hx => ?_
  rw [add_sub_cancel_right] at boundary
  obtain ⟨y,hy⟩ := boundary x hx
  rw [ap_comp] at hy
  obtain ⟨w,m,e⟩ := F.shave (by omega) (cut x) y hy
  exact (mem_push ..).mpr ⟨w,(mem _).mpr m,e⟩

lemma exact_fold (fine : ∀ i ≤ m, F.Fine S μ i) : S.Exact μ (P).co := by
  let T := (⊤ : Subobject ((P).cyc : C))
  have inv : (P).onCyc.Inv ∅ T := .top
  have h := F.filtered fine m le_rfl T inv (fun x =>
    ⟨fun _ j hj => by erw [readCycle, ap_comp, F.high hj], fun _ => mem_top x⟩)
  let U := T.push (P).π
  have : Epi U.arrow := by
    rw [FM.epi_iff_surjective]
    intro z
    obtain ⟨x,rfl⟩ := surjective_ap (P).π z
    exact mem_iff.mp ((mem_push ..).mpr ⟨x,mem_top _,rfl⟩)
  exact h.epi (inv.push (P).eqvπ.empty).arrow

end Reel

end Factor

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
