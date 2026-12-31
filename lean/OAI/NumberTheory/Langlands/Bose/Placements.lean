module

public import OAI.NumberTheory.Langlands.Bose.Window
public import OAI.NumberTheory.Langlands.Bose.Lens.LensSheet
public import OAI.NumberTheory.Langlands.Bose.ProfileMap
public import OAI.NumberTheory.Langlands.Bose.Label
public import OAI.NumberTheory.Langlands.Tensor.BasicOps
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # Tap, mask and label operations -/

@[expose] public section
noncomputable section

/-! ## Tap lists -/

namespace OAI.NumberTheory.Langlands.Bose

open Tensor

variable {E D A B : Type}

def moveEnd (φ : E → D) (e : AffineEnd E) : AffineEnd D :=
  (φ e.1, e.2)

@[simp] theorem moveEnd_fst (φ : E → D) (e : AffineEnd E) :
    (moveEnd φ e).1 = φ e.1 := rfl
@[simp] theorem moveEnd_snd (φ : E → D) (e : AffineEnd E) :
    (moveEnd φ e).2 = e.2 := rfl

variable [Monoid A] [Monoid B] {F : Type*} [FunLike F A B] [MonoidHomClass F A B]

def taps (b : ℝ) (l : List (AffineEnd E)) (y : A) : Sheet E A :=
  (l.map fun e => tap b e y).prod

theorem support_tap {b : ℝ} {e : AffineEnd E} {y : A} {s : Finset E} (h : e.1 ∈ s) :
    (tap b e y).support ⊆ s :=
  Sheet.support_single h

theorem support_taps {b : ℝ} {l : List (AffineEnd E)} {y : A} {s : Finset E}
    (h : ∀ e ∈ l, e.1 ∈ s) :
    (taps b l y).support ⊆ s := by
  refine Sheet.support_list_prod ?_
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ e he rfl
  exact support_tap (h e he)

variable (b : ℝ)

@[simp] theorem taps_nil (y : A) : taps (E := E) b [] y = 1 := rfl
@[simp] theorem taps_cons (e : AffineEnd E) (l) (y : A) :
    taps b (e :: l) y = tap b e y * taps b l y := rfl
@[simp] theorem taps_append (l k : List (AffineEnd E)) (y : A) :
    taps b (l ++ k) y = taps b l y * taps b k y := by
  simp only [taps, List.map_append, List.prod_append]

theorem map_tap (e : AffineEnd E) (y : A) (f : F) :
    (tap b e y).map f = tap b e (f y) := by
  simp only [tap, Sheet.map_mk, map_pow]

theorem map_taps (l : List (AffineEnd E)) (y : A) (f : F) :
    (taps b l y).map f = taps b l (f y) := by
  simp only [taps, Sheet.map_list_prod_hom, List.map_map, Function.comp_def, map_tap]

theorem place_tap (e : AffineEnd E) (y : A) (φ : E → D) :
    (tap b e y).place φ = tap b (moveEnd φ e) y :=
  Sheet.place_single ..

theorem place_taps (l : List (AffineEnd E)) (y : A) (φ : E → D) :
    (taps b l y).place φ = taps b (l.map (moveEnd φ)) y := by
  simp only [taps, Sheet.place_list_prod, List.map_map, Function.comp_def, place_tap]

end OAI.NumberTheory.Langlands.Bose

/-! ## Polynomial coefficient legs -/

namespace OAI.NumberTheory.Langlands.Bose

open Tensor Polynomial

variable {E D A B : Type} [CommSemiring A] [CommSemiring B]

def rootLeg (b : ℝ) (e : AffineEnd E) : Sheet E ℕ :=
  Sheet.mk (.single e.1 (fun n : ℕ => -(n * (e.2 / b)))) id

def extract (b : ℝ) (e : AffineEnd E) (x : Sheet E (Polynomial A)) : Sheet E A :=
  x.zipWith (rootLeg b e) fun f n => f.coeff n

theorem support_extract {b : ℝ} {e : AffineEnd E} {x : Sheet E (Polynomial A)} {s : Finset E}
    (he : e.1 ∈ s) (hx : x.support ⊆ s) :
    (extract b e x).support ⊆ s :=
  Sheet.support_zipWith hx (Sheet.support_single he)

variable (b : ℝ) (e : AffineEnd E) (x : Sheet E (Polynomial A))

theorem map_extract (f : A →+* B) :
    (extract b e x).map f = extract b e (x.map (mapRingHom f)) := by
  simp only [extract, Sheet.map_zipWith, Sheet.zipWith_map_left,
    coe_mapRingHom, coeff_map]

theorem place_rootLeg (φ : E → D) :
    (rootLeg b e).place φ = rootLeg b (moveEnd φ e) :=
  Sheet.place_single ..

theorem place_extract (φ : E → D) :
    (extract b e x).place φ = extract b (moveEnd φ e) (x.place φ) := by
  simp only [extract, Sheet.place_zipWith, place_rootLeg]

end OAI.NumberTheory.Langlands.Bose

/-! ## Mask placements and naturality -/

namespace OAI.NumberTheory.Langlands.Bose

open Tensor Polynomial _root_.MeasureTheory

variable {E F A B : Type} [CommRing A] [CommRing B]

def Clause.sites (c : Clause E) : List E :=
  c.endpoints.map Prod.fst

def Mask.sites : Mask E → List E
  | base c => c.sites
  | clip m c => m.sites ++ c.sites

def Lens.sites (l : Lens E) : List E :=
  l.masks.flatMap Mask.sites

theorem Clause.sites_map (c : Clause E) (φ : E → F) :
    (c.map (moveEnd φ)).sites = c.sites.map φ := by
  simp only [sites, endpoints_map, List.map_map]
  rfl

theorem Mask.sites_map (m : Mask E) (φ : E → F) :
    (m.map (moveEnd φ)).sites = m.sites.map φ := by
  induction m <;> simp_all only [map, sites, Clause.sites_map, List.map_append]

@[simp] theorem Lens.sites_nil : nil.sites = ([] : List E) := rfl
@[simp] theorem Lens.sites_cons (m : Mask E) (l : Lens E) :
    (l.cons m).sites = m.sites ++ l.sites := rfl

theorem Lens.sites_map (l : Lens E) (φ : E → F) :
    (l.map (moveEnd φ)).sites = l.sites.map φ := by
  induction l using Lens.inductionOn with
  | nil => rfl
  | cons m l ih => rw [map_cons, sites_cons, sites_cons, ih, Mask.sites_map, List.map_append]

theorem Mask.sheet_base (c : Clause Space) (b : ℝ) (y : A) :
    (base c).sheet b y = taps b c.endpoints y := by rw [sheet]; rfl

theorem Mask.sheet_clip (m : Mask Space) (c : Clause Space) (b : ℝ) (y : A) :
    (m.clip c).sheet b y =
      (extract b c.o (m.sheet b (C y + X) * taps b c.more X)).shift
        (-(∫ z, maskKernel m c z ∂(beta b))) := by
  rw [sheet]; rfl

theorem Mask.map_sheet (m : Mask Space) (b : ℝ) (y : A) (f : A →+* B) :
    (m.sheet b y).map f = m.sheet b (f y) := by
  induction m generalizing A B with
  | base => rw [sheet_base, sheet_base, map_taps]
  | clip m c ih =>
    rw [sheet_clip, sheet_clip, Sheet.map_shift, map_extract, Sheet.map_mul_hom, ih, map_taps,
      map_add, coe_mapRingHom, map_C, map_X]

theorem Mask.support_sheet (m : Mask Space) {b : ℝ} {y : A}
    {s : Finset Space} (h : ∀ z ∈ m.sites, z ∈ s) :
    (m.sheet b y).support ⊆ s := by
  induction m generalizing A with
  | base c =>
    rw [sheet_base]
    exact support_taps fun e he => h e.1 (List.mem_map.mpr ⟨e, he, rfl⟩)
  | clip m c ih =>
    have hc : ∀ e ∈ c.endpoints, e.1 ∈ s :=
      fun e he => h _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
    rw [sheet_clip, Sheet.support_shift]
    exact support_extract (hc _ (List.mem_cons_self ..)) (Sheet.support_mul
      (ih fun z hz => h _ (List.mem_append_left _ hz))
      (support_taps fun e he => hc e (List.mem_cons_of_mem _ he)))

theorem Lens.map_sheet (l : Lens Space) (b : ℝ) (y : A) (f : A →+* B) :
    (l.sheet b y).map f = l.sheet b (f y) := by
  induction l using Lens.inductionOn with
  | nil => rw [sheet_nil, sheet_nil, Sheet.map_one_hom]
  | cons m l ih => rw [sheet_cons, sheet_cons, Sheet.map_mul_hom, ih, Mask.map_sheet]

theorem Lens.support_sheet (l : Lens Space) {b : ℝ} {y : A}
    {s : Finset Space} (h : ∀ z ∈ l.sites, z ∈ s) :
    (l.sheet b y).support ⊆ s := by
  induction l using Lens.inductionOn with
  | nil => simp
  | cons m l ih =>
    exact Sheet.support_mul
      (m.support_sheet fun z hz => h _ (List.mem_append_left _ hz))
      (ih fun z hz => h _ (List.mem_append_right _ hz))

end OAI.NumberTheory.Langlands.Bose

/-! ## Translation of a lens -/

namespace OAI.NumberTheory.Langlands.Bose

open Tensor Polynomial _root_.MeasureTheory
open scoped RealInnerProductSpace

variable (w : Space)

def Mask.translate (m : Mask Space) (w : Space) : Mask Space :=
  m.map (moveEnd (w + ·))

def Lens.translate (l : Lens Space) (w : Space) : Lens Space :=
  l.map (moveEnd (w + ·))

theorem aff_translate (e : AffineEnd Space) (z : Space) :
    aff (moveEnd (w + ·) e) z = ⟪w, z⟫ + aff e z := by
  rw [aff, aff, moveEnd_fst, moveEnd_snd, inner_add_left, add_assoc]

theorem Mask.Valid.translate {m : Mask Space} (h : m.Valid) : (m.translate w).Valid :=
  h.map (φ := moveEnd (w + ·)) strictMono_id (fun _ => rfl)

theorem Mask.profile_translate (m : Mask Space) (z : Space) :
    (m.translate w).profile z = ⟪w, z⟫ + m.profile z :=
  m.profile_map (monotone_const.add monotone_id) (fun e => aff_translate w e z)

theorem Lens.Upgrade.translate {l : Lens Space} {f g}
    (h : l.Upgrade g f) :
    (l.translate w).Upgrade (fun z => ⟪w, z⟫ + g z) (fun z => ⟪w, z⟫ + f z) :=
  h.map id rfl (fun z r => ⟪w, z⟫ + r)
    (fun _ _ _ e => add_lt_add_right e _) (aff_translate w)

theorem maskKernel_translate (m : Mask Space) (c : Clause Space) :
    maskKernel (m.map (moveEnd (w + ·))) (c.map (moveEnd (w + ·))) = maskKernel m c := by
  funext z
  have hu : Monotone (fun r => ⟪w, z⟫ + r) := monotone_const.add monotone_id
  have ha := fun e => aff_translate w e z
  rw [maskKernel, maskKernel, m.profile_map hu ha, c.profile_map hu ha,
    Clause.o_map, aff_translate, ← add_max, add_sub_add_left_eq_sub]

variable {A : Type} [CommRing A]

theorem Mask.sheet_translate (m : Mask Space) (b : ℝ) (y : A) :
    (m.translate w).sheet b y = (m.sheet b y).place (w + ·) := by
  unfold translate
  induction m generalizing A with
  | base =>
    rw [map, sheet_base, sheet_base, place_taps, Clause.endpoints_map]
  | clip m c ih =>
    rw [map, sheet_clip, sheet_clip, Sheet.place_shift, place_extract, Sheet.place_mul,
      place_taps, ih, maskKernel_translate, Clause.o_map, Clause.more_map]

theorem Lens.sheet_translate (l : Lens Space) (b : ℝ) (y : A) :
    (l.translate w).sheet b y = (l.sheet b y).place (w + ·) := by
  induction l using Lens.inductionOn with
  | nil => rw [translate, map_nil, sheet_nil, Sheet.place_one]
  | cons m l ih =>
    change ((l.translate w).cons (m.translate w)).sheet b y = _
    rw [sheet_cons, sheet_cons, ih, Mask.sheet_translate, Sheet.place_mul]

end OAI.NumberTheory.Langlands.Bose

/-! ## Window placements and naturality -/

namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open scoped Classical

variable {A A' : Type} [CommRing A] [CommRing A']

def windowSites (B : Body) (f : ℂ → ℝ) : Finset Space :=
  (windowLens B f).sites.toFinset

theorem support_window (b : ℝ) (B : Body) (f : ℂ → ℝ) (y : A) :
    (window b B f y).support ⊆ windowSites B f :=
  Lens.support_sheet _ (fun _ => List.mem_toFinset.mpr)

theorem first_windowSites {B : Body} {f : ℂ → ℝ} {z : Space}
    (h : z ∈ windowSites B f) : z.fst = 0 := by
  rw [windowSites, List.mem_toFinset, windowLens] at h
  split at h
  · exact (List.not_mem_nil h).elim
  · change z ∈ ((Lens.get B f).map (moveEnd (pt 0))).sites at h
    rw [Lens.sites_map] at h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl

theorem map_window {F : Type*} [FunLike F A A'] [RingHomClass F A A']
    (b : ℝ) (B : Body) (f : ℂ → ℝ) (y : A) (g : F) :
    (window b B f y).map g = window b B f (g y) :=
  Lens.map_sheet _ b y (g : A →+* A')

end OAI.NumberTheory.Langlands.Bose

/-! ## Label placements and naturality -/

namespace OAI.NumberTheory.Langlands.Bose

open Tensor

variable {E D K K' L L' ι : Type} [Finite ι] [CommSemiring K] [CommSemiring K']

theorem support_label {z : E} {f : L → ι} {s : Finset E} (h : z ∈ s) :
    (label (K := K) z f).support ⊆ s :=
  Sheet.support_single h

theorem support_labels (s : Finset E) (f : L → ι) :
    (labels (K := K) s f).support ⊆ s :=
  Sheet.support_prod _ _ (fun _ hx => support_label hx)

theorem place_label (z : E) (f : L → ι) (φ : E → D) :
    (label (K := K) z f).place φ = label (φ z) f :=
  Sheet.place_single ..

theorem place_labels [DecidableEq D] (s : Finset E) (f : L → ι)
    {φ : E → D} (h : Function.Injective φ) :
    (labels (K := K) s f).place φ = labels (s.image φ) f := by
  simp only [labels, Sheet.place_prod, place_label, Finset.prod_image h.injOn]

variable {F : Type*} [FunLike F K K'] [MonoidWithZeroHomClass F K K']

theorem map_label (z : E) (f : L → ι) (g : F) (e : L' → L) :
    (label z f).map (fun v l => g (v (e l))) = label z (f ∘ e) := by
  simp only [label, Sheet.map_mk, apply_ite g, map_zero, map_one, Function.comp_apply]

theorem map_labels (s : Finset E) (f : L → ι) (g : F) (e : L' → L) :
    (labels s f).map (fun v l => g (v (e l))) = labels s (f ∘ e) := by
  let h : (L → K) →* (L' → K') :=
    { toFun := fun v l => g (v (e l))
      map_one' := funext fun _ => map_one g
      map_mul' := fun _ _ => funext fun _ => map_mul g .. }
  exact (Sheet.map_prod_hom s (label · f) h).trans (Finset.prod_congr rfl
    fun z _ => map_label z f g e)

theorem labels_precomp (s : Finset E) (f : L → ι) (e : L' → L) :
    (labels (K := K) s f).map (fun v => v ∘ e) = labels s (f ∘ e) :=
  map_labels s f (RingHom.id K) e

end OAI.NumberTheory.Langlands.Bose
