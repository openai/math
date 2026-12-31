module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

noncomputable section

open Function

/-!
# Cubical diagrams on a convex part of the face poset

Faces are finsets. The indexing set need not be finite. Regard a diagram zero
outside its "live" faces. Thus morphisms changing shape still make sense and
commute with all restrictions (after zero padding).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open DC

/-- A diagram with restrictions between live faces. -/
structure Cell (R : Type) [Ring R] (ι : Type) where
  live : Finset ι → Prop
  X : (s : Finset ι) → live s → DC R
  res : ∀ {s t : Finset ι}, s ⊆ t → ∀ h k, X s h ⟶d X t k
  convex : ∀ {s t u : Finset ι}, s ⊆ t → t ⊆ u → live s → live u → live t
  res_self : ∀ (s : Finset ι) h x, (res (show s ⊆ s from le_rfl) h h).f x = x
  res_res : ∀ {s t u : Finset ι} (a : s ⊆ t) (b : t ⊆ u) h k l x,
    (res b k l).f ((res a h k).f x) = (res (a.trans b) h l).f x

namespace Cell

variable {R : Type} [Ring R] {ι : Type}

attribute [simp] res_self

/-- Full diagram, zero outside the live faces. At a face, cochains have an
extra argument `⟨h⟩` for `h` : the face is live. -/
abbrev full (C : Cell R ι) (s : Finset ι) : DC R := pad (C.X s)

variable {s t u : Finset ι}

def arr (C : Cell R ι) (a : s ⊆ t) : C.full s ⟶d C.full t :=
  padMap _ _ (C.res a)

theorem arr_f (C : Cell R ι) (a : s ⊆ t) (h : C.live s) (k : C.live t)
    (x : C.full s) :
    (C.arr a).f x ⟨k⟩ = (C.res a h k).f (x ⟨h⟩) :=
  padMap_f _ h k x

theorem dead (C : Cell R ι) (h : ¬ C.live s) : Subsingleton (C.full s) :=
  subsingleton_pad _ h

theorem arr_dead (C : Cell R ι) (a : s ⊆ t) (h : ¬ C.live s) (x : C.full s) :
    (C.arr a).f x = 0 := by rw [(C.dead h).elim x 0, map_zero]

@[simp] theorem arr_self (C : Cell R ι) (x : C.full s) :
    (C.arr (le_rfl : s ⊆ s)).f x = x := by
  funext ⟨h⟩
  rw [C.arr_f _ h, C.res_self]

theorem arr_arr (C : Cell R ι) (a : s ⊆ t) (b : t ⊆ u) (x : C.full s) :
    (C.arr b).f ((C.arr a).f x) = (C.arr (a.trans b)).f x := by
  by_cases h : C.live s
  · funext ⟨l⟩
    rw [C.arr_f _ (C.convex a b h l), C.arr_f _ h, C.arr_f _ h, C.res_res]
  · rw [C.arr_dead _ h, C.arr_dead _ h, map_zero]

/-- Natural transformation (with both diagrams considered zero outside). -/
@[ext] structure Hom (C D : Cell R ι) where
  map : ∀ s, C.full s ⟶d D.full s
  natural : ∀ {s t : Finset ι} (a : s ⊆ t) x,
    (D.arr a).f ((map s).f x) = (map t).f ((C.arr a).f x)

scoped infixr:25 " ⟶c " => Hom

variable {C D E : Cell R ι}

def id (C : Cell R ι) : C ⟶c C :=
  ⟨fun _ ↦ DC.id _, fun _ _ ↦ rfl⟩

@[simp] theorem id_map (C : Cell R ι) (s) : C.id.map s = DC.id _ := rfl

instance : Zero (C ⟶c D) := ⟨⟨fun _ ↦ 0, by simp⟩⟩

namespace Hom

@[simp] theorem zero_map (s) : (0 : C ⟶c D).map s = 0 := rfl

def comp (g : D ⟶c E) (f : C ⟶c D) : C ⟶c E :=
  ⟨fun s ↦ (g.map s).comp (f.map s), by simp [natural]⟩

@[simp] theorem comp_map (g : D ⟶c E) (f : C ⟶c D) (s) :
    (g.comp f).map s = (g.map s).comp (f.map s) := rfl

def app (f : C ⟶c D) (s : Finset ι) (h : C.live s) (k : D.live s) : C.X s h ⟶d D.X s k :=
  (padEval _ k).comp ((f.map s).comp (padIn _ h))

theorem map_f (f : C ⟶c D) (h : C.live s) (k : D.live s) (x : C.full s) :
    (f.map s).f x ⟨k⟩ = (f.app s h k).f (x ⟨h⟩) := rfl

theorem map_dead (f : C ⟶c D) (h : ¬ C.live s) (x : C.full s) :
    (f.map s).f x = 0 := by rw [(C.dead h).elim x 0, map_zero]

theorem app_natural (f : C ⟶c D) (a : s ⊆ t) (h : C.live s) (k : D.live s)
    (l : C.live t) (m : D.live t) (x) :
    (D.res a k m).f ((f.app s h k).f x) = (f.app t l m).f ((C.res a h l).f x) := by
  have e := congrFun (f.natural a (fun _ ↦ x)) ⟨m⟩
  rw [D.arr_f _ k, f.map_f h, f.map_f l, C.arr_f _ h] at e
  exact e

theorem ext_app {f g : C ⟶c D} (e : ∀ s h k, f.app s h k = g.app s h k) : f = g := by
  apply Hom.ext
  funext s
  apply DC.Hom.ext
  apply LinearMap.ext
  intro x
  by_cases h : C.live s
  · funext ⟨k⟩
    rw [f.map_f h, g.map_f h, e]
  · rw [f.map_dead h, g.map_dead h]

end Hom

/-- Typical sufficient criterion on shapes for naturality to be automatic
at squares with some dead vertex. -/
abbrev Compatible (C D : Cell R ι) : Prop :=
  ∀ {s t : Finset ι}, s ⊆ t → C.live s → D.live t → D.live s ∧ C.live t

theorem compatible_of_same {C D : Cell R ι} (h : ∀ s, C.live s ↔ D.live s) :
    C.Compatible D :=
  fun _ hs ht ↦ ⟨(h _).mp hs, (h _).mpr ht⟩

/-- Define a morphism between shape-compatible diagrams. -/
def Hom.mkCompat (C D : Cell R ι) (hc : C.Compatible D)
    (f : ∀ s h k, C.X s h ⟶d D.X s k)
    (hf : ∀ {s t : Finset ι} (a : s ⊆ t) h k l m x,
      (D.res a k m).f ((f s h k).f x) = (f t l m).f ((C.res a h l).f x)) :
    C ⟶c D where
  map s := padMap _ _ (f s)
  natural {s t} a x := by
    by_cases h : C.live s
    · funext ⟨m⟩
      obtain ⟨k, l⟩ := hc a h m
      rw [D.arr_f _ k, padMap_f _ h, padMap_f _ l, C.arr_f _ h, hf _ h k l m]
    · rw [(C.dead h).elim x 0]; simp

@[simp] theorem Hom.mkCompat_app (C D : Cell R ι) (hc : C.Compatible D)
    (f hf s h k) : (Hom.mkCompat C D @hc f hf).app s h k = f s h k := by
  apply DC.Hom.ext; apply LinearMap.ext
  intro x
  exact padMap_f (f s) h k (fun _ ↦ x)

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Horizontal differential of a cube
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace Cell

variable {R : Type} [Ring R] {ι : Type}

variable [LinearOrder ι]
open DC Finset

/-- Sign of erasing i in s, for vertices in increasing order. -/
def sign (s : Finset ι) (i : ι) : ℤ := alt #{j ∈ s | j < i}

variable {s : Finset ι} {i j : ι}

theorem sign_erase_of_lt (hi : i ∈ s) (h : i < j) :
    sign (s.erase i) j = -sign s j := by
  have e := card_erase_add_one (mem_filter.mpr ⟨hi, h⟩ : i ∈ {k ∈ s | k < j})
  unfold sign
  rw [filter_erase, ← e, Nat.cast_add, Nat.cast_one, alt_add_one, neg_neg]

theorem sign_erase_of_ge (h : j ≤ i) :
    sign (s.erase i) j = sign s j := by
  unfold sign
  rw [filter_erase, erase_eq_of_notMem (by simp [not_lt.mpr h])]

theorem sign_sign (hi : i ∈ s) (hj : j ∈ s) (h : i ≠ j) :
    sign s i * sign (s.erase i) j = -(sign s j * sign (s.erase j) i) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sign_erase_of_lt hi h, sign_erase_of_ge h.le, mul_neg, mul_comm]
  · rw [sign_erase_of_lt hj h, sign_erase_of_ge h.le, mul_neg, neg_neg, mul_comm]

variable (C : Cell R ι)

/-- Module of total cochains (element at s: cochain of C.full s). -/
abbrev cochains : Ob R := Ob.pi (fun t ↦ (C.full t).ob)

/-- Horizontal differential. -/
def hor : (no_index (C.cochains : Type)) →ₗ[R] (no_index (C.cochains : Type)) :=
  LinearMap.pi fun s ↦ ∑ i ∈ s,
    sign s i • (C.arr (erase_subset i s)).f.comp (LinearMap.proj (s.erase i))

theorem hor_apply (x : C.cochains) (s : Finset ι) :
    C.hor x s = ∑ i ∈ s, sign s i • (C.arr (erase_subset i s)).f (x (s.erase i)) := by
  simp [hor, LinearMap.sum_apply]

omit [LinearOrder ι] in
theorem arr_congr {t t' : Finset ι} (e : t = t') (a : t ⊆ s) (b : t' ⊆ s)
    (x : C.cochains) : (C.arr a).f (x t) = (C.arr b).f (x t') := by
  subst t'; rfl

theorem hor_hor (x : C.cochains) : C.hor (C.hor x) = 0 := by
  funext s
  change _ = (0 : C.full s)
  simp only [hor_apply, map_sum, map_zsmul, smul_sum, ← mul_smul, C.arr_arr]
  rw [sum_sigma']
  refine sum_involution (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨i, j⟩ h
    rw [mem_sigma, mem_erase] at h
    dsimp only
    rw [sign_sign h.1 h.2.2 (Ne.symm h.2.1), neg_smul, neg_add_eq_zero]
    exact congrArg (_ • ·) (C.arr_congr erase_right_comm _ _ x)
  · rintro ⟨i, j⟩ h _ e
    rw [mem_sigma, mem_erase] at h
    exact h.2.1 (congrArg Sigma.fst e)
  · rintro ⟨i, j⟩ h
    rw [mem_sigma, mem_erase] at h ⊢
    exact ⟨h.2.2, Ne.symm h.2.1, h.1⟩

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Cellular totalization and morphisms
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace Cell

variable {R : Type} [Ring R] {ι : Type}

open DC Finset

variable (C : Cell R ι)

/-- Vertical complex. -/
abbrev vertical : DC R := pi (fun s ↦ (C.full s).shift (- (#s : ℤ)))

theorem vertical_d (x : C.cochains) (s) :
    C.vertical.d x s = alt #s • (C.full s).d (x s) := by
  simp [vertical]

theorem vertical_p (n : ℤ) (x : C.cochains) (s) :
    C.vertical.p n x s = (C.full s).p (n - #s) (x s) := rfl

variable [LinearOrder ι]

theorem hor_vertical (x : C.cochains) :
    C.vertical.d (C.hor x) = - C.hor (C.vertical.d x) := by
  funext s
  rw [Pi.neg_apply, vertical_d, hor_apply, hor_apply, map_sum, smul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [map_zsmul, Hom.d_f, vertical_d, map_zsmul, ← card_erase_add_one hi,
    Nat.cast_add, Nat.cast_one, alt_add_one, neg_smul, smul_comm]

theorem hor_p (n : ℤ) (x : C.cochains) :
    C.hor (C.vertical.p n x) = C.vertical.p (n+1) (C.hor x) := by
  funext s
  rw [hor_apply, vertical_p, hor_apply, map_sum]
  apply sum_congr rfl
  intro i hi
  have h : n+1 - #s = n - #(s.erase i) := by rw [← card_erase_add_one hi]; omega
  rw [map_zsmul, Hom.p_f, h, vertical_p]

def totalData : DCData C.cochains where
  d := C.hor + C.vertical.d
  p := C.vertical.p
  dd x := by simp [hor_hor, hor_vertical]
  pp := C.vertical.pp
  dp i x := by simp only [LinearMap.add_apply, hor_p, C.vertical.dp, map_add]

/-- Cellular complex. Grade = face size + internal grade; differential =
horizontal + vertical (with sign `(-1)^faceSize`). -/
abbrev total : DC R := ⟨_, C.totalData⟩

theorem total_d (x : C.cochains) (s : Finset ι) :
    C.total.d x s = C.hor x s + alt #s • (C.full s).d (x s) := by
  rw [← vertical_d]; rfl

@[simp] theorem total_p (n : ℤ) (x : C.cochains) (s : Finset ι) :
    C.total.p n x s = (C.full s).p (n - #s) (x s) := rfl

open Classical in
/-- Expanded differential in raw cells. -/
theorem total_d_live (x : C.cochains) (s : Finset ι) (h : C.live s) :
    C.total.d x s ⟨h⟩ =
      (∑ i ∈ s, if k : C.live (s.erase i)
        then sign s i • (C.res (erase_subset i s) k h).f (x (s.erase i) ⟨k⟩)
        else 0) + alt #s • (C.X s h).d (x s ⟨h⟩) := by
  rw [total_d, hor_apply, Pi.add_apply, sum_apply]
  congr 1
  apply sum_congr rfl
  intro i hi
  split_ifs with k
  · rw [Pi.smul_apply, C.arr_f _ k]
  · rw [C.arr_dead _ k, smul_zero]; rfl

variable {C} {D E : Cell R ι}

def Hom.total (f : C ⟶c D) : C.total ⟶d D.total where
  f := LinearMap.pi fun s ↦ (f.map s).f.comp (LinearMap.proj s)
  d_f x := by
    funext s
    simp only [total_d, hor_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      map_add, map_sum, map_zsmul, f.natural, DC.Hom.d_f]
  p_f i x := by
    funext s
    exact (f.map s).p_f _ _

@[simp] theorem Hom.total_f (f : C ⟶c D) (x : C.cochains) (s : Finset ι) :
    f.total.f x s = (f.map s).f (x s) := rfl

theorem Hom.total_live (f : C ⟶c D) (x : C.cochains) (s : Finset ι) (h : C.live s) (k : D.live s) :
    f.total.f x s ⟨k⟩ = (f.app s h k).f (x s ⟨h⟩) := rfl

@[simp] theorem id_total (C : Cell R ι) : C.id.total = C.total.id := by ext; rfl

@[simp] theorem Hom.comp_total (g : D ⟶c E) (f : C ⟶c D) :
    (g.comp f).total = g.total.comp f.total := by ext; rfl

@[simp] theorem Hom.zero_total : (0 : C ⟶c D).total = 0 := by ext; rfl

theorem Hom.total_injective (f : C ⟶c D) (h : ∀ s, Injective (f.map s).f) :
    Injective f.total.f :=
  fun _ _ e ↦ funext fun s ↦ h s (congrFun e s)

theorem Hom.total_surjective (f : C ⟶c D) (h : ∀ s, Surjective (f.map s).f) :
    Surjective f.total.f := by
  intro y
  choose x hx using fun s ↦ h s (y s)
  exact ⟨x, funext hx⟩

theorem Hom.total_bijective (f : C ⟶c D) (h : ∀ s, Bijective (f.map s).f) :
    Bijective f.total.f :=
  ⟨f.total_injective (fun s ↦ (h s).1), f.total_surjective (fun s ↦ (h s).2)⟩

theorem total_exact (f : C ⟶c D) (g : D ⟶c E) (h : ∀ s, Exact (f.map s).f (g.map s).f) :
    Exact f.total.f g.total.f := by
  intro y
  constructor
  · intro hy
    choose x hx using fun s ↦ (h s (y s)).mp (congrFun hy s)
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩; exact funext fun s ↦ (h s).apply_apply_eq_zero (x s)

theorem total_ses (f : C ⟶c D) (g : D ⟶c E) (h : ∀ s, SES (f.map s).f (g.map s).f) :
    SES f.total.f g.total.f :=
  ⟨f.total_injective (fun s ↦ (h s).inj), total_exact _ _ (fun s ↦ (h s).ex),
    g.total_surjective (fun s ↦ (h s).surj)⟩

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP

/-!
# Cutting a cube to a convex subset of faces
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace Cell

variable {R : Type} [Ring R] {ι : Type}

open DC

abbrev FaceConvex (p : Finset ι → Prop) : Prop :=
  ∀ {s t u : Finset ι}, s ⊆ t → t ⊆ u → p s → p u → p t

variable {p : Finset ι → Prop}

theorem convex_of_mono (h : Monotone p) : FaceConvex p := fun a _ hs _ ↦ h a hs

theorem convex_of_anti (h : Antitone p) : FaceConvex p := fun _ b _ hu ↦ h b hu

@[instance_reducible] def cut (C : Cell R ι) (p : Finset ι → Prop) (hp : FaceConvex p) :
    Cell R ι where
  live s := C.live s ∧ p s
  X s h := C.X s h.1
  res a h k := C.res a h.1 k.1
  convex a b h k := ⟨C.convex a b h.1 k.1, hp a b h.2 k.2⟩
  res_self s h := C.res_self s h.1
  res_res a b h k l := C.res_res a b h.1 k.1 l.1

@[simp] theorem cut_live (C : Cell R ι) (hp : FaceConvex p) (s) :
    (C.cut p hp).live s ↔ C.live s ∧ p s := .rfl

variable {s t : Finset ι}

theorem cut_X (C : Cell R ι) (hp : FaceConvex p) (h : (C.cut p hp).live s) :
    (C.cut p hp).X s h = C.X s h.1 := rfl

theorem cut_res (C : Cell R ι) (hp : FaceConvex p) (a : s ⊆ t) (h k) :
    (C.cut p hp).res a h k = C.res a h.1 k.1 := rfl

abbrev upper (C : Cell R ι) (h : Monotone p) : Cell R ι :=
  C.cut p (convex_of_mono h)

abbrev lower (C : Cell R ι) (h : Antitone p) : Cell R ι :=
  C.cut p (convex_of_anti h)

def upperIn (C : Cell R ι) (h : Monotone p) : C.upper h ⟶c C :=
  Hom.mkCompat _ _ (fun a hs ht ↦ ⟨hs.1, ht, h a hs.2⟩)
    (fun _ _ _ ↦ DC.id _) (by intros; rfl)

def lowerOut (C : Cell R ι) (h : Antitone p) : C ⟶c C.lower h :=
  Hom.mkCompat _ _ (fun a hs ht ↦ ⟨⟨hs, h a ht.2⟩, ht.1⟩)
    (fun _ _ _ ↦ DC.id _) (by intros; rfl)

theorem upperIn_app (C : Cell R ι) (h : Monotone p) (s hs k) :
    (C.upperIn h).app s hs k = DC.id _ := by rw [upperIn, Hom.mkCompat_app]

theorem lowerOut_app (C : Cell R ι) (h : Antitone p) (s hs k) :
    (C.lowerOut h).app s hs k = DC.id _ := by rw [lowerOut, Hom.mkCompat_app]

theorem upperIn_map (C : Cell R ι) (h : Monotone p) (hs : C.live s) (k : p s)
    (x : (C.upper h).full s) :
    ((C.upperIn h).map s).f x ⟨hs⟩ = x ⟨⟨hs, k⟩⟩ := by
  rw [(C.upperIn h).map_f (s := s) ⟨hs, k⟩, upperIn_app]; rfl

theorem lowerOut_map (C : Cell R ι) (h : Antitone p) (k : (C.lower h).live s)
    (x : C.full s) :
    ((C.lowerOut h).map s).f x ⟨k⟩ = x ⟨k.1⟩ := by
  rw [Hom.map_f _ k.1, lowerOut_app]; rfl

/-- Splitting along complementary cuts. -/
theorem cut_ses (C : Cell R ι) {q : Finset ι → Prop} (h : Monotone p) (k : Antitone q)
    (hc : ∀ s, q s ↔ ¬ p s) (s) :
    SES ((C.upperIn h).map s).f ((C.lowerOut k).map s).f where
  inj := by
    intro x y he
    funext ⟨⟨hs, hp⟩⟩
    rw [← C.upperIn_map h hs hp x, ← C.upperIn_map h hs hp y, he]
  ex x := by
    constructor
    · intro hx
      refine ⟨fun l ↦ x ⟨l.down.1⟩, ?_⟩
      funext ⟨hs⟩
      by_cases hp : p s
      · rw [C.upperIn_map h hs hp]
      · have e : (C.lower k).live s := ⟨hs, (hc s).mpr hp⟩
        rw [(C.upperIn h).map_dead (fun v ↦ hp v.2)]
        have hh := congrFun hx ⟨e⟩
        rw [lowerOut_map] at hh
        exact hh.symm
    · rintro ⟨y, rfl⟩
      funext ⟨e⟩
      rw [(C.upperIn h).map_dead (fun v ↦ (hc s).mp e.2 v.2), map_zero]
  surj := by
    intro y
    by_cases hq : q s
    · refine ⟨fun l ↦ y ⟨⟨l.down, hq⟩⟩, ?_⟩
      funext ⟨e⟩; rw [lowerOut_map]
    · exact ⟨0, ((C.lower k).dead (fun v ↦ hq v.2)).elim ..⟩

theorem cut_short [LinearOrder ι] (C : Cell R ι) {q : Finset ι → Prop}
    (h : Monotone p) (k : Antitone q) (hc : ∀ s, q s ↔ ¬ p s) :
    Short (C.upperIn h).total (C.lowerOut k).total :=
  .ofSES (total_ses _ _ (C.cut_ses h k hc))

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP
