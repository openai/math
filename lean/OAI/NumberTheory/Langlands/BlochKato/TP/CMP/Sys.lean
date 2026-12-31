module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Fan
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell

/-!
# Section systems, scenes and plans

Based on Synthetic II §§12–13. `Sys` is an R-module presheaf over
areas or other preordered sets (short fans, cut levels). A `Strip`
feeds it to `Cell`. A `Plan` places tests on all nonempty finite faces of
a fixed (possibly infinite) set of labels. Formal cohomology uses the top
areas on **all** labels; this is literal module cohomology, not pro-derived.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

noncomputable section
open DC Function

/-- An R-module presheaf. `Sys R Area` is the usual case, over areas. -/
structure Sys (R : Type) [Ring R] (U : Type) [Preorder U] where
  val (A : U) : Ob R
  res {A B : U} (h : A ≤ B) : val B →ₗ[R] val A
  res_self {A} (x : val A) : res le_rfl x = x
  res_res {A B C} (h : A ≤ B) (k : B ≤ C) (x : val C) :
    res h (res k x) = res (le_trans h k) x

attribute [simp] Sys.res_self Sys.res_res

variable {R : Type} [Ring R] {U U' : Type} [Preorder U] [Preorder U']

namespace Sys

/-- Change of base along a monotone map. -/
abbrev reindex (X : Sys R U) (u : U' → U) (h : Monotone u) : Sys R U' where
  val A := X.val (u A)
  res p := X.res (h p)
  res_self x := X.res_self x
  res_res p q := X.res_res (h p) (h q)

@[ext] structure Hom (X Y : Sys R U) where
  app (A : U) : X.val A →ₗ[R] Y.val A
  map_res {A B} (h : A ≤ B) (x : X.val B) :
    app A (X.res h x) = Y.res h (app B x)

attribute [simp] Hom.map_res

namespace Hom

variable {X Y Z : Sys R U}

def id (X : Sys R U) : Hom X X where
  app _ := LinearMap.id
  map_res _ _ := rfl

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  app A := (g.app A).comp (f.app A)
  map_res _ _ := by simp

@[simp] lemma id_app (X : Sys R U) (A) : (id X).app A = LinearMap.id := rfl

@[simp] lemma comp_app (g : Hom Y Z) (f : Hom X Y) (A) :
    (g.comp f).app A = (g.app A).comp (f.app A) := rfl

abbrev reindex (f : Hom X Y) (u : U' → U) (h : Monotone u) :
    Hom (X.reindex u h) (Y.reindex u h) where
  app A := f.app (u A)
  map_res p x := f.map_res (h p) x

def symm (f : Hom X Y) (hf : ∀ A, Bijective (f.app A)) : Hom Y X where
  app A := (LinearEquiv.ofBijective (f.app A) (hf A)).symm.toLinearMap
  map_res {A B} h y := by
    let e (A) := LinearEquiv.ofBijective (f.app A) (hf A)
    apply (hf A).1
    rw [f.map_res]
    change e A ((e A).symm (Y.res h y)) = Y.res h (e B ((e B).symm y))
    simp

@[simp] lemma app_symm (f : Hom X Y) (hf) (A) (y : Y.val A) :
    f.app A ((f.symm hf).app A y) = y :=
  (LinearEquiv.ofBijective _ (hf A)).apply_symm_apply y

@[simp] lemma symm_app (f : Hom X Y) (hf) (A) (x : X.val A) :
    (f.symm hf).app A (f.app A x) = x :=
  (LinearEquiv.ofBijective _ (hf A)).symm_apply_apply x

instance : Zero (Hom X Y) where
  zero := {
    app _ := 0
    map_res _ _ := by simp
  }

open Classical in
/-- Inverse, or zero if not all components are bijective. -/
def symm? (f : Hom X Y) : Hom Y X :=
  if h : ∀ A, Bijective (f.app A) then f.symm h else 0

lemma symm?_eq (f : Hom X Y) (h) : f.symm? = f.symm h := by simp [symm?, h]

end Hom

lemma bijective_res (X : Sys R U) {A B} (h : A ≤ B) (k : B ≤ A) :
    Bijective (X.res h) :=
  bijective_iff_has_inverse.mpr ⟨X.res k, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Compatibility of sections on an indexed family of areas, on pairwise intersections. -/
def Matches (X : Sys R Area) {ι : Type} {B : ι → Area} (x : ∀ i, X.val (B i)) : Prop :=
  ∀ i j, X.res (inf_le_left (b := B j)) (x i) = X.res inf_le_right (x j)

/-- Sheaf condition for all covers by areas. -/
structure Sheaf (X : Sys R Area) : Prop where
  unique {ι : Type} {B : ι → Area} {A}
    (ba : ∀ i, B i ≤ A) (cover : A ≤ ⨆ i, B i) (x y : X.val A)
    (h : ∀ i, X.res (ba i) x = X.res (ba i) y) : x = y
  glue {ι : Type} {B : ι → Area} {A}
    (ba : ∀ i, B i ≤ A) (cover : A ≤ ⨆ i, B i)
    (y : ∀ i, X.val (B i)) (h : X.Matches y) :
    ∃ x : X.val A, ∀ i, X.res (ba i) x = y i

end Sys

/-- Areas indexed by live faces for evaluating a system. -/
structure Strip (U : Type) [Preorder U] (ι : Type) where
  live : Finset ι → Prop
  area (s) : live s → U
  mid {s t u} : live s → live u → s ⊆ t → t ⊆ u → live t
  anti {s t} (hs : live s) (ht : live t) (h : s ⊆ t) :
    area t ht ≤ area s hs

variable {ι : Type}

abbrev Strip.map (S : Strip U' ι) (u : U' → U) (h : Monotone u) :
    Strip U ι where
  live := S.live
  area s hs := u (S.area s hs)
  mid := S.mid
  anti a b e := h (S.anti a b e)

/-- A sufficient condition for passing from one scene to another by restriction. -/
structure Strip.Arrow (S T : Strip U ι) : Prop where
  sub {s} : T.live s → S.live s
  down {s t} : S.live s → T.live t → s ⊆ t → T.live s
  le {s} (ht : T.live s) : T.area s ht ≤ S.area s (sub ht)

lemma Strip.Arrow.refl (S : Strip U ι) : S.Arrow S :=
  ⟨fun h ↦ h, fun h _ _ ↦ h, fun _ ↦ le_rfl⟩

lemma Strip.Arrow.trans {S T V : Strip U ι} (f : S.Arrow T) (g : T.Arrow V) :
    S.Arrow V where
  sub h := f.sub (g.sub h)
  down hs ht e := g.down (f.down hs (g.sub ht) e) ht e
  le ht := le_trans (g.le ht) (f.le _)

/-- Place sections on the scene, in (vertical) degree zero. -/
abbrev Sys.cell (X : Sys R U) (S : Strip U ι) : Cell R ι where
  live := S.live
  X s hs := single 0 (X.val (S.area s hs))
  res h hs ht := singleMap 0 _ _ (X.res (S.anti hs ht h))
  convex a b hs hu := S.mid hs hu a b
  res_self _ _ := X.res_self
  res_res a b hs ht hu := X.res_res (S.anti ht hu b) (S.anti hs ht a)

namespace Sys

variable {S T : Strip U ι}

def arr (X : Sys R U) (f : S.Arrow T) :
    Cell.Hom (X.cell S) (X.cell T) :=
  Cell.Hom.mkCompat _ _ (fun a b c ↦ ⟨f.down b c a, f.sub c⟩)
    (fun _ _ ht ↦ singleMap 0 _ _ (X.res (f.le ht)))
    (fun a h k l m x ↦
      (X.res_res (T.anti k m a) (f.le k) x).trans
        (X.res_res (f.le m) (S.anti h l a) x).symm)

variable {X Y : Sys R U}

def Hom.cell (f : X.Hom Y) (S : Strip U ι) :
    Cell.Hom (X.cell S) (Y.cell S) :=
  Cell.Hom.mkCompat _ _ (fun _ a b => ⟨a,b⟩)
    (fun _ _ _ ↦ singleMap 0 _ _ (f.app _))
    (fun a h _ l _ x ↦ (f.map_res (S.anti h l a) x).symm)

lemma arr_app (X : Sys R U) (f : S.Arrow T) (s a b) :
    ((X.arr f).app s a b).f = X.res (f.le b) := by
  erw [arr, Cell.Hom.mkCompat_app]
  rfl

lemma Hom.cell_app (f : X.Hom Y) (S : Strip U ι) (s a b) :
    ((f.cell S).app s a b).f = f.app (S.area s a) := by
  erw [cell, Cell.Hom.mkCompat_app]
  rfl

@[simp] lemma arr_apply (X : Sys R U) (f : S.Arrow T) (s x h) :
    ((X.arr f).map s).f x h = X.res (f.le h.down) (x ⟨f.sub h.down⟩) := by
  cases h with | up t =>
    rw [Cell.Hom.map_f _ (f.sub t), arr_app]

@[simp] lemma Hom.cell_apply (f : X.Hom Y) (S : Strip U ι) (s x h) :
    ((f.cell S).map s).f x h = f.app (S.area s h.down) (x h) := by
  cases h with | up t =>
    rw [(f.cell S).map_f t, cell_app]

variable [LinearOrder ι]

lemma arr_total (X : Sys R U) (f : S.Arrow T) (x s h) :
    (X.arr f).total.f x s h = X.res (f.le h.down) (x s ⟨f.sub h.down⟩) := by simp

lemma Hom.cell_total (f : X.Hom Y) (S : Strip U ι) (x s h) :
    (f.cell S).total.f x s h = f.app (S.area s h.down) (x s h) := by simp

lemma Hom.cell_total_injective (f : X.Hom Y)
    (inj : ∀ s h, Injective (f.app (S.area s h))) :
    Injective (f.cell S).total.f := by
  intro x y e
  funext s h
  apply inj s h.down
  rw [← cell_total, ← cell_total, e]

lemma Hom.cell_total_surjective (f : X.Hom Y)
    (surj : ∀ s h, Surjective (f.app (S.area s h))) :
    Surjective (f.cell S).total.f := by
  intro y
  choose x e using fun s (h : PLift (S.live s)) ↦ surj s h.down (y s h)
  refine ⟨x, ?_⟩
  funext s h
  rw [cell_total]
  exact e s h

lemma Hom.cell_total_bijective (f : X.Hom Y)
    (bij : ∀ s h, Bijective (f.app (S.area s h))) :
    Bijective (f.cell S).total.f :=
  ⟨f.cell_total_injective (fun s h ↦ (bij s h).1),
    f.cell_total_surjective (fun s h ↦ (bij s h).2)⟩

lemma Hom.cell_total_quasi (f : X.Hom Y)
    (bij : ∀ s h, Bijective (f.app (S.area s h))) :
    (f.cell S).total.Quasi :=
  (f.cell S).total.quasi_of_bijective (f.cell_total_bijective bij)

lemma cell_total_short {Z : Sys R U} (f : X.Hom Y) (g : Y.Hom Z)
    (ses : ∀ s h, SES (f.app (S.area s h)) (g.app (S.area s h))) :
    Short (f.cell S).total (g.cell S).total := by
  refine Short.ofSES ⟨f.cell_total_injective (fun s h ↦ (ses s h).inj), ?_,
    g.cell_total_surjective (fun s h ↦ (ses s h).surj)⟩
  intro y
  constructor
  · intro e
    have k (s) (h : PLift (S.live s)) : g.app (S.area s h.down) (y s h) = 0 := by
      rw [← g.cell_total, e]
      rfl
    choose x eq using fun s h ↦ ((ses s h.down).ex _).mp (k s h)
    refine ⟨x, ?_⟩
    funext s h
    rw [f.cell_total]
    exact eq s h
  · rintro ⟨x,rfl⟩
    funext s h
    rw [g.cell_total, f.cell_total]
    exact (ses s h.down).zero _

lemma cell_p (X : Sys R U) (S : Strip U ι) (n x s h) :
    (X.cell S).total.p n x s h = if n = s.card then x s h else 0 := by
  rw [Cell.total_p]
  exact (single_p 0 _ _ (x s h)).trans (if_congr sub_eq_zero rfl rfl)

open Classical in
lemma cell_d (X : Sys R U) (S : Strip U ι) (x s h) :
    (X.cell S).total.d x s h =
    ∑ i ∈ s, if k : S.live (s.erase i) then
      Cell.sign s i • X.res (S.anti k h.down (Finset.erase_subset i s))
        (x (s.erase i) ⟨k⟩)
    else 0 := by
  rcases h with ⟨h⟩
  have e : ((X.cell S).X s h).d (x s ⟨h⟩) = 0 := rfl
  rw [Cell.total_d_live, e, smul_zero, add_zero]
  rfl

lemma cell_eq_zero (X : Sys R U) (S : Strip U ι) {n} (x)
    (hx : (X.cell S).total.p n x = x) (s h)
    (ne : n ≠ s.card) : x s h = 0 := by
  rw [← hx, cell_p, ite_eq_right ne]

lemma cell_ext (X : Sys R U) (S : Strip U ι) {n} (x y)
    (hx : (X.cell S).total.p n x = x) (hy : (X.cell S).total.p n y = y)
    (e : ∀ s h, n = s.card → x s h = y s h) :
    x = y := by
  funext s h
  rw [← hx, ← hy, cell_p, cell_p]
  split
  · exact e s h ‹_›
  · rfl

end Sys

abbrev Live (J : Set ℕ) (s : Finset ℕ) : Prop :=
  s.Nonempty ∧ ↑s ⊆ J

structure Plan (J : Set ℕ) where
  area (s) : Live J s → Area
  anti {s t} (hs : Live J s) (ht : Live J t) (h : s ⊆ t) :
    area t ht ≤ area s hs
  bound {s} (hs : Live J s) : area s hs ≤ Area.full s

variable {J K : Set ℕ}

abbrev Plan.scene (P : Plan J) : Strip Area ℕ where
  live := Live J
  area := P.area
  mid hs hu a b := ⟨hs.1.mono a, fun _ i ↦ hu.2 (b i)⟩
  anti := P.anti

abbrev Plan.full (J : Set ℕ) : Plan J where
  area s _ := Area.full s
  anti _ _ h := Area.full_anti h
  bound _ := le_rfl

structure Plan.Arrow (P : Plan J) (Q : Plan K) : Prop where
  sub : K ⊆ J
  le {s} (hs : Live J s) (hk : Live K s) : Q.area s hk ≤ P.area s hs

lemma Plan.Arrow.refl (P : Plan J) : P.Arrow P :=
  ⟨le_rfl, fun _ _ ↦ le_rfl⟩

lemma Plan.Arrow.trans {L} {P : Plan J} {Q : Plan K} {V : Plan L}
    (a : P.Arrow Q) (b : Q.Arrow V) : P.Arrow V where
  sub := b.sub.trans a.sub
  le h k := le_trans (b.le ⟨k.1, k.2.trans b.sub⟩ k) (a.le h _)

lemma Plan.Arrow.scene {P : Plan J} {Q : Plan K} (h : P.Arrow Q) :
    P.scene.Arrow Q.scene where
  sub ht := ⟨ht.1, ht.2.trans h.sub⟩
  down hs ht e := ⟨hs.1, fun _ i ↦ ht.2 (e i)⟩
  le ht := h.le _ ht

lemma Plan.arrow (P : Plan J) : (Plan.full Set.univ).Arrow P where
  sub := Set.subset_univ _
  le _ := P.bound

namespace Sys
variable (X : Sys R Area)

abbrev cx (P : Plan J) : DC R := (X.cell P.scene).total

abbrev block (J : Set ℕ) := X.cx (.full J)

abbrev formal := X.block Set.univ

def restrict {P : Plan J} {Q : Plan K} (a : P.Arrow Q) : X.cx P ⟶d X.cx Q :=
  (X.arr a.scene).total

def project (P : Plan J) : X.formal ⟶d X.cx P :=
  X.restrict P.arrow

def Hom.cx {X Y : Sys R Area} (f : X.Hom Y) (P : Plan J) : X.cx P ⟶d Y.cx P :=
  (f.cell P.scene).total

variable {P : Plan J} {Q : Plan K}

@[simp] lemma restrict_apply (a : P.Arrow Q) (x s h) :
    (X.restrict a).f x s h =
      X.res (a.scene.le h.down) (x s ⟨a.scene.sub h.down⟩) :=
  X.arr_total _ _ _ _

@[simp] lemma project_apply (P : Plan J) (x s h) :
    (X.project P).f x s h =
      X.res (P.bound h.down) (x s ⟨P.arrow.scene.sub h.down⟩) :=
  X.restrict_apply _ _ _ _

@[simp] lemma restrict_refl (P : Plan J) :
    X.restrict (.refl P) = DC.id _ := by
  apply DC.Hom.ext_apply
  intro x
  funext s h
  rw [restrict_apply, X.res_self]
  rfl

lemma restrict_comp {L} {V : Plan L} (b : Q.Arrow V) (a : P.Arrow Q) :
    (X.restrict b).comp (X.restrict a) = X.restrict (a.trans b) := by
  apply DC.Hom.ext_apply
  intro x
  funext s h
  simp

lemma restrict_project (a : P.Arrow Q) :
    (X.restrict a).comp (X.project P) = X.project Q :=
  X.restrict_comp _ _

namespace Hom
variable {X Y Z : Sys R Area}

def formal (f : X.Hom Y) : X.formal ⟶d Y.formal :=
  f.cx (.full Set.univ)

@[simp] lemma cx_apply (f : X.Hom Y) (P : Plan J) (x s h) :
    (f.cx P).f x s h = f.app (P.area s h.down) (x s h) :=
  f.cell_total _ _ _ _

@[simp] lemma formal_apply (f : X.Hom Y) (x s h) :
    f.formal.f x s h = f.app (Area.full s) (x s h) :=
  f.cx_apply _ _ _ _

lemma cx_restrict (f : X.Hom Y) (a : P.Arrow Q) :
    (f.cx Q).comp (X.restrict a) = (Y.restrict a).comp (f.cx P) := by
  apply DC.Hom.ext_apply
  intro x
  funext s h
  simp

lemma cx_project (f : X.Hom Y) (P : Plan J) :
    (f.cx P).comp (X.project P) = (Y.project P).comp f.formal :=
  f.cx_restrict _

@[simp] lemma id_cx (X : Sys R Area) (P : Plan J) : (id X).cx P = DC.id _ := by
  apply DC.Hom.ext_apply
  intro x
  funext s h
  rw [cx_apply]
  rfl

@[simp] lemma comp_cx (g : Y.Hom Z) (f : X.Hom Y) (P : Plan J) :
    (g.comp f).cx P = (g.cx P).comp (f.cx P) := by
  apply DC.Hom.ext_apply
  intro x
  funext s h
  simp

@[simp] lemma comp_formal (g : Y.Hom Z) (f : X.Hom Y) :
    (g.comp f).formal = g.formal.comp f.formal :=
  g.comp_cx f _

end Hom

end Sys

structure FanPlan (J : Set ℕ) where
  fan (s) : Live J s → Fan
  face {s} (hs : Live J s) : (fan s hs).face = s
  anti {s t} (hs : Live J s) (ht : Live J t) (h : s ⊆ t) :
    fan t ht ≤ fan s hs

abbrev FanPlan.plan (F : FanPlan J) : Plan J where
  area s hs := (F.fan s hs).area
  anti hs ht e := Fan.area_mono (F.anti hs ht e)
  bound hs := Fan.area_le_full.mpr (F.face hs).ge

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
