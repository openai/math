module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Vertical
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.End
public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef
import OAI.NumberTheory.Langlands.BlochKato.TP.LiftChain

/-!
# Coefficient systems of fabrics

We ask functoriality and additivity on the nose on the ambient complex.
Vertical exactness is an additional property.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function DC

variable {R D : Type} [Ring R] [PartialOrder D]

structure Spools (R D : Type) [Ring R] [PartialOrder D] where
  F : Coef → Fabric R D
  map : ∀ {M N : Coef}, (M →+ N) → ((F M).A ⟶d (F N).A)
  goes : ∀ {M N : Coef} (f : M →+ N), (F M).Goes (F N) (map f)
  map_id : ∀ M : Coef, map (AddMonoidHom.id M) = (F M).A.id
  map_comp : ∀ {M N P : Coef} (g : N →+ P) (f : M →+ N), map (g.comp f) = (map g).comp (map f)
  map_add : ∀ {M N : Coef} (f g : M →+ N), map (f + g) = map f + map g

namespace Spools

variable (S : Spools R D) {M N P : Coef}

attribute [simp] map_id map_comp map_add


def mapAdd (M N : Coef) :
    (M →+ N) →+ ((S.F M).A ⟶d (S.F N).A) :=
  .mk' _ (fun f g => S.map_add f g)

@[simp] lemma map_zero :
    S.map (0 : M →+ N) = 0 := _root_.map_zero (S.mapAdd M N)

@[simp] lemma map_nsmul (n : ℕ) (f : M →+ N) :
    S.map (n • f) = n • S.map f := _root_.map_nsmul (S.mapAdd M N) n f

def wmap (f : M →+ N) (d : D) :
    ((S.F M).w d).cx ⟶d ((S.F N).w d).cx :=
  (S.goes f).atW d

lemma wmap_val (f : M →+ N) (d : D) (x) :
    ((S.wmap f d).f x : ((S.F N).w d).space).val = (S.map f).f x := rfl

@[simp] lemma wmap_id (M : Coef) (d : D) :
    S.wmap (AddMonoidHom.id M) d = DC.id _ :=
  DC.Hom.ext <| LinearMap.ext fun x => Subtype.ext (by rw [wmap_val, map_id]; rfl)

@[simp] lemma wmap_comp (g : N →+ P) (f : M →+ N) (d) :
    S.wmap (g.comp f) d = (S.wmap g d).comp (S.wmap f d) :=
  DC.Hom.ext <| LinearMap.ext fun x => Subtype.ext (by rw [wmap_val, map_comp]; rfl)

@[simp] lemma wmap_add (f g : M →+ N) (d) :
    S.wmap (f + g) d = S.wmap f d + S.wmap g d :=
  DC.Hom.ext <| LinearMap.ext fun x => Subtype.ext (by rw [wmap_val, map_add]; rfl)

def wmapAdd (M N : Coef) (d : D) :
    (M →+ N) →+ (((S.F M).w d).cx ⟶d ((S.F N).w d).cx) :=
  .mk' (fun f => S.wmap f d) (fun f g => S.wmap_add f g d)

@[simp] lemma wmap_zero (d : D) :
    S.wmap (0 : M →+ N) d = 0 := _root_.map_zero (S.wmapAdd M N d)

@[simp] lemma wmap_nsmul (n : ℕ) (f : M →+ N) (d : D) :
    S.wmap (n • f) d = n • S.wmap f d := _root_.map_nsmul (S.wmapAdd M N d) n f

def Wmap (f : M →+ N) (d : D) :
    (S.F M).W d →ₗ[R] (S.F N).W d :=
  ((S.F N).Wcycles d).symm.toLinearMap.comp (((S.wmap f d).cycles 0).comp ((S.F M).Wcycles d).toLinearMap)

lemma Wmap_val (f : M →+ N) (d) (x) :
    (S.Wmap f d x).val = (S.map f).f x := rfl

@[simp] lemma Wmap_id (M : Coef) (d : D) :
    S.Wmap (AddMonoidHom.id M) d = .id :=
  LinearMap.ext fun x => Subtype.ext (by rw [Wmap_val, map_id]; rfl)

@[simp] lemma Wmap_comp (g : N →+ P) (f : M →+ N) (d) :
    S.Wmap (g.comp f) d = (S.Wmap g d).comp (S.Wmap f d) :=
  LinearMap.ext fun x => Subtype.ext (by rw [Wmap_val, map_comp]; rfl)

@[simp] lemma Wmap_add (f g : M →+ N) (d) :
    S.Wmap (f + g) d = S.Wmap f d + S.Wmap g d :=
  LinearMap.ext fun x => Subtype.ext (by rw [Wmap_val, map_add]; rfl)

def WmapAdd (M N : Coef) (d : D) :
    (M →+ N) →+ ((S.F M).W d →ₗ[R] (S.F N).W d) :=
  .mk' (fun f => S.Wmap f d) (fun f g => S.Wmap_add f g d)

@[simp] lemma Wmap_zero (d : D) :
    S.Wmap (0 : M →+ N) d = 0 := _root_.map_zero (S.WmapAdd M N d)

@[simp] lemma Wmap_nsmul (n : ℕ) (f : M →+ N) (d : D) :
    S.Wmap (n • f) d = n • S.Wmap f d := _root_.map_nsmul (S.WmapAdd M N d) n f

section
variable [AddCommGroup D]

def slot (f : M →+ N) (K : Set D) (d : D) :
    (S.F M).slot K d ⟶d (S.F N).slot K d :=
  (S.goes f).map K d

lemma slot_rf (f : M →+ N) (K d x) :
    (S.slot f K d).f (((S.F M).rf K d).f x) = ((S.F N).rf K d).f ((S.wmap f d).f x) := rfl

@[simp] lemma slot_id (M : Coef) (K d) :
    S.slot (AddMonoidHom.id M) K d = DC.id _ := by
  refine DC.Hom.ext <| LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (S.F M).rf_surj K d x
  rw [slot_rf, wmap_id]; rfl

@[simp] lemma slot_comp (g : N →+ P) (f : M →+ N) (K d) :
    S.slot (g.comp f) K d = (S.slot g K d).comp (S.slot f K d) := by
  refine DC.Hom.ext <| LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (S.F M).rf_surj K d x
  rw [slot_rf,wmap_comp]; rfl

@[simp] lemma slot_add (f g : M →+ N) (K d) :
    S.slot (f + g) K d = S.slot f K d + S.slot g K d := by
  refine DC.Hom.ext <| LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (S.F M).rf_surj K d x
  rw [slot_rf,wmap_add]
  exact _root_.map_add _ ((S.wmap f d).f x) ((S.wmap g d).f x)

def slotAdd (M N : Coef) (K : Set D) (d : D) :
    (M →+ N) →+ ((S.F M).slot K d ⟶d (S.F N).slot K d) :=
  .mk' (fun f => S.slot f K d) (fun f g => S.slot_add f g K d)

@[simp] lemma slot_zero (K : Set D) (d : D) :
    S.slot (0 : M →+ N) K d = 0 := _root_.map_zero (S.slotAdd M N K d)

@[simp] lemma slot_nsmul (n : ℕ) (f : M →+ N) (K : Set D) (d : D) :
    S.slot (n • f) K d = n • S.slot f K d := _root_.map_nsmul (S.slotAdd M N K d) n f

lemma slot_up [IsOrderedAddMonoid D] (f : M →+ N) (K) {d e} (h : d ≤ e) (x) :
    (S.slot f K e).f (((S.F M).up K h).f x) =
    ((S.F N).up K h).f ((S.slot f K d).f x) :=
  (S.goes f).map_up K h x

lemma slot_res (f : M →+ N) {K L} (h : K ⊆ L) (d x) :
    (S.slot f L d).f (((S.F M).res h d).f x) =
    ((S.F N).res h d).f ((S.slot f K d).f x) :=
  (S.goes f).map_res h d x
end

section
variable {V : Coef → Ob R}
  {t : ∀ {M N : Coef}, (M →+ N) → (V M →ₗ[R] V N)}

def PreservesSES (V : Coef → Ob R)
    (t : ∀ {M N : Coef}, (M →+ N) → (V M →ₗ[R] V N)) : Prop :=
  ∀ ⦃M N P : Coef⦄ (f : M →+ N) (g : N →+ P), Injective f → Exact f g → Surjective g →
    SES (t f) (t g)

namespace PreservesSES

variable (h : PreservesSES V t)
include h

lemma injective (f : M →+ N) (hf : Injective f) : Injective (t f) :=
  letI := Finite.of_surjective _ (QuotientAddGroup.mk'_surjective f.range)
  (h (P := .of _) f (QuotientAddGroup.mk' f.range) hf
    (fun x => (QuotientAddGroup.eq_zero_iff x).trans AddMonoidHom.mem_range)
    (QuotientAddGroup.mk'_surjective _)).inj

lemma surjective (g : N →+ P) (hg : Surjective g) : Surjective (t g) :=
  (h (M := .of _) g.ker.subtype g (fun _ _ => Subtype.ext)
    (fun x => ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩) hg).surj

lemma exact (comp : ∀ {M N P : Coef} (g : N →+ P) (f : M →+ N),
    t (g.comp f) = (t g).comp (t f))
    (f : M →+ N) (g : N →+ P) (he : Exact f g) :
    Exact (t f) (t g) := by
  let A := Coef.of f.range
  let B := Coef.of g.range
  let a : M →+ A := f.rangeRestrict
  let i : A →+ N := f.range.subtype
  let j : N →+ B := g.rangeRestrict
  let b : B →+ P := g.range.subtype
  have q : SES (t i) (t j) := by
    refine h _ _ (fun _ _ => Subtype.ext) (fun x => ?_) g.rangeRestrict_surjective
    constructor
    · intro hx
      exact ⟨⟨x, AddMonoidHom.mem_range.mpr ((he x).mp (congrArg Subtype.val hx))⟩, rfl⟩
    · rintro ⟨y,rfl⟩
      exact Subtype.ext ((he y).mpr (AddMonoidHom.mem_range.mp y.property))
  change Exact (t (i.comp a)) (t (b.comp j))
  rw [comp,comp]
  intro x
  rw [LinearMap.comp_apply, ← _root_.map_zero (t b), (h.injective b (fun _ _ => Subtype.ext)).eq_iff,
    q.2]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := h.surjective a f.rangeRestrict_surjective y
    exact ⟨z,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,rfl⟩

end PreservesSES
end

def Vertical : Prop :=
  ∀ ⦃M N P : Coef⦄ (f : M →+ N) (g : N →+ P), Injective f → Exact f g → Surjective g →
    (S.F M).Vertical (S.F N) (S.F P) (S.map f) (S.map g)

namespace Vertical

variable {S} (h : S.Vertical)
include h

lemma w_ses (d : D) :
    PreservesSES (fun M => ((S.F M).w d).cx.ob) (fun f => (S.wmap f d).f) :=
  fun {_ _ _} f g a b c => (h f g a b c).ses d

lemma w_exact (d : D) (f : M →+ N) (g : N →+ P) (he : Exact f g) :
    Exact (S.wmap f d).f (S.wmap g d).f :=
  (h.w_ses d).exact (fun g f => by rw [wmap_comp]; rfl) f g he

section
variable [AddCommGroup D] [IsOrderedAddMonoid D] {K : Set D}

lemma slot_ses (f : M →+ N) (g : N →+ P)
    (i : Injective f) (e : Exact f g) (s : Surjective g)
    (hr : (S.F P).Reg K) (d : D) :
    SES (S.slot f K d).f (S.slot g K d).f :=
  (h f g i e s).slot_ses hr d

lemma slot_preserves (hr : ∀ P, (S.F P).Reg K) (d : D) :
    PreservesSES (fun M => ((S.F M).slot K d).ob) (fun f => (S.slot f K d).f) :=
  fun {_ _ _} f g a b c => h.slot_ses f g a b c (hr _) _
end

lemma W_ses (f : M →+ N) (g : N →+ P)
    (i : Injective f) (e : Exact f g) (s : Surjective g)
    {d : D} (hv : ((S.F M).w d).cx.Van 1) :
    SES (S.Wmap f d) (S.Wmap g d) := by
  have q := (DC.Short.ofSES (h.w_ses d f g i e s)).ses_cycles 0 hv
  let r (M) := (S.F M).Wcycles d
  constructor
  · intro x y a
    exact (r M).injective (q.inj (congrArg (r N) a))
  · intro x
    constructor
    · intro a
      obtain ⟨y,hy⟩ := (q.2 (r N x)).mp (congrArg (r P) a)
      exact ⟨(r M).symm y, congrArg (r N).symm hy⟩
    · rintro ⟨y,rfl⟩
      exact (r P).injective (q.2.apply_apply_eq_zero (r M y))
  · intro x
    obtain ⟨y,hy⟩ := q.surj (r P x)
    exact ⟨(r N).symm y, congrArg (r P).symm hy⟩

lemma W_preserves {d : D} (hv : ∀ M, ((S.F M).w d).cx.Van 1) :
    PreservesSES (fun M => .of _ ((S.F M).W d)) (fun f => S.Wmap f d) :=
  fun {_ _ _} f g a b c => h.W_ses f g a b c (hv _)

lemma W_exact {d : D} (hv : ∀ M, ((S.F M).w d).cx.Van 1) (f : M →+ N) (g : N →+ P) :
    Exact f g → Exact (S.Wmap f d) (S.Wmap g d) :=
  (h.W_preserves hv).exact (fun g f => S.Wmap_comp g f d) f g

end Vertical
end Spools
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
