module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Close
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum.BinSum
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# A realization carrying lattices

Abstraction used to organize the integral and rational evaluations. `Keel`
keeps a reference lattice in each realized object, with no conditions on
morphisms intrinsically. We derive bounds when needed from strong estimates
or integrality. A `Tie` relates an integral model pointwise to that lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category
open SharedCat Adic Frac
open Subobject

variable {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape ℕ C] [HasLimitsOfShape ℕᵒᵖ C]
  {D D' I : Type*} [Category* D] [Preadditive D]
  [Category* D'] [Preadditive D'] [Category* I] {p : ℕ}

variable (D C) in
structure Keel (p : ℕ) where
  rev : D ⥤ C
  add : rev.Additive
  wt : ∀ X, Subobject (rev.obj X)
  hull (X) : Hull (some p) (wt X).arrow
  complete (X) : Adic.Complete p (wt X : C)

attribute [instance] Keel.add

namespace Keel
variable (K : Keel C D p)

def pull (E : D' ⥤ D) [E.Additive] : Keel C D' p where
  rev := E ⋙ K.rev
  add := inferInstance
  wt X := K.wt (E.obj X)
  hull X := K.hull (E.obj X)
  complete X := K.complete (E.obj X)

lemma local_obj (X) : IsLocal (some p) (K.rev.obj X) := (K.hull X).loc
lemma invert (X) : IsIso (p • 𝟙 (K.rev.obj X)) := (isLocal_some_iff _ _).mp (K.local_obj X)

variable {X Y Z : D} {A B : C}

/-- Lattice compatibility predicate, e.g., for integral arrows. -/
def Int (f : X ⟶ Y) : Prop := MapsTo (K.rev.map f) (K.wt X) (K.wt Y)

lemma int_id (X : D) : K.Int (𝟙 X) := by rw [Int,K.rev.map_id]; exact .id _

lemma int_zero (X Y : D) : K.Int (0 : X ⟶ Y) := by rw [Int,K.rev.map_zero]; exact .zero ..

lemma Int.comp {K : Keel C D p} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : K.Int f) (hg : K.Int g) :
    K.Int (f ≫ g) := by rw [Int, K.rev.map_comp]; exact MapsTo.comp hf hg

lemma wt_frame (s : SumFrame X Y Z) (hl : K.Int s.inl) (hr : K.Int s.inr)
    (hf : K.Int s.fst) (hg : K.Int s.snd) :
    K.wt Z = (s.image K.rev).bin.subobj (K.wt X) (K.wt Y) := by
  refine le_antisymm ?_ (sup_le hl hr)
  rw [BinSum.subobj_eq_pull]
  exact le_inf hf.le_pull hg.le_pull

/-- The realization of this object comes with an integral model. -/
structure Tie (i : A ⟶ K.rev.obj X) : Prop where
  mono : Mono i
  wt_eq : imageSubobject i = K.wt X

lemma tie_wt (X) : K.Tie (K.wt X).arrow :=
  ⟨inferInstance, by rw [imageSubobject_mono,mk_arrow]⟩

namespace Tie
variable {K} {i : A ⟶ K.rev.obj X} {j : B ⟶ K.rev.obj Y}

def iso (hi : K.Tie i) : A ≅ (K.wt X : C) :=
  have := hi.mono
  isoOfMkEq _ _ ((imageSubobject_mono i).symm.trans hi.wt_eq)

@[reassoc] lemma iso_arrow (hi : K.Tie i) :
    hi.iso.hom ≫ (K.wt X).arrow = i := by
  have := hi.mono
  simp [iso]

lemma hull (hi : K.Tie i) : Hull (some p) i := by
  rw [← hi.iso_arrow]
  exact (K.hull X).pre _ (by infer_instance)

lemma pre (hi : K.Tie i) (e : B ≅ A) : K.Tie (e.hom ≫ i) where
  mono := by have := hi.mono; infer_instance
  wt_eq := by
    have k : imageSubobject e.hom = ⊤ := image_eq_top_iff.mpr (by infer_instance)
    rw [← push_top, push_comp, push_top, k, push_top, hi.wt_eq]

lemma image (hi : K.Tie i) (f : X ⟶ Y) :
    imageSubobject (i ≫ K.rev.map f) = (K.wt X).push (K.rev.map f) := by
  rw [← push_top, push_comp, push_top, hi.wt_eq]

lemma integral (hi : K.Tie i) (hj : K.Tie j) {f : X ⟶ Y}
    (g : A ⟶ B) (e : g ≫ j = i ≫ K.rev.map f) : K.Int f := by
  change (K.wt X).push (K.rev.map f) ≤ K.wt Y
  rw [← hi.image, ← e, ← hj.wt_eq, ← push_top, push_comp]
  exact push_le_image _ _
end Tie

/-- The standard `Tie` natural in integral objects. -/
structure Moor (E : I ⥤ D) (F : I ⥤ C) where
  tie : F ⟶ E ⋙ K.rev
  tied (X : I) : K.Tie (X := E.obj X) (tie.app X)

namespace Moor
variable {K} {E : I ⥤ D} {F : I ⥤ C} (m : K.Moor E F)

def hook (X : I) : F.obj X ⟶ K.rev.obj (E.obj X) := m.tie.app X

@[reassoc]
lemma naturality {X Y : I} (f : X ⟶ Y) :
    F.map f ≫ m.hook Y = m.hook X ≫ K.rev.map (E.map f) := m.tie.naturality f

lemma hooked (X : I) : K.Tie (m.hook X) := m.tied X

instance (X : I) : Mono (m.hook X) := (m.hooked X).mono

lemma hull (X : I) : Hull (some p) (m.hook X) := (m.hooked X).hull

lemma wt_eq (X : I) : imageSubobject (m.hook X) = K.wt (E.obj X) := (m.hooked X).wt_eq

include m in
lemma integral {X Y : I} (f : X ⟶ Y) : K.Int (E.map f) :=
  (m.hooked X).integral (m.hooked Y) _ (m.naturality f)

def pre {J : Type*} [Category* J] (U : J ⥤ I) : K.Moor (U ⋙ E) (U ⋙ F) where
  tie := Functor.whiskerLeft U m.tie
  tied _ := m.tied _

def along {G : I ⥤ C} (e : G ≅ F) : K.Moor E G where
  tie := e.hom ≫ m.tie
  tied X := (m.tied X).pre (e.app X)

end Moor

open Preadditive in
lemma int_of_coprime {f : X ⟶ Y} {d : ℕ} (h : K.Int (d • f)) (hd : p.Coprime d) :
    K.Int f := by
  have ep := (K.complete X).isIso_coprime hd
  have hh : (K.wt X).push (d • 𝟙 _) = K.wt X := by
    calc
      _ = push ((K.wt X).arrow ≫ (d • 𝟙 _)) ⊤ := by rw [push_comp,push_arrow_top]
      _ = _ := by
        rw [comp_nsmul,comp_id,← id_comp (K.wt X).arrow,← nsmul_comp,
          push_comp,push_top,image_eq_top_iff.mpr (by infer_instance),push_arrow_top]
  rw [Int,← hh,MapsTo,← push_comp,nsmul_comp,id_comp,← Functor.map_nsmul]
  exact h

lemma int_pow (hp : p.Prime) {f : X ⟶ Y} (d : ℕ) (hd : 0 < d)
    (h : K.Int (d • f)) : ∃ n, p^n ≤ d ∧ K.Int (p^n • f) := by
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    by_cases e : p ∣ d
    · obtain ⟨k,rfl⟩ := e
      have hk : 0 < k := Nat.pos_of_mul_pos_left hd
      rw [mul_comm, mul_smul] at h
      obtain ⟨n, le, g⟩ := ih k (lt_mul_of_one_lt_left hk hp.one_lt) hk h
      exact ⟨n+1, by rw [pow_succ']; gcongr, by rwa [pow_succ,mul_smul]⟩
    · exact ⟨0, by rw [pow_zero];exact hd, by simpa using K.int_of_coprime h (hp.coprime_iff_not_dvd.mpr e)⟩

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {α : Type*} (u : α → ℝ) {M N : α → D}

def Safe (f : ∀ i, M i ⟶ N i) : Prop :=
  Bounded p u (fun i => K.wt (M i)) (fun i => K.wt (N i)) (fun i => K.rev.map (f i))

lemma safe_poly (hp : p.Prime) {f : ∀ i, M i ⟶ N i} (d : α → ℕ) (hd : ∀ i, 0 < d i)
    (pd : Poly u (fun i => ell (d i))) (hf : ∀ i, K.Int (d i • f i)) : K.Safe u f := by
  choose n hn g using fun i => K.int_pow hp _ (hd i) (hf i)
  have pol : Poly u (fun i => (n i : ℝ)) := by
    apply (pd.mul (.const u (Real.log p)⁻¹)).of_le
    intro i
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    apply le_trans _ (le_abs_self _)
    have hi : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    rw [← div_eq_mul_inv,le_div_iff₀ (Real.log_pos hi),← Real.log_pow,ell]
    apply Real.log_le_log (by positivity)
    have : (p:ℝ) ^ n i ≤ d i := by exact_mod_cast hn i
    exact this.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  apply Bounded.of_poly pol
  intro i
  rw [scale_nat,← push_comp,Preadditive.comp_nsmul,comp_id,← Functor.map_nsmul]
  exact g i

variable {K u} {f : ∀ i, M i ⟶ N i}

lemma Safe.bounded (h : K.Safe u f) :
    Bounded p u (fun i => K.wt (M i)) (fun i => K.wt (N i)) (fun i => K.rev.map (f i)) := h

lemma Safe.of_int (h : ∀ i, K.Int (f i)) : K.Safe u f := Bounded.of_push_le h

lemma Safe.reindex (h : K.Safe u f) {β : Type*} (e : β → α) {v : β → ℝ} (hv : Poly v (fun i => u (e i))) :
    K.Safe v (fun i => f (e i)) := h.bounded.reindex e hv

lemma Safe.comp (h : K.Safe u f) {O : α → D} {g : ∀ i, N i ⟶ O i} (k : K.Safe u g) :
    K.Safe u (fun i => f i ≫ g i) :=
  (h.bounded.comp k.bounded).congr fun _ => (K.rev.map_comp _ _).symm

/-- Apply a safe family to the full lattice on a tied source. -/
lemma Safe.from_tie (h : K.Safe u f) {L : α → C} {g : ∀ i, L i ⟶ K.rev.obj (M i)}
    (hg : ∀ i, K.Tie (g i)) :
    Lighter p u (fun i => imageSubobject (g i ≫ K.rev.map (f i))) (fun i => K.wt (N i)) :=
  h.bounded.lighter.mono_left fun i => ((hg i).image _).le

end Keel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
