module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Products
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject

/-!
# Bounded products

Bounded products of gauged groups (including Banach objects).
Membership means locally bounded, as always on our site.

These are not claimed to be categorical products. For example one
shouldn't try to lift a family of morphisms to a bounded product
without estimates.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

variable {I : Type} {U V : P.C}

namespace Bounded

variable {X : I → P.RAb} (B : ∀ i, Balls (X i))

def part : (RAb.pi X).Part :=
  Part.localize (fun x => ∃ r ≥ 0, ∀ i, (B i).ball r (x i))
    ⟨0, le_rfl, fun _ => Part.zero _⟩

theorem part_apply (x : RAb.pi X U) :
    part B x ↔ Loc (fun f => ∃ r ≥ 0, ∀ i, (B i).ball r ((X i).res f (x i))) := Iff.rfl

theorem mem_part {r : ℝ} {x : RAb.pi X U} (hx : ∀ i, (B i).ball r (x i)) : part B x :=
  (part_apply B x).mpr (Loc.pure fun f => ⟨max 0 r, le_max_left ..,
    fun i => ((B i).ball _).res f ((B i).mono_mem (le_max_right ..) (hx i))⟩)

theorem isGroup : (part B).IsGroup where
  add := by
    intro U x y
    simp only [part_apply, RAb.pi_add, PreAb.res_add]
    intro hx hy
    refine (hx.and hy).mono ?_
    rintro V f ⟨⟨r, hr, hx⟩, ⟨s, hs, hy⟩⟩
    exact ⟨r + s, add_nonneg hr hs, fun i => (B i).add_mem hr hs (hx i) (hy i)⟩
  neg := by
    intro U x
    simp only [part_apply, RAb.pi_neg, PreAb.res_neg, Balls.neg_mem_iff]
    exact id

@[instance_reducible]
def obj : P.RAb where
  val U := (isGroup B).subgroup U
  res f x := ⟨_, (part B).res f x.property⟩
  res_id _ := Subtype.ext ((RAb.pi X).res_id _)
  res_comp _ _ _ := Subtype.ext ((RAb.pi X).res_comp _ _ _)
  addGroup U := inferInstanceAs (AddCommGroup ((isGroup B).subgroup U))
  res_add _ _ _ := Subtype.ext ((RAb.pi X).res_add ..)
  sheaf := (isGroup B).obj.sheaf
  reduced := (isGroup B).obj.reduced

theorem mem (x : obj B U) : part B x.val := x.property

def sectionMk (x : RAb.pi X U) (hx : part B x) : obj B U := ⟨x, hx⟩

@[simp] theorem sectionMk_val (x : RAb.pi X U) (hx) : (sectionMk B x hx).val = x := rfl

def incl : obj B ⟶ RAb.pi X := (isGroup B).inclusion

@[simp] theorem incl_apply (x : obj B U) : incl B x = x.val := rfl

instance : Mono (incl B) := inferInstanceAs (Mono (isGroup B).inclusion)

def proj (i : I) : obj B ⟶ X i := incl B ≫ RAb.proj X i

@[simp] theorem proj_apply (i : I) (x : obj B U) : proj B i x = x.val i := rfl

theorem separates : Joint.separates (proj B) :=
  fun _ _ _ h => Subtype.ext (funext h)

theorem exhaustive : Joint.exhaustive (proj B) B := by
  intro U x
  refine ((part_apply ..).mp (mem B x)).mono ?_
  rintro V f ⟨r, _, h⟩; exact ⟨r, h⟩

theorem closed : Joint.closed (proj B) B := by
  intro U y h
  change RAb.pi X U at y
  obtain ⟨x, hx⟩ := h 1 zero_lt_one
  have hd : part B (y - x.val) := mem_part (r := 1) B hx
  have hy : part B y := by simpa using (isGroup B).add hd (mem B x)
  exact ⟨sectionMk B y hy, fun _ => rfl⟩

variable {Y : P.RAb}

def CanLift (f : ∀ i, Y ⟶ X i) : Prop :=
  ∀ ⦃U⦄ (y : Y U), Loc (fun a => ∃ r, ∀ i, (B i).ball r (f i (Y.res a y)))

theorem canLift_of_proj (F : Y ⟶ obj B) : CanLift B (fun i => F ≫ proj B i) := by
  intro U y
  simpa [F.natural] using exhaustive B (F y)

def lift (f : ∀ i, Y ⟶ X i) (h : CanLift B f) : Y ⟶ obj B where
  app y := sectionMk B (piLift f y) ((part B).of_loc ((h y).mono (by
    rintro V a ⟨r, hr⟩
    rw [(piLift f).natural]
    exact mem_part B hr)))
  natural _ _ := Subtype.ext ((piLift f).natural ..)
  app_add _ _ := Subtype.ext ((piLift f).app_add ..)

@[reassoc (attr := simp)] theorem lift_proj (f : ∀ i, Y ⟶ X i) (h : CanLift B f) (i : I) :
    lift B f h ≫ proj B i = f i := rfl

theorem ext {f g : Y ⟶ obj B} (h : ∀ i, f ≫ proj B i = g ≫ proj B i) : f = g :=
  RAb.hom_ext _ _ fun y => separates B _ _ fun i => congr_apply (h i) y

def gauge (C : ∀ i, Gauge (X i)) : Gauge (obj fun i => (C i).toBalls) :=
  Joint.gauge (proj _) C (separates _) (exhaustive _) (closed _)

def banach (C : ∀ i, Banach 𝕜 (X i)) : Banach 𝕜 (obj fun i => (C i).toBalls) :=
  let D := fun i => (C i).toBalls
  Joint.banach (proj D) C (separates _) (exhaustive _) (closed _)
    (fun z => lift D (fun i => proj D i ≫ (C i).scalar z) (by
      intro U x
      refine (exhaustive D x).mono ?_
      rintro V a ⟨r, h⟩
      exact ⟨_, fun i => (C i).scalar_mem z (h i)⟩))
    (fun _ _ => rfl)

end Bounded

namespace Ban

variable (X : I → Ban 𝕜 P)

abbrev bballs (i : I) := (X i).gauge.toBalls

@[instance_reducible]
def bpi : Ban 𝕜 P where
  obj := Bounded.obj (bballs X)
  gauge := Bounded.banach (fun i => (X i).gauge)

def bπ (i : I) : bpi X ⟶ X i :=
  ⟨Bounded.proj _ i, fun _ => rfl⟩

@[simp] theorem bπ_apply (i : I) (x : (bpi X).obj U) :
    (bπ X i).hom x = x.val i := rfl

@[simp] theorem bpi_ball (r : ℝ) (x : (bpi X).obj U) :
    (bpi X).ball r x ↔ ∀ i, (X i).ball r (x.val i) := Iff.rfl

@[simp] theorem bpi_scalar (a : 𝕜) (x : (bpi X).obj U) (i : I) :
    ((bpi X).scalar a x).val i = (X i).scalar a (x.val i) := rfl

@[simp] theorem bpi_zero (i : I) : (0 : (bpi X).obj U).val i = 0 := rfl
@[simp] theorem bpi_add (x y : (bpi X).obj U) (i : I) :
    (x+y).val i = x.val i + y.val i := rfl
@[simp] theorem bpi_neg (x : (bpi X).obj U) (i : I) :
    (-x).val i = -(x.val i) := rfl
@[simp] theorem bpi_sub (x y : (bpi X).obj U) (i : I) :
    (x-y).val i = x.val i - y.val i := rfl
@[simp] theorem bpi_res (x : (bpi X).obj U) (a : V ⟶ U) (i : I) :
    ((bpi X).obj.res a x).val i = (X i).obj.res a (x.val i) := rfl

variable {X} {A : Ban 𝕜 P}

theorem bpi_ext {f g : A ⟶ bpi X}
    (h : ∀ i, f ≫ bπ X i = g ≫ bπ X i) : f = g :=
  hom_ext (Bounded.ext _ fun i => congrArg Hom.hom (h i))

def CanLiftPi (f : ∀ i, A ⟶ X i) : Prop :=
  ∀ ⦃U⦄ (x : A.obj U), Loc (fun a => ∃ r, ∀ i, (X i).ball r ((f i).hom (A.obj.res a x)))

theorem canLiftPi (F : A ⟶ bpi X) : CanLiftPi (fun i => F ≫ bπ X i) :=
  Bounded.canLift_of_proj _ F.hom

theorem canLiftPi_of_bound (f : ∀ i, A ⟶ X i)
    (h : ∀ r > 0, ∀ ⦃U⦄ (x : A.obj U), A.ball r x →
      ∃ s, ∀ i, (X i).ball s ((f i).hom x)) : CanLiftPi f := by
  intro U x
  refine (A.gauge.loc x).mono ?_
  rintro V a ⟨r, hr, hx⟩
  exact h r hr _ hx

def bliftPi (f : ∀ i, A ⟶ X i) (h : CanLiftPi f) : A ⟶ bpi X :=
  ⟨Bounded.lift _ (fun i => (f i).hom) h, fun z =>
    Bounded.ext _ fun i => (f i).linear z⟩

@[reassoc (attr := simp)] theorem bliftPi_bπ (f : ∀ i, A ⟶ X i) (h : CanLiftPi f) (i : I) :
    bliftPi f h ≫ bπ X i = f i := rfl

@[simp] theorem bliftPi_apply (f : ∀ i, A ⟶ X i) (h : CanLiftPi f) (x : A.obj U) (i : I) :
    ((bliftPi f h).hom x).val i = (f i).hom x := rfl

variable (X)

open Classical in
def bι (i : I) : X i ⟶ bpi X :=
  bliftPi (fun j => if h : i = j then eqToHom (congrArg X h) else 0)
    (canLiftPi_of_bound _ (by
      intro r _ U x hx
      refine ⟨r, fun j => ?_⟩
      split
      · subst j; exact hx
      · exact Part.zero _))

@[reassoc] theorem bι_bπ [DecidableEq I] (i j : I) :
    bι X i ≫ bπ X j = if h : i = j then eqToHom (congrArg X h) else 0 := by
  by_cases h : i = j <;> simp [bι, h]

@[reassoc (attr := simp)] theorem bι_bπ_self (i : I) : bι X i ≫ bπ X i = 𝟙 _ := by
  classical exact by simp [bι_bπ]

@[reassoc (attr := simp)] theorem bι_bπ_ne {i j : I} (h : i ≠ j) :
    bι X i ≫ bπ X j = 0 := by
  classical exact by simp [bι_bπ, h]

@[simp] theorem bι_apply_self (i : I) (x : (X i).obj U) : ((bι X i).hom x).val i = x :=
  congr_apply (congrArg Hom.hom (bι_bπ_self X i)) x

@[simp] theorem bι_apply_ne {i j : I} (h : i ≠ j) (x : (X i).obj U) :
    ((bι X i).hom x).val j = 0 :=
  congr_apply (congrArg Hom.hom (bι_bπ_ne X h)) x

instance (i : I) : IsSplitMono (bι X i) := ⟨⟨bπ X i, bι_bπ_self _ _⟩⟩
instance (i : I) : IsSplitEpi (bπ X i) := ⟨⟨bι X i, bι_bπ_self _ _⟩⟩

variable {X}

theorem bpi_real (X : I → Ban 𝕜 P) : (bpi X).real = bpi (fun i => (X i).real) := rfl
theorem bπ_real (X : I → Ban 𝕜 P) (i : I) :
    (bπ X i).real = bπ (fun j => (X j).real) i := rfl

theorem bι_real (X : I → Ban 𝕜 P) (i : I) :
    (bι X i).real = bι (fun j => (X j).real) i := by
  let Y := (fun j => (X j).real)
  apply bpi_ext (X := Y)
  intro j
  change (bι X i ≫ bπ X j).real = bι Y i ≫ bπ Y j
  by_cases h : i = j
  · subst j; simp only [bι_bπ_self, id_real]; rfl
  · simp only [bι_bπ_ne _ h, zero_real]

theorem bι_ball (i : I) {r : ℝ} {x : (X i).obj U} (hx : (X i).ball r x) :
    (bpi X).ball r ((bι X i).hom x) := by
  rw [bpi_ball]
  intro j
  by_cases h : i = j
  · subst j; rwa [bι_apply_self]
  · rw [bι_apply_ne _ h]; exact Part.zero _

section
variable [P.Saturated]

@[simp] theorem ocost_bπ (X : I → Ban 𝕜 P) (i : I) : ocost (bπ X i) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  intro U x hx
  exact hx i

@[simp] theorem ocost_bι (X : I → Ban 𝕜 P) (i : I) : ocost (bι X i) 0 = 0 := by
  rw [ocost_eq_zero_iff_forall, Real.exp_zero]
  intro U x hx
  exact bι_ball i hx

theorem ocost_comp_bπ_le (f : A ⟶ bpi X) (i : I) (t : ℝ) :
    ocost (f ≫ bπ X i) t ≤ ocost f t := by
  simpa using ocost_comp f (bπ X i) t 0

theorem ocost_bι_comp_le (f : bpi X ⟶ A) (i : I) (t : ℝ) :
    ocost (bι X i ≫ f) t ≤ ocost f t := by
  simpa using ocost_comp (bι X i) f 0 t

@[simp] theorem ocost_comp_bι (i : I) (f : A ⟶ X i) (t : ℝ) :
    ocost (f ≫ bι X i) t = ocost f t := by
  apply le_antisymm
  · simpa using ocost_comp f (bι X i) t 0
  · simpa using ocost_comp_bπ_le (f ≫ bι X i) i t

@[simp] theorem ocost_bπ_comp (i : I) (f : X i ⟶ A) (t : ℝ) :
    ocost (bπ X i ≫ f) t = ocost f t := by
  apply le_antisymm
  · simpa using ocost_comp (bπ X i) f 0 t
  · simpa using ocost_bι_comp_le (bπ X i ≫ f) i t

theorem ocost_bpi_eq_zero_iff (F : A ⟶ bpi X) (t : ℝ) :
    ocost F t = 0 ↔ ∀ i, ocost (F ≫ bπ X i) t = 0 := by
  simp only [ocost_eq_zero_iff_forall, bpi_ball]
  exact ⟨fun h i _ x hx => h x hx i, fun h _ x hx i => h i x hx⟩

@[simp] theorem ocost_bliftPi_eq_zero {f : ∀ i, A ⟶ X i} (h : CanLiftPi f) {t : ℝ} :
    ocost (bliftPi f h) t = 0 ↔ ∀ i, ocost (f i) t = 0 :=
  ocost_bpi_eq_zero_iff ..

theorem canLiftPi_of_ocost_zero {f : ∀ i, A ⟶ X i} {t : ℝ} (h : ∀ i, ocost (f i) t = 0) :
    CanLiftPi f :=
  canLiftPi_of_bound _ fun _ _ _ _ hx => ⟨_, fun i => send_of_ocost_eq_zero (h i) hx⟩

end

variable {Y Z : I → Ban 𝕜 P}

/-- Dimensionwise family acts on bounded products. -/
def CanMapPi (f : ∀ i, X i ⟶ Y i) : Prop :=
  CanLiftPi (fun i => bπ X i ≫ f i)

def bmapPi (f : ∀ i, X i ⟶ Y i) (h : CanMapPi f) : bpi X ⟶ bpi Y :=
  bliftPi (fun i => bπ X i ≫ f i) h

@[reassoc (attr := simp)] theorem bmapPi_bπ (f : ∀ i, X i ⟶ Y i) (h : CanMapPi f) (i : I) :
    bmapPi f h ≫ bπ Y i = bπ X i ≫ f i := rfl

@[simp] theorem bmapPi_apply (f : ∀ i, X i ⟶ Y i) (h : CanMapPi f)
    (x : (bpi X).obj U) (i : I) : ((bmapPi f h).hom x).val i = (f i).hom (x.val i) := rfl

theorem canMapPi (f : ∀ i, X i ⟶ Y i) (F : bpi X ⟶ bpi Y)
    (h : ∀ i, F ≫ bπ Y i = bπ X i ≫ f i) : CanMapPi f := by
  simpa only [CanMapPi, h] using canLiftPi F

@[reassoc (attr := simp)] theorem bι_bmapPi (f : ∀ i, X i ⟶ Y i) (h : CanMapPi f) (i : I) :
    bι X i ≫ bmapPi f h = f i ≫ bι Y i := by
  apply bpi_ext
  intro j
  by_cases e : i = j
  · subst j; simp
  · simp [e]

theorem CanMapPi.id (X : I → Ban 𝕜 P) : CanMapPi (fun i => 𝟙 (X i)) :=
  canMapPi _ (𝟙 _) (by simp)

@[simp] theorem bmapPi_id : bmapPi (fun i => 𝟙 (X i)) (.id X) = 𝟙 _ := rfl

theorem CanMapPi.comp {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (hf : CanMapPi f) (hg : CanMapPi g) : CanMapPi (fun i => f i ≫ g i) :=
  canMapPi _ (bmapPi f hf ≫ bmapPi g hg) (by simp)

theorem bmapPi_comp (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i)
    (hf : CanMapPi f) (hg : CanMapPi g) :
    bmapPi (fun i => f i ≫ g i) (hf.comp hg) = bmapPi f hf ≫ bmapPi g hg := rfl

variable [P.Saturated]

theorem canMapPi_of_ocost_zero {f : ∀ i, X i ⟶ Y i} {t : ℝ} (h : ∀ i, ocost (f i) t = 0) :
    CanMapPi f :=
  canLiftPi_of_ocost_zero (t := t) (by simpa using h)

@[simp] theorem ocost_bmapPi_eq_zero {f : ∀ i, X i ⟶ Y i} (h : CanMapPi f) {t : ℝ} :
    ocost (bmapPi f h) t = 0 ↔ ∀ i, ocost (f i) t = 0 := by
  simp [bmapPi]

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
