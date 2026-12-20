module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Tile
public import OAI.NumberTheory.BSD.RADCOM.C03.StageRef

/-!
# Dyes

Local references on tiles. These remember local roofs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G C02 Filter

variable {P : Type} {ν : P → ℝ}

@[ext]
structure Dye (S : Stage ν) (A : S.F) (ι : Type) [Fintype ι] where
  hue (v : P) : Tile (S.Y v) A ι
  rare : ∀ᶠ v in cofinite, hue v = 0

namespace Tile

variable {F : Frame} [Copies F] {A : F} {W : Web F} [Lat W] {ι : Type} [Fintype ι]

lemma slide_mono {x y : Tile W A ι} {s t : ℝ} (h : x ≤ y) (k : s ≤ t) :
    x.slide s ≤ y.slide t := fun _ => shift_le_shift (h _) k

lemma flat_mono {s t : ℝ} (k : s ≤ t) : (flat s : Tile W A ι) ≤ flat t :=
  slide_mono (show (0 : Tile W A ι) ≤ 0 from le_rfl) k

@[simp] lemma slide_zero (x : Tile W A ι) : x.slide 0 = x := by ext; simp

lemma slide_flat (s t : ℝ) : (flat s : Tile W A ι).slide t = flat (s+t) := by
  ext; rw [row_slide, row_flat, row_flat, shift_anchor]

lemma slide_large (x y : Tile W A ι) :
    ∀ᶠ t in atTop, x ≤ y.slide t := by
  obtain ⟨_,b,_,hx⟩ := x.bounded
  obtain ⟨a,_,hy,_⟩ := y.bounded
  filter_upwards [eventually_ge_atTop (b-a)] with t ht
  have := slide_mono hy ht
  rw [slide_flat, show a+(b-a) = b by ring] at this
  exact hx.trans this

end Tile

namespace Dye

variable {S : Stage ν} {A B C : S.F}
variable {ι κ τ υ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype υ]

instance [IsEmpty ι] : Subsingleton (Dye S A ι) :=
  ⟨fun _ _ => Dye.ext (funext fun _ => Subsingleton.elim ..)⟩

def ref (d : Dye S A ι) (h : Nonempty ι) : S.Ref (S.F.copy (tray _ h) ▣ A) :=
  fun v => (d.hue v).row h

lemma valid (d : Dye S A ι) (h) : S.Valid (d.ref h) where
  finite := by
    change ∀ᶠ v in cofinite, d.ref h v = 0
    filter_upwards [d.rare] with v hv
    rw [ref, hv, Tile.row_zero]
  cap v := (d.hue v).cap h

instance : PartialOrder (Dye S A ι) where
  le d e := ∀ v, d.hue v ≤ e.hue v
  le_refl _ _ := le_rfl
  le_trans _ _ _ a b v := (a v).trans (b v)
  le_antisymm _ _ a b := Dye.ext (funext fun v => (a v).antisymm (b v))

instance : Zero (Dye S A ι) := ⟨⟨fun _ => 0, by simp⟩⟩

@[simp] lemma hue_zero (v) : (0 : Dye S A ι).hue v = 0 := rfl
@[simp] lemma ref_zero (h) : (0 : Dye S A ι).ref h = 0 := rfl

open scoped Classical in
def single (v : P) (x : Tile (S.Y v) A ι) : Dye S A ι where
  hue := Pi.single v x
  rare := by
    filter_upwards [eventually_cofinite_ne v] with w hw
    simp [hw]

@[simp] lemma hue_single (v : P) (x : Tile (S.Y v) A ι) :
    (single v x).hue v = x := by simp [single]

lemma hue_single_ne {w v : P} (h : w ≠ v) (x : Tile (S.Y v) A ι) :
    (single v x).hue w = 0 :=
  let := Classical.decEq P
  Pi.single_eq_of_ne h _

@[simp] lemma single_zero (v : P) : single v 0 = (0 : Dye S A ι) := by
  classical
  apply Dye.ext
  exact Pi.single_zero _

lemma single_mono {v : P} {x y : Tile (S.Y v) A ι} (h : x ≤ y) :
    single v x ≤ single v y := by
  intro w
  by_cases e : w = v
  · subst w; simpa
  rw [hue_single_ne e, hue_single_ne e]

def act (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ B)) (d : Dye S A ι) : Dye S B κ where
  hue v := Tile.act σ g (d.hue v)
  rare := d.rare.mono fun v h => by simp [h]

lemma hue_act (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ B)) (d : Dye S A ι) (v) :
    (act σ g d).hue v = Tile.act σ g (d.hue v) := rfl

lemma act_seq (σ : ι ≃ κ) (g : ι → (A ⟶ᵍ B)) (e : κ ≃ τ) (f : κ → (B ⟶ᵍ C))
    (d : Dye S A ι) :
    act e f (act σ g d) = act (σ.trans e) (fun i => g i ≫ᵍ f (σ i)) d :=
  Dye.ext (funext fun _ => Tile.act_seq ..)

def perm (σ : ι ≃ κ) (d : Dye S A ι) : Dye S A κ :=
  act σ (fun _ => S.F.id A) d

lemma perm_refl (d : Dye S A ι) : perm (.refl _) d = d :=
  Dye.ext (funext fun _ => Tile.perm_refl _)

variable (z : A ▣ B ⟶ᵍ C)

def tensor (d : Dye S A ι) (e : Dye S B κ) : Dye S C (ι × κ) where
  hue v := Tile.tensor z (d.hue v) (e.hue v)
  rare := (d.rare.and e.rare).mono fun v h => by simp [h.1,h.2]

lemma hue_tensor (d : Dye S A ι) (e : Dye S B κ) (v) :
    (tensor z d e).hue v = Tile.tensor z (d.hue v) (e.hue v) := rfl

@[simp] lemma tensor_zero : tensor z (0 : Dye S A ι) (0 : Dye S B κ) = 0 :=
  Dye.ext (funext fun _ => Tile.tensor_zero _)

lemma tensor_act (σ : ι ≃ τ) (g : ι → (A ⟶ᵍ A)) (d : Dye S A ι)
    (f : κ ≃ υ) (h : κ → (B ⟶ᵍ B)) (e : Dye S B κ) :
    tensor z (act σ g d) (act f h e) =
      act (σ.prodCongr f) (fun p => Wire.parallel z (g p.1) (h p.2)) (tensor z d e) :=
  Dye.ext (funext fun _ => Tile.tensor_act ..)

lemma tensor_swap (z' : B ▣ A ⟶ᵍ C) (d : Dye S A ι) (e : Dye S B κ) :
    act (Equiv.prodComm ..) (fun _ => z⁻¹ᵍ ≫ᵍ S.F.swap _ _ ≫ᵍ z') (tensor z d e) =
      tensor z' e d := Dye.ext (funext fun _ => Tile.tensor_swap ..)

lemma tensor_assoc {D E T : S.F} (p : A ▣ B ⟶ᵍ D) (q : D ▣ C ⟶ᵍ T)
    (r : B ▣ C ⟶ᵍ E) (s : A ▣ E ⟶ᵍ T)
    (h : p ⊠ᵍ S.F.id C ≫ᵍ q = S.F.assoc A B C ≫ᵍ S.F.id A ⊠ᵍ r ≫ᵍ s)
    (x : Dye S A ι) (y : Dye S B κ) (t : Dye S C τ) :
    perm (Equiv.prodAssoc ..) (tensor q (tensor p x y) t) =
      tensor s x (tensor r y t) :=
  Dye.ext (funext fun _ => Tile.tensor_assoc _ _ _ _ h ..)

def Part (e : ι → κ) (d : Dye S A ι) (a : Dye S A κ) :=
  ∀ v, Tile.Part e (d.hue v) (a.hue v)

variable [∀ v, Polished (S.Y v)] {e : ι → κ} {x : Dye S A ι} {y : Dye S A κ}

lemma Part.trans (p : Part e x y) {f : κ → τ} {t}
    (q : Part f y t) : Part (fun i => f (e i)) x t :=
  fun v => (p v).trans (q v)

lemma part_refl (x : Dye S A ι) : Part id x x :=
  fun _ => Tile.part_refl _

lemma part_zero (i : ι → κ) (hi : Function.Injective i) :
    Part i (0 : Dye S A ι) 0 := fun _ => Tile.part_zero i hi

lemma part_single {i : ι → κ} {v : P} {a : Tile (S.Y v) A ι} {b : Tile (S.Y v) A κ}
    (h : Tile.Part i a b) : Part i (single v a) (single v b) := by
  intro w
  by_cases e : w = v
  · subst w; simpa
  rw [hue_single_ne e, hue_single_ne e]
  exact Tile.part_zero _ h.inj

lemma part_perm (σ : ι ≃ κ) (x : Dye S A ι) : Part σ x (perm σ x) :=
  fun _ => Tile.part_perm _ _

lemma Part.act (p : Part e x y)
    (σ : ι ≃ τ) (f : κ ≃ υ) (g : ι → (A ⟶ᵍ A)) (h : κ → (A ⟶ᵍ A))
    (d : τ → υ)
    (ht : ∀ i, f (e i) = d (σ i)) (hg : ∀ i, h (e i) = g i) :
    Part d (act σ g x) (act f h y) :=
  fun v => (p v).act σ f g h d ht hg

lemma Part.tensor (p : Part e x y) {f : τ → υ}
    {x' : Dye S B τ} {y'} (q : Part f x' y') :
    Part (Prod.map e f) (tensor z x x') (tensor z y y') :=
  fun v => (p v).tensor z (q v)

lemma part_unit_right (u : S.F.unit ⟶ᵍ B) (p : A ▣ B ⟶ᵍ A)
    (h : S.F.id A ⊠ᵍ u ≫ᵍ p = S.F.unitor A) (x : Dye S A ι) (j : κ) :
    Part (fun i => (i,j)) x (tensor p x 0) :=
  fun _ => Tile.part_unit_right u p h _ j

lemma part_unit_left (u : S.F.unit ⟶ᵍ B) (p : B ▣ A ⟶ᵍ A)
    (h : u ⊠ᵍ S.F.id A ≫ᵍ p = S.F.swap _ _ ≫ᵍ S.F.unitor A) (x : Dye S A ι) (j : κ) :
    Part (fun i => (j,i)) x (tensor p 0 x) :=
  fun _ => Tile.part_unit_left u p h _ j

lemma test {y t : Dye S A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x x' : Dye S A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x' t ∧ x ≤ x') :
    y ≤ t := by
  intro v
  apply Tile.test
  intro j
  obtain ⟨_,_,_,_,_,a,b,c,r⟩ := h j
  exact ⟨_,_,_,_,_,a,b v,c v,r v⟩

lemma test_eq {y t : Dye S A κ}
    (h : ∀ j, ∃ (ι : Type) (_ : Fintype ι) (e : ι → κ) (x : Dye S A ι),
      j ∈ Set.range e ∧ Part e x y ∧ Part e x t) :
    y = t := by
  apply Dye.ext
  funext v
  apply Tile.test_eq
  intro j
  obtain ⟨_,_,_,_,a,b,c⟩ := h j
  exact ⟨_,_,_,_,a,b v,c v⟩

variable {D : Type*} {I : D → Type} [∀ p, Fintype (I p)] {d : ∀ p, I p → κ}

def pack (hd : Divides d) (x : ∀ p, Dye S A (I p)) : Dye S A κ where
  hue v := Tile.pack hd (fun p => (x p).hue v)
  rare := by
    filter_upwards [eventually_all.mpr fun p : hd.live => (x p).rare] with v hv
    apply Tile.zero_of_parts
    intro j
    obtain ⟨p,i,rfl⟩ := hd.cover j
    refine ⟨I p,inferInstance,d p,⟨i,rfl⟩,?_⟩
    rw [← hv ⟨p,(hd.mem_live p).mpr ⟨i⟩⟩]
    exact Tile.part_pack hd (fun p => (x p).hue v) p

lemma part_pack (hd : Divides d) (x : ∀ p, Dye S A (I p)) (p) :
    Part (d p) (x p) (pack hd x) :=
  fun v => Tile.part_pack hd (fun p => (x p).hue v) p

end Dye
end OAI.NumberTheory.BSD.RADCOM.C03.Casting
