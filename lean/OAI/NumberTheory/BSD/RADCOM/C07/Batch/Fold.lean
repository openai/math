module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Stone
import OAI.NumberTheory.BSD.RADCOM.Cat.Meets.Tensor

/-!
# Description of cone kernels and rules

`Fold`: clock-band and single-pair vanishing data on a tensor product.
Shifted naturality, compatibility with adding spectators.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Arr Cut Cones

variable {C : Sheet} [C.Tensor] [C.Rectangle] {Λ : Type*}

def Granted (B : Box) (a : Ask) (r : Grant Λ) :=
  r.Valid B {a.t.y} ∧ a.test.Allows r

def foldRect (t : Draw) (X Y : C.Ob) (c : Box → C.Cut) (P Q : Λ → ℝ → C.Cut)
    (r : Grant Λ) :=
  c r.b * Y.full ⊔ P (r.g t.y) (r.y t.y) * Y.full ⊔ X.full * Q (r.g t.y) (r.z t.y)

structure Fold (B : Box) (a : Ask) (X Y : C.Ob)
    (c : Box → C.Cut) (P Q : Λ → ℝ → C.Cut) (K : C.Cut) : Prop where
  clock {b} : b ≤ B → c b ≤ X.full
  left (g d) : P g d ≤ X.full
  right (g d) : Q g d ≤ Y.full
  le : K ≤ (X*Y).full
  grant {r} : Granted B a r → K ≤ foldRect a.t X Y c P Q r
  glb {U} : U ≤ (X*Y).full →
    (∀ r, Granted B a r → U ≤ foldRect a.t X Y c P Q r) → U ≤ K

variable {B B' : Box} {a : Ask} {t : Draw} {e e' l g : ℝ}

theorem Granted.thicken (s : t.Shift B B' e e' l g) {r : Grant Λ}
    (h : Granted B' ⟨t,e',l⟩ r) :
    Granted B ⟨t,e,l⟩ {r with b := r.b.box (r.b.h + g)} := by
  refine ⟨⟨le_trans ?_ s.smaller,h.1.y,h.1.z⟩, ?_⟩
  · exact ⟨h.1.sub.1, max_le_max (add_le_add_left h.1.sub.2 _) le_rfl⟩
  rintro ⟨x,u⟩ hx
  have hu : u ≤ r.b.h + g :=
    hx.2.2.trans (le_of_eq (max_eq_left (add_nonneg r.b.h_nonneg s.gap)))
  refine (h.2 (x,r.b.h) ⟨hx.1,r.b.h_nonneg,le_rfl⟩).trans ?_
  change e' - l * r.b.h ≤ e - l * u
  rw [s.threshold]
  have hl : 0 ≤ l := (Real.exp_pos _).le.trans s.left.slope
  linarith [mul_le_mul_of_nonneg_left hu hl]

namespace Fold

variable {X X' Y : C.Ob} {c c' : Box → C.Cut}
  {P P' Q : Λ → ℝ → C.Cut} {K K' : C.Cut}

theorem unique (h : Fold B a X Y c P Q K) (h' : Fold B a X Y c P Q K') : K = K' :=
  le_antisymm (h'.glb h.le (fun _ => h.grant)) (h.glb h'.le (fun _ => h'.grant))

theorem carry (h : Fold B ⟨t,e,l⟩ X Y c P Q K)
    (h' : Fold B' ⟨t,e',l⟩ X' Y c' P' Q K')
    (s : t.Shift B B' e e' l g) {f : C.Arr} (hf : f :ₒ X ⟶ X')
    (packet : ∀ i d, f.map (P i d) ≤ P' i d)
    (clock : ∀ b ≤ B', f.map (c (b.box (b.h + g))) ≤ c' b) :
    (f * Y.id).map K ≤ K' := by
  rcases hf with ⟨rfl,rfl⟩
  apply h'.glb (by simpa only [tgt_mul,Ob.tgt_id] using (f * Y.id).map_le_full K)
  intro r hr
  have hx := hr.thicken s
  refine (map_mono _ (h.grant hx)).trans ?_
  unfold foldRect
  rw [map_sup, map_sup, map_mul_id (h.clock hx.1.sub) le_rfl, map_mul_id (h.left ..) le_rfl,
    map_mul_id le_rfl (h.right ..)]
  exact sup_le_sup (sup_le_sup (mul_le_mul' (clock r.b hr.1.sub) le_rfl)
    (mul_le_mul' (packet ..) le_rfl)) (mul_le_mul' (map_le_full ..) le_rfl)

variable (h : Fold B a X Y c P Q K)
include h
variable [C.Length] [C.Complete] [C.ProductLength] [C.FlatRects]

theorem over (Z : C.Ob) {U : C.Cut} :
    U ≤ K * Z.full ↔ U ≤ (X*Y).full * Z.full ∧
      ∀ r, Granted B a r → U ≤ foldRect a.t X Y c P Q r * Z.full := by
  let f := fun r : {r : Grant Λ // Granted B a r} => foldRect a.t X Y c P Q r.1
  have hf (r) : f r ≤ (X*Y).full :=
    sup_le (sup_le (mul_le_full (h.clock r.2.1.sub) le_rfl)
      (mul_le_full (h.left ..) le_rfl)) (mul_le_full le_rfl (h.right ..))
  have m : K = meets (X*Y).full f :=
    le_antisymm (le_meets h.le fun r => h.grant r.2)
      (h.glb (meets_le_self ..) fun r hr => meets_le _ f ⟨r,hr⟩)
  rw [m, meets_mul_cut le_rfl hf le_rfl, le_meets_iff, Subtype.forall]

theorem after (Z : C.Ob) :
    Fold B a X (Y * Z) c P (fun i d => Q i d * Z.full) (K * Z.full) where
  clock hb := h.clock hb
  left := h.left
  right i d := mul_le_full (h.right i d) le_rfl
  le := by rw [← mul_assoc]; exact mul_le_full h.le le_rfl
  grant hr := by
    simpa only [foldRect, Ob.full_mul, sup_mul_cut, mul_assoc] using
      mul_le_mul' (h.grant hr) (le_refl Z.full)
  glb hu hg := by
    rw [h.over]
    simpa only [foldRect, Ob.full_mul, sup_mul_cut, mul_assoc] using And.intro hu hg

theorem behind {Z : C.Ob} (ha : Y.Apart Z) :
    Fold B a (X*Z) Y (fun b => c b * Z.full) (fun i d => P i d * Z.full) Q (K * Z.full) := by
  have full : (X*Y).full * Z.full = (X*Z*Y).full := by
    rw [← Ob.full_mul, mul_assoc, ha.eq, ← mul_assoc]
  have rect (r) : foldRect a.t X Y c P Q r * Z.full =
      foldRect a.t (X*Z) Y (fun b => c b * Z.full) (fun i d => P i d * Z.full) Q r := by
    unfold foldRect
    simp only [Ob.full_mul, sup_mul_cut, mul_assoc]
    rw [(ha.commute_cut le_rfl le_rfl).eq, (ha.commute_cut (h.right ..) le_rfl).eq]
  exact {
    clock := fun hb => mul_le_full (h.clock hb) le_rfl
    left := fun i d => mul_le_full (h.left i d) le_rfl
    right := h.right
    le := full ▸ mul_le_mul' h.le le_rfl
    grant := fun hr => by rw [← rect]; exact mul_le_mul' (h.grant hr) le_rfl
    glb := fun hu hg => by simpa only [h.over, full, rect] using And.intro hu hg
  }

end Fold
end OAI.NumberTheory.BSD.RADCOM.Trials
