module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Goal
import OAI.NumberTheory.BSD.RADCOM.C02.PP.Arrays
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Shear
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Concrete
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Transfer

/-! # Subspace windows and the local realization theorem -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

namespace Target
open OAI.NumberTheory.HeckeWeil.AR

open OAI.NumberTheory.HeckeWeil.G Layout

variable {ι : Type 1} [Nonempty ι] {τ : Type} {X : Tile ι τ}
variable {A B C Z : Rows ι} {L M N : Layout τ}
variable (I J : Slots)
variable {E : Env X} [E.Laws]

open C02 Cell SlotsLA

/-! ## Windows of predicates -/

@[instance_reducible] def literal (E : Env X) [E.Laws] (A : Rows ι) (L : Layout τ) :
    Cell (fun I => Obj E (arrayRows I A) L) where
  stack I J P := Obj.gate (fuseGate I J A) (.refl _) (Obj.stack I P)
  perm I J e P := Obj.gate (permGate I J A e) (.refl _) P
  mix I g P := Obj.move (.mix I g) (.refl _) P

open Mat

omit [E.Laws] in
/-- Evaluation in one test model, expressed in slot coordinates. -/
def test (m : Model X L Z) (P : Obj E (arrayRows I A) L) : Submodule ℚ (I → Mat Z A) :=
  (P.val m).map (coords I).toLinearMap

omit [E.Laws] in
lemma test_mem (m : Model X L Z) (P : Obj E (arrayRows I A) L) (f) :
    coords I f ∈ test I m P ↔ f ∈ P.val m := by
  simp [test]

lemma test_const (m : Model X L Z) (P : Obj E A L) :
    test I m (Obj.stack I (fun _ => P)) = boxed I (P.val m) := by
  ext x
  obtain ⟨f,rfl⟩ := (coords I).surjective x
  rw [test_mem, mem_boxed]
  rfl

lemma test_stack (m : Model X L Z) (P : I → Obj E (arrayRows J A) L) :
    test (I.prod J) m ((literal E A L).stack I J P) =
      striped _ (fun i => test J m (P i)) := by
  ext x
  obtain ⟨f,rfl⟩ := (coords (I.prod J)).surjective x
  let e := Iso.gate (fuseGate I J A)
  obtain ⟨f,rfl⟩ : ∃ f', f = e.hom ⋄ f' := ⟨_, (e.hom_inv_assoc f).symm⟩
  rw [test_mem, mem_striped]
  simp only [literal, Obj.gate_val, Form.rel_id]
  change e.hom ⋄ f ∈ (Form.im e.hom _) m ↔ _
  rw [Form.im_iso_mem, Obj.stack_val, Form.mem_stack]
  refine forall_congr' fun i => ?_
  have h : (fun j => coords (I.prod J) (e.hom ⋄ f) (i,j)) = coords J (take I i ⋄ f) :=
    funext fun j => take_fuse I J f (i,j)
  rw [h, test_mem]

lemma test_motion (m : Model X L Z) (e : Iso (arrayRows I A) (arrayRows J A))
    (F : (I → Mat Z A) →ₗ[ℚ] (J → Mat Z A))
    (h : ∀ f, coords J (e.hom ⋄ f) = F (coords I f))
    (P : Obj E (arrayRows I A) L) :
    test J m (Obj.move e (.refl _) P) = (test I m P).map F := by
  rw [test, Obj.move_val, Form.rel_id, test]
  change ((P.val m).map e.hom.post).map _ = _
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext h

lemma test_perm (m : Model X L Z) (e : I ≃ J) (P : Obj E (arrayRows I A) L) :
    test J m ((literal E A L).perm I J e P) =
      (test I m P).map (relabel _ e).toLinearMap :=
  test_motion I J m (.gate (permGate I J A e)) (relabel _ e).toLinearMap
    (fun f => funext fun k => take_perm I J e f k) P

lemma test_mix (m : Model X L Z) (g : I.GLQ) (P : Obj E (arrayRows I A) L) :
    test I m ((literal E A L).mix I g P) =
      (test I m P).map (expand _ g.toLinearMap) := by
  refine test_motion I I m (.mix I g) _ ?_ P
  intro f
  funext j
  classical
  rw [expand_apply]
  change take I j ⋄ Mat.mix I g ⋄ f = _
  rw [take_mix]
  simp only [coeff_apply]
  rfl

lemma literal_win (P Q : Obj E A L) (h : P ≤ Q) :
    (literal E A L).Win
      (fun I => Obj.stack I (fun _ => P)) (fun I => Obj.stack I (fun _ => Q)) := by
  refine Win.of_sim (fun m : Σ Z, Model X L Z =>
    concrete_win (h m.2)) {
      rel := fun {I} R f => ∀ m, test I m.2 R = f m
      total := fun R _ _ => ⟨_,fun _ => rfl⟩
      uniq := ?_
      bot := fun _ _ => test_const ..
      top := fun _ _ => test_const ..
      inf := ?_
      sup := ?_
      stack := ?_
      perm := ?_
      mix := ?_ }
  · intro I R S f hr hs
    refine Obj.ext (Form.ext_mem fun {Z} m a => ?_)
    rw [← test_mem I, ← test_mem I]
    rw [show test I m R = test I m S from (hr ⟨_,m⟩).trans (hs ⟨_,m⟩).symm]
  · intro I R S f g hr hs m
    rw [Pi.inf_apply, ← hr, ← hs]
    exact Submodule.map_inf _ (coords I).injective
  · intro I R S f g hr hs m
    rw [Pi.sup_apply, ← hr, ← hs]
    exact Submodule.map_sup ..
  · intro I J R f hr m
    simp_rw [← hr]
    exact test_stack ..
  · intro I J e R f hr m
    simp_rw [← hr]
    exact test_perm ..
  · intro I g R f hr m
    simp_rw [← hr]
    exact test_mix ..

/-! ## Sequential approximation -/

open Filter
open scoped Topology

def Limit (x : Space E A L) (P : ℕ → Obj E A L) : Prop :=
  Tendsto (fun n => put (P n)) atTop (𝓝 x)

lemma hasLimit (x : Space E A L) : ∃ P, Limit x P := by
  obtain ⟨y,hy,k⟩ := mem_closure_iff_seq_limit.mp (densePut x)
  choose P h using hy
  exact ⟨P,by simpa only [Limit, h] using k⟩

namespace Limit

variable {x y : Space E A L} {P Q : ℕ → Obj E A L}

lemma inf (h : Limit x P) (k : Limit y Q) :
    Limit (x ⊓ y) (P ⊓ Q) := by
  simp only [Limit, Pi.inf_apply, put_inf]
  exact Tendsto.inf_nhds h k

lemma sup (h : Limit x P) (k : Limit y Q) :
    Limit (x ⊔ y) (P ⊔ Q) := by
  simp only [Limit, Pi.sup_apply, put_sup]
  exact Tendsto.sup_nhds h k

lemma move (e : Iso A B) (h : Limit x P) :
    Limit (motion e (.refl _) x) (fun n => Obj.move e (.refl _) (P n)) := by
  simp only [Limit, ← motion_put]
  exact ((continuous_motion ..).tendsto x).comp h

lemma stack {x : I → Space E A L} {P : I → ℕ → Obj E A L}
    (h : ∀ i, Limit (x i) (P i)) :
    Limit (array I x) (fun n => Obj.stack I (fun i => P i n)) := by
  have t : Tendsto (fun n i => put (P i n)) atTop (𝓝 x) :=
    tendsto_pi_nhds.mpr h
  simp only [Limit, ← array_put]
  exact ((continuous_array I).tendsto x).comp t

end Limit

@[instance_reducible] def cell (E : Env X) [E.Laws] (A : Rows ι) (L : Layout τ) :
    Cell (fun I => Space E (arrayRows I A) L) where
  stack I J x := act (fuseGate I J A) (.refl _) (array I x)
  perm I J e x := act (permGate I J A e) (.refl _) x
  mix I g x := blend I g x

lemma win (x y : Space E A L) (xy : x ≤ y) :
    (cell E A L).Win (basedEnd (fun I => array I) x) (basedEnd (fun I => array I) y) := by
  obtain ⟨P,h⟩ := hasLimit x
  obtain ⟨Q,k⟩ := hasLimit y
  have k' := h.sup k
  rw [sup_eq_right.mpr xy] at k'
  exact Win.of_sim (fun n => literal_win (P n) ((P ⊔ Q) n) le_sup_left) {
    rel := Limit
    total := fun z _ _ => hasLimit z
    uniq := fun hz hz' => tendsto_nhds_unique hz hz'
    bot := fun I => Limit.stack I (fun _ => h)
    top := fun I => Limit.stack I (fun _ => k')
    inf := Limit.inf
    sup := Limit.sup
    stack := fun I _ {_ _} hz => Limit.move _ (Limit.stack I hz)
    perm := fun _ _ _ => Limit.move _
    mix := fun _ _ => Limit.move _ }

/-! ## Gathering the axioms -/

lemma based : (cell E A L).Based (fun I => array I) := by
  intro I x
  simp only [cell]
  rw [fuse_array I singleSlot (fun i _ => x i), perm_array]
  rfl

lemma basedLat : BasedLat (array (E := E) (A := A) (L := L)) where
  inf x y := array_inf _ (fun _ => x) (fun _ => y)
  sup x y := array_sup _ (fun _ => x) (fun _ => y)

lemma looseWin : Mark.LooseWindow (web E) := fun _ => win

local instance : Mark.Loose (web E) where
  toLooseData := inferInstance
  lstk_inf I := array_inf I
  lstk_sup I := array_sup I
  lstk_shift I := array_shift I
  dist_lstk I := array_dist I
  lstk_const I := array_const I
  lstk_ten I := array_tensor I
  ctrl_lstk I := ctrl_array I
  perm_lstk I J := perm_array I J
  fuse_lstk I J := fuse_array I J

  lmix_id I := blend_id I
  lmix_trans I := blend_trans I
  lmix_inf I _ g := motion_inf (.mix I g) _
  lmix_shift I _ g := motion_shift (.mix I g) _
  dist_lmix I _ g := motion_dist (.mix I g) _
  lmix_act I _ _ g e := blend_act I g e.1 e.2
  lmix_ten I := blend_tensor I
  lmix_const I := blend_const I

  lmix_only I _ g i j hg x u h :=
    (win u x h).mix_only based I g i j hg
  lshear_elim x y u v h₁ h₂ h₃ h₄ :=
    (win u v (h₁.trans h₃)).shear_elim based basedLat x y h₁ h₂ h₃ h₄

public theorem realizes : Goal where
  realizes E :=
    ⟨web E, inferInstance, inferInstance, inferInstance, point E,
      works E looseWin fuseMix (fun I => point_stack I) (fun I => point_mix I)⟩

end Target
end OAI.NumberTheory.BSD.RADCOM.PP
