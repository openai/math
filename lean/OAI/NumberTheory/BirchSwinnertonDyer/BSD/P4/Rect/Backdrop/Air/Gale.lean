module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Stream
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.ProtoArrow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure

/-!

# Laws of steering

Compare on horizontal rows, or with prototype operations.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
open _root_.CategoryTheory CategoryTheory Log Limits

variable {C : Context} {D E G : Backdrop C} {Y Z W : Primary}
variable {p q r : Packet} {P : Pool C} {l : Nat.Primes} {j : ℕ}

lemma fly_fly (b : D ≤ E) (Y : Primary) (h : Contact Y.height p q)
    (d : E ≤ G) (u : Contact Y.height q r) :
    fly b Y h ≫ fly d Y u = fly (b.trans d) Y (h.trans u) := by
  by_cases hr : Here C r.face
  · have hq := here_of_spanway u.spanway hr
    have hp := here_of_spanway h.spanway hq
    apply G.tone_extQ Y hr default
    intro j pos le v hv
    rw [Proj.Hom.toFinite,Functor.map_comp,Category.assoc,fly_tone d Y u hq hr pos le hv,
      fly_tone_assoc b Y h hp hq pos le hv,fly_tone _ Y _ hp hr pos le hv]
    unfold Proj.Hom.toFinite
    rw [← Functor.map_comp,plumb_plumb b (h.weaken le).spanway d (u.weaken le).spanway hr]
  · exact (G.K_out Y r hr).eq_of_tgt ..

lemma fly_id (D : Backdrop C) (Y : Primary) (p) :
    fly (le_refl D) Y (.refl p) = 𝟙 _ := by
  by_cases hp : Here C p.face
  · apply D.tone_extQ Y hp default
    intro j pos le u hu
    rw [fly_tone (le_refl D) Y (.refl p) hp hp pos le hu, D.plumb_id j hp]
    simp [Proj.Hom.toFinite]
  · exact (D.K_out Y p hp).eq_of_tgt ..

lemma send_fly (b : D ≤ E) (g : Y ⟶ Z)
    (h : Contact Y.height p q) (k : Contact Z.height p q) :
    D.send g p ≫ fly b Z k = fly b Y h ≫ E.send g q := by
  by_cases hq : Here C q.face
  · have hp := here_of_spanway h.spanway hq
    apply E.tone_extQ Z hq default
    intro j pos le u hu
    unfold Proj.Hom.toFinite
    rw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
      fly_tone b Z k hp hq pos le hu, D.send_tone_assoc g hp pos hu,
      E.send_tone g hq pos hu]
    rcases le_or_gt j Y.height with hj | hj
    · exact (fly_tone b Y h hp hq pos hj (hu.comp g)).symm
    · rw [D.tone_high Y hp _ hj,E.tone_high Y hq _ hj,zero_comp,comp_zero]
  · exact (E.K_out Z q hq).eq_of_tgt ..

variable (D)

lemma send_send (j : Y ⟶ Z) (k : Z ⟶ W) (p) :
    D.send j p ≫ D.send k p = D.send (j ≫ k) p := by
  by_cases hp : Here C p.face
  · have e := D.reference_free p
    rw [← cancel_mono (D.tether W hp e).hom,Category.assoc,D.send_tether,
      D.send_tether_assoc,D.send_tether,(D.fresh hp e).hand_comp (D.alive hp)]
  · exact (D.K_out W p hp).eq_of_tgt ..

lemma send_add (j k : Y ⟶ Z) (p) :
    D.send (j+k) p = D.send j p + D.send k p := by
  by_cases hp : Here C p.face
  · have e := D.reference_free p
    rw [← cancel_mono (D.tether Z hp e).hom,D.send_tether,Preadditive.add_comp,
      D.send_tether,D.send_tether,Stem.hand_add,Preadditive.comp_add]
  · exact (D.K_out Z p hp).eq_of_tgt ..

variable (Y)

lemma send_id (p) : D.send (𝟙 Y) p = 𝟙 _ := by
  by_cases hp : Here C p.face
  · have e := D.reference_free p
    rw [← cancel_mono (D.tether Y hp e).hom,D.send_tether,
      (D.fresh hp e).hand_id (D.alive hp),Category.comp_id,Category.id_comp]
  · exact (D.K_out Y p hp).eq_of_tgt ..

lemma K_unit (p) : IsZero (D.K Primary.unit p) := by
  by_cases hp : Here C p.face
  · have e := D.reference_free p
    have z := (D.fresh hp e).prototype_weight_zero (Y := Primary.unit)
      (D.alive hp) (Coeff.DRWeights.trivial _)
    exact z.of_iso (D.tether Primary.unit hp e)
  · exact D.K_out _ p hp

private lemma vanishes (p) (h : Here C p.face → ∀ j, IsZero (D.ground j p)) :
    IsZero (D.K Y p) := by
  by_cases hp : Here C p.face
  · have e := D.reference_free p
    have z := (D.fresh hp e).prototype_id_zero (D.alive hp) Y
      (fun j _ _ => (h hp j).eq_of_tgt ..)
    exact ((IsZero.iff_id_eq_zero _).mpr z).of_iso (D.tether Y hp e)
  · exact D.K_out Y p hp

lemma cell_empty (A : Plate) (h : ¬ A.Live) : IsZero (D.cell Y A) :=
  vanishes D Y _ fun hp j => D.ground_cell_empty j A hp h

lemma step_empty (s : Scene) (I : Slab) (h : I.hi ≤ I.lo) :
    IsZero (D.step Y s I) :=
  vanishes D Y _ fun hp j => D.ground_step_empty j s hp I h

lemma step_dead (s : Scene) (I) (h : s.mask = ∅) : IsZero (D.step Y s I) :=
  vanishes D Y _ fun hp j => D.ground_step_dead j s hp I h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Air
