module

public import OAI.NumberTheory.Langlands.Cuts.CohExact
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Testing maps out of a free-like panel on cohomology

If P lies in a heart and has no maps to higher bands, then
maps out of P biject with maps on cohomology. Likewise for
cohomology evaluated after a display full and faithful on the
heart. More generally for suitable homological realizations.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory Function
open scoped Ac

variable {C D : TriCat.{0}} {P : Cuts C} {Q : Cuts D}
    {A : Ac.{0}} [Abel A] {p q : ℝ}

variable (H : AF C.ac A)


variable (X : C)
    (ex : ∀ ⦃Y Z T : C⦄ ⦃f : Y ⟶ Z⦄ ⦃g : Z ⟶ T⦄,
      C.tri f g → ExactA (H.map (C.packMor f)) (H.map (C.packMor g)))

include ex


private lemma bij_iff {Y Z B T : C} {f : B ⟶ Y} {g : Y ⟶ Z} {k : Z ⟶ T}
    (s : C.tri f g) (t : C.tri g k)
    (a : IsZeroA (H (C.pack B)) ∧ ∀ i : X ⟶ B, i = 0)
    (b : IsZeroA (H (C.pack T)) ∧ ∀ i : X ⟶ T, i = 0) :
    Bijective (fun i : X ⟶ Y ↦ H.map (C.packMor i)) ↔
    Bijective (fun i : X ⟶ Z ↦ H.map (C.packMor i)) := by
  have hm := (ex s).monic_iff.mpr (a.1.eq_from _)
  have he := (ex t).epic_iff.mpr (b.1.eq_to _)
  have hb : Bijective (fun i : Mor (H (C.pack X)) _ ↦ i ≫ₐ H.map (C.packMor g)) := by
    obtain ⟨j, _, hj⟩ := hm.isIso he
    exact ⟨fun _ _ => hm.cancel.mp, fun y => ⟨y ≫ₐ j, by dsimp only; rw [Mor.seq_assoc, hj, Mor.seq_aid]⟩⟩
  have hx : Bijective (fun i : X ⟶ Y ↦ i ≫ g) :=
    ⟨fun _ _ => s.lift_ext a.2, fun _ => t.lift (b.2 _)⟩
  refine (hb.of_comp_iff' _).symm.trans (Iff.trans ?_ (hx.of_comp_iff _))
  exact iff_of_eq (congrArg Bijective (funext fun _ ↦ (H.map_seq ..).symm))

public theorem panel_probe
    (high : ∀ ⦃Y⦄, P.High (p+1) Y → IsZeroA (H (C.pack Y)) ∧ ∀ i : X ⟶ Y, i = 0)
    (low : ∀ ⦃Y⦄, P.Low p Y → IsZeroA (H (C.pack Y)) ∧ ∀ i : X ⟶ Y, i = 0)
    (heart : ∀ Y, P.Ioc p (p+1) Y → Bijective (fun i : X ⟶ Y ↦ H.map (C.packMor i)))
    (Z) :
    Bijective (fun i : X ⟶ Z ↦ H.map (C.packMor i)) := by
  obtain ⟨g, _, t⟩ := (P.cut p Z).ext
  obtain ⟨_, _, s⟩ := C.fiber g
  have b := P.lower_low p Z
  apply (bij_iff H X ex s t (low (P.low_shift (s.susp t) b (by linarith))) (low b)).mp
  obtain ⟨_, k, s⟩ := (P.cut (p+1) (P.upper p Z)).ext
  obtain ⟨_, _, t⟩ := C.cone k
  have a := P.upper_high (p+1) (P.upper p Z)
  apply (bij_iff H X ex s t (high a)
    (high (P.high_shift (s.susp t) a (by linarith)))).mpr
  exact heart _ (P.piece_ioc ..)

omit ex

public lemma Hmap_bijective (X Y : P.heart p) :
    Bijective (P.Hmap p (X := X.1) (Y := Y.1)) := by
  change Bijective (fun f : Mor X Y ↦ P.Hmap p f.unheart)
  let i := P.Hiso p X
  let j := P.Hiso p Y
  have e (f : Mor X Y) : i.hom ≫ₐ P.Hmap p f.unheart = f ≫ₐ j.hom :=
    (P.Hiso_nat p f).symm
  constructor
  · intro f g h
    exact j.hom_monic.cancel.mp (by dsimp only at h; rw [← e, ← e, h])
  intro f
  refine ⟨i.hom ≫ₐ f ≫ₐ j.inv, i.hom_epic.cancel.mp ?_⟩
  dsimp only
  rw [e, Mor.seq_assoc, Mor.seq_assoc, j.inv_hom, Mor.seq_aid]

public structure PortLink (P : Cuts C) (p : ℝ) (Q : Cuts D) (q : ℝ) (G : C ⥤ D) : Prop where
  exact : TriCat.Exact G
  heart ⦃Y⦄ : P.Ioc p (p+1) Y → Q.Ioc q (q+1) (G.obj Y)
  high ⦃Y⦄ : P.High (p+1) Y → Q.High (q+1) (G.obj Y)
  low ⦃Y⦄ : P.Low p Y → Q.Low q (G.obj Y)
  ff ⦃X Y⦄ : P.Ioc p (p+1) X → P.Ioc p (p+1) Y → Bijective (G.map (X := X) (Y := Y))

@[expose] public def ProjectiveDetector (P : Cuts C) (p : ℝ) (X : P.heart p) : Prop :=
  ∀ ⦃Y⦄, P.High (p+1) Y → ∀ i : X.1 ⟶ Y, i = 0

namespace PortLink

variable {G : C ⥤ D}

public lemma id (P : Cuts C) (p) : PortLink P p P p (𝟭 _) :=
  ⟨fun _ _ _ _ _ t => t, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ _ _ _ => bijective_id⟩

public theorem probe [G.Additive]
    (h : PortLink P p Q q G) (X : P.heart p) (hx : ProjectiveDetector P p X) (Z) :
    Bijective (fun f : X.1 ⟶ Z ↦ Q.Hmap q (G.map f)) :=
  panel_probe ((TriCat.af G).seq (Q.coh q)) X.1
    (fun _ _ _ _ _ t => Q.Hmap_exact q (h.exact t))
    (fun _ hk => ⟨Q.H_zero_high q (h.high hk), hx hk⟩)
    (fun _ hk => ⟨Q.H_zero_low q (h.low hk), P.orth X.2.1 hk⟩)
    (fun _ hy => (Hmap_bijective ⟨_, h.heart X.2⟩ ⟨_, h.heart hy⟩).comp (h.ff X.2 hy)) Z

end PortLink

public theorem ProjectiveDetector.probe {X : P.heart p} (hx : ProjectiveDetector P p X) (Z) :
    Bijective (fun f : X.1 ⟶ Z ↦ P.Hmap p f) :=
  (PortLink.id P p).probe _ hx Z

end OAI.NumberTheory.Langlands.Cuts
