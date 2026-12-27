module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Exact

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-!
# Results for pairs

* Long exact sequence of pairs and triples.
* Homotopy invariance.
* Excision and relative MV.
* Coefficient-change SES.
* Comparison to kernel.
-/

namespace DG.Hom

variable {A B C : DG}

theorem triple_les (f : A.Hom B) (g : B.Hom C) (h : A.Hom C) (e : ∀ x, g (f x) = h x) :
    LES (f.fiberMap h A.id g (fun x => (e x).symm)).H
      (h.fiberMap g f C.id e).H (f.fiberIn.H.composeRight g.fiberFst.H) := by
  rw [← H_composeRight]
  constructor <;> rw [exact_H_iff]
  · constructor
    · rintro ⟨b,c⟩ hc
      simp [Fiber.cycle_iff] at hc
      exact ⟨(0,-c),by ext <;> simp [hc.2]⟩
    · rintro ⟨a,b⟩ hc ⟨⟨t,s⟩,r⟩
      have ra := congrArg Prod.fst r
      have rb := congrArg Prod.snd r
      simp [Fiber.cycle_iff] at hc ra rb
      refine ⟨(b - f t,-s), ?_, (t,0), ?_⟩
      · rw [Fiber.cycle_iff]; simp [Cycle,e,ra,← rb,hc.2]
      · ext <;> simp [ra]
  · constructor
    · rintro ⟨a,b⟩ hc
      simp [Fiber.cycle_iff] at hc
      exact ⟨(b,0),by ext <;> simp [hc.2]⟩
    · rintro ⟨a,c⟩ hc ⟨⟨b,t⟩,r⟩
      have ra := congrArg Prod.fst r
      have rc := congrArg Prod.snd r
      simp [Fiber.cycle_iff] at hc ra rc
      refine ⟨(a,b), (Fiber.cycle_iff _).mpr ⟨hc.1,ra.symm⟩, (0,t), ?_⟩
      ext <;> simp [← rc]
  · constructor
    · rintro ⟨a,c⟩ hc
      simp [Fiber.cycle_iff] at hc
      exact ⟨(a,0),by ext <;> simp [hc.1.eq]⟩
    · rintro ⟨b,c⟩ hc ⟨⟨a,t⟩,r⟩
      have ra := congrArg Prod.fst r
      have rb := congrArg Prod.snd r
      simp [Fiber.cycle_iff] at hc ra rb
      refine ⟨(a,c + g t), ?_, (-t,0), ?_⟩
      · rw [Fiber.cycle_iff]; simp [Cycle,ra,← hc.2,← rb,e]
      · ext <;> simp [← rb]

end DG.Hom

namespace Sing

open scoped unitInterval
open Function

section
variable {A B C X Y Z : Type}
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {f : A → X} {g : B → Y} {h : C → Z}
variable {i : A → B} {x : X → Y} {j : B → C} {y : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

theorem rel_les (hf : Continuous f) (M : Type) [AddCommGroup M] :
    DG.LES (bRelOut hf M) (bPull hf M) (bRelIn hf M) :=
  (pull hf M).fiber_les

theorem triple_les {k : A → C} (hi : Continuous i) (hj : Continuous j)
    (hk : Continuous k) (e : ∀ x, j (i x) = k x)
    (M : Type) [AddCommGroup M] :
    DG.LES
      (bRelPull hk hj hi continuous_id (fun x => (e x).symm) M)
      (bRelPull hi hk continuous_id hj e M)
      ((bRelIn hj M).composeRight (bRelOut hi M)) := by
  have sq (x) : pull hi M (pull hj M x) = pull hk M x := by
    rw [pull_pull,pull_congr (hj.comp hi) hk M e]
  unfold bRelPull
  have p : relPull hk hj hi continuous_id (fun x => (e x).symm) M =
      (pull hj M).fiberMap (pull hk M) (DG.id _) (pull hi M) (fun x => (sq x).symm) := by
    ext <;> simp [relPull_apply]
  have q : relPull hi hk continuous_id hj e M =
      (pull hk M).fiberMap (pull hi M) (pull hj M) (DG.id _) sq := by
    ext <;> simp [relPull_apply]
  rw [p,q]
  exact DG.Hom.triple_les (pull hj M) (pull hi M) (pull hk M) sq

variable (hf : Continuous f) (hg : Continuous g)

theorem relPull_qi
    (hi : Continuous i) (hx : Continuous x) (sq : ∀ a, x (f a) = g (i a))
    (M : Type) [AddCommGroup M] (hi' : (pull hi M).QI) (hx' : (pull hx M).QI) :
    (relPull hf hg hi hx sq M).QI :=
  DG.Hom.fiberMap_qi _ _ _ _ (pull_square hf hg hi hx sq M) hx' hi'

theorem bRelPull_homotopy {i' : A → B} {x' : X → Y}
    (hi : Continuous i) (hx : Continuous x) (sq : ∀ a, x (f a) = g (i a))
    (hi' : Continuous i') (hx' : Continuous x') (sq' : ∀ a, x' (f a) = g (i' a))
    (H : I × A → B) (K : I × X → Y)
    (hH : Continuous H) (hK : Continuous K)
    (e : ∀ t a, K (t, f a) = g (H (t,a)))
    (hH₀ : ∀ a, H (0,a) = i a) (hK₀ : ∀ z, K (0,z) = x z)
    (hH₁ : ∀ a, H (1,a) = i' a) (hK₁ : ∀ z, K (1,z) = x' z)
    (M : Type) [AddCommGroup M] :
    bRelPull hf hg hi hx sq M = bRelPull hf hg hi' hx' sq' M := by
  let := contractible_I
  have hc := (continuous_id (X := I)).prodMap hf
  have e' : ∀ a : I × A, K (Prod.map id f a) = g (H a) := fun a => e _ _
  ext y₀
  have surj : Surjective (bRelPull hc hf continuous_snd continuous_snd (fun _ => rfl) M) :=
    (relPull_qi hc hf _ _ _ M (pull_qi_snd ..) (pull_qi_snd ..)).surjective
  obtain ⟨z,hz⟩ := surj (bRelPull hc hg hH hK e' M y₀)
  have aux (t : I) {i'' : A → B} {x'' : X → Y}
      (hi'' : Continuous i'') (hx'' : Continuous x'') (sq'' : ∀ a, x'' (f a) = g (i'' a))
      (hHt : ∀ a, H (t,a) = i'' a) (hKt : ∀ z, K (t,z) = x'' z) :
      z = bRelPull hf hg hi'' hx'' sq'' M y₀ := by
    have at_t (X : Type) [TopologicalSpace X] : Continuous (fun a : X => (t,a)) :=
      continuous_const.prodMk continuous_id
    have h := congrArg (bRelPull hf hc (at_t A) (at_t X) (fun _ => rfl) M) hz
    rw [bRelPull_bRelPull,bRelPull_bRelPull,
      bRelPull_congr hf hg (hH.comp (at_t _)) (hK.comp (at_t _)) (e t) hi'' hx'' sq'' M hHt hKt] at h
    change bRelPull hf hf continuous_id continuous_id (fun _ => rfl) M z = _ at h
    simpa using h
  exact (aux 0 hi hx sq hH₀ hK₀).symm.trans (aux 1 hi' hx' sq' hH₁ hK₁)

/-- Comparison kernel→relative. -/
abbrev kerToRel (M : Type) [AddCommGroup M] :
    (pull hf M).ker.dg.Hom (Rel hf M) :=
  (pull hf M).fiberLift (pull hf M).ker.ι (fun a => a.prop)

theorem kerToRel_qi (M : Type) [AddCommGroup M] (h : Injective f) :
    (kerToRel hf M).QI :=
  ((pull hf M).ses_ker (pull_surjective hf M h)).triangle.liftQI

theorem exists_rel_cl (h : Injective f) (y : RelBetti hf M) :
    ∃ (a : Co X M) (ha : (Rel hf M).Cycle (a,0)),
      (Rel hf M).cl (a,0) ha = y := by
  obtain ⟨x,rfl⟩ := (kerToRel_qi hf M h).surjective y
  induction x using DG.H_induction with
  | cl a ha =>
    rw [DG.Hom.H_cl]
    exact ⟨a,_,rfl⟩

theorem exists_rel_cl_deg (h : Injective f) {k} {y : RelBetti hf M}
    (dy : (RelBetti hf M).Deg k y) :
    ∃ (a : Co X M) (ha : (Rel hf M).Cycle (a,0)),
      (Co X M).Deg k a ∧ (Rel hf M).cl (a,0) ha = y := by
  obtain ⟨x,rfl⟩ := (kerToRel_qi hf M h).surjective y
  obtain ⟨a,ha,da,rfl⟩ :=
    ((kerToRel hf M).H.deg_of₀ (kerToRel_qi hf M h).injective dy).exists_cl
  rw [DG.Hom.H_cl]
  exact ⟨a,_,(pull hf M).ker.ι.deg₀ da,rfl⟩

theorem bRelOut_bijective [IsEmpty A] (M : Type) [AddCommGroup M] :
    Bijective (bRelOut hf M) :=
  (rel_les hf M).bijective_iff.mpr (fun _ => Subsingleton.elim ..)

theorem relCoeff_injective (u : M →+ N) (hu : Injective u) :
    Injective (relCoeff hf u) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  rw [relCoeff_apply,Prod.ext_iff] at h
  exact Prod.ext ((coeff_injective X u hu) (by simpa using h.1))
    ((coeff_injective A u hu) (by simpa using h.2))

theorem relCoeff_surjective (u : M →+ N) (hu : Surjective u) :
    Surjective (relCoeff hf u) := by
  intro a
  obtain ⟨b,hb⟩ := coeff_surjective X u hu a.1
  obtain ⟨c,hc⟩ := coeff_surjective A u hu a.2
  exact ⟨(b,c), by rw [relCoeff_apply]; exact Prod.ext hb hc⟩

theorem relCoeff_exact (u : M →+ N) (v : N →+ L) (h : Exact u v) :
    Exact (relCoeff hf u) (relCoeff hf v) := by
  intro a
  constructor
  · intro ha
    rw [relCoeff_apply, Prod.ext_iff] at ha
    obtain ⟨b,hb⟩ := (coeff_exact X u v h a.1).mp ha.1
    obtain ⟨c,hc⟩ := (coeff_exact A u v h a.2).mp ha.2
    exact ⟨(b,c), by rw [relCoeff_apply]; exact Prod.ext hb hc⟩
  · rintro ⟨b,rfl⟩
    ext <;> simp [relCoeff_apply, (coeff_exact _ u v h).apply_apply_eq_zero]

theorem relCoeff_ses (u : M →+ N) (v : N →+ L)
    (hu : Injective u) (h : Exact u v) (hv : Surjective v) :
    DG.SES (relCoeff hf u) (relCoeff hf v) :=
  ⟨relCoeff_injective hf u hu, relCoeff_exact hf u v h, relCoeff_surjective hf v hv⟩

end

namespace MV

open Topology

variable {W U V X : Type} [TopologicalSpace W] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace X]
variable {p : W → U} {s : W → V} {i : U → X} {j : V → X}

variable (h : MV p s i j)

theorem excision (M : Type) [AddCommGroup M] :
    (relPull h.cp h.cj h.cs h.ci h.comm M).QI :=
  (h.co M).qi

theorem δ_excision (M : Type) [AddCommGroup M] (y) (x)
    (e : bRelPull h.cp h.cj h.cs h.ci h.comm M y = - bRelIn h.cp M x) :
    h.δ M x = bRelOut h.cj M y :=
  (h.co M).δ_of_fiberIn y x e

variable {W' U' V' X' : Type} [TopologicalSpace W'] [TopologicalSpace U']
  [TopologicalSpace V'] [TopologicalSpace X']
variable {p' : W' → U'} {s' : W' → V'} {i' : U' → X'} {j' : V' → X'}
variable {w : W' → W} {u : U' → U} {v : V' → V} {f : X' → X}
variable (h' : MV p' s' i' j')
  (hw : Continuous w) (hu : Continuous u) (hv : Continuous v) (hf : Continuous f)
  (ep : ∀ x, p (w x) = u (p' x)) (es : ∀ x, s (w x) = v (s' x))
  (ei : ∀ x, i (u x) = f (i' x)) (ej : ∀ x, j (v x) = f (j' x))
  (M : Type) [AddCommGroup M]

/-- Mayer–Vietoris for pairs. `h` is ambient MV and `h'` the MV for subspaces. -/
theorem rel :
    DG.Bicart (relPull hu hf h'.ci h.ci ei M) (relPull hv hf h'.cj h.cj ej M)
      (relPull hw hu h'.cp h.cp ep M) (relPull hw hv h'.cs h.cs es M) :=
  (h.co M).fiber (h'.co M) (pull hf M) (pull hu M) (pull hv M) (pull hw M)
    (pull_square hu hf h'.ci h.ci ei M) (pull_square hv hf h'.cj h.cj ej M)
    (pull_square hw hu h'.cp h.cp ep M) (pull_square hw hv h'.cs h.cs es M)

theorem rel_δ_bRelIn (x) :
    (h.rel h' hw hu hv hf ep es ei ej M).δ (bRelIn hw M x) =
      - bRelIn hf M (h'.δ M x) :=
  (h'.co M).naturality (h.rel h' hw hu hv hf ep es ei ej M)
    (relIn hf M) (relIn hu M) (relIn hv M) (relIn hw M)
    (relPull_relIn _ _ _ _ _) (relPull_relIn _ _ _ _ _)
    (relPull_relIn _ _ _ _ _) (relPull_relIn _ _ _ _ _) x

theorem δ_bRelOut (x) :
    h.δ M (bRelOut hw M x) =
      bRelOut hf M ((h.rel h' hw hu hv hf ep es ei ej M).δ x) :=
  (h.rel h' hw hu hv hf ep es ei ej M).naturality (h.co M)
    (relOut hf M) (relOut hu M) (relOut hv M) (relOut hw M)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.MV
