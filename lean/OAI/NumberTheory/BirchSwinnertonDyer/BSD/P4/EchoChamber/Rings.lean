module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.EchoChamber.Blend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Stereo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Eval

/-!
# The ringing calculus for external-factor actions

Additional constructors, in particular resonance for evaluation of raw
projectives and transport of the tether endpoint.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.P3.Vol

namespace BSD.P4.EchoChamber

open Probe Probe.RAb SharedCat

attribute [local irreducible] Adic.Hat Frac.functor

variable {P : Probe.{0}} [P.Saturated]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {W X Y Z : Lat P} {I : Type} {F : I → Lat P}

lemma CanRing.image {f : X ⟶ Y} (r : Lat.Image f)
    (hx : CanRing W X) (hy : CanRing W Y) (hf : f.Integral) : CanRing W r.lat :=
  Resonates.image (fun _ => r) hx hy (fun _ => hf)

section Pi

variable [Finite I]

lemma CanRing.pi (h : ∀ i, CanRing W (F i)) : CanRing W (Lat.pi F) := by
  let := Fintype.ofFinite I
  exact Resonates.pi (Moderate.const _ _) (Resonates.finite (fun i => h i.2))

namespace Natural

lemma ι (h : ∀ i, CanRing W (F i)) (i) : Natural W (Lat.ι F i) :=
  of_integral (h i) (CanRing.pi h) (Lat.integral_ι ..)

lemma π (h : ∀ i, CanRing W (F i)) (i) : Natural W (Lat.π F i) :=
  of_integral (CanRing.pi h) (h i) (Lat.integral_π ..)

lemma target_pi {f : X ⟶ Lat.pi F} (h : ∀ i, CanRing W (F i))
    (hf : ∀ i, Natural W (f ≫ Lat.π F i)) : Natural W f := by
  let := Fintype.ofFinite I
  rw [← Category.comp_id f, ← Lat.pi_total F, Preadditive.comp_sum]
  apply sum
  intro i _
  rw [← Category.assoc]
  exact (hf i).comp (ι h i)

lemma source_pi {f : Lat.pi F ⟶ Y} (h : ∀ i, CanRing W (F i))
    (hf : ∀ i, Natural W (Lat.ι F i ≫ f)) : Natural W f := by
  let := Fintype.ofFinite I
  rw [← Category.id_comp f, ← Lat.pi_total F, Preadditive.sum_comp]
  apply sum
  intro i _
  rw [Category.assoc]
  exact (π h i).comp (hf i)

end Natural

end Pi

section Eval

open Log

variable {R : Type*} [Ring R] (ρ : R →+* End W)

lemma Resonates.evalRaw [Countable I] {u : I → ℝ} (A : I → Raw R)
    (hc : Moderate u (fun i => Fintype.card (A i).shape))
    (ha : ∀ i j k, (ρ ((A i).proj j k)).coeHom.Integral) :
    Resonates W u (fun i => (Lat.evalRaw ρ).obj (A i)) := by
  have h : Resonates W u (fun i => W.power (A i).shape) := pi hc (self ..)
  exact image (fun i => Lat.rawImage ρ (A i)) h h
    (fun i => (Lat.integral_matrixPi _).mpr (ha i))

variable (A : Raw R)

lemma CanRing.evalRaw (ha : ∀ j k, (ρ (A.proj j k)).coeHom.Integral) :
    CanRing W ((Lat.evalRaw ρ).obj A) :=
  Resonates.evalRaw ρ _ (Moderate.const _ _) (fun _ => ha)

lemma Natural.evalIncl (ha : ∀ j k, (ρ (A.proj j k)).coeHom.Integral) (i) :
    Natural W (Lat.evalIncl ρ A i) :=
  of_integral (.self _) (.evalRaw _ _ ha) ((Lat.integral_evalIncl ..).mpr (fun j => ha j i))

lemma Natural.evalProj (ha : ∀ j k, (ρ (A.proj j k)).coeHom.Integral) (i) :
    Natural W (Lat.evalProj ρ A i) :=
  of_integral (.evalRaw _ _ ha) (.self _) (Lat.integral_evalProj ..)

end Eval

section Tether

variable {T U J : Lat P}

/-- Change the second summand. -/
def plug (b : SumFrame T X Z) (e : X ≅ Y) : SumFrame T Y Z where
  fst := b.fst
  snd := b.snd ≫ e.hom
  inl := b.inl
  inr := e.inv ≫ b.inr
  inl_fst := b.inl_fst
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by simp

lemma Duet.plug {b : SumFrame T X Z} (h : Duet W b)
    (e : X ≅ Y) (he : Natural W e.hom) : Duet W (plug b e) :=
  egress _ h.fst (h.snd.comp he)

def Reel.right (r : Reel W U J) (e : J ≅ Y) (hy : CanRing W Y)
    (he : Natural W e.hom) : Reel W U Y :=
  { r with
    ringJ := hy
    odd := plug r.odd e
    odd_duet := r.odd_duet.plug e he }

def Reel.left (r : Reel W U J) (e : U ≅ X) (hx : CanRing W X)
    (he : Natural W e.hom) : Reel W X J :=
  { r with
    ringU := hx
    even := plug r.even e
    even_duet := r.even_duet.plug e he }

namespace Tether

lemma right (h : Tether W U J) (e : J ≅ Y) (hy : CanRing W Y)
    (he : Natural W e.hom) : Tether W U Y :=
  h.elim (fun r => ⟨r.right e hy he⟩)

lemma left (h : Tether W U J) (e : U ≅ X) (hx : CanRing W X)
    (he : Natural W e.hom) : Tether W X J :=
  h.elim (fun r => ⟨r.left e hx he⟩)

lemma refl (hx : CanRing W X) : Tether W X X := by
  let T := Lat.pi (fun _ : Empty => W)
  have ht : IsZero T :=
    (IsZero.iff_id_eq_zero T).mpr (Lat.pi_ext (fun i => i.elim))
  let b := (SumFrame.zeroRight X ht).swap
  have hb : Duet W b := Duet.ingress _ Natural.zero (Natural.id _)
  refine ⟨{
    T := T
    A := X
    B := X
    ringT := CanRing.pi (fun i => i.elim)
    ringU := hx
    ringJ := hx
    ringA := hx
    ringB := hx
    even := b
    odd := b
    even_duet := hb
    odd_duet := hb
    d := 𝟙 X
    e := 0
    natD := Natural.id _
    natE := Natural.zero
    de := ?_
    ed := ?_
  }⟩ <;> rw [Lat.id_toQ, Lat.zero_toQ] <;> refine ⟨by simp, ?_⟩
  · rw [ShortComplex.exact_iff_epi _ rfl]
    exact inferInstanceAs (Epi (𝟙 X.toQ))
  · rw [ShortComplex.exact_iff_mono _ rfl]
    exact inferInstanceAs (Mono (𝟙 X.toQ))

lemma of_iso (e : X ≅ Y) (hx : CanRing W X) (hy : CanRing W Y)
    (he : Natural W e.hom) : Tether W X Y :=
  (refl hx).right e hy he

end Tether

end Tether

section IntegralRaw

open Log

variable {A B : Raw W.A}

lemma Resonates.evalA [Countable I] {u : I → ℝ} (A : I → Raw W.A)
    (hc : Moderate u (fun i => Fintype.card (A i).shape)) :
    Resonates W u (fun i => (Lat.evalRaw W.actA).obj (A i)) :=
  evalRaw _ _ hc (fun _ _ _ => W.integral_actA _)

lemma CanRing.evalA (A : Raw W.A) : CanRing W ((Lat.evalRaw W.actA).obj A) :=
  evalRaw _ _ (fun _ _ => W.integral_actA _)

lemma Natural.evalA (f : A ⟶ B) : Natural W ((Lat.evalRaw W.actA).map f) :=
  of_integral (.evalA _) (.evalA _) (Lat.integral_evalRaw_map _ _ (fun _ _ => W.integral_actA _))

lemma Tether.rawIso (h : Tether W X ((Lat.evalRaw W.actA).obj A)) (e : A ≅ B) :
    Tether W X ((Lat.evalRaw W.actA).obj B) :=
  h.right ((Lat.evalRaw W.actA).mapIso e) (.evalA _) (.evalA _)

end IntegralRaw

lemma Resonates.stereo {G : I → Lat P} {u : I → ℝ}
    (hf : Resonates W u F) (hg : Resonates W u G) :
    Resonates W u (fun i => Lat.stereo (F i) (G i)) := by
  apply pi (Moderate.const _ _)
  apply cases (fun p => p.2 = true)
  · have h := hf.reindex (fun p : {p : Σ _ : I, Bool // p.2 = true} => p.1.1)
    refine h.congr ?_
    intro p
    rw [p.2]; rfl
  · have h := hg.reindex (fun p : {p : Σ _ : I, Bool // p.2 ≠ true} => p.1.1)
    refine h.congr ?_
    intro p
    rw [Bool.not_eq_true _ |>.mp p.2]; rfl

lemma CanRing.stereo (hx : CanRing W X) (hy : CanRing W Y) :
    CanRing W (Lat.stereo X Y) :=
  Resonates.stereo hx hy

lemma duet_soundstage (hx : CanRing W X) (hy : CanRing W Y) : Duet W (Lat.soundstage X Y) :=
  Duet.ingress _
    (.of_integral hx (hx.stereo hy) (Lat.integral_soundstage_inl ..))
    (.of_integral hy (hx.stereo hy) (Lat.integral_soundstage_inr ..))

end BSD.P4.EchoChamber

end OAI.NumberTheory.BirchSwinnertonDyer
