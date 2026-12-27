module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EtaleGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seat

/-!
# Local Galois action

`D.gact b A g`: local action of `GalAbs ℚ` on `(D.pt (arch b)).B A`,
for `b : R →+* Qbar`, D a diagram over R and A any GalTag.

This is an action near 1 and on the fixer of b (indeed on the
open subgroup `D.venue b` of g such that b and gb are Close).
Functoriality properties hold near 1 and on fixer, expressed
using the filter `seat b`.

Also `Dia.Close.ptHom` lemmas (`gal_ptHom`).

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped _root_.Topology

namespace BSD.Plate

namespace Dia

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {D E : Dia (QP R)} {a b c : R →+* S}

namespace Close

@[simp] lemma ptHom_refl (h : D.Close a a) (σ : S →+* ℂ) :
    h.ptHom σ = (D.pt (σ.comp a)).id := by
  unfold ptHom Hom.pt
  rw [hom_refl,Hom.map_id]
  rfl

lemma ptHom_eq_transport (h : D.Close a b) (σ : S →+* ℂ) (e : a = b) :
    h.ptHom σ = (D.ptTransport (congrArg (σ.comp ·) e)).hom := by
  subst b; simp

lemma ptHom_comp (h : D.Close a b) (k : D.Close b c) (σ : S →+* ℂ) :
    h.ptHom σ ≫ᵈ k.ptHom σ = (h.trans k).ptHom σ := by
  unfold ptHom Hom.pt
  rw [← hom_comp h k,Hom.map_post]

lemma ptHom_bc (h : D.Close a b) (d : S →+* T) (σ : T →+* ℂ) :
    (h.bc d).ptHom σ = h.ptHom (σ.comp d) := by
  unfold ptHom
  rw [← hom_bc h]
  rfl

lemma ptHom_B_B (h : D.Close a b) (k : D.Close b c) (σ : S →+* ℂ)
    (A : Type) [AddCommGroup A] (x) :
    (h.ptHom σ).B A ((k.ptHom σ).B A x) = ((h.trans k).ptHom σ).B A x := by
  rw [← ptHom_comp h k]
  simp only [Hom.B,Hom.ev_post,DG.Hom.composeRight_apply]

end Close

private lemma map_pre {X Y Z : Dia (QP S)} {n : ℤ} (g : Y.Hom Z n) (f : X ⟶ᵈ Y) (F : QP S ⥤ TopCat.{0}) :
    (g.pre f).map F = (g.map F).pre (f.map F) :=
  Hom.ext (DMat.map_seq ..)


lemma Close.ptHom_natural {n : ℤ} (f : D.Hom E n) (σ : S →+* ℂ)
    (h : D.Close a b) (k : E.Close a b)
    (w : f.bc a ≫ᵈ k.hom = (f.bc b).pre h.hom) :
    f.pt (σ.comp a) ≫ᵈ k.ptHom σ = (f.pt (σ.comp b)).pre (h.ptHom σ) := by
  have e := congrArg (Hom.map · (QP.ptFunctor σ)) w
  rw [Hom.map_post,map_pre] at e
  exact e

lemma Close.ptHom_B_natural {n : ℤ} (f : D.Hom E n) (σ : S →+* ℂ)
    (h : D.Close a b) (k : E.Close a b)
    (w : f.bc a ≫ᵈ k.hom = (f.bc b).pre h.hom)
    (A : Type) [AddCommGroup A] (x) :
    (h.ptHom σ).B A ((f.pt (σ.comp b)).B A x) =
      (f.pt (σ.comp a)).B A ((k.ptHom σ).B A x) := by
  have e := congrArg (fun u => Hom.ev u (Sing A) x) (ptHom_natural f σ h k w).symm
  rw [Hom.ev_post,Hom.ev_pre] at e
  exact e



private def Step {X Y Z W : Dia TopCat.{0}} (A : Type) [CommRing A]
    (u : (X.B A).Hom (Z.B A)) (v : (Y.B A).Hom (W.B A))
    (f : X ⟶ᵈ Y) (g : Z ⟶ᵈ W) : Prop :=
  ∀ x, u (f.B A x) = g.B A (v x)

lemma gal_ptHom {k : Type} [Field k] [IsAlgClosed k]
    {a b : R →+* k} (h : D.Close a b) (σ τ : k →+* ℂ)
    (A : Type) [CommRing A] [GalTag A] :
    ∀ x, D.gal A a σ τ ((h.ptHom σ).B A x) =
      (h.ptHom τ).B A (D.gal A b σ τ x) := by
  let i := RingHom.id k
  have e : Step A ((D.bc a).gal A i σ τ) ((D.bc b).gal A i σ τ)
      (h.hom.pt (σ.comp i)) (h.hom.pt (τ.comp i)) :=
    gal_naturality i σ τ h.hom A
  change Step A (D.gal A a σ τ) (D.gal A b σ τ) (h.ptHom σ) (h.ptHom τ)
  rw [gal_bc,gal_bc] at e
  exact e


end Dia

variable {R S : Type} [CommRing R] [CommRing S]

/-- Postcompose by a Galois element. -/
abbrev drift (g : GalAbs ℚ) (b : R →+* Qbar) : R →+* Qbar :=
  g.toAlgHom.toRingHom.comp b

lemma seat_drift (b : R →+* Qbar) :
    ∀ x, ∀ᶠ g in seat b, (fun _ : GalAbs ℚ => b) g x = drift g b x := by
  intro x
  refine eventually_seat.mpr ⟨?_,fun g hg => (DFunLike.congr_fun hg x).symm⟩
  exact (gal_eventually_one (K := ℚ) (b x)).mono fun g h => h.symm

namespace Dia

variable (D : Dia (QP R)) (b : R →+* Qbar)

/-- Open subgroup of `g` for which `b` and `gb` are Close on D. -/
def venue : Subgroup (GalAbs ℚ) where
  carrier := {g | D.Close b (drift g b)}
  one_mem' := Close.refl D b
  mul_mem' {g h} hg hh := Close.trans hg (Close.bc hh g.toAlgHom.toRingHom)
  inv_mem' {g} hg := by
    have h := Close.bc hg g⁻¹.toAlgHom.toRingHom
    change D.Close _ (drift (g⁻¹ * g) b) at h
    rw [inv_mul_cancel] at h
    exact h.symm

lemma mem_venue (g : GalAbs ℚ) :
    g ∈ D.venue b ↔ D.Close b (drift g b) := Iff.rfl

lemma eventually_mem_venue :
    ∀ᶠ g in seat b, g ∈ D.venue b :=
  D.eventually_close (seat_drift b)

lemma fixer_le_venue : fixer b ≤ D.venue b :=
  (eventually_seat.mp (D.eventually_mem_venue b)).2

lemma venue_isOpen : IsOpen (D.venue b : Set (GalAbs ℚ)) :=
  Subgroup.isOpen_of_mem_nhds _ (eventually_seat.mp (D.eventually_mem_venue b)).1

variable (A : Type) [CommRing A] [GalTag A]

-- ring maps from Qbar to ℂ
local notation "ι" => qbarComplex.toRingHom

open Classical in
/-- Local Galois action (zero outside `venue`). -/
def gact (g : GalAbs ℚ) :
    ((D.pt (arch b)).B A).Hom ((D.pt (arch b)).B A) :=
  if h : D.Close b (drift g b) then
    ((h.ptHom ι).B A).comp (D.gal A b ι (arch g.toAlgHom.toRingHom))
  else 0

lemma gact_eq {g : GalAbs ℚ} (h : D.Close b (drift g b)) (x) :
    D.gact b A g x =
      (h.ptHom ι).B A (D.gal A b ι (arch g.toAlgHom.toRingHom) x) := by
  rw [gact,_root_.dite_eq_left h]
  rfl

lemma gact_of_mem_fixer {g : GalAbs ℚ} (h : g ∈ fixer b) (x) :
    D.gact b A g x =
      (D.ptTransport (congrArg arch ((mem_fixer b g).mp h).symm)).hom.B A
        (D.gal A b ι (arch g.toAlgHom.toRingHom) x) := by
  rw [gact_eq _ _ _ (D.fixer_le_venue b h), Close.ptHom_eq_transport]
  exact ((mem_fixer b g).mp h).symm

@[simp] lemma gact_one (x) : D.gact b A 1 x = x := by
  rw [gact_eq D b A (g := 1) (Close.refl D b)]
  change ((Close.refl D b).ptHom ι).B A (D.gal A b ι ι x) = x
  rw [gal_self,Close.ptHom_refl]
  rw [Hom.B,Hom.ev_id]
  rfl

lemma gact_mul {g h : GalAbs ℚ} (hg : g ∈ D.venue b) (hh : h ∈ D.venue b) (x) :
    D.gact b A (g * h) x = D.gact b A g (D.gact b A h x) := by
  rw [mem_venue] at hg hh
  let g' := g.toAlgHom.toRingHom
  let h' := h.toAlgHom.toRingHom
  have c := hg.trans (hh.bc g')
  rw [gact_eq _ _ _ hg, gact_eq _ _ _ hh, gal_ptHom]
  erw [← Close.ptHom_bc hh g' ι, Close.ptHom_B_B]
  rw [D.gal_extend b h']
  exact (D.gact_eq b A (g := g * h) c x).trans
    (congrArg ((c.ptHom ι).B A) (D.gal_gal b ι (arch h') ((arch g').comp h') A x)).symm


lemma gact_bijective {g : GalAbs ℚ} (hg : g ∈ D.venue b) :
    Function.Bijective (D.gact b A g) := by
  have hx : g⁻¹ ∈ D.venue b := (D.venue b).inv_mem hg
  refine ⟨Function.LeftInverse.injective (g := D.gact b A g⁻¹) (fun x => ?_),
          Function.RightInverse.surjective (g := D.gact b A g⁻¹) (fun x => ?_)⟩
  · rw [← gact_mul _ _ _ hx hg, inv_mul_cancel, gact_one]
  · rw [← gact_mul _ _ _ hg hx, mul_inv_cancel, gact_one]

lemma gact_linear (g : GalAbs ℚ) : (D.gact b A g).Linear A := by
  intro a x
  rw [gact]
  split
  · rename_i h
    exact (congrArg ((h.ptHom ι).B A)
      (D.gal_smul b ι (arch g.toAlgHom.toRingHom) a x)).trans
        (Hom.B_linear (h.ptHom ι) A A a _)
  · simp

lemma gact_smul (g : GalAbs ℚ) (a : A) (x) :
    D.gact b A g (a • x) = a • D.gact b A g x :=
  D.gact_linear b A g a x

variable {A}

lemma extB_gact {B : Type} [CommRing B] [GalTag B]
    (u : A →+* B) (g : GalAbs ℚ) (x) :
    (D.pt (arch b)).extB u (D.gact b A g x) =
      D.gact b B g ((D.pt (arch b)).extB u x) := by
  unfold gact
  split
  · rename_i h
    exact (extB_B (h.ptHom ι) u _).trans (congrArg ((h.ptHom ι).B B)
      (D.extB_gal b ι (arch g.toAlgHom.toRingHom) u x))
  · simp


lemma coeff_gact {A B : Type} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (u : A →+ B) (g : GalAbs ℚ) (x) :
    (D.pt (arch b)).coeff u (D.gact b A g x) =
      D.gact b B g ((D.pt (arch b)).coeff u x) := by
  unfold gact
  split
  · rename_i h
    exact (coeff_B (h.ptHom ι) u _).trans (congrArg ((h.ptHom ι).B B)
      (D.coeff_gal b ι (arch g.toAlgHom.toRingHom) u x))
  · simp

lemma eventually_gact_mul :
    ∀ᶠ p : GalAbs ℚ × GalAbs ℚ in 𝓝 (1,1),
      ∀ (A : Type) [CommRing A] [GalTag A] x,
        D.gact b A (p.1 * p.2) x = D.gact b A p.1 (D.gact b A p.2 x) := by
  have e := (eventually_seat.mp (D.eventually_mem_venue b)).1
  filter_upwards [(continuous_fst.tendsto (1,1)).eventually e,
    (continuous_snd.tendsto (1,1)).eventually e] with p h k
  exact fun A _ _ => D.gact_mul b A h k


variable {D}

lemma eventually_gact_naturality {E : Dia (QP R)} {n : ℤ} (f : D.Hom E n) :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A] x,
      D.gact b A g ((f.pt (arch b)).B A x) =
        (f.pt (arch b)).B A (E.gact b A g x) := by
  filter_upwards [D.eventually_mem_venue b, E.eventually_mem_venue b,
    eventually_close_naturality f (seat_drift b)] with g h k e
  intro A _ _ x
  rw [mem_venue] at h k
  rw [gact_eq _ _ _ h,gact_eq _ _ _ k,gal_naturality]
  exact Close.ptHom_B_natural f ι h k (e h k) A _

variable (D)

lemma eventually_gact_finite (A : Type) [CommRing A] [Finite A] :
    ∀ᶠ g in 𝓝 1, ∀ x, D.gact b A g x = x := by
  let t (g : GalAbs ℚ) := arch g.toAlgHom.toRingHom
  have e (x) : ∀ᶠ g in 𝓝 1, t g x = ι x :=
    (gal_eventually_one (K := ℚ) x).mono fun _ h => congrArg ι h
  filter_upwards [D.eventually_gal_close b ι A t e,
    (eventually_seat.mp (D.eventually_mem_venue b)).1] with g v h
  rw [mem_venue] at h
  intro x
  rw [gact_eq _ _ _ h,v (h.symm.bc ι)]
  have he : (h.symm.bc ι).atId = h.symm.ptHom ι :=
    Close.ptHom_bc h.symm ι (.id ℂ)
  rw [he]
  refine (h.ptHom_B_B h.symm ι A x).trans ?_
  rw [Close.ptHom_refl, Hom.B, Hom.ev_id]
  rfl


lemma continuousAt_gact (p : ℕ) [Fact p.Prime] (w : (D.pt (arch b)).B ℚ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (x) :
    ContinuousAt (fun g => w (D.gact b ℚ_[p] g x)) 1 :=
  tendsto_galTag (Et.ft D _) (Et.ft D _) (fun g A _ _ => D.gact b A g) 1 p
    (fun g _ _ _ u => D.extB_gact b u g)
    (fun A _ _ x => (D.eventually_gact_finite b A).mono fun _ h =>
      (h x).trans (D.gact_one b A x).symm)
    w x


lemma conj_mem_fixer_iff :
    qbarConj ∈ fixer b ↔ (starRingEnd ℂ).comp (arch b) = arch b := by
  rw [mem_fixer]
  constructor
  · intro h
    ext x
    exact (qbarComplex_qbarConj _).symm.trans (congrArg ι (DFunLike.congr_fun h x))
  · intro h
    ext x
    exact qbarComplex.injective ((qbarComplex_qbarConj _).trans (DFunLike.congr_fun h x))

variable (A)

omit [GalTag A] in
private lemma conj_slide {a c : R →+* ℂ}
    (h : a = c) (s : (starRingEnd ℂ).comp a = c) (t : (starRingEnd ℂ).comp a = a) (x) :
    (D.ptTransport h).hom.B A ((D.ptConj s).inv.B A x) =
      (D.ptConj t).hom.B A x := by
  subst c
  rw [ptTransport_rfl,Iso.hom_refl,Hom.B,Hom.ev_id]
  rfl

lemma gact_conj (h : (starRingEnd ℂ).comp (arch b) = arch b) (x) :
    D.gact b A qbarConj x = (D.ptConj h).hom.B A x := by
  have e : (starRingEnd ℂ).comp ι = arch qbarConj.toAlgHom.toRingHom := by
    ext z
    exact (qbarComplex_qbarConj z).symm
  rw [gact_of_mem_fixer _ _ _ ((conj_mem_fixer_iff b).mpr h), D.gal_conj b _ _ A e]
  exact conj_slide ..


lemma eventually_gact_bc (a : R →+* S) (b : S →+* Qbar) :
    ∀ᶠ g in seat b, ∀ (A : Type) [CommRing A] [GalTag A],
      (D.bc a).gact b A g = D.gact (b.comp a) A g := by
  filter_upwards [(D.bc a).eventually_mem_venue b,
    seat_le a b (D.eventually_mem_venue (b.comp a)),
    D.eventually_close_bc a (seat_drift b)] with g h k e
  intro A _ _
  rw [mem_venue] at h k
  unfold gact
  rw [_root_.dite_eq_left h,_root_.dite_eq_left k,gal_bc]
  unfold Close.ptHom
  rw [e h k]

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
