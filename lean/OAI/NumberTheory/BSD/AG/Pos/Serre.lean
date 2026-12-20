module
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.Coh.Clean
import OAI.NumberTheory.BSD.AG.Coh.Sums
import OAI.NumberTheory.BSD.AG.Pos.Embed
import OAI.NumberTheory.BSD.AG.VB.TensorExact
import OAI.NumberTheory.BSD.AG.VB.Subquot
import OAI.NumberTheory.BSD.AG.Space.Local

/-!
# Serre vanishing

For an ample line with acyclic high powers, all bundles become
acyclic after high twists. Applications to lifting/extending maps,
and affineness of principal opens.

If the powers are even clean we deduce CBC.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

open Filter

variable {X : Space}

namespace VB

theorem cd_induction (X : Space) [QCS X] {P : ℕ → Prop}
    (high : ∀ i, (∀ j ≥ i, ∀ E : VB X, Subsingleton (E.H j)) → P i)
    (step : ∀ i, P (i+1) → P i) : ∀ i, P i := by
  obtain ⟨d,c⟩ := QCS.exists_coverNum X
  intro i
  have h := high (max i d)
    (fun j hj E => E.van_cover c ((le_max_right _ _).trans hj))
  exact Nat.decreasingInduction (motive := fun i _ => P i)
    (fun _ _ => step _) h (le_max_left i d)

/-- Vanishing of Hom-sheaf cohomology in a given degree. -/
def HomVanish (E : VB X) (n : ℕ) (F : VB X) : Prop :=
  Subsingleton ((E.hom F).H n)

variable {E F G T : VB X} {n : ℕ}

theorem HomVanish.iso (h : E.HomVanish n F) (e : F ≃ᵥ G) : E.HomVanish n G :=
  (((Iso.refl E).homCongr e).H n).toEquiv.subsingleton_congr.mp h

theorem HomVanish.prod (h : E.HomVanish n F) (k : E.HomVanish n G) :
    E.HomVanish n (F.prod G) :=
  ((ses_inl_snd F G).id_hom E).van₂ h k

variable {i : E ⟶ᵥ F} {p : F ⟶ᵥ G}

theorem HomVanish.coker (h : T.HomVanish n F) (s : SES i p)
    (k : T.HomVanish (n+1) E) : T.HomVanish n G :=
  (s.id_hom T).van₃ h k

theorem SES.extend_of_van (s : SES i p) (h : G.HomVanish 1 T) (f : E ⟶ᵥ T) :
    ∃ g : F ⟶ᵥ T, g.comp i = f := by
  obtain ⟨u,e⟩ := (s.hom_id T).surj_Γ_of_van h f.toSection
  refine ⟨.ofSection u,?_⟩
  simpa using congrArg Hom.ofSection e

theorem SES.lift_of_van (s : SES i p) (h : T.HomVanish 1 E) (f : T ⟶ᵥ G) :
    ∃ g : T ⟶ᵥ F, p.comp g = f := by
  obtain ⟨u,e⟩ := (s.id_hom T).surj_Γ_of_van h f.toSection
  refine ⟨.ofSection u,?_⟩
  simpa using congrArg Hom.ofSection e

theorem HomVanish.noExt (h : E.HomVanish 1 F) : E.NoExt F :=
  fun s => s.extend_of_van h F.id

end VB

namespace Line

open VB

variable {L H M : Line X} {s : Val X} {ι : Type} [Fintype ι]

theorem Section.affine_of_sum {ι : Type*} [Fintype ι] (hs : L.Section s)
    (t : ι → Val X) (ht : ∀ i, L.Section (t i)) (a : ∀ i, Affine (ht i).basic.space)
    (e : ∑ i, t i = s) :
    Affine hs.basic.space := by
  let d := hs.basicIso.symm
  have hu i := d.transport ((ht i).pull hs.basic.incl)
  let u (i) : O hs.basic.space := ⟨_, zero_section_iff.mp (hu i)⟩
  have sum : ∑ i, u i = 1 := by
    apply O.ext
    change O.toVal (∑ i, u i) = 1
    rw [map_sum]
    change ∑ i, d.val * hs.basic.incl.val (t i) = 1
    rw [← Finset.mul_sum, ← map_sum, e]
    exact hs.basicIso.val_symm_mul
  refine affine_of_basicOpen (Set.range u) ?_ ?_
  · rw [Ideal.eq_top_iff_one, ← sum]
    exact Submodule.sum_mem _ fun i _ => Ideal.subset_span ⟨i,rfl⟩
  · rintro _ ⟨i,rfl⟩
    change Affine (hu i).basic.space
    rw [((ht i).pull _).basic_transport d]
    exact Hom.IsAff.affine_pre hs.isAff (ht i).basic


private theorem hom_copi_surj [DecidableEq ι]
    {t : ι → Val X} (ht : ∀ i, (M-L).Section (t i))
    (c : ∀ p : Point X, ∃ i, p ∈ (ht i).basic) :
    (VB.Hom.copi (fun i => hom (ht i))).Surj := by
  intro p y
  obtain ⟨i,hi⟩ := c p
  obtain ⟨z,hz⟩ : t i p.x ∣ y () := (show IsUnit (t i p.x) from hi).dvd
  refine ⟨(VB.single _ i).fiber p (fun _ => z),?_⟩
  rw [← LinearMap.comp_apply, ← VB.Hom.comp_fiber, VB.Hom.copi_single]
  funext (_ : Unit)
  rw [VB.Hom.fiber_scalar, hom_scalar]
  exact hz.symm

namespace Ample

theorem cbc {A : Type} [CommRing A] [Over A X] (h : H.Ample)
    (hc : ∀ᶠ n : ℕ in atTop, (n • H).Clean A) : CBC A X := by
  intro E
  obtain ⟨n,a,k,f,hf⟩ := (hc.and (h.embed E)).exists
  obtain ⟨_,_,s⟩ := hf.coker
  exact ⟨_,_,_,_,s,.pi (fun _ => a.vb)⟩

variable (h : H.Ample) (ha : ∀ᶠ n : ℕ in atTop, (n • H).Acyclic)
include h ha

private theorem vanishing (i : ℕ) (E : VB X) :
    ∀ᶠ n : ℕ in atTop, ∀ j ≥ i, Subsingleton ((E.twist (n • H)).H (j+1)) := by
  have := h.qcs
  revert i E
  refine VB.cd_induction X (fun i hi E => Eventually.of_forall
    (fun _ j hj => hi (j+1) (by omega) _)) ?_
  intro i ih E
  obtain ⟨m,k,f,hf⟩ := (h.cover E).exists
  obtain ⟨F,_,s⟩ := hf.ker
  have hm : ∀ᶠ n : ℕ in atTop, (-(m • H) + n • H).Acyclic := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp ha
    refine (eventually_ge_atTop (m+b)).mono ?_
    intro n hn
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
    rw [add_smul, neg_add_cancel_left]
    exact hb t (by omega)
  refine ((ih F).and hm).mono fun n hn j hj => ?_
  refine (s.twist _).van₃ ?_ (hn.1 (j+1) (by omega))
  rw [pi_twist, line_twist]
  exact van_pi (fun _ => hn.2 j)

theorem acyclic (E : VB X) : ∀ᶠ n : ℕ in atTop, (E.twist (n • H)).Acyclic :=
  (vanishing h ha 0 E).mono fun _ hn j => hn j (Nat.zero_le _)

theorem acyclic_add (L : Line X) : ∀ᶠ n : ℕ in atTop, (L + n • H).Acyclic :=
  (h.acyclic ha L.vb).mono fun _ hn => by rw [line_twist] at hn; exact hn

theorem sections {E F : VB X} {p : E ⟶ᵥ F} (hp : p.Surj) :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (p.twist (n • H)).Γ := by
  obtain ⟨K,_,s⟩ := hp.ker
  exact (h.acyclic ha K).mono fun _ hn => (s.twist _).surj_Γ_of_van (hn 0)

theorem homVanish (E F : VB X) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, E.HomVanish (j+1) (F.twist (n • H)) := by
  refine (h.acyclic ha (E.hom F)).mono fun n hn => ?_
  rw [← twist_zero E, HomVanish, twist_hom_twist, sub_zero]
  exact hn j

theorem homVanish_neg (E F : VB X) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, (E.twist (-(n • H))).HomVanish (j+1) F := by
  refine (h.acyclic ha (E.hom F)).mono fun n hn => ?_
  rw [← twist_zero F, HomVanish, twist_hom_twist, sub_neg_eq_add, zero_add]
  exact hn j

theorem extend {E F : VB X} {i : E ⟶ᵥ F} (hi : i.Inj) (G : VB X) :
    ∀ᶠ n : ℕ in atTop, ∀ f : E ⟶ᵥ G.twist (n • H),
      ∃ g : F ⟶ᵥ G.twist (n • H), g.comp i = f := by
  obtain ⟨C,_,s⟩ := hi.coker
  exact (h.homVanish ha C G 0).mono fun _ => s.extend_of_van

theorem lift {E F : VB X} {p : E ⟶ᵥ F} (hp : p.Surj) (G : VB X) :
    ∀ᶠ n : ℕ in atTop, ∀ f : G.twist (-(n • H)) ⟶ᵥ F,
      ∃ g : G.twist (-(n • H)) ⟶ᵥ E, p.comp g = f := by
  obtain ⟨K,_,s⟩ := hp.ker
  exact (h.homVanish_neg ha G K 0).mono fun _ => s.lift_of_van

theorem mul_surj (t : ι → Val X) (ht : ∀ i, L.Section (t i))
    (c : ∀ p : Point X, ∃ i, p ∈ (ht i).basic) (M : Line X) :
    ∀ᶠ n : ℕ in atTop, ∀ s, (L + (M + n • H)).Section s →
      ∃ u : ι → Val X, (∀ i, (M + n • H).Section (u i)) ∧ (∑ i, t i * u i) = s := by
  classical
  have ht' (i) : (L-0).Section (t i) := by rw [sub_zero]; exact ht i
  refine (h.lift ha (hom_copi_surj ht' c) (-M).vb).mono ?_
  intro n hn s hs
  rw [line_twist, ← neg_add] at hn
  have hs' : (L - -(M + n • H)).Section s := by rwa [sub_neg_eq_add]
  obtain ⟨g,e⟩ := hn (hom hs')
  refine ⟨fun i => ((proj _ i).comp g).scalar, ?_, ?_⟩
  · intro i
    simpa using ((proj _ i).comp g).section_scalar
  · rw [VB.Hom.copi_eq, VB.Hom.sum_comp] at e
    simpa only [VB.Hom.assoc, VB.Hom.sum_scalar, VB.Hom.comp_scalar, hom_scalar] using
      congrArg VB.Hom.scalar e

theorem affine_basic (hs : H.Section s) : Affine hs.basic.space := by
  obtain ⟨d,hd,c⟩ := h.charted
  obtain ⟨ι,fin,t,ht,a,c⟩ := c.sections
  let := Fintype.ofFinite ι
  obtain ⟨n,hn⟩ := (h.mul_surj ha t ht c 0).exists
  rw [zero_add] at hn
  have hs' : (d • H + n • H).Section (s ^ (d+n)) := by
    rw [← add_smul]; exact hs.pow _
  obtain ⟨u,hu,e⟩ := hn _ hs'
  rw [← hs.basic_pow (n := d+n) (by omega)]
  refine hs'.affine_of_sum _ (fun i => (ht i).mul (hu i)) (fun i => ?_) e
  rw [(ht i).basic_mul (hu i)]
  exact (Open.cart_inf _ _).affine (hu i).isAff

end Ample
end Line
end OAI.NumberTheory.BSD.AG
