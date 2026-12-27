module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CapsuleFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Voyage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Ring
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Invoice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Transmission
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech.CechZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Finite depth calibration in a cabin

Projects from the principal parts in an actual raw wide system to
the H¹ of any covering chart slot. Applies the marked connecting map
method (`Ring`); gives the transition formula across root transfers
by pinned division.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Wide

section

open _root_.HomologicalComplex HomologicalComplex

variable {B C : Type*} [Category* B] [Abelian B] [Category* C] [Abelian C]
    (K : B ⥤ CochainComplex C ℤ) [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    {P Q : B}

private abbrev chain (i : P ⟶ Q) :=
  (ShortComplex.mk _ _ (cokernel.condition i)).map K

private lemma ses (i : P ⟶ Q) (h : Mono i) :
    (chain K i).ShortExact :=
  ((IsSES.cokernel i).map K).shortExact

/-- Twin for the cohomology of any exact cochain-complex functor,
with the connecting maps as usual. -/
private def twins : Twin B C where
  Γ := K ⋙ homologyFunctor _ _ 0
  H := K ⋙ homologyFunctor _ _ 1
  δ i h := (ses K i h).δ 0 1 (by simp)
  right i h := ((ses K i h).homology_exact₁ 0 1 _).pair
  mid i h := ((ses K i h).homology_exact₃ 0 1 _).pair
  left i h := ((ses K i h).homology_exact₂ 0).pair
  natural := by
    intro P Q D E i j h k a b e
    let φ : chain K i ⟶ chain K j := {
      τ₁ := K.map a
      τ₂ := K.map b
      τ₃ := K.map (cokernel.map _ _ _ _ e)
      comm₁₂ := by
        change K.map a ≫ K.map j = K.map i ≫ K.map b
        rw [← K.map_comp,← K.map_comp,e]
      comm₂₃ := by
        change K.map b ≫ K.map (cokernel.π j) = K.map (cokernel.π i) ≫ K.map (cokernel.map _ _ _ _ e)
        rw [← K.map_comp,← K.map_comp,cokernel.map,cokernel.π_desc] }
    exact (HomologySequence.δ_naturality φ (ses K i h) (ses K j k) 0 1 (by simp)).symm

end
end BSD.P4.Wide

namespace BSD.P3.Raw.Cabin

open P4 P2 SharedCat Category

variable {C : Context} {b : Cabin C} {D : Sheet C} {a a' : Spokes} {o p : Ceiling}

public abbrev house (b : Cabin C) (D : Sheet C) (a : Spokes) (M : FAb) (o : Ceiling) :=
  (b.upper D a o).page (b.X M)

public abbrev attic (b : Cabin C) (D : Sheet C) (a : Spokes) (M : FAb) (o : Ceiling) : Curr C :=
  (firstCo ..).obj (b.house D a M o)

namespace Covers

variable (h : b.Covers D a) (M : FAb)

private def twin (b : Cabin C) : Wide.Twin (Chart b.I ⥤ Curr C) (Curr C) :=
  Wide.twins (cech b.I).cochainFunctor

private def zer : (twin b).Γ ≅ sections _ _ :=
  Cech.zeroNatIso _ _

private def riseIso {o : Ceiling} (ho : (D.wide a M).High o) :
    (twin b).Γ.obj (b.house D a M o) ≅ (D.wide a M).E o :=
  zer.app _ ≪≫ h.imageE M ho

@[reassoc] private lemma rise_send (ho : (D.wide a M).High o) :
    (riseIso h M ho).hom ≫ (D.wide a M).intoTotal ho =
      zer.hom.app (b.house D a M o) ≫ h.send M o := by
  rw [riseIso,Iso.trans_hom,assoc]
  exact congrArg _ (h.imageE_total M ho)

section

variable (b D a)

private def rise (l : o ≤ p) : b.house D a M o ⟶ b.house D a M p :=
  (Folio.sends (b.X M) (b.upper_mono D a l)).fwd

private lemma rise_eq (l : o ≤ p) :
    rise b D a M l = (b.Y M a).map (homOfLE ((b.top_le ..).mpr l)) :=
  Folio.Sends.fwd_eq _ _ ((QSlot.π ..).naturality _).symm

end

include h

private lemma mono (l : o ≤ p) : Mono (rise b D a M l) := by
  have z := (b.top_le D a o p).mpr l
  rw [rise_eq]
  exact (h.fits.reg_rect M.obj (p := Cut.ofLE z) (by simp [Cut.ofLE])).mono_map _
    (by simp [Cut.ofLE])

private lemma far {x y : Ceiling} (l : o ≤ x) (k : p ≤ y) (u : o ≤ p) (v : x ≤ y)
    (sum : y = x + (p - o)) (dis : ∀ w, x w = o w ∨ p w = o w) :
    IsPushout (rise b D a M l) (rise b D a M u) (rise b D a M v) (rise b D a M k) := by
  have sep : apart (span l).val (span u).val := by
    rw [Pole.apart_def]
    rintro (w|z)
    · simpa [span,sub_eq_zero] using dis w.base
    · exact Or.inl (Pole.uniform_inr ..)
  have po : CoCartSq (b.Y M a) (b.stamp a (span l)) (b.stamp a (span u)) :=
    ((h.fits.regular M.obj).crt (b.isSheaf M) ((b.frame M).cr _ sep)).2
  simp only [rise_eq]
  exact po.at' (top_add_span_self ..) (top_add_span_self ..)
    (by rw [top_add_span,← sum]) _ _ _ _

private lemma clears (k : b.Covers D a') {N : FAb}
    (m : D.wide a M ⟶ D.wide a' N) (ho : (D.wide a M).High o) (hp : (D.wide a' N).High p)
    (l : m.Allows o p) (f : b.house D a M o ⟶ b.house D a' N p)
    (e : (sections ..).map f ≫ k.send N p = h.send M o ≫ m.mapTotal) :
    (twin b).Γ.map f ≫ (riseIso k N hp).hom = (riseIso h M ho).hom ≫ m.onE ho hp l := by
  rw [← cancel_mono ((D.wide a' N).intoTotal hp),assoc, rise_send,
      NatTrans.naturality_assoc,e,assoc,Wide.Hom.onE_intoTotal,rise_send_assoc]

private lemma compat (ho : (D.wide a M).High o) (l : o ≤ p) :
    (twin b).Γ.map (rise b D a M l) ≫ (riseIso h M (ho.mono l)).hom =
      (riseIso h M ho).hom ≫ (D.wide a M).inc ho l := by
  rw [← Wide.Hom.onE_id]
  apply clears
  rw [Wide.Hom.mapTotal_id,comp_id]
  exact h.res_send M l

private lemma calm (ho : (D.wide a M).High o) :
    IsZero ((twin b).H.obj (b.house D a M o)) := by
  have c : Concentrated (b.Y M a) (b.top D a o) := by
    exact h.conc M ho
  change IsZero (((RΓ (b.Y M a)).obj (b.top D a o)).homology 1)
  have := c.2
  exact CochainComplex.isZero_of_isLE _ 0 _

private def roof : Wide.Roof (twin b) (D.wide a M) where
  page := b.house D a M
  step l := rise b D a M l
  refl _ := Folio.Sends.fwd_self _
  trans _ _ := Folio.Sends.fwd_comp ..
  mono := mono h M
  far := far h M
  lit := riseIso h M
  calm := calm h M
  compat := compat h M

private def flyShift (k : b.Covers D a') : (roof h M).Fly (roof k M) where
  m := D.shift D a a' M
  pay := b.Voyage D a a'
  more V l := ⟨h,k,V.sub,fun w => (V.pay w).mono le_rfl (l w)⟩
  afford V := V.allows M
  raise := by
    intro w o p q V u
    let R := max (p w) (a.shiftFee a' w (q w))
    refine ⟨p.update w R,.update (le_max_left ..),h,k,V.sub,fun x => ?_⟩
    rcases eq_or_ne x w with rfl | n
    · exact .shift (by classical simp [R])
    rw [Wide.update_of_ne _ _ n,← u.away n]
    exact V.pay x
  go V := V.push M
  square l k U V := (U.natural M V (Folio.sends _ (b.upper_mono _ _ l))
    (Folio.sends _ (b.upper_mono _ _ k))).symm
  clear ha hb V := clears h M k _ ha hb _ _ (V.send_push M).symm

variable {M}

private def coeffPage {M N : FAb} (f : M ⟶ N) (o : Ceiling) :
    b.house D a M o ⟶ b.house D a N o :=
  (b.upper D a o).pageMap (b.change f)

private def flyCoeff {N : FAb} (f : M ⟶ N) : (roof h M).Fly (roof h N) where
  m := D.coeff a f
  pay := (· ≤ ·)
  more := le_trans
  afford := (D.coeff_fits a f).le
  raise := (roof h M).wind.raise
  go l := coeffPage f _ ≫ rise b D a N l
  square l k u v := by
    change rise b D a M l ≫ coeffPage f _ ≫ rise b D a N v =
      (coeffPage f _ ≫ rise b D a N u) ≫ rise b D a N k
    have e : rise b D a M l ≫ coeffPage f _ = coeffPage f _ ≫ rise b D a N l :=
      Folio.Sends.fwd_map ..
    rw [← assoc,e, assoc,assoc,rise,rise,rise,rise,Folio.Sends.fwd_comp,Folio.Sends.fwd_comp]
  clear ha hb v := clears h M h _ ha hb _ (coeffPage f _ ≫ rise b D a N v) (by
    have e : (sections ..).map (rise b D a N v) ≫ h.send N _ = h.send N _ := h.res_send N v
    rw [Functor.map_comp,assoc,e]
    exact (h.send_coeff f _).symm)

local instance : Infinite (Place ℚ) :=
  Infinite.of_injective (fun p : Nat.Primes => .finite (ratPlace p)) (fun _ _ => Place.finite.inj)

variable {S : Set (Place ℚ)} [Finite S] [Nonempty S]
variable (M)

/-- Projection from P_S to the finite-depth attic, by the marked
connecting maps. -/
public def tone (ho : Wide.Supported S o) :
    (D.wide a M).Y S ⟶ b.attic D a M o :=
  (roof h M).ring ho

public instance (ho : Wide.Supported S o) : Epi (h.tone M ho) :=
  inferInstanceAs (Epi ((roof h M).ring ho))

public lemma exact_tone (ho : Wide.Supported S o) :
    ExactPair ((D.wide a M).tailsY S (Wide.depths S o)) (h.tone M ho) :=
  (roof h M).exact_ring ho

@[reassoc] public lemma tone_shift (k : b.Covers D a')
    (ho : Wide.Supported S o) (hp : Wide.Supported S p)
    (v : b.Voyage D a a' o p) (i : (D.shift D a a' M).Integral S) :
    h.tone M ho ≫ (firstCo ..).map (v.push M) = (D.shift D a a' M).mapY i ≫ k.tone M hp :=
  (flyShift h M k).ring_go ho hp v i

@[reassoc] public lemma tone_mono (ho : Wide.Supported S o) (hp : Wide.Supported S p)
    (l : o ≤ p) :
    h.tone M ho ≫ (firstCo ..).map (Folio.sends (b.X M) (b.upper_mono D a l)).fwd = h.tone M hp :=
  (roof h M).ring_step ho hp l

variable {M}

@[reassoc] public lemma tone_coeff {N : FAb} (f : M ⟶ N)
    (ho : Wide.Supported S o) (i : (D.coeff a f).Integral S) :
    h.tone M ho ≫ (firstCo ..).map ((b.upper D a o).pageMap (b.change f)) =
      (D.coeff a f).mapY i ≫ h.tone N ho := by
  have t := (flyCoeff h f).ring_go ho ho le_rfl i
  change h.tone M ho ≫ (firstCo ..).map (coeffPage f o ≫ rise b D a N le_rfl) = _ at t
  rw [show rise b D a N (le_refl o) = 𝟙 _ from Folio.Sends.fwd_self _, comp_id] at t
  exact t

end Covers

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
