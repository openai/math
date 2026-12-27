module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Data
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Smooth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Survey
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef.Tack


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef

open Common P6 BSDSpec.Kato BSDSpec.Mazur _root_.CategoryTheory CategoryTheory CRep
open Hull Length
open Comparator.Kato (placesQ)
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
variable {p : Primes} {E : EC ℚ} {W : WeierstrassCurve ℤ} {S : Finset Primes}
  {hs : E.Eligible p S}
  (s : Survey E W p) (m : Mirror (cyclone hs) (Hull hs (split p)))

lemma here_cyc (g : Galois (K p)) : hereκ p g = cyc (K p) p g :=
  κ_loc _ g

def shift (a : A p) : E.pts (Sky p) →+ E.pts (Sky p) :=
  send (Mazur.spin p a).toAlgHom.toRingHom

lemma promote (g : Galois (K p)) (x : E.pts (Sky p)) :
    send (algebraMap (Sky p) (Closure p)) (shift (hereκ p g) x) =
      oar E p g (send (algebraMap _ _) x) := by
  rw [here_cyc]
  exact send_square (spin_cyc g) x

lemma fixed (u : E.pts (Closure p)) :
    (∀ g, hereκ p g = 1 → oar E p g u = u) ↔
      ∃ x, send (algebraMap (Sky p) (Closure p)) x = u := by
  constructor
  · intro h
    apply E.space.exists_extend_eq_of_fixed
    intro z hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    rintro ⟨g, hg⟩
    let σ : Gal(Closure p/Sky p) :=
      { g with commutes' := fun x => x.property ⟨g, hg⟩ }
    exact hz σ (h g ((here_cyc g).trans hg))
  · rintro ⟨x, rfl⟩ g hg
    rw [← promote, hg, shift, map_one]
    exact congrArg _ (send_id x)

def dock : Dock p (hereκ p) (oar E p) s.t.Xi (E.pts (Sky p)) (Sky p) where
  inc := send (algebraMap (Sky p) (Closure p))
  inj := send_inj _
  fixed := fixed
  log := s.log
  ask := s.t.ask
  asks := s.t.surj
  zero v := (s.t.ask_zero v).trans (s.floor v)
  fin := s.fin
  full v :=
    let ⟨r, hr⟩ := s.t.full v
    let ⟨y, hy⟩ := (s.floor _).mp hr
    ⟨r, y, hy.symm⟩
  roots _ _ := E.surjective_nsmul _ _ _
  onto := here_onto p

lemma shift_tag {x u} (h : (dock s).Tag x u) (g : Galois (K p)) :
    (dock s).Tag (s.t.path (hereκ p g) x) (oar E p g u) := by
  obtain ⟨r, y, v, hu, hv, rfl⟩ := h
  refine ⟨r, shift (hereκ p g) y, Mazur.spin p (hereκ p g) v, ?_, ?_, s.t.ask_spin _ _⟩
  · rw [← map_nsmul, hu]; exact (promote g y).symm
  · rw [← map_nsmul, hv]; exact (s.gal _ y).symm

/-! ### The duality and winds -/

def duet : Duet p (Hull hs (split p)) m.D where
  finite := inferInstance
  topology := by
    have : T2Space (Hull hs (split p)) := inferInstanceAs (T2Space (E.cofShape → Ω p))
    exact Patch.Tight.isModuleTopology _ _
  disc := m.disc
  smooth := m.smooth
  pair := m.pair
  lc := m.lc
  left := fun _ _ h => m.ext (DFunLike.congr_fun h)
  onto := m.lift
  balanced := m.bal
  cyclo g := m.cyc (GalS.proj ℚ _ g)

lemma spin_gamma :
    Hull.spin m (Brand.γ p) = (1 + PowerSeries.X : Λ p) • (1 : End m.D) := by
  have e := scale_stem_mul hs (split p) (1 + PowerSeries.X : Λ p) 1
  rw [mul_one, map_one] at e
  change m.mirror (scale hs _ (lab _)) = _
  rw [← stem_X, e, map_smul, m.mirror_one]

variable (hs) in
lemma left_coin (k : ℕ) :
    peel hs (split p) k ≫ hoist hs (split p) k =
      coin (R := End _) k (turn hs (split p)) := by
  have he : (split p).coin k = coin k (onΩ p) 1 := by
    rw [coin_label]
    exact ((split p).fold_cut k 1).trans (mul_one _) |>.symm
  rw [left, he]
  simp only [coin, LinearMap.sum_apply, LinearMap.smul_apply, onΩ_apply, mul_one,
    smul_omega, map_sum]
  exact Finset.sum_congr rfl fun _ _ => scale_stem_mul ..

lemma adj (k : ℕ) : (duet m).Adjoint (peel hs (split p) k ≫ hoist hs (split p) k)
    (coin (R := End _) k (Hull.spin m)) := by
  have h : m.mirror (coin k (turn hs _)) = coin k (Hull.spin m) := by
    simp only [coin, map_sum, map_smul]; rfl
  rw [left_coin, ← h]
  exact m.adj _

/-! ### Local join -/

abbrev pool := localAt m.D p

abbrev pondSlots : Slots p (hereκ p) (oar E p) (pool m) :=
  localSlots m

abbrev Hit := (dock s).Hit (pondSlots m)

scoped instance : TotallyDisconnectedSpace ℤ_[p]ˣ :=
  Units.isOpenEmbedding_val.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

scoped instance : SecondCountableTopology ℤ_[p]ˣ :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

include s in
lemma finite_pool : Finite (pool m).invariants :=
  (dock s).invs (pondSlots m)

private lemma joinable : ∃ f : s.t.Xi →+ (pool m).H1,
    Function.Injective f ∧ ∀ x z, f x = H1.mk z ↔ Hit s m x z := by
  have : SecondCountableTopology (GalAbs ℚ_[p]) :=
    (ratPlace p).isClosedEmbedding_loc.isEmbedding.secondCountableTopology
  exact (dock s).join_exists (pondSlots m)

lemma join_linear :
    ∃ f : s.t.Xi →ₗ[Λ p] (pool m).H1, Function.Injective f ∧
      (∀ a x, f (s.t.path a x) = (Hom.res (Hull.spin m a) (visit S p)).H1 (f x)) ∧
      (∀ x z, f x = H1.mk z ↔ Hit s m x z) := by
  obtain ⟨f, inj, e⟩ := joinable s m
  have eqn (a x) : f (s.t.path a x) = (Hom.res (Hull.spin m a) (visit S p)).H1 (f x) := by
    obtain ⟨z, hz⟩ := H1.mk_surjective (f x)
    obtain ⟨g, rfl⟩ := here_onto p a
    rw [← hz, Hom.H1_mk]
    refine (e _ _).mpr ((dock s).hit_transport _ ((e _ _).mp hz.symm) g
      (fun _ h => shift_tag s h g) _ fun b => ?_)
    change send plunge (slot m 1 ((Hull.spin m _).hom _)) = _
    rw [slot_spin, one_mul]; rfl
  refine ⟨{ f with map_smul' := auto_lc s.t.fine.1 f (fun x => ?_) }, inj, eqn, e⟩
  rw [← fine_gamma s.t.fine, eqn, spin_gamma]
  change (Hom.H1 ((1 + PowerSeries.X : Λ p) • 𝟙 (pool m))) (f x) = _
  rw [Hom.H1_smul, Hom.H1_id]; rfl

/-- Fully fitted data for PT. -/
def vessel (k : ℕ) : Punt hs k s.t where
  M := Hull hs (split p)
  D := m.D
  duet := duet m
  cut := peel hs (split p) k
  hoist := hoist hs (split p) k
  right := (Hull.right ..).trans (by rw [two_smul, two_smul])
  wind := Hull.spin m
  projectile := adj m k
  join := (join_linear s m).choose
  inj := (join_linear s m).choose_spec.1
  equiv := (join_linear s m).choose_spec.2.1
  finite := finite_pool s m

lemma join_hit (k : ℕ) (x) (z : (pool m).Z1) :
    (vessel s m k).join x = H1.mk z ↔ Hit s m x z :=
  (join_linear s m).choose_spec.2.2 x z

/-! ### Selmer modules -/

lemma H1_lc (x : m.D.H1) : IsLocallyConstant (fun r : Λ p => r • x) := by
  obtain ⟨z, rfl⟩ := H1.mk_surjective x
  have lc : IsLocallyConstant (fun (r : Λ p) g => r • z g) :=
    lcCurry ((IsLocallyConstant.iff_continuous _).mpr
      (continuous_fst.smul (z.continuous.comp continuous_snd)))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro r
  filter_upwards [lc.eventually_eq r] with t ht
  rw [← map_smul, ← map_smul]
  exact congrArg H1.mk (DFunLike.ext _ _ (congrFun ht))

variable {k : ℕ} (μ : Measure s.t k)

abbrev sel : Submodule (Λ p) m.D.H1 :=
  (vessel s m k).sel μ

lemma fine : Fine ((vessel s m k).action μ) := by
  constructor
  · intro x
    rw [IsLocallyConstant.iff_eventually_eq]
    intro r
    filter_upwards [(H1_lc m x.val).eventually_eq r] with t h using Subtype.ext h
  · refine ⟨_, gamma_val p, fun x => Subtype.ext ?_⟩
    change (Hom.H1 (Hull.spin m _)) x.val = _
    rw [spin_gamma]
    change (Hom.H1 ((1 + PowerSeries.X : Λ p) • 𝟙 m.D)) _ = _
    rw [Hom.H1_smul, Hom.H1_id]; rfl

abbrev inflate : m.D.Z1 →ₗ[Λ p] m.D.absGal.Z1 :=
  m.D.restZ1 (GalS.proj ℚ S)

abbrev listen (q : Primes) : m.D.absGal.Z1 →ₗ[Λ p] (localAt m.D q).Z1 :=
  m.D.absGal.restZ1 (ratPlace q).loc

def Off (w : m.D.absGal.Z1) : Prop :=
  ∀ q : Primes, q ≠ p → H1.mk (listen m q w) = 0

def On (w : m.D.absGal.Z1) : Prop :=
  ∃ x ∈ μ.U, Hit s m x (listen m p w)

lemma sel_iff (w : m.D.Z1) :
    H1.mk w ∈ sel s m μ ↔ Off m (inflate m w) ∧ On s m μ (inflate m w) := by
  change (∃ x ∈ μ.U, sing m.D hs.mem ((vessel s m k).join x) = hear m.D (H1.mk w)) ↔ _
  simp only [sing, LinearMap.single_apply]
  constructor
  · rintro ⟨x, hx, e⟩
    constructor
    · intro q hq
      by_cases h : q ∈ S
      · have hne : (⟨q, h⟩ : S) ≠ ⟨p, hs.mem⟩ := fun he => hq (congrArg Subtype.val he)
        exact (congrFun e ⟨q, h⟩).symm.trans (Pi.single_eq_of_ne hne _)
      · exact (globalSlots m).auto (H1.mk w) hq h
    · have eqn := congrFun e ⟨p, hs.mem⟩
      rw [Pi.single_eq_same] at eqn
      exact ⟨x, hx, (join_hit s m k x _).mp eqn⟩
  · rintro ⟨hoff, x, hx, e⟩
    refine ⟨x, hx, funext fun q => ?_⟩
    by_cases h : q = ⟨p, hs.mem⟩
    · subst q
      rw [Pi.single_eq_same]
      exact (join_hit s m k _ _).mpr e
    · rw [Pi.single_eq_of_ne h]
      exact (hoff q (fun he => h (Subtype.ext he))).symm

lemma off_lift (w : m.D.absGal.Z1) (h : Off m w) :
    ∃ v, inflate m v = w :=
  descends w fun q hq => h q (ne_of_mem_of_not_mem hs.mem hq).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Coef
