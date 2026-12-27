module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QAdm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.AdeScalar


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hill

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Probe P3.Vol SharedCat Adic
open _root_.CategoryTheory CategoryTheory Limits Category Preadditive _root_.HomologicalComplex HomologicalComplex
open scoped ENNReal

variable {P : Probe.{0}} {p : ℕ}
variable {I : Type} [AddGroup I] [One I]
variable {X Y Z : P.RAb} {A B : CochainComplex P.RAb I}

/-! ## Transfer across an intersection -/

section

abbrev dk (f : X ⟶ Y) := elen (kernel f)
abbrev dc (f : X ⟶ Y) := elen (cokernel f)

lemma dk_of_mono (f : X ⟶ Y) [Mono f] : dk f = 0 :=
  elen_of_isZero (isZero_kernel_of_mono f)

lemma dk_eq {f : X ⟶ Y} {g : Y ⟶ Z} (e : ExactPair f g) :
    dk g = erk f := by
  have e' := (exactPair_epi_comp_iff (factorThruImage f)).mp (show ExactPair
      (factorThruImage f ≫ image.ι f) g by rwa [image.fac])
  rw [erk_eq_elen_image]
  exact elen_iso ((kernelIsKernel g).conePointUniqueUpToIso e'.isKernel)

lemma dc_eq {f : X ⟶ Y} {g : Y ⟶ Z} (e : ExactPair f g) :
    dc f = erk g := by
  have e' := (exactPair_comp_mono_iff (image.ι g)).mp (show ExactPair f
      (factorThruImage g ≫ image.ι g) by rwa [image.fac])
  rw [erk_eq_elen_image]
  exact elen_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso e'.isCokernel)

lemma dk_le {f : X ⟶ Y} {g : Y ⟶ Z} (e : ExactPair f g) :
    dk g ≤ elen X :=
  (dk_eq e).trans_le (erk_le_elen_source _)

lemma dc_le {f : X ⟶ Y} {g : Y ⟶ Z} (e : ExactPair f g) :
    dc f ≤ elen Z :=
  (dc_eq e).trans_le (erk_le_elen_target _)

private lemma h_le (A : CochainComplex P.RAb I) (i : I) :
    elen (A.homology i) ≤ elen (A.X i) :=
  (elen_le_of_epi (A.homologyπ i)).trans (elen_le_of_mono (A.iCycles i))

/-- Cost of the kernel and cokernel of the comparison on cohomology. -/
lemma h_cost (f : A ⟶ B) (i : I) :
    dk (homologyMap f i) ≤ dk (f.f i) + dc (f.f (i-1)) ∧
    dc (homologyMap f i) ≤ dk (f.f (i+1)) + dc (f.f i) := by
  have le : IsSES (kernel.ι f) (factorThruImage f) := by
    refine ⟨(exactPair_comp_mono_iff (image.ι f)).mp ?_, inferInstance, inferInstance⟩
    rw [image.fac]
    exact .kernel _
  have re : IsSES (image.ι f) (cokernel.π f) := by
    refine ⟨(exactPair_epi_comp_iff (factorThruImage f)).mp ?_, inferInstance, inferInstance⟩
    rw [image.fac]
    exact .cokernel _
  have lk (j : I) : dk (f.f j) = elen ((kernel f).X j) := by
    rw [dk_eq ((ExactPair.kernel f).f j), erk_of_mono]
  have rc (j : I) : dc (f.f j) = elen ((cokernel f).X j) := by
    rw [dc_eq ((ExactPair.cokernel f).f j), erk_of_epi]
  have eq : homologyMap (factorThruImage f) i ≫ homologyMap (image.ι f) i
      = homologyMap f i := by rw [← homologyMap_comp, image.fac]
  rw [← eq, lk, lk, rc, rc]
  refine ⟨(price_ker_comp_le ..).trans (add_le_add ?_ ?_),
    (price_coker_comp_le ..).trans (add_le_add ?_ ?_)⟩
  · exact (dk_le (le.shortExact.homology_exact₂ i).pair).trans (h_le _ i)
  · exact (dk_le (re.shortExact.homology_exact₁ (i-1) i
      (sub_add_cancel ..)).pair).trans (h_le _ (i-1))
  · exact (dc_le (le.shortExact.homology_exact₃ i (i+1) rfl).pair).trans (h_le _ (i+1))
  · exact (dc_le (re.shortExact.homology_exact₂ i).pair).trans (h_le _ i)

abbrev tors (p : ℕ) (X : P.RAb) := dk (Frac.ι (some p) X)

local notation:max "F" => Frac.functor (some p)
local notation:max "♭" => CategoryTheory.Functor.map F
local notation:max "𝒬" => Frac.obj (some p)
local notation:max "η" => Frac.ι (some p)

open RAb

/-- Localization torsion lengths under comparison. -/
lemma tors_cost (f : X ⟶ Y) (hf : Mono (♭ f)) :
    tors p X ≤ dk f + tors p Y ∧ tors p Y ≤ dc f + tors p X := by
  have k := ExactPair.kernel (η X)
  have k' := (exactPair_comp_mono_iff (♭ f)).mpr k
  rw [Frac.ι_map] at k'
  rw [show tors p X = dk (f ≫ η Y) from (dk_eq k).trans (dk_eq k').symm]
  refine ⟨price_ker_comp_le .., ?_⟩
  change entropy (kernel _) ≤ entropy (cokernel _) + entropy (kernel _)
  rw [price_ker, price_coker, price_ker, Part.preimage_comp]
  refine (h_triangle _ (((Part.preimage 0 (η Y)).preimage f).image f) _).trans
    (add_le_add ?_ ?_)
  · rw [Part.image_preimage, h_inf_self']
    exact h_mono_left le_top _
  · rw [h_image]
    exact h_anti_right _ bot_le

lemma mod_ses (h : TF p X) : IsSES (p • 𝟙 X) (mk p X) :=
  ⟨.cokernel _, h, inferInstance⟩

lemma red_cost (f : X ⟶ Y) [Mono f] (hy : TF p Y) :
    dk (Red.map p f) ≤ dc f ∧ dc (Red.map p f) ≤ dc f := by
  have s := (Red.mk_map p f).symm
  have t : f ≫ (p • 𝟙 Y) = (p • 𝟙 X) ≫ f := by simp
  refine ⟨?_, price_coker_le s⟩
  have e := price_kernel_exact (mod_ses (hy.of_mono f)) (mod_ses hy) t s
  rw [show (kernel f).entropy = 0 from dk_of_mono f, zero_add, zero_add] at e
  change entropy (kernel _) ≤ entropy (cokernel _)
  rw [← e, price_coker]
  exact h_mono_left le_top _

/-- Uniform two-sided error bars. -/
def Near (u v : ℕ → ℝ≥0∞) : Prop :=
  (∃ c, c ≠ ∞ ∧ ∀ b, u b ≤ c + v b) ∧ (∃ c, c ≠ ∞ ∧ ∀ b, v b ≤ c + u b)

lemma Near.symm {u v} (h : Near u v) : Near v u := ⟨h.2, h.1⟩

lemma Near.trans {u v w} (h : Near u v) (k : Near v w) : Near u w := by
  have t {u v w} (h : Near u v) (k : Near v w) : ∃ c, c ≠ ∞ ∧ ∀ b, u b ≤ c + w b := by
    obtain ⟨c, hc, lc⟩ := h.1
    obtain ⟨d, hd, ld⟩ := k.1
    refine ⟨c + d, ENNReal.add_ne_top.mpr ⟨hc, hd⟩, fun b => (lc b).trans ?_⟩
    rw [add_assoc]
    gcongr
    exact ld b
  exact ⟨t h k, t k.symm h.symm⟩

lemma dk_diff (f : X ⟶ Y) : elen X ≤ dk f + elen Y :=
  (elen_kernel_add_erk f).symm.trans_le (add_le_add le_rfl (erk_le_elen_target _))

lemma dc_diff (f : X ⟶ Y) : elen Y ≤ dc f + elen X := by
  rw [← erk_add_elen_cokernel f, add_comm]
  exact add_le_add le_rfl (erk_le_elen_source _)

abbrev modC (n : ℕ) : CochainComplex P.RAb I ⥤ CochainComplex P.RAb I :=
  (Red.functor n).mapHomologicalComplex _

def steps (p : ℕ) (A : CochainComplex P.RAb I) (i : I) (b : ℕ) :=
  elen (((modC (p^b)).obj A).homology i)

def slope (p : ℕ) (r : ℝ) (b : ℕ) := ENNReal.ofReal (b * Real.log p * r)

structure Sharp (p : ℕ) (A : CochainComplex P.RAb I) (i : I) (r : ℝ) : Prop where
  tors : Hill.tors p (A.homology i) ≠ ∞
  near : Near (steps p A i) (slope p r)

lemma Sharp.finite {i r} (h : Sharp p A i r) (b : ℕ) :
    LCFinite (((modC (p^b)).obj A).homology i) := by
  obtain ⟨_, h₁, h₂⟩ := h.near.1
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h₁, ENNReal.ofReal_ne_top⟩) (h₂ b)

/-- A finite-cost inclusion identifying rationalizations. -/
structure Span (p : ℕ) (f : X ⟶ Y) : Prop where
  mono : Mono f
  qi : IsIso ((Frac.functor (some p)).map f)
  fin : dc f ≠ ∞

section

variable (f : A ⟶ B) (s : ∀ j, Span p (f.f j)) (i : I)
include s

lemma h_qi : IsIso (♭ (homologyMap f i)) := by
  let g := ((F).mapHomologicalComplex _).map f
  have : ∀ j, IsIso (g.f j) := fun j => (s j).qi
  have : IsIso g := Hom.isIso_of_components g
  rw [← (Iso.inv_comp_eq _).2 (mapHomologyIso_hom_naturality F i f)]
  infer_instance

lemma h_tors :
    tors p (A.homology i) ≠ ∞ ↔ tors p (B.homology i) ≠ ∞ := by
  have := h_qi f s i
  obtain ⟨l, r⟩ := tors_cost (p := p) (homologyMap f i) inferInstance
  have zero (j : I) : dk (f.f j) ≠ ∞ := by
    have := (s j).mono
    simp [dk_of_mono]
  have fin (j k) := ENNReal.add_ne_top.mpr ⟨zero j, (s k).fin⟩
  exact ⟨fun h => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top (fin _ _) (h_cost f i).2, h⟩) r,
    fun h => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (fin _ _) (h_cost f i).1, h⟩) l⟩

variable (tf : ∀ j, TF p (B.X j))
include tf

lemma h_near : Near (steps p A i) (steps p B i) := by
  let g (b : ℕ) := (modC (p^b)).map f
  have rr (j : I) (b : ℕ) :
      dk ((g b).f j) ≤ dc (f.f j) ∧ dc ((g b).f j) ≤ dc (f.f j) := by
    have := (s j).mono
    exact red_cost (f.f j) ((tf j).pow b)
  have fin (j k) := ENNReal.add_ne_top.mpr ⟨(s j).fin, (s k).fin⟩
  exact ⟨⟨_, fin i (i-1), fun b => (dk_diff (homologyMap (g b) i)).trans (add_le_add
      ((h_cost (g b) i).1.trans (add_le_add (rr _ _).1 (rr _ _).2)) le_rfl)⟩,
    ⟨_, fin (i+1) i, fun b => (dc_diff (homologyMap (g b) i)).trans (add_le_add
      ((h_cost (g b) i).2.trans (add_le_add (rr _ _).1 (rr _ _).2)) le_rfl)⟩⟩

lemma sharp_iff (r : ℝ) : Sharp p A i r ↔ Sharp p B i r :=
  ⟨fun h => ⟨(h_tors f s i).mp h.tors, (h_near f s i tf).symm.trans h.near⟩,
   fun h => ⟨(h_tors f s i).mpr h.tors, (h_near f s i tf).trans h.near⟩⟩

end

variable [P.Saturated]

/-- The index of the intersection in either chart is finite. -/
lemma span_intersection {W : P.RAb} {f : W ⟶ X} {g : W ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}
    (h : IsPullback f g i j) (hi : PChart p i) (hj : PChart p j) :
    Span p f := by
  refine ⟨h.mono_fst_of_mono hj.mono, (h.map F).isIso_fst_of_isIso hj.hull.isIso, ?_⟩
  obtain ⟨_, _, u, v, hk, h₁, h₂⟩ := hi.refine hj (𝟙 _)
  rw [← h₁] at h₂
  have e := h.lift_fst u v (by rw [h₂, comp_id])
  exact ne_top_of_le_ne_top (hk.logDet_map hi (h₁.trans (comp_id _).symm)).1
    (price_coker_le ((comp_id _).trans e.symm))

structure Peak (p : Nat.Primes) (A : CochainComplex P.RAb I) (i : I) : Prop where
  ban : PBan p (Frac.obj (some p.val) (A.homology i))
  sharp : Sharp p A i (pdim p (Frac.obj (some p.val) (A.homology i)))

variable {q : Nat.Primes}

lemma peak_iff (f : A ⟶ B) (s : ∀ j, Span q (f.f j)) (i : I) (tf : ∀ j, TF q (B.X j)) :
    Peak q A i ↔ Peak q B i := by
  have := h_qi f s i
  let e := asIso ((Frac.functor (some q.val)).map (homologyMap f i))
  constructor
  · intro h
    refine ⟨h.ban.iso e, ?_⟩
    rw [← h.ban.pdim_iso e]
    exact (sharp_iff f s i tf _).mp h.sharp
  · intro h
    refine ⟨h.ban.iso e.symm, ?_⟩
    rw [← h.ban.pdim_iso e.symm]
    exact (sharp_iff f s i tf _).mpr h.sharp

/-- Transfer from a model to a complex realizing the same rational data. -/
lemma transfer {C : CochainComplex P.RAb I} {f : A ⟶ C} {g : B ⟶ C}
    (hf : ∀ j, PChart q (f.f j)) (hg : ∀ j, PChart q (g.f j)) {i}
    (h : Peak q A i) : Peak q B i := by
  let s := IsPullback.of_hasPullback f g
  have t (j : I) := s.map (eval _ _ j)
  apply (peak_iff (pullback.snd f g)
    (fun j => span_intersection (t j).flip (hg j) (hf j)) i (fun j => (hg j).tf)).mp
  exact (peak_iff (pullback.fst f g)
    (fun j => span_intersection (t j) (hf j) (hg j)) i (fun j => (hf j).tf)).mpr h

end

/-! ## The integral model -/

section LES

private lemma dk_pow (b : ℕ) :
    dk (p^b • 𝟙 X) ≤ tors p X := by
  let f := Frac.ι (some p) X
  have : IsIso (p^b • 𝟙 (Frac.obj (some p) X)) := (Frac.isLocal_obj _ X).isIso_block 0 b
  have z : kernel.ι (p^b • 𝟙 X) ≫ f = 0 := by
    rw [← cancel_mono (p^b • 𝟙 _), assoc]
    convert kernel.condition_assoc (p^b • 𝟙 X) f using 1 <;> simp
  have := mono_of_mono_fac (kernel.lift_ι _ _ z)
  exact elen_le_of_mono (kernel.lift _ _ z)

private def cut (n : ℕ) (A : CochainComplex P.RAb I) : A ⟶ (modC n).obj A where
  f i := mk n (A.X i)
  comm' _ _ _ := Red.mk_map _ _

abbrev fee (p : ℕ) (X : P.RAb) (b : ℕ) := elen (Red (p^b) X)

lemma steps_eq (tf : ∀ j, TF p (A.X j)) (i : I) (b : ℕ) :
    steps p A i b =
      fee p (A.homology i) b + dk (p^b • 𝟙 (A.homology (i+1))) := by
  let n := p^b
  let f := n • 𝟙 A
  have s : IsSES f (cut n A) :=
    .of_f (fun j => mod_ses ((tf j).pow b))
  have c (j) : homologyMap f j = p^b • 𝟙 (A.homology j) := by
    let F := homologyFunctor P.RAb (ComplexShape.up I) j
    change F.map (n • 𝟙 A) = _
    rw [F.map_nsmul, F.map_id]
    rfl
  change _ = dc (p^b • 𝟙 _) + _
  rw [← c, ← c]
  exact (erk_add_erk (s.shortExact.homology_exact₃ i (i+1) rfl)).symm.trans
    (congrArg₂ (· + ·) (dc_eq (s.shortExact.homology_exact₂ i).pair).symm
      (dk_eq (s.shortExact.homology_exact₁ i (i+1) rfl).pair).symm)

lemma steps_near (tf : ∀ j, TF p (A.X j)) (i : I)
    (fin : tors p (A.homology (i+1)) ≠ ∞) :
    Near (steps p A i) (fee p (A.homology i)) := by
  refine ⟨⟨_, fin, fun b => ?_⟩, ⟨0, by simp, fun b => ?_⟩⟩
  · rw [steps_eq tf, add_comm]
    exact add_le_add (dk_pow _) le_rfl
  · rw [zero_add, steps_eq tf]
    exact le_self_add

private lemma fee_ses {f : X ⟶ Y} {g : Y ⟶ Z} (s : IsSES f g) (fin : elen X ≠ ∞) :
    Near (fee p Y) (fee p Z) := by
  refine ⟨⟨_, fin, fun b => ?_⟩, ⟨0, by simp, fun b => ?_⟩⟩
  · have l : (p^b • 𝟙 _) ≫ f = f ≫ (p^b • 𝟙 _) := by simp
    have r : (p^b • 𝟙 _) ≫ g = g ≫ (p^b • 𝟙 _) := by simp
    exact (le_self_add.trans_eq (price_cokernel_exact s s l r)).trans
      (add_le_add (elen_cokernel_le (p^b • 𝟙 X)) le_rfl)
  · rw [zero_add]
    have := s.epi
    exact elen_le_of_epi (Red.map _ g)

lemma fee_iso (e : X ≅ Y) : fee p X = fee p Y :=
  funext fun _ => elen_iso ((Red.functor _).mapIso e)

end LES

variable [P.Saturated] (q : Nat.Primes)

local notation:max "F" => Frac.functor (some q.val)
local notation:max "𝒬" => Frac.obj (some q.val)

private lemma model_fee (L : QForm P) (e : X ≅ L.completion q) :
    PBan q (𝒬 X) ∧ tors q X ≠ ∞ ∧
      Near (fee q X) (slope q (pdim q (𝒬 X))) := by
  have t := ((L.adm_completion q).iso e.symm).finite_kernel_ι
  let d : L.adic q ≅ 𝒬 X := (F).mapIso e.symm
  refine ⟨(L.pban q).iso d, t, ?_⟩
  have chart : fee q (L.lat.unit q) = slope q (pdim q (𝒬 X)) := by
    rw [← (L.pban q).pdim_iso d, QForm.pdim_adic]
    ext b : 1
    refine (elen_iso (Hat.redIso q L.lat.disc b)).trans
      ((L.lat.isLatticeMap.entropy_cokernel_nat _ (pow_pos q.2.pos _)).trans ?_)
    rw [slope, Nat.cast_pow, Real.log_pow, mul_comm]
    rfl
  rw [fee_iso e, ← chart]
  exact fee_ses (L.ses_completion_T q)
    ((L.T.adm_completion q).finite_of_zero (QForm.adic_zero q L.isZero_T))

abbrev completionC : CochainComplex (Form P) I ⥤ CochainComplex P.RAb I :=
  (Form.completionFunctor P q).mapHomologicalComplex _

private lemma model_peak (L : CochainComplex (Form P) I)
    (tf : ∀ j, TF q ((L.X j).completion q)) (i : I) :
    Peak q ((completionC q).obj L) i := by
  let h (j : I) := model_fee q (L.homology j).toQ
    (L.mapHomologyIso (Form.completionFunctor P q) j)
  exact ⟨(h i).1, (h i).2.1, (steps_near tf _ (h (i+1)).2.1).trans (h i).2.2⟩

section Graph

variable {U V W T : Lat P} {f : U ⟶ V} {g : V ⟶ W} {k : W ⟶ T}

/-- Archimedean differential made integral by restricting each source lattice
to the inverse image of the next. -/
private def bridge (z : f ≫ g = 0) : f.domLat ⟶ g.domLat :=
  Lat.ofDisc _ _ f.arch (g.isPullback.lift f.right 0 (by
    have : f.arch.hom ≫ g.arch.hom = 0 := congrArg (fun h : U ⟶ W => h.arch.hom) z
    rw [f.right_incl_assoc, this, comp_zero, comp_zero, zero_comp])) (by
    change _ ≫ g.left ≫ _ = (f.left ≫ _) ≫ _
    rw [IsPullback.lift_fst_assoc, assoc, f.right_incl])

private lemma bridge_comp (z : f ≫ g = 0) :
    bridge z ≫ g.domLeft = f.domLeft ≫ f := by
  apply Lat.hom_ext
  change f.arch ≫ 𝟙 _ = (𝟙 _) ≫ f.arch
  simp

private def ford (z : f ≫ g = 0) : f.domLat.form ⟶ g.domLat.form :=
  (bridge z).form (Lat.integral_ofDisc ..)

private lemma ford_sq (z : f ≫ g = 0) (w : g ≫ k = 0) : ford z ≫ ford w = 0 :=
  Lat.form_ext (congrArg (fun h : U ⟶ W => h.arch.hom) z)

private def pier (f : U ⟶ V) : f.domLat.unit q ⟶ U.adic q :=
  f.domLat.unitι q ≫ f.domLeft.adic q

private lemma chart_pier (f : U ⟶ V) : PChart q (pier q f) :=
  (f.domLat.chart q).iso (asIso (f.domLeft.adic q))

private lemma pier_comm (z : f ≫ g = 0) :
    pier q f ≫ f.adic q = (Form.completionFunctor P q).map (ford z) ≫ pier q g := by
  rw [pier, assoc, ← Lat.comp_adic, ← bridge_comp z, Lat.comp_adic,
    Lat.unitι_adic_assoc q (bridge z) (Lat.integral_ofDisc ..)]
  rfl

end Graph

variable {q} {L : I → Lat P}

theorem peak_of_global (d : ∀ j, L j ⟶ L (j+1)) (dd : ∀ j, d j ≫ d (j+1) = 0)
    (a : ∀ j, A.X j ⟶ (L j).adic q) (ha : ∀ j, PChart q (a j))
    (comm : ∀ j, a j ≫ (d j).adic q = A.d j (j+1) ≫ a (j+1)) (i : I) :
    Peak q A i := by
  classical
  let M := CochainComplex.of (fun j => (d j).domLat.form)
    (fun j => ford (dd j)) (fun _ => ford_sq ..)
  let C := CochainComplex.of (fun j => (L j).adic q) (fun j => (d j).adic q)
    (by intro j; rw [← Lat.comp_adic, dd, Lat.zero_adic])
  have c (j) : C.d j (j+1) = (d j).adic q :=
    CochainComplex.of_d (fun j => (L j).adic q) (fun j => (d j).adic q) j
  have m (j) : M.d j (j+1) = ford (dd j) :=
    CochainComplex.of_d (fun j => (d j).domLat.form) (fun j => ford (dd j)) j
  let f : (completionC q).obj M ⟶ C :=
    CochainComplex.ofHom (fun j => pier q (d j)) (by
      intro j
      rw [c]
      change _ = (Form.completionFunctor P q).map (M.d _ _) ≫ _
      rw [m]
      exact pier_comm _ _)
  let g : A ⟶ C := CochainComplex.ofHom a (by intro j; rw [c]; exact comm j)
  exact transfer (f := f) (g := g) (fun j => chart_pier q (d j)) ha
    (model_peak q M (fun j => (chart_pier q (d j)).tf) i)

local notation:max "G" => Lat.adicFunctor P q

/-- Restate the comparison with just a rational isomorphism. -/
private lemma peak_iso (pc : ∀ j, PCompact q (A.X j)) (tf : ∀ j, TF q (A.X j))
    (d : ∀ j, L j ⟶ L (j+1)) (s : ∀ j, 𝒬 (A.X j) ⟶ (G).obj (L j))
    (iso : ∀ j, IsIso (s j))
    (comm : ∀ j, s j ≫ (G).map (d j) = (F).map (A.d j (j+1)) ≫ s (j+1)) (i : I) :
    Peak q A i := by
  have dd (j) : d j ≫ d (j+1) = 0 := by
    apply (G).map_injective
    rw [← cancel_epi (s j), Functor.map_comp, ← assoc, comm, assoc, comm,
      ← assoc, ← Functor.map_comp, d_comp_d, (F).map_zero, zero_comp,
      (G).map_zero, comp_zero]
  refine peak_of_global d dd (fun j => Frac.ι (some q.val) _ ≫ s j)
    (fun j => ((pc j).chart (tf j)).iso (asIso (s j))) (fun j => ?_) i
  change _ ≫ (G).map (d j) = _
  rw [assoc, comm, Frac.ι_map_assoc]

omit [P.Saturated] in
private lemma project {π : Y ⟶ Z} {ι : Z ⟶ Y} (split : ι ≫ π = 𝟙 _)
    {f : X ⟶ Y} (mono : Mono f) (e : ExactPair f (𝟙 _ - π ≫ ι)) :
    IsIso (f ≫ π) ∧ (f ≫ π) ≫ ι = f := by
  have l := e.zero
  rw [comp_sub, comp_id, ← assoc, sub_eq_zero] at l
  have z : ι ≫ (𝟙 _ - π ≫ ι) = 0 := by
    rw [comp_sub, comp_id, ← assoc, split, id_comp, sub_self]
  refine ⟨⟨e.lift ι z, ?_, ?_⟩, l.symm⟩
  · rw [← cancel_mono f, assoc, ExactPair.lift_f, ← l, id_comp]
  · rw [ExactPair.lift_f_assoc, split]

/-- Variant allowing a global presentation with some redundant summands,
spelling out the positive summand by idempotents. -/
theorem peak (pc : ∀ j, PCompact q (A.X j)) (tf : ∀ j, TF q (A.X j))
    (d : ∀ j, L j ⟶ L (j+1)) (e : ∀ j, L j ⟶ L j) (ee : ∀ j, e j ≫ e j = e j)
    (s : ∀ j, 𝒬 (A.X j) ⟶ (G).obj (L j)) (mono : ∀ j, Mono (s j))
    (ex : ∀ j, ExactPair (s j) (𝟙 _ - (G).map (e j)))
    (comm : ∀ j, s j ≫ (G).map (d j) = (F).map (A.d j (j+1)) ≫ s (j+1)) (i : I) :
    Peak q A i := by
  let m (j) := (e j).image
  let u (j) := s j ≫ (G).map (m j).proj
  have h (j) : IsIso (u j) ∧ u j ≫ (G).map (m j).incl = s j := by
    apply project _ (mono j)
    · rw [← Functor.map_comp, (m j).fac]
      exact ex j
    · rw [← Functor.map_comp, (m j).incl_proj (ee j), (G).map_id]
  refine peak_iso pc tf (L := fun j => (m j).lat)
    (fun j => (m j).incl ≫ d j ≫ (m (j+1)).proj) u
    (fun j => (h j).1) (fun j => ?_) i
  rw [Functor.map_comp, Functor.map_comp, ← assoc, (h j).2, ← assoc, comm, assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Hill
