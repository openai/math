module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Socket.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Clip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Filtered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Quenched
import OAI.NumberTheory.BirchSwinnertonDyer.MapIso


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Strict
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex SharedCat

section
variable {A : Type*} [Category* A] [Abelian A] {p : ℕ}

/-- Cone test in the bounded-up-to-isogeny sense. -/
lemma power_les {X Y Z : ℤ → A} {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Y i ⟶ Z i}
    (l : LES f g) :
    (∀ i, PowerIso p (f i)) ↔ ∀ i, Quenched p (Z i) := by
  constructor
  · intro h i
    obtain ⟨m, u, -, hx⟩ := h i
    obtain ⟨n, v, hy, -⟩ := h (i+1)
    refine ⟨m+n, ?_⟩
    have zg : p^m • g i = 0 := by
      rw [← Category.id_comp (g i), ← Preadditive.nsmul_comp, ← hx, Category.assoc,
        (l.exact₂ i).zero, comp_zero]
    have zδ : (p^n • 𝟙 _) ≫ l.δ i = 0 := by
      rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id (l.δ i),
        ← Preadditive.comp_nsmul, ← hy, ← Category.assoc, (l.exact₁ i).zero, zero_comp]
    obtain ⟨_, e, _, he, heq⟩ := (l.exact₃ i).exact.exact_up_to_refinements _ zδ
    rw [← cancel_epi e, pow_add, mul_smul, comp_zero, Preadditive.comp_nsmul, heq,
      ← Preadditive.comp_nsmul, zg, comp_zero]
  · intro h i
    exact .exact (l.exact₁' (i-1) i (by omega)) (l.exact₂ i) (h _) (h _)

lemma Socket.Hom.power {S T : Socket A} (a : Socket.Hom S T) (hc : QuasiIso a.C)
    (hf : ∀ i, PowerIso p (homologyMap a.F i)) :
    ∀ i, PowerIso p (homologyMap a.K i) := by
  rw [power_les (mappingCone.les a.K)]
  intro i
  have := a.qi_cone hc
  exact ((power_les (mappingCone.les a.F)).mp hf i).of_mono
    (homologyMap (mappingCone.map _ _ _ _ a.kf) i)

end

variable {B : Probe.{0}} {p : ℕ}
local notation "Q" => Frac.functor (some p)

lemma Quenched.qzero {U : B.RAb} (h : Quenched p U) : IsZero ((Q).obj U) := by
  obtain ⟨n, hn⟩ := h
  apply Frac.isZero_of_killed 0 n
  rwa [Frac.block_some]

lemma PowerIso.rational {X Y : B.RAb} {f : X ⟶ Y} (h : PowerIso p f) :
    IsIso ((Q).map f) :=
  have := ((ExactPair.kernel f).map Q).mono_iff.mpr (h.ker.qzero.eq_of_src ..)
  have := ((ExactPair.cokernel f).map Q).epi_iff.mpr (h.cok.qzero.eq_of_tgt ..)
  isIso_of_mono_of_epi _

end BSD.P4.Strict

namespace BSD.P4.Strict.Socket

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex SharedCat

section
variable {A : Type*} [Category* A] [Abelian A] (S : Socket A)

/-- Replace F by τ≤1 F. -/
abbrev trunc : Socket A :=
  ⟨_, _, _, S.d, S.F.ιTruncLE 1 ≫ S.f⟩

abbrev left : Hom S.trunc S :=
  ⟨𝟙 _, 𝟙 _, _, by simp [trunc], (Category.comp_id _).symm⟩

lemma left_C : S.left.C = 𝟙 S.C := mappingFiber.map_id _

/-- Replace F by the clip on N. -/
abbrev sat {N : A} (n : N ⟶ S.P.homology 1) : Socket A :=
  ⟨_, _, _, S.d, Clip.ι n⟩

def leftConeF : Cofib S.left.F (S.F.truncGE 2) := Cofib.truncation S.F 1

def leftCone : Cofib S.left.K (S.F.truncGE 2) :=
  S.left.project (by rw [left_C]; infer_instance) S.leftConeF

lemma left_iso (i : ℤ) (hi : i ≤ 1) : IsIso (homologyMap S.left.K i) :=
  S.leftCone.les.isIso_f i
    ((S.F.truncGE 2).isZero_of_isGE 2 _) ((S.F.truncGE 2).isZero_of_isGE 2 _)

instance : IsIso (homologyMap S.left.K 1) := S.left_iso _ le_rfl
instance : IsIso (homologyMap S.left.F 1) :=
  inferInstanceAs (IsIso (homologyMap (S.F.ιTruncLE 1) 1))

end

variable {B : Probe.{0}} (S : Socket B.RAb) (p : ℕ)

local notation "Q" => Frac.functor (some p)

/-- The hypotheses for the span conclusion (with n mono). -/
structure Span {N : B.RAb} (n : N ⟶ S.P.homology 1) (g : S.F.homology 1 ⟶ N) : Prop where
  fac : g ≫ n = homologyMap S.f 1
  lowP (i : ℤ) (hi : i < 1) : IsZero (S.P.homology i)
  lowK (i : ℤ) (hi : i < 1) : IsZero (S.K.homology i)
  power : PowerIso p g
  high (i : ℤ) (hi : 1 < i) : Quenched p (S.F.homology i)

namespace Span
variable {S p} {N : B.RAb} {n : N ⟶ S.P.homology 1} {g : S.F.homology 1 ⟶ N}
  (h : S.Span p n g)

abbrev right : Hom S.trunc (S.sat n) :=
  ⟨𝟙 _, 𝟙 _, Clip.lift n S.trunc.f (homologyMap S.left.F 1 ≫ g)
      (by rw [Category.assoc, h.fac, ← homologyMap_comp]),
    by simp [sat, trunc], by rw [Category.comp_id]; exact Clip.lift_ι ..⟩

lemma right_C : h.right.C = 𝟙 S.C := mappingFiber.map_id _

include h

lemma lowF (i : ℤ) (hi : i < 1) : IsZero (S.F.homology i) := by
  let pb := S.isPullback (i-1) i (by omega) ((h.lowP _ (by omega)).epi _)
  have w := pb.lift_snd 0 (𝟙 _) ((h.lowP _ hi).eq_of_tgt ..)
  rw [IsZero.iff_id_eq_zero, ← w, (h.lowK _ hi).eq_of_tgt (pb.lift ..) 0, zero_comp]

lemma outside_trunc (i : ℤ) (hi : i ≠ 1) : IsZero (S.trunc.F.homology i) := by
  rcases hi.lt_or_gt with hi | hi
  · have := S.F.quasiIsoAt_ιTruncLE 1 i hi.le
    exact (h.lowF i hi).of_mono (homologyMap (S.F.ιTruncLE 1) i)
  · exact (S.F.truncLE 1).isZero_of_isLE 1 i

lemma outside_sat (i : ℤ) (hi : i ≠ 1) : IsZero ((S.sat n).F.homology i) := by
  rcases hi.lt_or_gt with hi | hi
  · have := Clip.isIsoH n i hi
    exact (h.lowP i hi).of_mono (homologyMap (Clip.ι n) i)
  · exact (Clip n).isZero_of_isLE 1 i

lemma leftF : ∀ i, PowerIso p (homologyMap S.left.F i) := by
  rw [power_les S.leftConeF.les]
  intro i
  rcases lt_or_ge i 2 with hi | hi
  · exact .zero ((S.F.truncGE 2).isZero_of_isGE 2 i hi)
  · have := S.F.quasiIsoAt_πTruncGE 2 i hi
    exact (h.high i (by omega)).of_epi (homologyMap (S.F.πTruncGE 2) i)

lemma leftK : ∀ i, PowerIso p (homologyMap S.left.K i) :=
  S.left.power (by rw [left_C]; infer_instance) h.leftF

/-- The span on H¹. -/
def kn : S.K.homology 1 ⟶ (S.sat n).K.homology 1 :=
  inv (homologyMap S.left.K 1) ≫ homologyMap h.right.K 1

@[reassoc]
lemma left_kn : homologyMap S.left.K 1 ≫ h.kn = homologyMap h.right.K 1 :=
  IsIso.hom_inv_id_assoc ..

@[reassoc]
lemma kn_kd :
    h.kn ≫ homologyMap (S.sat n).kd 1 = homologyMap S.kd 1 := by
  rw [← cancel_epi (homologyMap S.left.K 1), left_kn_assoc,
    ← homologyMap_comp, ← homologyMap_comp, h.right.kd, S.left.kd]

variable [Mono n]

@[reassoc]
lemma right_g :
    homologyMap h.right.F 1 ≫ (Clip.isoH n).hom =
      homologyMap S.left.F 1 ≫ g := by
  rw [← cancel_mono n, Category.assoc, Clip.isoH_hom_r,
    Category.assoc, h.fac, ← homologyMap_comp, ← homologyMap_comp]
  change homologyMap (h.right.F ≫ (S.sat n).f) _ = _
  rw [h.right.f]
  exact congrArg (fun a => homologyMap a 1) (Category.comp_id _)

omit h in
abbrev loc (S : Socket B.RAb) {N : B.RAb} {n : N ⟶ S.P.homology 1} [Mono n]
    (g : S.F.homology 1 ⟶ N) : S.F.homology 1 ⟶ (S.sat n).F.homology 1 :=
  g ≫ (Clip.isoH n).inv

lemma left_loc :
    homologyMap S.left.F 1 ≫ loc S (n := n) g = homologyMap h.right.F 1 := by
  rw [loc, ← Category.assoc, ← h.right_g, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

lemma rightF (i : ℤ) : PowerIso p (homologyMap h.right.F i) := by
  obtain rfl | hi := eq_or_ne i 1
  · rw [← left_loc]
    exact (h.leftF 1).comp (h.power.comp (.iso _))
  · have := (h.outside_trunc i hi).isIso (h.outside_sat i hi) (homologyMap h.right.F i)
    exact .iso _

lemma rightK : ∀ i, PowerIso p (homologyMap h.right.K i) :=
  h.right.power (by rw [right_C]; infer_instance) h.rightF

lemma kn_power : PowerIso p h.kn :=
  (PowerIso.iso _).comp (h.rightK 1)

local notation "Qc" => Functor.mapHomologicalComplex Q (ComplexShape.up ℤ)

omit h in
private lemma send_qi {X Y : CochainComplex B.RAb ℤ} {f : X ⟶ Y}
    (hf : ∀ i, IsIso ((Q).map (homologyMap f i))) : QuasiIso ((Qc).map f) := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap ..).mpr ?_⟩
  rw [← isIso_comp_right_iff _ (Y.mapHomologyIso Q i).hom, mapHomologyIso_hom_naturality]
  infer_instance

omit [Mono n] in
lemma qi_left : QuasiIso ((Qc).map S.left.K) := send_qi (fun i => (h.leftK i).rational)

lemma qi_right : QuasiIso ((Qc).map h.right.K) := send_qi (fun i => (h.rightK i).rational)

omit [Mono n] in
lemma qi_leftF : QuasiIso ((Qc).map S.left.F) :=
  send_qi fun i => (h.leftF i).rational

lemma qi_rightF : QuasiIso ((Qc).map h.right.F) :=
  send_qi fun i => (h.rightF i).rational

/-! ### Integral comparison -/

omit [Mono n] in
/-- The kernel would embed into H¹(K), yet be torsion. -/
lemma mono (tf : Mono (p • 𝟙 (S.K.homology 1))) : Mono g := by
  let pb := S.isPullback 0 1 rfl ((h.lowP _ (by decide)).epi _)
  let x := pb.lift 0 (kernel.ι g) (by rw [← h.fac, zero_comp, kernel.condition_assoc, zero_comp])
  have hz := h.power.ker.qzero
  have : Mono (Frac.ι (some p) (S.K.homology 1)) := Frac.mono_ι fun _ => tf
  have hx : x = 0 := by
    rw [← cancel_mono (Frac.ι (some p) _), ← Frac.ι_map, hz.eq_of_src ((Q).map x) 0,
      comp_zero, zero_comp]
  rw [(ExactPair.kernel g).mono_iff]
  have w : x ≫ _ = kernel.ι g := pb.lift_snd ..
  rw [← w, hx, zero_comp]

variable [Mono g]

lemma right_ses :
    IsSES (homologyMap h.right.F 1) ((Clip.isoH n).hom ≫ cokernel.π g) := by
  refine (IsSES.cokernel g).of_iso (asIso (homologyMap S.left.F 1)).symm (Clip.isoH n).symm
    (Iso.refl _) ?_ (by simp)
  rw [← cancel_mono (Clip.isoH n).hom, Category.assoc, right_g,
    Category.assoc, Iso.symm_hom, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  exact IsIso.inv_hom_id_assoc ..

def rightConeF :
    Cofib h.right.F ((single B.RAb _ 1).obj (cokernel g)) :=
  .top 1 h.right_ses fun i hi => by
    exact (h.outside_trunc i hi.ne).isIso (h.outside_sat i hi.ne) _

def rightCone : Cofib h.right.K ((single B.RAb _ 1).obj (cokernel g)) :=
  h.right.project (by rw [right_C]; infer_instance) h.rightConeF

instance : Mono h.kn := by
  have := h.rightCone.les.mono_f 1
    (exactAt_single_obj _ _ _ _ (by decide)).isZero_homology
  unfold kn
  infer_instance

end Span

end BSD.P4.Strict.Socket

end OAI.NumberTheory.BirchSwinnertonDyer
