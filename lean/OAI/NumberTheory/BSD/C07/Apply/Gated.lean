module

public import OAI.NumberTheory.BSD.C07.Apply.Marker
public import OAI.NumberTheory.BSD.C07.Separator.Spec
public import OAI.NumberTheory.BSD.C07.Payload.Kit
public import OAI.NumberTheory.BSD.C07.Payload.Moment

/-!
# Coset gates

Produce RF gates from coset separation, and show the turned markers
maintain kit validity. Also: angular weight identity for calibration.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C07.Apply

open ShaFiniteness Stage Obj Set MeasureTheory
open RankCircuits.EC (Geo)
open Spin
open scoped Quaternion

variable (H : PhaseGroup)

@[expose] public def angle (z : Z ⊤) : UQuat := H.factor z.g

@[expose] public def event (A : Gate) : Set (Z ⊤) := angle H ⁻¹' A.val

public lemma measurable_angle : Measurable (angle H) :=
  H.measurable_factor.comp Z.continuous_g.measurable

public lemma event_meas (A : Gate) : MeasurableSet (event H A) :=
  measurable_angle H A.property

public lemma event_full : event H .full = univ := rfl

variable {H} {S T U : ArithSys} {E : Geo} {κ : Type} [Finite κ]

section

variable [RFClosed] {V : Visit S T U} {m : κ → Motion V.g}
variable {D : Kit S E ⊤ κ} {D' : Kit T E ⊤ κ} {K : ℝ}

@[expose] public def Coset (D : Kit S E ⊤ κ) (H : PhaseGroup) (g : Gates D.pkt) : Prop :=
  ∀ b A B w, (rfG _ (.slot B w)).map (g b A) = ((D.mask A).label B w).proj (event H b)

public theorem exists_coset [Masks.CosetAPI]
    {R : Rot (S.goodEnv E) ⊤}
    (cand : ∀ A, (D.mask A).Candidate R)
    (mem : ∀ p e, (R.h p e : UQuat) ∈ H) :
    ∃ g, Coset D H g := by
  choose f hf using fun (b : Gate) A => (cand A).gate (D.pkt.full A) H mem b.property
  refine ⟨fun b A => ofRFHom _ _ (f b A),fun b A B w => ?_⟩
  rw [rfG_map, rf_ofRFHom]
  exact hf ..

variable {g : Gates D.pkt}

public theorem Coset.gated (hg : Coset D H g) (h : D.Valid K) :
    Gated D.act g := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b A
    apply (rfG _ (.slot default 0)).injective_map
    rw [AddFun.map_comp, hg]
    exact (Label.proj_inter _ (event_meas H b)).symm.trans (by rw [inter_self])
  · intro b c A
    apply (rfG _ (.slot default 0)).injective_map
    rw [AddFun.map_comp, AddFun.map_comp, hg, hg]
    exact (((D.mask A).label default 0).cell_comm ..).commute
  · intro b i a A C
    apply (rfG _ (.slot default 0)).injective_map
    rw [AddFun.map_comp, AddFun.map_comp, hg, hg]
    exact ((h.mask_act i a A C default 0).square _).symm
  · intro b p A C
    apply (rfG _ (.slot default 0)).injective_map
    rw [AddFun.map_comp, AddFun.map_comp, hg, hg]
    exact ((h.mask_wall p A C default 0).square _).symm
  · intro b A B w v g' d
    change ((rfG _ (.slot B w)).map (g b A)).Stable _
    rw [hg]
    exact Label.preserves_iff_proj.mp (h.mask_pkt A B w v g' d) _ (event_meas ..)

public theorem Turns.valid_kit [GeoMarkAlg] {l : Link V D.pkt D'.pkt}
    (hg : Coset D H g) (h : D.Valid K) (h' : D'.Valid K)
    {N} (t : Turns m l D.act g N)
    (rel : ∀ A B w s, MeasurableSet s →
      ((l.d A).slot B w).fiber.relHom ((l.d A).slot B w).fiber
        (((D.mask A).label B w).proj s) (((D'.mask A).label B w).proj s)) :
    ({ D' with act := N } : Kit T E ⊤ κ).Valid K :=
  { h' with
    act := t.valid
    mask_act i a A C B w := Label.intertwines_iff_proj.mpr (by
      intro s hs
      have hp : Respects D.act (.slot B w) (fun A => ((D.mask A).label B w).proj s) :=
        fun _ _ _ _ => ((h.mask_act _ _ _ _ B w).square s).symm
      symm
      refine t.respects h'.pkt.toBase hp ?_ (fun A => rel A B w s hs) i a A C
      intro b A
      rw [hg]
      exact (((D.mask A).label B w).cell_comm ..).commute) }

end

/-! ## Calibration integrals -/

variable (H)
variable (T : Portrait κ) (L : LayerLaw ⊤) (s : Set (Z ⊤))

@[expose] public def measure : Measure (Z ⊤) := (L.coneMoment T.B T.l T.e).restrict s

@[expose] public def integrand (z : Z ⊤) : ℍ := T.factor • z.mark

omit [Finite κ]
public theorem integrable : Integrable (integrand T) (measure T L s) :=
  (L.integrable_scale T.B T.l T.e measurable_subtype_coe).restrict.smul T.factor

public theorem left (A : Gate) :
    ∫ z in angle H ⁻¹' A.val, integrand T z ∂measure T L s =
      T.factor • ∫ z in event H A ∩ s, Z.scale (fun g => g) z ∂L.coneMoment T.B T.l T.e := by
  change ∫ z in event H A, T.factor • z.mark ∂_ = _
  rw [measure, Measure.restrict_restrict (event_meas ..), integral_smul]
  rfl

public theorem right :
    ∫ z, (angle H z : ℍ) * integrand T z ∂measure T L s =
      T.factor • ∫ z in s, Z.scale (fun g => H.demote g) z ∂L.coneMoment T.B T.l T.e := by
  rw [measure, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (angle H z : ℍ) * (T.factor • (z.rho • ((z.g : UQuat) : ℍ))) =
    T.factor • (z.rho • (((H.factor z.g * z.g : UQuat) : ℍ)))
  rw [mul_smul_comm, mul_smul_comm]
  rfl

end OAI.NumberTheory.BSD.C07.Apply
