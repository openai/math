module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Trip

/-!
# The regulator sequence on the absolute Thom cone
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open Character CategoryTheory Cord

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {r : ℕ} {T : Dia (Bfun R r)} {d : ℤ} (y : T.Intro (-d)) (p : Tip T)

local notation "X₀" => QP.spec a ha
local notation "B₀" => B' k a ha
local notation "XT₀" => Functor.obj (Functor.const (Bfun R r)) X₀
local notation "bt" => BT k a ha r
local notation "v₀" => lampView k a ha T

local notation "Y₀" => matBase k a ha d
local notation "F₀" => air k a ha y

abbrev glide (d : ℤ) : M (matBase k a ha d) (Dia.of X₀) :=
  ((Dia.of B₀).up d).m ≫ᵐ (deck k a ha).pick (Fin.last k)

lemma glide_pure (d : ℤ) : (glide k a ha d).Pure (d+2*k) (0+k) :=
  pure_comp (Dia.Hom.pure_m _) ((deck k a ha).pure_pick _)

lemma turn (d) : rudder k a ha d ≫ᵐ glide k a ha d = M.id _ := by
  rw [rudder,glide,assoc,after (drop_lift _ _),id_comp]
  exact (deck k a ha).pb.diag _

variable (hx : PathConnectedSpace ((QP.spec a ha).pt archQ))
variable (leX : (QP.spec a ha).BQ.LE 1)

/-! d = 2m-2, k = r-m. -/

include leX in
lemma glide_full {j} (hi : d+2*k ≤ j) {x} (h : (Y₀).BQ.Deg j x) :
    (glide k a ha d).pull ((rudder k a ha d).pull x) = x := by
  rw [glide,rudder,pull_comp,pull_comp,
    insertB,top_full _ leX (by omega) ((Dia.Hom.pure_m _).pull_deg h),
    ← pull_comp,lift_drop,pull_id]

include leX in
lemma base_ceiling : (Y₀).BQ.LE (d+2*k+1) := by
  intro j hj x h
  have z : (rudder k a ha d).pull x = 0 :=
    leX (by omega) ((rudder_pure k a ha).pull_deg h)
  rw [← glide_full k a ha leX (by omega) h,z,map_zero]

variable (eqn : d + 2*k + 1 = 2*r-1)

include hx leX eqn p in
lemma beam_zero : (beam k a ha y).BQ = 0 := by
  ext x
  induction x using DG.induction with
  | deg i x h =>
    by_cases hi : i < 2*r
    · rw [(torch_line k a ha p hx).ge hi h,map_zero,map_zero]
    · exact base_ceiling k a ha leX (by omega) ((beam k a ha y).BQ.deg h)
  | add _ _ h g => rw [map_add,map_add,h,g]

local notation "i₀" => (2*(r:ℤ)-1)
local notation "j₀" => (2*(r:ℤ))

abbrev lane (d : ℤ) (r : ℕ) :=
  (glide k a ha d).pullPiece 1 (2*r-1)

include eqn in
lemma lane_return (x) :
    (rudder k a ha d).pull (lane k a ha d r x).val = x.val := by
  rw [lane,(glide_pure k a ha d).pullPiece_apply _ _ (by omega),
    ← pull_comp,turn,pull_id]

include eqn leX in
lemma lane_bij : Function.Bijective (lane k a ha d r) := by
  constructor
  · intro x y e
    apply Subtype.ext
    rw [← lane_return k a ha eqn x,← lane_return k a ha eqn y,e]
  · intro x
    refine ⟨(rudder k a ha d).pullPiece i₀ 1 x,Subtype.ext ?_⟩
    rw [lane,(glide_pure ..).pullPiece_apply _ _ (by omega),
      (rudder_pure k a ha).pullPiece_apply _ _ (by omega),
      glide_full k a ha leX (by omega) x.2]

/-- Rooted extension map on H¹. -/
abbrev slot : (X₀).BQ.slice 1 →ₗ[ℚ] (F₀).BQ.slice j₀ :=
  (beamView k a ha y).π.BQPiece i₀ j₀ (by omega) ∘ₗ lane k a ha d r

/-- Read by putting the cup product in the projective base slot. -/
lemma slot_apply (eqn : d + 2*k + 1 = 2*r-1) (x) :
    (slot k a ha y x).val = (pinAir k a ha y).BQ
      ((B₀).bqCup ((proj k a ha).BQ x.val)
        ((oB k a ha).BQ (Space.slice (k+1) k).eval)) := by
  rw [slot,LinearMap.comp_apply,Dia.Hom.BQPiece_apply,lane,
    (glide_pure k a ha d).pullPiece_apply _ _ (by omega),glide,pull_comp,
    pull_m,deck_pull_pick,eval_paper,pinAir_eq,Dia.Hom.BQ_seq]
  rfl

private lemma readout (x : (F₀).BQ) (q : ℚ)
    (h : (beamView k a ha y).ι.BQ x = q • (torch k a ha p).eval) :
    (bow k a ha y p).BQ x = q • (q' k a ha r).BQ (Space.slice (r+(k+1)) r).eval := by
  rw [← pull_of,← eval_comp,← torch_vertex k a ha p]
  rw [bow_eq,← pull_m,Dia.Hom.m_post,Dia.Hom.m_post,pull_comp,pull_comp,
    pull_m (beamView k a ha y).ι,h,map_smul,map_smul]
  rw [← eval_comp,← eval_comp]

/-- Sequence for the total diagram. -/
theorem airfare (m : ℕ) (e : k+m=r) (ed : d = 2*m-2)
    (hx : PathConnectedSpace ((X₀).pt archQ))
    (leX : (X₀).BQ.LE 1) :
    ∃ pr : (F₀).BQ.slice j₀ →ₗ[ℚ] ℚ,
      ∃ h : (((Dia.of X₀).cordNQ 1).twist m).SeqQ (((F₀).cordNQ j₀).twist r)
        (unit meshQ) (slot k a ha y) pr,
      h.cls = ((capture a ha y p).wt m).spark 1 m ∧
      (∀ x : (F₀).BQ.slice j₀, (beamView k a ha y).ι.BQ x.val = pr x • (torch k a ha p).eval) ∧
      ∀ x q, pr x = q ↔ (bow k a ha y p).BQ x.val =
        q • (q' k a ha r).BQ (Space.slice (r+(k+1)) r).eval := by
  have e₀ : d + 2*k + 1 = i₀ := by omega
  have w := torch_pure k a ha p
  obtain ⟨pr,h,u,s⟩ := trip (i := i₀) (m := m) (by omega) (by omega) (by omega)
    (by rw [Int.even_iff]; omega)
    (beamView k a ha y) (beam_zero k a ha y p hx leX e₀) w
    (Bottom.line _ (by rw [w.evalPiece_val]; exact torch_line k a ha p hx))
    (rudder_pure k a ha) _ (lane_bij k a ha leX e₀) (lane_return k a ha e₀)
  rw [capture_beam k a ha y p m e] at u
  refine ⟨pr,h,u,s,fun x q => ?_⟩
  rw [readout k a ha y p _ (pr x) (s x)]
  rw [← sub_eq_zero, ← sub_eq_zero (a := pr x • _), ← sub_smul,smul_eq_zero,
    or_iff_left (q_crest_ne k a ha r hx)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
