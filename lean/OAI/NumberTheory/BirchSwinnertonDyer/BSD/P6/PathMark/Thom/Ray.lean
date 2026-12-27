module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom.Lantern

/-!
# Integrating the Euler polynomial
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
open Common Plate M

open Character CategoryTheory

variable (k : ℕ) {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {r : ℕ} {T : Dia (Bfun R r)} {d : ℤ} (y : T.Intro (-d)) (p : Tip T)

local notation "X₀" => QP.spec a ha
local notation "B₀" => B' k a ha
local notation "XT₀" => Functor.obj (Functor.const (Bfun R r)) X₀
local notation "bt" => BT k a ha r
local notation "v₀" => lampView k a ha T

local notation "yB" => Dia.Hom.m (y.atObj B₀)
local notation "ℓ" => VRep.Rank.c (rank_L k a ha r) T
local notation "W₀" => VRep.matrix_rank a ha r

abbrev insertB := (deck k a ha).β (Fin.last k)

lemma pure_insertB : (insertB k a ha).Pure (-(2*(k:ℤ))) (-k) :=
  Balcony.pure_β ..

abbrev capture : M (Dia.of X₀) point :=
  (y.atObj X₀).m ≫ᵐ (W₀).cAsk T ≫ᵐ p.coda.outro XT₀

lemma yL : (yB).Sync (deck k a ha).h ℓ := by
  have over : ((Dia.Land.self B₀).post (oB k a ha)).Over
      (T.land (oBT k a ha r)) (y.atObj B₀) := by
    intro j
    rcases j with ⟨⟩
    rw [y.atObj_mat]
    exact (y.word_deg).map (fun _ _ => rfl)
  change yB ≫ᵐ ℓ = (rank_L' k a ha).c ≫ᵐ yB
  rw [(rank_L k a ha r).c_generated T (oBT k a ha r) (.refl _),
    over.act_par (Space.pure_hyper _).kDeg.par_k, Dia.Land.post_act, act_self,
    (rank_L' k a ha).c_generated (oB k a ha) (.refl _)]

local notation "P" => T.mStep (projBT k a ha r)
local notation "vB" => VRep.Rank.cAsk (rank_V k a ha r) T

lemma yP : yB ≫ᵐ P = (deck k a ha).π ≫ᵐ (y.atObj X₀).m := by
  have e := congrArg Dia.Hom.m (y.atObj_natural (proj k a ha))
  rwa [Dia.Hom.m_post,Dia.Hom.m_pre] at e

lemma via_X : (P).Sync vB ((W₀).cAsk T) :=
  (W₀).cAsk_pull (projBT k a ha r) T

lemma capture_all :
    insertB k a ha ≫ᵐ yB ≫ᵐ (ℓ).helix ≫ᵐ vB ≫ᵐ p.coda.outro bt = capture a ha y p := by
  rw [← p.coda.step_outro (projBT k a ha r), (via_X k a ha (T := T)).flip.after,
      ((yL k a ha y).helix (deck k a ha).nil ((rank_L k a ha r).pure_c T).nilpotent₂).after,
      after₂ (yP k a ha y), ← assoc (deck k a ha).h.helix, after (deck_total k a ha), id_comp]

lemma capture_light (m : ℕ) (e : k+m=r) :
    insertB k a ha ≫ᵐ yB ≫ᵐ T.mStep (secT k a ha r) ≫ᵐ (v₀).ι.m ≫ᵐ torch k a ha p
    = (capture a ha y p).wt m := by
  rw [torch,after (attach_horiz k a ha T).2,after (seat_label k a ha T),
    ← capture_all k a ha y p,
    (pure_insertB k a ha).weight.wt_comp,
    (y.atObj B₀).pure_m.weight.wt_comp₀,
    ← assoc (ℓ).helix,(p.coda.pure_outro bt).weight.wt_pre₀,
    show (m:ℤ) - -(k:ℤ) = r by omega]

abbrev matBase (d : ℤ) := (Dia.of B₀).raise d
abbrev beam : matBase k a ha d ⟶ᵈ lamp k a ha T :=
  (arrow k a ha (y.tag (VI.gl R r))).restrict a ha

abbrev beamView : Dia.ConeView (beam k a ha y) (air k a ha y) :=
  (arrow k a ha (y.tag (VI.gl R r))).view.map (QP.restrictFunctor a ha)

lemma beam_eq :
    beam k a ha y =
      ((((Dia.of B₀).up d).seq (y.atObj B₀)).rez 0 (by simp) ≫ᵈ T.nat (secT k a ha r))
        ≫ᵈ (v₀).ι := rfl

lemma pinAir_eq :
    pinAir k a ha y = (beamView k a ha y).π.seq ((Dia.of B₀).up d) := rfl

lemma bow_eq :
    bow k a ha y p = p.into.map (QT k a ha r) ≫ᵈ (v₀).ι ≫ᵈ (beamView k a ha y).ι := rfl

abbrev rudder (d : ℤ) : M (Dia.of X₀) (matBase k a ha d) :=
  insertB k a ha ≫ᵐ ((Dia.of B₀).down d).m

lemma rudder_pure : (rudder k a ha d).Pure (-(2*(k:ℤ)) + -d) (-k + (0:ℤ)) :=
  pure_comp (pure_insertB k a ha) (Dia.Hom.pure_m _)

lemma drop_lift (A : Obj) (d) :
    (A.down d).m ≫ᵐ (A.up d).m = M.id _ := by
  have h := congrArg Dia.Hom.m (A.down_up d)
  rwa [Dia.Hom.m_rez, Dia.Hom.m_seq,Dia.Hom.m_id] at h

lemma lift_drop (A : Obj) (d) :
    (A.up d).m ≫ᵐ (A.down d).m = M.id _ := by
  have h := congrArg Dia.Hom.m (A.up_down d)
  rwa [Dia.Hom.m_rez, Dia.Hom.m_seq,Dia.Hom.m_id] at h

lemma capture_beam (m : ℕ) (e : k+m=r) :
    rudder k a ha d ≫ᵐ (beam k a ha y).m ≫ᵐ torch k a ha p
    = (capture a ha y p).wt m := by
  rw [rudder,beam_eq,Dia.Hom.m_post,Dia.Hom.m_post,Dia.Hom.m_rez,Dia.Hom.m_seq]
  simp only [M.assoc]
  rw [after (drop_lift _ _),id_comp]
  exact capture_light k a ha y p m e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Thom
