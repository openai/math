module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LogTracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Wrap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Reedy

/-!
# Top Hodge classes represented by logarithmic forms

We use the smooth-log computes-F theorem. In matching form-degree
and Hodge step, it gives uniqueness *on the nose* for representatives,
independent of compactification. Thus functoriality too, even without
a chosen compactification.

Here "top" means F^n in cohomological degree n.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory
open scoped Common.Analytic

namespace QP

variable {R : Type} [CommRing R] {X Y : QP R} {n m : ℤ}

namespace Wrap

variable (r : R →+* ℂ) (K : (X.bc r).Wrap)

/-- Smooth-log subcomplex for a compactification over ℂ after base change. -/
@[instance_reducible]
def shell (p : ℤ) : (X.scene r).dR.Sub :=
  K.snc.directF (.id ℂ) p

instance (p) : (K.shell r p).Linear ℂ :=
  inferInstanceAs ((K.snc.directF (.id ℂ) p).Linear ℂ)

lemma shell_tracks (n) :
    (K.shell r n).Tracks ((X.MH r).F n) (X.scene r).per := by
  have h := K.snc.directF_tracks n
  rw [← Dia.rootMH_inside] at h
  exact h

lemma shell_le (n) :
    K.shell r n ≤ (X.scene r).dRF n :=
  K.snc.directF_le _ _

lemma shell_equal {a b : (X.scene r).dR}
    (ha : a ∈ K.shell r n) (hb : b ∈ K.shell r n)
    (da : (X.scene r).dR.Deg n a) (db : (X.scene r).dR.Deg n b)
    (ca : (X.scene r).dR.Cycle a) (cb : (X.scene r).dR.Cycle b)
    (e : (X.scene r).per ((X.scene r).dR.cl a ca) =
         (X.scene r).per ((X.scene r).dR.cl b cb)) :
    a = b :=
  (K.shell_tracks r n).equal_top
    ((K.shell_le r n).trans ((X.scene r).dRF_le_tail n)) ha hb da db ca cb e

lemma shell_one :
    1 ∈ K.shell r 0 :=
  K.snc.directF_one _ le_rfl

lemma shell_mul {a b} (ha : a ∈ K.shell r n) (hb : b ∈ K.shell r m) :
    a*b ∈ K.shell r (n+m) :=
  K.snc.directF_mul _ ha hb

variable {r K}

lemma shell_pull {L : (Y.bc r).Wrap} (f : X ⟶ Y) (he : K.Fits L (f.bc r)) {a}
    (ha : a ∈ L.shell r n) :
    (X.scene r).dRPull (Y.scene r).toStage (f.hol_pt r).smooth a ∈ K.shell r n :=
  SNC.directF_pull _ he.hom ha

lemma shell_mono {L : (X.bc r).Wrap} (le : K ≤ L) :
    K.shell r n ≤ L.shell r n := by
  intro a ha
  rw [← (X.scene r).dRPull_id a]
  exact shell_pull (𝟙 X) (K := L) le ha

lemma shell_indep {a} (ha : a ∈ K.shell r n)
    (da : (X.scene r).dR.Deg n a) (ca : (X.scene r).dR.Cycle a)
    (L : (X.bc r).Wrap) : a ∈ L.shell r n := by
  obtain ⟨b,c,hb,db,e⟩ := (L.shell_tracks r n).lift_deg
    ((K.shell_tracks r n).cl_mem ha ca)
    ((X.scene r).per.deg₀ (da.cl ca))
  obtain ⟨M,hk,hl⟩ := exists_ge_ge K L
  rw [M.shell_equal r (shell_mono hk ha) (shell_mono hl hb) da db ca c e.symm]
  exact hb

end Wrap

/-- A closed degree-`n` smooth form, logarithmic of top Hodge step in
any (equivalently some) good compactification. -/
structure HighLog (X : QP R) (r : R →+* ℂ) (n : ℤ) (a : (X.scene r).dR) : Prop where
  deg : (X.scene r).dR.Deg n a
  cycle : (X.scene r).dR.Cycle a
  mem (K : (X.bc r).Wrap) : a ∈ K.shell r n

variable {r : R →+* ℂ} {a b : (X.scene r).dR}

namespace HighLog

lemma of_wrap (K : (X.bc r).Wrap)
    (da : (X.scene r).dR.Deg n a) (ca : (X.scene r).dR.Cycle a)
    (ha : a ∈ K.shell r n) : X.HighLog r n a :=
  ⟨da, ca, Wrap.shell_indep ha da ca⟩

lemma zero (X : QP R) (r : R →+* ℂ) (n : ℤ) : X.HighLog r n 0 :=
  ⟨DG.deg_zero .., DG.cycle_zero .., fun _ ↦ DG.Sub.zero_mem _⟩

lemma add (ha : X.HighLog r n a) (hb : X.HighLog r n b) : X.HighLog r n (a+b) :=
  ⟨ha.deg.add hb.deg, ha.cycle.add hb.cycle, fun _ ↦ DG.Sub.add_mem _ (ha.mem _) (hb.mem _)⟩

lemma smul (ha : X.HighLog r n a) (c : ℂ) : X.HighLog r n (c • a) :=
  ⟨ha.deg.smul c, ha.cycle.smul c, fun _ ↦ DG.Sub.smul_mem _ _ (ha.mem _)⟩

lemma one (X : QP R) (r : R →+* ℂ) : X.HighLog r 0 1 :=
  ⟨(X.scene r).dR_deg_one, (X.scene r).dR_cycle_one, fun K ↦ K.shell_one r⟩

lemma mul (ha : X.HighLog r n a) (hb : X.HighLog r m b) :
    X.HighLog r (n+m) (a*b) :=
  ⟨(X.scene r).dR_deg_mul ha.deg hb.deg, (X.scene r).dRCup.cycle ha.cycle hb.cycle,
    fun K ↦ K.shell_mul r (ha.mem K) (hb.mem K)⟩

lemma pull (ha : X.HighLog r n a) (f : Y ⟶ X) :
    Y.HighLog r n ((Y.scene r).dRPull (X.scene r).toStage (f.hol_pt r).smooth a) := by
  obtain ⟨L⟩ : Nonempty (X.bc r).Wrap := inferInstance
  obtain ⟨K,h⟩ := (L.eventually_fits (f.bc r)).exists
  exact of_wrap K (DG.Hom.deg₀ _ ha.deg) (DG.Hom.cycle _ ha.cycle)
    (Wrap.shell_pull f h (ha.mem _))

lemma high (ha : X.HighLog r n a) : a ∈ (X.scene r).dRF n := by
  obtain ⟨K⟩ : Nonempty (X.bc r).Wrap := inferInstance
  exact K.shell_le r _ (ha.mem K)

lemma holo (ha : X.HighLog r n a) (x) : (X.scene r).Holo a.val x :=
  (X.scene r).holo_of_dRF ha.high ha.deg ha.cycle x

lemma unique (ha : X.HighLog r n a) (hb : X.HighLog r n b)
    (e : (X.scene r).per ((X.scene r).dR.cl a ha.cycle) =
        (X.scene r).per ((X.scene r).dR.cl b hb.cycle)) : a = b := by
  obtain ⟨K⟩ : Nonempty (X.bc r).Wrap := inferInstance
  exact K.shell_equal r (ha.mem K) (hb.mem K) ha.deg hb.deg _ _ e

lemma lift {x} (hx : x ∈ (X.MH r).F n)
    (dx : (Sing.Betti (X.pt r) ℂ).Deg n x) :
    ∃ a, ∃ ha : X.HighLog r n a, (X.scene r).per ((X.scene r).dR.cl a ha.cycle) = x := by
  obtain ⟨K⟩ : Nonempty (X.bc r).Wrap := inferInstance
  obtain ⟨a,c,h,d,e⟩ := (K.shell_tracks r n).lift_deg hx dx
  exact ⟨a,of_wrap K d c h,e⟩

end HighLog
end QP

namespace Dia

open SNC

variable {k : Type} [Field k] [CharZero k] (r : k →+* ℂ)

private def Lands (D : Dia StageCat)
    (s : ∀ i, (Glob.obj (D.X i)).Sub)
    (t : ((D.map StageCat.space).B ℂ).Sub) : Prop :=
  ∀ a (ha : (D.eval Glob).Cycle a), (∀ i, (D.get Glob) a i ∈ s i) →
    D.globPer ((D.eval _).cl a ha) ∈ t

private lemma lands₀ (L : Dia (SNC ℂ)) (n) :
    Lands (L.map (wind (.id ℂ))) (fun i ↦ (L.X i).directF (.id ℂ) n)
      (L.compactMH.F n) := by
  intro a ha h
  exact (L.logF_tracks n).cl_mem (Theory.Sub.mem_eval.mpr h) ha

omit [CharZero k] in
private lemma lands (C : Dia (SNC k)) (n) :
    Lands (C.inside.map (QP.toScene r ⋙ SceneCat.forget))
      (fun i ↦ QP.Wrap.shell (X := (C.X i).U) r ((C.X i).bc r).wrap n)
      ((C.inside.MH r).F n) := by
  rw [MH_inside]
  exact lands₀ (C.cbc r) n

/-- If every vertex form is closed of degree n and logarithmic in the
top Hodge step, then a diagram cycle gives a class of Hodge step n. -/
theorem mh_mem_of_highLog (D : Dia (QP k)) (n)
    {a} (ha : (D.eval (Glob.pre (QP.toScene r ⋙ SceneCat.forget))).Cycle a)
    (h : ∀ i, (D.X i).HighLog r n ((D.get _) a i)) :
    (D.map (QP.toScene r ⋙ SceneCat.forget)).globPer ((D.eval _).cl a ha) ∈
      (D.MH r).F n := by
  induction D using inside_induction with
  | _ C =>
    exact lands r C n a ha (fun i ↦ (h i).mem _)

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
