module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormExistsImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.LogNormCompat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

variable {K S T : Type} [Field K] [CommRing S] [CommRing T] {p : K →+* S} {q : K →+* T}

lemma LineBundle.Total.exists_smul {X : Sch K} {L : LineBundle X} {u v : L.Total p}
    (h : u.point = v.point) : ∃ a : Sˣ, a • u = v := by
  obtain ⟨x,u⟩ := u; obtain ⟨y,v⟩ := v
  change x = y at h; subst y
  exact ⟨_,congrArg (TotalRaw.mk x) (v.ratio_smul u)⟩

namespace Biext

open LineBundle

variable {A B : GS K} (P : Biext A B) (f : A ⟶ B)

def onDiag (u : (P.diagonal f).Total p) : (P.obj p).E :=
  P.frame.symm ⟨(u.point,f.app _ u.point),u.frame⟩

lemma smul_onDiag (u : (P.diagonal f).Total p) (a : Sˣ) :
    P.onDiag f (a • u) = a • P.onDiag f u := by
  apply P.frame.injective
  rw [onDiag,frame_smul,onDiag,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

lemma fst_onDiag (u : (P.diagonal f).Total p) :
    (P.obj p).fst (P.onDiag f u) = u.point :=
  P.fst_frame_symm _

lemma snd_onDiag (u : (P.diagonal f).Total p) :
    (P.obj p).snd (P.onDiag f u) = f.app _ u.point :=
  P.snd_frame_symm _

lemma map_onDiag (i : S →+* T) (e : i.comp p = q) (u : (P.diagonal f).Total p) :
    P.map i e (P.onDiag f u) = P.onDiag f ((P.diagonal f).mapTotal i e u) := by
  apply P.frame.injective
  rw [frame_map,onDiag,onDiag,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  let z : P.line.Total p := ⟨(u.point,f.app _ u.point),u.frame⟩
  exact (z.mapTo_eq i e (y := (A.map i e u.point,f.app q (A.map i e u.point)))
    (by apply Prod.ext; rfl; exact (f.naturality i e u.point).symm)).symm

variable {J : Type} [Fintype J] {m : ℕ} {F : Type} [NormedField F] {g : K →+* F}

def discrepancy (s : J → ((P.diagonal f)^m).Section) (u : (P.diagonal f).Total g) : ℝ :=
  (u.pow m).fs s - m * P.logNorm g (P.onDiag f u)

variable [A.IsAV] [B.IsAV] {s : J → ((P.diagonal f)^m).Section}

lemma discrepancy_smul (h : Generated s) (u : (P.diagonal f).Total g) (a : Fˣ) :
    P.discrepancy f s (a • u) = P.discrepancy f s u := by
  rw [discrepancy,Total.smul_pow,h.fs_smul,smul_onDiag,logNorm_smul,
      Units.val_pow_eq_pow_val,norm_pow,Real.log_pow, discrepancy]
  ring

lemma discrepancy_tame (h : Generated s) (M : Album K)
    (u : ∀ i, (P.diagonal f).Total (M.embed i)) :
    M.Tame (fun i => P.discrepancy f s (u i)) := by
  obtain ⟨x,hx⟩ := A.lift_album M (fun i => (u i).point)
  let z : (P.diagonal f).Total M.base := ⟨x,(M.frame _).some⟩
  refine ((h.tame_fs M (z.pow m)).sub ((P.logNorm_tame M (P.onDiag f z)).mul m)).congr fun i => ?_
  obtain ⟨a,e⟩ := Total.exists_smul (u := (P.diagonal f).mapTotal (M.ev i) (M.comm i) z)
    (v := u i) (hx i)
  rw [Total.map_pow,map_onDiag,← e,discrepancy_smul _ _ h]
  rfl

lemma discrepancy_bound (h : Generated s) (M : Album K) :
    ∃ c : M.V →₀ ℝ, ∀ (i : M.I) (u : (P.diagonal f).Total (M.embed i)),
      |P.discrepancy f s u| ≤ c (M.v i) :=
  by
    let I := (i : M.I) × (P.diagonal f).Total (M.embed i)
    obtain ⟨c,hc⟩ := P.discrepancy_tame f h (M.reindex (fun z : I => z.1)) (fun z => z.2)
    exact ⟨c,fun i u => hc ⟨i,u⟩⟩

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
