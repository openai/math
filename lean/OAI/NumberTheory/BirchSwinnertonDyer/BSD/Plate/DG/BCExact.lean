module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.SES

/-!
# Base change comparison for exact triangles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace DG
open Function

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T}
  {A B C D A' B' C' : DG} {i j k : ℤ}

theorem Hom.Semilinear.tw [Module R A] [Module S B] {u : A.Hom B i}
    (hu : u.Semilinear σ) (j) : (tw j u).Semilinear σ := by
  unfold Plate.tw
  split
  · exact hu
  · exact hu.neg

variable [Module R A] [Module R B] [Module R C] [Module S A'] [Module S B'] [Module S C']

namespace LES

variable {f : A.Hom B i} {g : B.Hom C j} {h : C.Hom A k}
  {f' : A'.Hom B' i} {g' : B'.Hom C' j} {h' : C'.Hom A' k}
  (s : LES f g h) (s' : LES f' g' h') (hσ : σ.Flat)
  (hf : f.Linear R) (hg : g.Linear R) (hh : h.Linear R)
  (hf' : f'.Linear S) (hg' : g'.Linear S) (hh' : h'.Linear S)
  {l : ℤ} (u : A.Hom A' l) (v : B.Hom B' l) (w : C.Hom C' l)
  (ef : ∀ x, f' (u x) = v (f x))
  (eg : ∀ x, g' (v x) = w (g x))
  (eh : ∀ x, h' (w x) = u (h x))
include s s' hσ hf hg hh hf' hg' hh' ef eg eh

theorem bc_middle (hu : u.BC σ) (hv : v.Semilinear σ) (hw : w.BC σ) : v.BC σ :=
  IsBC.five hσ hh.map hf.map hg.map hh.map hh'.map hf'.map hg'.map hh'.map
    s.left s.middle s.right s'.left s'.middle s'.right
    hw hu hv.sl hw hu eh ef eg eh

theorem bc_left (hu : u.Semilinear σ) (hv : v.BC σ) (hw : w.BC σ) : u.BC σ :=
  s.rotate.rotate.bc_middle s'.rotate.rotate hσ hh hf hg hh' hf' hg'
    w u v eh ef eg hw hu hv

theorem bc_right (hu : u.BC σ) (hv : v.BC σ) (hw : w.Semilinear σ) : w.BC σ :=
  s.rotate.bc_middle s'.rotate hσ hg hh hf hg' hh' hf'
    v w u eg eh ef hv hw hu

end LES

variable {f : A.Hom B} {g : B.Hom C} {f' : A'.Hom B'} {g' : B'.Hom C'}

namespace SES

variable (s : SES f g) (s' : SES f' g')
    (hf : f.Linear R) (hg : g.Linear R) (hf' : f'.Linear S) (hg' : g'.Linear S)
    (u : A.Hom A' i) (v : B.Hom B' i) (w : C.Hom C' i)
    (ef : ∀ x, f' (u x) = v (f x)) (eg : ∀ x, g' (v x) = w (g x))
include s s' hf hg hf' hg' ef eg

theorem bc_left (hσ : σ.Flat) (hv : v.BC σ) (hw : w.BC σ) : u.BC σ :=
  IsBC.left_exact hf.map hg.map hf'.map hg'.map s.exact s'.exact ef eg
    hσ s.injective s'.injective hv hw

theorem bc_middle (hu : u.BC σ) (hv : v.Semilinear σ) (hw : w.BC σ) : v.BC σ :=
  IsBC.middle_exact hf.map hg.map hf'.map hg'.map s.exact s'.exact
    s.surjective s'.injective hu hv.sl hw ef eg

theorem bc_right (hu : u.BC σ) (hv : v.BC σ) : w.BC σ :=
  IsBC.right_exact hf.map hg.map hf'.map hg'.map s.exact s'.exact ef eg
    s.surjective s'.surjective hu hv

end SES

section Tri

variable [A.Linear R] [B.Linear R] [C.Linear R] [A'.Linear S] [B'.Linear S] [C'.Linear S]
    (s : Triangle f g) (s' : Triangle f' g') (hσ : σ.Flat)
    (hf : f.Linear R) (hg : g.Linear R) (hf' : f'.Linear S) (hg' : g'.Linear S)
    (u : A.Hom A' i) (v : B.Hom B' i) (w : C.Hom C' i)
    (ef : ∀ x, f' (u x) = v (f x)) (eg : ∀ x, g' (v x) = w (g x))
include s s' hσ hf hg hf' hg' ef eg

theorem Triangle.qbc_left (hu : u.Semilinear σ) (hv : v.QBC σ) (hw : w.QBC σ) :
    u.QBC σ :=
  ⟨hu,s.les.bc_left (s'.les.tw_right i) hσ hf.H hg.H (s.δ_linear hf hg)
    hf'.H hg'.H ((s'.δ_linear hf' hg').tw i)
    u.H v.H w.H (Hom.H_comm ef) (Hom.H_comm eg)
    (s.naturality' s' u v w ef eg) hu.H hv.bc hw.bc⟩

theorem Triangle.qbc_middle (hu : u.QBC σ) (hv : v.Semilinear σ) (hw : w.QBC σ) :
    v.QBC σ :=
  ⟨hv,s.les.bc_middle (s'.les.tw_right i) hσ hf.H hg.H (s.δ_linear hf hg)
    hf'.H hg'.H ((s'.δ_linear hf' hg').tw i)
    u.H v.H w.H (Hom.H_comm ef) (Hom.H_comm eg)
    (s.naturality' s' u v w ef eg) hu.bc hv.H hw.bc⟩

theorem Triangle.qbc_right (hu : u.QBC σ) (hv : v.QBC σ) (hw : w.Semilinear σ) :
    w.QBC σ :=
  ⟨hw,s.les.bc_right (s'.les.tw_right i) hσ hf.H hg.H (s.δ_linear hf hg)
    hf'.H hg'.H ((s'.δ_linear hf' hg').tw i)
    u.H v.H w.H (Hom.H_comm ef) (Hom.H_comm eg)
    (s.naturality' s' u v w ef eg) hu.bc hv.bc hw.H⟩

end Tri

namespace Hom

variable {u : A.Hom A' i} {v : B.Hom B' i} (ef : ∀ x, f' (u x) = v (f x))

theorem BC.prodMap (hu : u.BC σ) (hv : v.BC σ) : (u.prodMap v).BC σ :=
  hu.prod hv

theorem BC.fiberMap (hu : u.BC σ) (hv : v.BC σ) : (f.fiberMap f' u v ef).BC σ := by
  refine IsBC.congr (hu.prod (hv.tw i)) ?_
  intro x
  rw [fiberMap_apply, tw_apply]

theorem BC.coneMap (hu : u.BC σ) (hv : v.BC σ) : (f.coneMap f' u v ef).BC σ := by
  refine IsBC.congr ((hu.tw i).prod hv) ?_
  intro x
  rw [coneMap_apply, tw_apply]

variable [A.Linear R] [B.Linear R] [A'.Linear S] [B'.Linear S]

theorem QBC.prodMap (hu : u.QBC σ) (hv : v.QBC σ) : (u.prodMap v).QBC σ := by
  refine ⟨hu.semilinear.prodMap hv.semilinear, (hu.bc.prodMap hv.bc).transport
    (prodH_linear A B R).sl (prodH_linear A' B' S).sl (bijective_prodH ..) (bijective_prodH ..) ?_⟩
  intro x
  apply (bijective_HProd A' B').1
  rw [HProd_H_prodMap,HProd_prodH,HProd_prodH]
  rfl

theorem QBC.fiberMap (hu : u.QBC σ) (hv : v.QBC σ) (hσ : σ.Flat)
    (hf : f.Linear R) (hf' : f'.Linear S) :
    letI := hf.fiber
    letI := hf'.fiber
    (f.fiberMap f' u v ef).QBC σ := by
  let := hf.fiber
  let := hf'.fiber
  have hl := f.fiberMap_semilinear f' hu.semilinear hv.semilinear ef
  refine ⟨hl,f.fiber_les.bc_left (f'.fiber_les.tw_right i) hσ
    (f.fiberFst_linear R).H hf.H (f.fiberIn_linear R).H
    (f'.fiberFst_linear S).H hf'.H ((f'.fiberIn_linear S).H.tw i)
    _ u.H v.H (H_comm (fun _ => rfl)) (H_comm ef) ?_ hl.H hu.bc hv.bc⟩
  rw [← H_tw]
  apply H_comm
  intro
  ext <;> simp

theorem QBC.coneMap (hu : u.QBC σ) (hv : v.QBC σ) (hσ : σ.Flat)
    (hf : f.Linear R) (hf' : f'.Linear S) :
    letI := hf.cone
    letI := hf'.cone
    (f.coneMap f' u v ef).QBC σ := by
  let := hf.cone
  let := hf'.cone
  have hl := f.coneMap_semilinear f' hu.semilinear hv.semilinear ef
  refine ⟨hl,f.cone_les.bc_right (f'.cone_les.tw_right i) hσ
    hf.H (f.coneIn_linear R).H (f.coneFst_linear R).H
    hf'.H (f'.coneIn_linear S).H ((f'.coneFst_linear S).H.tw i)
    u.H v.H _ (H_comm ef) (H_comm (by simp)) ?_ hu.bc hv.bc hl.H⟩
  rw [← H_tw]
  apply H_comm
  simp

end Hom

namespace Triangle

variable [A.Linear R] [B.Linear R] [C.Linear R] [A'.Linear S] [B'.Linear S] [C'.Linear S]
    (hf : f.Linear R) (hg : g.Linear R) (hf' : f'.Linear S) (hg' : g'.Linear S)
    {u : A.Hom A' i} {v : B.Hom B' i} {w : C.Hom C' i}
    (hu : u.QBC σ) (hv : v.QBC σ) (hw : w.QBC σ)
    (ef : ∀ x, f' (u x) = v (f x)) (eg : ∀ x, g' (v x) = w (g x))
include hf hg hf' hg' hu hv hw ef eg

theorem transfer (s : Triangle f g) (hσ : σ.Flat) (e' : ∀ x, g' (f' x) = 0) :
    Triangle f' g' := by
  let := hg.fiber
  let := hg'.fiber
  exact (iff_lift e').mpr (hu.transfer_qi (hv.fiberMap eg hw hσ hg hg')
    (g.fiberLift_semilinear hf s.zero) (g'.fiberLift_semilinear hf' e')
    (by simp [ef]) s.liftQI)

theorem transfer_iff (hσ : σ.FaithfullyFlat)
    (e : ∀ x, g (f x) = 0) (e' : ∀ x, g' (f' x) = 0) :
    Triangle f' g' ↔ Triangle f g := by
  let := hg.fiber
  let := hg'.fiber
  rw [iff_lift e',iff_lift e]
  exact hu.qi_iff (hv.fiberMap eg hw hσ.flat hg hg')
    (g.fiberLift_semilinear hf e) (g'.fiberLift_semilinear hf' e')
    (by simp [ef]) hσ

end Triangle

namespace Hom

section Raise

variable {u : A.Hom A' i}

theorem BC.raise (hu : u.BC σ) (j) : (u.raise j).BC σ := by
  rw [raise_eq]
  exact BC.tw (show (u.raiseUnsigned j).BC σ from hu) _

variable [A.Linear R] [A'.Linear S]

theorem QBC.raise (hu : u.QBC σ) (j) : (u.raise j).QBC σ := by
  rw [raise_eq]
  exact (hu.transport (show (u.raiseUnsigned j).Semilinear σ from hu.semilinear)
    (A.raiser_linear R j) (A'.raiser_linear S j) (qi_raiser _ _) (qi_raiser _ _)
    (fun _ => rfl)).tw _

theorem QBC.fromRaise (hu : u.QBC σ) : u.fromRaise.QBC σ :=
  (hu.compose ((qi_lower A i).qbc (A.lower_linear R i))).congr (fun _ => rfl)

theorem QBC.toRaise (hu : u.QBC σ) : u.toRaise.QBC σ :=
  (((qi_raiser A' (-i)).qbc (A'.raiser_linear S _)).compose hu).congr (fun _ => rfl)

end Raise

variable {u : A.Hom A' i} {s s₀ : A.Sub} {t t₀ : A'.Sub}
  [s.Linear R] [s₀.Linear R] [t.Linear S] [t₀.Linear S]
  {h : ∀ x ∈ s, u x ∈ t} {h₀ : ∀ x ∈ s₀, u x ∈ t₀}

theorem BC.restrict_iff (hu : u.BC σ) (hσ : σ.Flat) :
    (u.restrict s t h).BC σ ↔ Submodule.span S (u '' s) = t.toSubmodule S :=
  hu.submodule_iff hσ (s := s.toSubmodule R) (t := t.toSubmodule S)
    (g := u.restrict s t h) (fun _ => rfl)

theorem BC.mapQ (hu : u.BC σ) (hs : (u.restrict s t h).BC σ) :
    (u.mapQ s t h).BC σ :=
  s.ses.bc_right t.ses (s.ι_linear R) (s.mkQ_linear R) (t.ι_linear S) (t.mkQ_linear S)
    (u.restrict s t h) u (u.mapQ s t h)
    (fun _ => rfl) (fun _ => (u.mapQ_mkQ ..).symm) hs hu

theorem BC.layer (hs : (u.restrict s t h).BC σ)
    (hs₀ : (u.restrict s₀ t₀ h₀).BC σ) (us : s₀ ≤ s) (ut : t₀ ≤ t) :
    (u.layer s s₀ t t₀ h (fun x _ => h₀ x)).BC σ :=
  (Sub.ses_inclusion us).bc_right (Sub.ses_inclusion ut)
    (Sub.inclusion_linear R us) (s.π_linear s₀ R)
    (Sub.inclusion_linear S ut) (t.π_linear t₀ S)
    _ _ _ (fun _ => rfl) (fun _ => (u.layer_π ..).symm) hs₀ hs

variable [A.Linear R] [A'.Linear S]

theorem QBC.mapQ (hu : u.QBC σ) (hs : (u.restrict s t h).QBC σ) (hσ : σ.Flat) :
    (u.mapQ s t h).QBC σ :=
  s.ses.triangle.qbc_right t.ses.triangle hσ
    (s.ι_linear R) (s.mkQ_linear R) (t.ι_linear S) (t.mkQ_linear S)
    (u.restrict s t h) u (u.mapQ s t h)
    (fun _ => rfl) (fun _ => (u.mapQ_mkQ ..).symm)
    hs hu (hu.semilinear.mapQ _ _ _)

theorem QBC.layer (hs : (u.restrict s t h).QBC σ)
    (hs₀ : (u.restrict s₀ t₀ h₀).QBC σ) (us : s₀ ≤ s) (ut : t₀ ≤ t) (hσ : σ.Flat) :
    (u.layer s s₀ t t₀ h (fun x _ => h₀ x)).QBC σ :=
  (Sub.ses_inclusion us).triangle.qbc_right (Sub.ses_inclusion ut).triangle hσ
    (Sub.inclusion_linear R us) (s.π_linear s₀ R)
    (Sub.inclusion_linear S ut) (t.π_linear t₀ S)
    _ _ _ (fun _ => rfl) (fun _ => (u.layer_π ..).symm)
    hs₀ hs (hs.semilinear.mapQ _ _ _)

end Hom

end DG
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
