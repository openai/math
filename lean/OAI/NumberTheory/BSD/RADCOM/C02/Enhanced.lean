module
public import OAI.NumberTheory.HeckeWeil.EN.IntegralAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Arrow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale} {G : Geo s} {A B : Reg s}

/-- Right adjoint to image, for generic indicators. -/
def pushObj [EmAPI] [ProjLaw G] [Conical G] [RecognitionAPI.{1}] (f : Value A B)
    (Y : Obj (Em G A)) : Obj (Em G B) :=
  cut (push 1 f (ind Y)) 1

class Enhanced : Prop where
  pullObj_id [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A : Reg s} (X : Obj (Em G A)) :
    pullObj (Value.id _) X = X
  pullObj_zero [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} (X : Obj (Em G B)) :
    pullObj (0 : Value A B) X = ⊥
  pullObj_bot [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f) :
    pullObj f (G := G) ⊥ = ⊥
  pullObj_tiny [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      {g : Value A B} (ht : Tiny (f - g)) (X : Obj (Em G B)) :
    pullObj f X = pullObj g X
  pullObj_add [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      {g : Value A B} (hg : Quasi g) (X : Obj (Em G B)) :
    pullObj (f + g) X ≤ pullObj f X ⊔ pullObj g X
  pullObj_comp [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      {C} {g : Value C A} (hg : Quasi g) (X : Obj (Em G B)) :
    pullObj (f ∘ₑ g) X = pullObj g (pullObj f X)
  ind_pushObj [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f) (Y : Obj (Em G A)) :
    ind (pushObj f Y) = push 1 f (ind Y)
  gap_pullObj_pushObj [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {G : Geo s} [ProjLaw G] [Conical G] [EA G]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      (X : Obj (Em G B)) (Y : Obj (Em G A)) :
    gap (pullObj f X) Y = gap X (pushObj f Y)
  enhanced [IntegralAPI] [RecognitionAPI.{1}]
      {s : Scale} {ι : Type} {ν : ι → ℝ} (S : Sys s ν) [S.FullEA]
      {A B : Reg s} {f : Value A B} (hf : Quasi f)
      (X : (S.arith B).L) (Y : (S.arith A).L)
      (V : Finset ι) (t : ι → ℝ) (ht : ∀ v ∈ V, 0 ≤ t v) :
    (S.arith B).eht (X ⊓ pushObj f Y) + (S.arith A).eht (pullObj f X ⊔ Y) +
      ENNReal.ofReal (∑ v ∈ V, ν v * (t v * gap (pullObj f X) Y -
        gap (pull 0 f ((S.arith B).spec v X (t v))) ((S.arith A).spec v Y (t v)))) ≤
      (S.arith B).eht X + (S.arith A).eht Y

export Enhanced (pullObj_id pullObj_zero)

open OAI.NumberTheory.BSD.RADCOM.First

variable {f : Value A B}

namespace Quasi
export Enhanced (pullObj_bot pullObj_tiny pullObj_add pullObj_comp ind_pushObj
  gap_pullObj_pushObj)

variable [ImageAPI] [ProjLaw G] [EA G]

/-- Action on local windows for any quasi-additive map of labels. -/
def winPull (hf : Quasi f) (t : ℝ) :
    Pull (Win (Em G B) t) (Win (Em G A) t) where
  map x := ⟨pull 0 f x.val, hf.pull_cap (le_max_right ..) x.cap⟩
  comap y := ⟨push (max t 0) f y.val, hf.push_cap (le_max_right ..) y.cap⟩
  gap_map x y := hf.gap_pull_push y.cap.1 x.cap.2

lemma val_winPull (hf : Quasi f) (t : ℝ) (x : Win (Em G B) t) :
    ((hf.winPull t).map x).val = pull 0 f x.val :=
  rfl

end Quasi

namespace Sys
export Enhanced (enhanced)

variable [IntegralAPI] [RecognitionAPI.{1}] [Enhanced]
    {ι : Type} {ν : ι → ℝ} (S : Sys s ν) [S.FullEA]

/-- The arrow associated to a quasi-additive label map. Pull on cuts acts
contravariantly. -/
def quasiArrow (hf : Quasi f) : Arrow (S.arith B) (S.arith A) where
  map := pullObj f
  comap := pushObj f
  gap_map := hf.gap_pullObj_pushObj
  pay x y := by
    simpa only [Finset.sum_empty, ENNReal.ofReal_zero, add_zero] using
      S.enhanced hf x y ∅ (fun _ => 0) (fun _ _ => le_rfl)
  loc _ := hf.winPull
  loc_widen _ _ _ _ _ := Win.ext rfl
  loc_red v t x := by
    change pull 0 f ((S.arith B).spec v x t) ≤ (S.arith A).spec v (pullObj f x) t
    rcases le_total 0 t with ht | ht
    · exact S.include_spec hf _ _ ht
    rw [((S.arith B).isSpec v).nonpos _ ht, ((S.arith A).isSpec v).nonpos _ ht]
    simpa using (hf.pull_anchor (G := S.L v) 0).le
  det := S.enhanced hf

lemma quasiArrow_map (hf : Quasi f) (x : (S.arith B).L) :
    (S.quasiArrow hf).map x = pullObj f x :=
  rfl

lemma quasiArrow_comap (hf : Quasi f) (y : (S.arith A).L) :
    (S.quasiArrow hf).comap y = pushObj f y :=
  rfl

lemma quasiArrow_loc (hf : Quasi f) (v t) :
    (S.quasiArrow hf).loc v t = hf.winPull t :=
  rfl

end Sys
end OAI.NumberTheory.HeckeWeil.Ent
