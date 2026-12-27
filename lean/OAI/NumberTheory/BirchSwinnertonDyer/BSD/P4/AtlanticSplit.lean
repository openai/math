module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MSplit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlantic.AtlanticSmooth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth
namespace BSD.P4
open Wide Laurent

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C] {V : Type}
    {T : TameSys C} [T.Law] [T.RankComplete]



/-! ## Lifting splittings into the rank category -/

namespace Wide.Splitting
variable {r : Regime} {X Y Z : RCat T r}
  {i : X ⟶ Y} {p : Y ⟶ Z} {I : X.seq ⟶ Y.seq} {J : Y.seq ⟶ Z.seq}

def liftEpi (e : SplitEpi J) (hs : IsRMap T r e.section_.mat) (hp : p.mat = J.mat) :
    SplitEpi p where
  section_ := hs.toHom
  id := by
    refine MatSystem.hom_ext ?_
    change e.section_.mat.comp p.mat = _
    rw [hp]
    exact congrArg DSeq.Hom.mat e.id

def liftRank (e : Splitting I J) (hr : IsRMap T r e.r.mat) (hs : IsRMap T r e.s.mat)
    (hi : i.mat = I.mat) (hp : p.mat = J.mat) :
    Splitting i p where
  r := hr.toHom
  s := hs.toHom
  zero := by
    refine MatSystem.hom_ext ?_
    change i.mat.comp p.mat = _
    rw [hi,hp]
    exact congrArg DSeq.Hom.mat e.zero
  i_r := by
    refine MatSystem.hom_ext ?_
    change i.mat.comp e.r.mat = _
    rw [hi]
    exact congrArg DSeq.Hom.mat e.i_r
  s_p := (liftEpi e.right hs hp).id
  total := by
    refine MatSystem.hom_ext ?_
    change e.r.mat.comp i.mat + p.mat.comp e.s.mat = _
    rw [hi,hp]
    exact congrArg DSeq.Hom.mat e.total

def liftLiteral (e : Splitting I J)
    (he : HasLiteral T (fun _ : Unit => 0) (fun _ => e))
    {d d' : ℝ} (hr : e.r.Drop d) (hs : e.s.Drop d')
    (hi : i.mat = I.mat) (hp : p.mat = J.mat) :
    Splitting i p :=
  e.liftRank ((he.r.isRMap () hr).relax (Regime.L_le _))
    ((he.s.isRMap () hs).relax (Regime.L_le _)) hi hp

end Wide.Splitting

namespace Atlantic
variable [Nontrivial V] {o : V} {h : V → ℝ} {P : Pack C} [T.Packs P]
    {A B D : Atlantic o h T P}
    {f : A.wide ⟶ B.wide} {g : B.wide ⟶ D.wide}
    {hf : Lifts A B f} {hg : Lifts B D g}

/-! ## Smooth epic -/

section
variable {e : Epic f}
  (he : Epic.Tame T h (fun _ : Unit => 0) (fun _ => e))
  (mf : MapTame T h (fun _ : Unit => 0) (fun _ => f))

def ofSmooth_local_split (v : V) :
    SplitEpi ((ofSmooth A B f hf).localMap v) :=
  Splitting.liftEpi (e.laurent A.frame B.frame A.coords B.coords v)
    ((he.laurent A.tame B.tame A.tame_coords B.tame_coords mf (.const ..)).isRMap
      () (e.laurent_drop ..)) rfl

lemma ofSmooth_local_split_mat (v : V) :
    (ofSmooth_local_split (hf:=hf) he mf v).section_.mat =
    (e.laurent A.frame B.frame A.coords B.coords v).section_.mat := rfl

def ofSmooth_locals_split (s : Finset V) :
    SplitEpi ((ofSmooth A B f hf).locals s) :=
  Splitting.liftEpi (e.LA A.frame B.frame A.coords B.coords s)
    ((he.LA A.tame B.tame A.tame_coords B.tame_coords mf (.const ..)).isRMap
      () (e.LA_drop ..)) rfl

lemma ofSmooth_locals_split_mat (s : Finset V) :
    (ofSmooth_locals_split (hf:=hf) he mf s).section_.mat =
    (e.LA A.frame B.frame A.coords B.coords s).section_.mat := rfl

def ofSmooth_actΓ_split (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    SplitEpi ((ofSmooth A B f hf).actΓ s a a hs) :=
  Splitting.liftEpi (e.Γ A.frame B.frame (A.model s a hs) (B.model s a hs))
    ((he.Γ A.tame B.tame (A.tame_model s a hs) (B.tame_model s a hs) mf).isRMap
      () (e.Γ_fringe ..).drop) rfl

lemma ofSmooth_actΓ_split_mat (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    (ofSmooth_actΓ_split (hf:=hf) he mf s a hs).section_.mat =
    (e.Γ A.frame B.frame (A.model s a hs) (B.model s a hs)).section_.mat := rfl

def ofSmooth_actY_split (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    SplitEpi ((ofSmooth A B f hf).actY s a a hs) :=
  Splitting.liftEpi (e.Y A.frame B.frame (A.model s a hs) (B.model s a hs))
    ((he.Y A.tame B.tame (A.tame_model s a hs) (B.tame_model s a hs) mf).isRMap
      () (e.Y_fringe ..).drop) rfl

lemma ofSmooth_actY_split_mat (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    (ofSmooth_actY_split (hf:=hf) he mf s a hs).section_.mat =
    (e.Y A.frame B.frame (A.model s a hs) (B.model s a hs)).section_.mat := rfl

end

/-! ## Smooth SES -/

variable {e : ESES f g}
  (he : ESES.Tame T h (fun _ : Unit => 0) (fun _ => e))
  (mf : MapTame T h (fun _ : Unit => 0) (fun _ => f))
  (mg : MapTame T h (fun _ : Unit => 0) (fun _ => g))

def ofSmooth_local_ses (v : V) :
    Splitting ((ofSmooth A B f hf).localMap v)
      ((ofSmooth B D g hg).localMap v) :=
  (e.laurent A.frame B.frame D.frame A.coords B.coords D.coords v).liftLiteral
    (he.laurent A.tame B.tame D.tame A.tame_coords B.tame_coords D.tame_coords mf mg (.const ..))
    (e.laurent_r_drop ..) (e.laurent_s_drop ..) rfl rfl

lemma ofSmooth_local_ses_r (v : V) :
    (ofSmooth_local_ses (hf:=hf) (hg:=hg) he mf mg v).r.mat =
    (e.laurent A.frame B.frame D.frame A.coords B.coords D.coords v).r.mat := rfl

lemma ofSmooth_local_ses_s (v : V) :
    (ofSmooth_local_ses (hf:=hf) (hg:=hg) he mf mg v).s.mat =
    (e.laurent A.frame B.frame D.frame A.coords B.coords D.coords v).s.mat := rfl

def ofSmooth_locals_ses (s : Finset V) :
    Splitting ((ofSmooth A B f hf).locals s)
      ((ofSmooth B D g hg).locals s) :=
  (e.LA A.frame B.frame D.frame A.coords B.coords D.coords s).liftLiteral
    (he.LA A.tame B.tame D.tame A.tame_coords B.tame_coords D.tame_coords mf mg (.const ..))
    (e.LA_r_drop ..) (e.LA_s_drop ..) rfl rfl

lemma ofSmooth_locals_ses_r (s : Finset V) :
    (ofSmooth_locals_ses (hf:=hf) (hg:=hg) he mf mg s).r.mat =
    (e.LA A.frame B.frame D.frame A.coords B.coords D.coords s).r.mat := rfl

lemma ofSmooth_locals_ses_s (s : Finset V) :
    (ofSmooth_locals_ses (hf:=hf) (hg:=hg) he mf mg s).s.mat =
    (e.LA A.frame B.frame D.frame A.coords B.coords D.coords s).s.mat := rfl

def ofSmooth_actΓ_ses (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    Splitting ((ofSmooth A B f hf).actΓ s a a hs)
      ((ofSmooth B D g hg).actΓ s a a hs) :=
  (e.Γ A.frame B.frame D.frame (A.model s a hs) (B.model s a hs) (D.model s a hs)).liftLiteral
    (he.Γ A.tame B.tame D.tame (A.tame_model s a hs) (B.tame_model s a hs) (D.tame_model s a hs) mf mg)
    (e.Γ_r_fringe ..).drop (e.Γ_s_fringe ..).drop rfl rfl

lemma ofSmooth_actΓ_ses_r (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    (ofSmooth_actΓ_ses (hf:=hf) (hg:=hg) he mf mg s a hs).r.mat =
    (e.Γ A.frame B.frame D.frame (A.model s a hs) (B.model s a hs) (D.model s a hs)).r.mat := rfl

lemma ofSmooth_actΓ_ses_s (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    (ofSmooth_actΓ_ses (hf:=hf) (hg:=hg) he mf mg s a hs).s.mat =
    (e.Γ A.frame B.frame D.frame (A.model s a hs) (B.model s a hs) (D.model s a hs)).s.mat := rfl

def ofSmooth_actY_ses (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    Splitting ((ofSmooth A B f hf).actY s a a hs)
      ((ofSmooth B D g hg).actY s a a hs) :=
  (e.Y A.frame B.frame D.frame (A.model s a hs) (B.model s a hs) (D.model s a hs)).liftLiteral
    (he.Y A.tame B.tame D.tame (A.tame_model s a hs) (B.tame_model s a hs) (D.tame_model s a hs) mf mg)
    (e.Y_r_fringe ..).drop (e.Y_s_fringe ..).drop rfl rfl

lemma ofSmooth_actY_ses_r (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    (ofSmooth_actY_ses (hf:=hf) (hg:=hg) he mf mg s a hs).r.mat =
    (e.Y A.frame B.frame D.frame (A.model s a hs) (B.model s a hs) (D.model s a hs)).r.mat := rfl

lemma ofSmooth_actY_ses_s (s : Finset V) (a : Pole V) (hs : o ∈ s) :
    (ofSmooth_actY_ses (hf:=hf) (hg:=hg) he mf mg s a hs).s.mat =
    (e.Y A.frame B.frame D.frame (A.model s a hs) (B.model s a hs) (D.model s a hs)).s.mat := rfl

end Atlantic
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
