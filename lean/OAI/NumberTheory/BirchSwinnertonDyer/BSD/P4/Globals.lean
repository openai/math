module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide.Kick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelPush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TidePush

/-!
# Reading and splitting on globals: literal step
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Depth Laurent Depth.DSeq
variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

namespace Tide.Form
variable {T : Tide V C} {K : C} (R : T.Form K) {q : ℝ}

def Vanishes (q : ℝ) : Prop :=
  ∀ {b} (hb : (T.X q).High b), R.atE q hb = 0

variable {c : (T.X q).Coords} {s : Finset V} {a : Pole V} (M : Model c s a)

def onΓ : M.Γ ⟶ core K :=
  M.desc (fun hb _ => coreMap (R.atE q hb))

@[reassoc (attr := simp)]
lemma embed_onΓ {b} (hb : (T.X q).High b) (h : Covers s a b) :
    M.embed hb h ≫ R.onΓ M = coreMap (R.atE q hb) :=
  M.embed_desc _ (by intro b _ d hb h'; simp) hb h


omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
@[reassoc]
lemma inc_onE_atE {r} (g : q ≤ r) {b} (ha : (T.X q).High a) (hb : (T.X r).High b)
    (h : (T.inc g).Allows a b) :
    (T.inc g).onE ha hb h ≫ R.atE r hb = R.atE q ha := by
  obtain ⟨d,ad,bd⟩ := exists_ge_ge a b
  rw [← R.inc_atE r hb bd, ← R.inc_atE q ha ad,
    ← R.alpha_atE g _ (hb.mono bd), Tide.alpha,
    Wide.Hom.onE_inc_assoc, Wide.Hom.inc_onE_assoc]

@[reassoc]
lemma actΓ_onΓ {r} (g : q ≤ r) {c' : (T.X r).Coords} {a'}
    (N : Model c' s a') (h : (T.inc g).AllowsOff s a a') :
    M.actΓ N (T.inc g) ≫ R.onΓ N = R.onΓ M :=
  M.embed_ext fun hb p => by
    obtain ⟨_,hb',p',e⟩ := h.extend M.nonempty p
    rw [M.embed_actΓ_assoc N hb p hb' p' e]
    simp [inc_onE_atE]

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma Vanishes.mono {R : T.Form K} (l : R.Vanishes q) {p} (pq : p ≤ q) : R.Vanishes p := by
  intro a ha
  obtain ⟨b,hb,e⟩ := (T.X q).exists_high_ge a
  rw [← R.inc_atE _ ha e, ← R.alpha_atE pq _ hb, l hb]
  simp

lemma onΓ_zero (l : R.Vanishes q) : R.onΓ M = 0 :=
  M.embed_ext fun hb p => by simp [l hb]
end Tide.Form


namespace XTide

universe v' u'
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable [∀ a b : D, TopologicalSpace (a ⟶ b)] [IsTopCat D]
variable {F : C ⥤ D} [F.Additive]
variable (X : XTide v C) (P : Pack C)
variable {K : D} (R : (X.push F).toTide.Form K)
variable (q : ℝ) (a : Pole V)

abbrev sound : ((X.home P q a).Γ.map F.obj) ⟶ core K :=
  R.onΓ ((X.home P q a).push F (X.canPush F q))

@[reassoc]
lemma embed_sound {b} (hb : (X.X q).High b) (p : Covers {v} a b) :
    ((X.home P q a).embed hb p).map F ≫ X.sound P R q a =
      coreMap (R.atE q hb) := by
  rw [← Model.push_embed _ (X.canPush F q)]
  exact R.embed_onΓ ..

lemma sound_zero (l : R.Vanishes q) : X.sound P R q a = 0 := R.onΓ_zero _ l

variable {q} {r : ℝ} (g : q ≤ r)

@[reassoc]
lemma liftΓ_sound :
    (X.liftΓ P a g).map F ≫ X.sound P R r a = X.sound P R q a := by
  rw [liftΓ, ← Model.push_actΓ _ (X.canPush F q) (X.canPush F r)]
  exact R.actΓ_onΓ _ g _ ((((X.push F).fits g).refl a).off _)


@[reassoc]
lemma padded_sound (q r : ℝ) :
    (X.padded P q r a).map F ≫ X.sound P R r a =
      coreMap (R.atE r (X.pad_snd q r a)) :=
  X.embed_sound ..

@[reassoc]
lemma brake_sound (h : q ≤ r) (l : R.Vanishes q) :
    (X.brake P q r a).map F ≫ X.sound P R r a = X.sound P R r a := by
  rw [brake,X.kick_eq P a h]
  simp [liftΓ_sound,X.sound_zero P R q a l]

lemma sound_formula (h : q ≤ r) (l : R.Vanishes q) :
    X.sound P R r a =
      (X.toPad P q r a).map F ≫ coreMap (R.atE r (X.pad_snd q r a)) := by
  rw [← padded_sound,← Category.assoc,← DSeq.Hom.map_comp,
    toPad_padded,X.brake_sound P R a h l]


omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
def splitAux {A B K U V : C} (i : A ⟶ B) (p : B ⟶ K)
    {α : U ⟶ V} {π : V ⟶ K} (s : Splitting α π)
    (r : B ⟶ A) (j : B ⟶ B) (e : U ⟶ A) (f : V ⟶ B) (w : B ⟶ V)
    (ir : i ≫ r = 𝟙 A) (ip : i ≫ p = 0)
    (eq : j = 𝟙 B - r ≫ i) (wf : w ≫ f = j)
    (sq : e ≫ i = α ≫ f) (fp : f ≫ p = π) : Splitting i p where
  r := r
  s := s.s ≫ f ≫ j
  zero := ip
  i_r := ir
  s_p := by
    simp [eq,ip,fp,s.s_p]
  total := by
    have pw : p = w ≫ π := by rw [← fp,← Category.assoc,wf,eq]; simp [ip]
    have z : α ≫ f ≫ j = 0 := by
      rw [← Category.assoc,← sq,Category.assoc,eq,Preadditive.comp_sub,
        ← Category.assoc i,ir]; simp
    rw [pw,Category.assoc,s.factor_p _ z,← Category.assoc,wf]
    rw [eq]
    have e : (r ≫ i) ≫ r = r := by rw [Category.assoc,ir,Category.comp_id]
    simp [← Category.assoc,e]


variable {g} (S : (X.push F).toTide.Step g)

abbrev PadSplit :=
  Splitting ((X.push F).alpha g (X.pad_fst q r a) (X.pad_snd q r a))
    (S.read.atE r (X.pad_snd q r a))

def soundSplitOf (s : X.PadSplit a S) :
    Splitting ((X.liftΓ P a g).map F) (X.sound P S.read r a) :=
  splitAux _ _ (s.map (DSeq.coreFunctor D))
    ((X.kick P r q a).map F) ((X.brake P q r a).map F)
    (((X.home P q a).embed (X.pad_fst q r a) (covers_fill ..)).map F)
    ((X.padded P q r a).map F) ((X.toPad P q r a).map F)
    (by rw [← DSeq.Hom.map_comp, liftΓ_kick]; simp)
    (by rw [liftΓ_sound]; exact X.sound_zero P S.read q a S.read_lo)
    (by rw [brake,X.kick_eq P a g]; simp)
    (by rw [← DSeq.Hom.map_comp,toPad_padded])
    (by
      rw [← DSeq.Hom.map_comp,liftΓ,
        Model.embed_actΓ _ _ _ _ (X.pad_snd q r a) (covers_fill ..) ((X.fits g).refl _),
        DSeq.Hom.map_comp,DSeq.Hom.map_coreMap]
      exact (congrArg coreMap (X.push_alpha F g (X.pad_fst q r a) (X.pad_snd q r a)).symm) =≫ _)
    (X.padded_sound P S.read a q r)


def soundSplit :
    Splitting ((X.liftΓ P a g).map F) (X.sound P S.read r a) :=
  X.soundSplitOf P a S (S.splits (X.pad_fst q r a) (X.pad_snd q r a)).some

lemma soundSplit_r : (X.soundSplit P a S).r = (X.kick P r q a).map F := rfl

lemma soundSplit_s (s : X.PadSplit a S) :
    (X.soundSplit P a S).s =
      coreMap s.s ≫ (X.padded P q r a).map F ≫ (X.brake P q r a).map F := by
  let t := X.soundSplit P a S
  let u := X.soundSplitOf P a S s
  change t.s = u.s
  have := t.ses.epi
  rw [← cancel_epi (X.sound P S.read r a), ← add_right_inj (t.r ≫ _), t.total]
  exact u.total.symm

end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
