module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PortBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelMap

/-!
# The integral retraction on globals
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]

open Depth Laurent Docks

section
variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
variable (X : XTide v C) (P : Pack C) (q r : ℝ) (a : Pole V)

abbrev iBet := (X.pass q).incl (X.home P q a).toContent
abbrev rBet := (X.pass q).ret (X.home P q a).toContent

@[reassoc]
lemma iBet_exp : X.iBet P q a = (X.home P q a).exp v ≫ X.betaLA q := by
  exact (X.home P q a).incl_σπ_assoc ⟨v,by simp⟩ _

/-- Compare at the same pole, via Betti port inclusions and splittings. -/
def kick := X.iBet P q a ≫ X.rBet P r a

variable {q r} (h : q ≤ r)

abbrev liftΓ := (X.home P q a).actΓ (X.home P r a) (X.inc h)


@[reassoc]
lemma liftΓ_iBet : X.liftΓ P a h ≫ X.iBet P r a = X.iBet P q a := by
  rw [liftΓ, iBet_exp, iBet_exp, Model.actΓ_exp_assoc _ _ (((X.fits h).refl a).off _)]
  rw [betaLA, Band.Hom.laurent_comp, X.port.comm]

lemma kick_eq : X.kick P q r a = X.liftΓ P a h := by
  rw [kick, ← X.liftΓ_iBet P a h, Category.assoc]
  simp [iBet,rBet]

@[reassoc]
lemma liftΓ_kick : X.liftΓ P a h ≫ X.kick P r q a = 𝟙 _ := by
  rw [kick,liftΓ_iBet_assoc]
  exact Pass.incl_ret ..

variable (q r)

def brake := 𝟙 _ - X.kick P r q a ≫ X.kick P q r a

lemma brake_eq :
    X.brake P q r a = X.iBet P r a ≫
      (X.pass q).proj (X.home P q a).toContent ≫
      (X.pass q).sec (X.home P q a).toContent ≫ X.rBet P r a := by
  rw [brake,kick,kick,sub_eq_iff_eq_add',Category.assoc,← Preadditive.comp_add]
  unfold iBet rBet
  rw [← Category.assoc,← Category.assoc _ _ ((X.pass r).ret _),
    ← Preadditive.add_comp,Pass.total]
  simp


lemma rBet_allows (k : ℤ) (hk : k ≤ 0) : (X.rBet P q a).Allows k k :=
  ((X.pass q).bi.allows (by simp)).comp ((X.home P q a).ret_allows hk)

lemma brake_tail {d : ℤ} (hd : (X.home P q a).H ≤ d) :
    X.brake P q r a ≫ DSeq.mask _ ((X.home P r a).Γ.ge (-d)) =
      X.brake P q r a := by
  let Q := (X.home P q a)
  let z := (X.pass q).sec Q.toContent ≫ X.rBet P r a
  have az : z.Allows 0 (-d) :=
    ((X.pass q).sec_drop Q.toContent).allows (by simpa using hd)
    |>.comp (X.rBet_allows P r a _ (by simpa using Q.pos.le.trans hd))
  rw [brake_eq,Category.assoc,Category.assoc]
  congr 2
  rw [DSeq.comp_mask_eq_self_iff]
  exact fun _ _ hy => az hy (Q.Y_nonneg _)


abbrev bumper := max (radius (X.X q) {v} a) (radius (X.X r) {v} a)
abbrev pad := fill {v} a (X.bumper q r a)

lemma bumper_fst : (X.home P q a).H ≤ X.bumper q r a := le_max_left ..
lemma bumper_snd : (X.home P r a).H ≤ X.bumper q r a := le_max_right ..

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma pad_fst : (X.X q).High (X.pad q r a) :=
  (radius_high _ _ (by simp : ({v} : Finset V).Nonempty)).mono
    (fill_mono _ _ (Int.cast_le.mpr (le_max_left ..)))

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
lemma pad_snd : (X.X r).High (X.pad q r a) :=
  (radius_high _ _ (by simp : ({v} : Finset V).Nonempty)).mono
    (fill_mono _ _ (Int.cast_le.mpr (le_max_right ..)))

abbrev padded := (X.home P r a).full (X.bumper_snd P q r a)

def toPad : (X.home P r a).Γ ⟶ DSeq.core ((X.X r).E (X.pad q r a)) :=
  X.brake P q r a ≫ DSeq.proj _ _ ≫ (X.home P r a).fullInv (X.bumper_snd P q r a)

@[reassoc]
lemma toPad_padded : X.toPad P q r a ≫ X.padded P q r a = X.brake P q r a := by
  rw [toPad, padded, Category.assoc, Category.assoc, Model.fullInv_full]
  exact X.brake_tail P q r a (X.bumper_fst P q r a)

end


variable {I : Type} {T : TameSys C} [T.Law] {ht : V → ℝ}
variable {u : I → ℝ} {X : I → XTide v C} {a : I → Pole V}

structure Fleet (T : TameSys C) (ht : V → ℝ) (u : I → ℝ) (X : I → XTide v C) : Prop where
  tame : Tame T ht u X
  tight : Tight u X

omit [T.Law] in
lemma Single.fleet {Z : XTide v C} (h : Single T ht Z) : Fleet T ht 0 (fun _ : Unit => Z) :=
  ⟨h, ⟨fun _ => .const .., fun _ => .const ..⟩⟩

namespace Fleet

variable [RankCat C] [T.RankComplete]
variable (h : Fleet T ht u X) (P : Pack C) [T.Packs P] (q r : ℝ) (ma : TightPole u a)
include h ma

lemma docked :
    Pass.Docked T u (fun i => ((X i).home P q (a i)).toContent)
      (fun i => (X i).pass q) :=
  h.tame.docked q h.tight P ma

lemma kick : ZeroLag T .H u (fun i => (X i).kick P q r (a i)) :=
  (h.docked P q ma).incl.up.comp (h.docked P r ma).ret

lemma liftΓ {q r} (g : q ≤ r) :
    ZeroLag T .H u (fun i => (X i).liftΓ P (a i) g) :=
  (h.kick P q r ma).congr (fun _ => kick_eq ..)


lemma brake : ZeroLag T .H u (fun i => (X i).brake P q r (a i)) :=
  (ZeroLag.id (h.docked P r ma).i.source).sub ((h.kick P r q ma).comp (h.kick P q r ma))

omit [T.Law] [T.Packs P] [T.RankComplete] in
include P in
lemma bumper : Poly u (fun i => ((X i).bumper q r (a i) : ℝ)) :=
  ((h.tight.home_H q P ma).max (h.tight.home_H r P ma)).congr (fun _ => (Int.cast_max ..).symm)

omit [T.Law] [T.Packs P] [T.RankComplete] in
include P in
lemma pad : TightPole u (fun i => (X i).pad q r (a i)) :=
  ma.fill v (h.bumper P q r ma)

lemma toPad : ZeroLag T .H u (fun i => (X i).toPad P q r (a i)) :=
  (h.brake P q r ma).comp <| ZeroLag.comp
    (ZeroLag.of_drop (.proj (h.docked P r ma).i.source _) (.const _ 0)
      (fun _ => DSeq.proj_drop ..)).up
    (ZeroLag.of_drop ((h.tame.home r P ma).fullInv (h.bumper P q r ma).moderate _)
      (.const _ 0) (fun _ => Model.fullInv_drop ..)).up


omit [T.RankComplete] in
lemma padded : ZeroLag T .L u (fun i => (X i).padded P q r (a i)) := by
  refine .of_drop ((h.tame.home r P ma).embed ((h.pad P q r ma).small _) _ _) (h.bumper P q r ma) ?_
  intro i y x e
  norm_cast
  exact sub_le_comm.mpr (by
    simpa using Model.full_allows _ ((X i).bumper_snd P q r (a i)) e le_rfl)

end Fleet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.XTide
