module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Liminal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DawnGlassDawn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Port

/-!
# At a Dawn, work in the rank-idempotent category

We can bring ordinary rigs at expanded plot under this measurement
(`glass`); it commutes with reindexing. From ordinary plot,
via expansion, it agrees with tinting and then taking echo.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory
universe u v w h

variable {R : Realization} [R.World]

namespace Ovate

variable {A C : Type*} [Category* A] [Category* C]
    {F : A ⥤ C} {x : C} {u v : Rig F x}

lemma same (h : u.Same v) : (into u).Same (into v) :=
  ⟨lift_into.mpr h.hom, lift_into.mpr h.inv⟩

end Ovate

namespace Dawn

variable {H : Horizon.{u,v} R} (X : Dawn H)
    {α β I : Type} (b : Budget α) (B : α → AxBlock ℝ I)

abbrev K := Liminal X.sys X.plot b (X.palette B)

abbrev hear : X.K b B ⥤ H.Dias b :=
  Liminal.hear X.sys X.plot b (X.palette B)

abbrev echo : X.XP b B ⥤ X.K b B :=
  Liminal.echo X.sys X.plot b (X.palette B)

abbrev sill : X.echo b B ⋙ X.hear b B ≅ X.sense b B ⋙ H.size.echo b :=
  Liminal.square X.sys X.plot b (X.palette B)

abbrev pullK (q : β → α) : X.K b B ⥤ X.K (b.comp q) (B ∘ q) :=
  Liminal.pull X.sys X.plot b (X.palette B) q

abbrev mate (q : β → α) :
    X.pullK b B q ⋙ X.hear (b.comp q) (B ∘ q) ≅ X.hear b B ⋙ H.pull q :=
  Liminal.mate X.sys X.plot b (X.palette B) q

def grows : House R b.bump (B ∘ Prod.fst) ⥤ X.K b B :=
  X.alter _ _ ⋙ Ovate.stem _

variable {b B}

section

variable {x y : Seen R b.bump (B ∘ Prod.fst)}
    {z : Rig (saw R ..) x} {w : Rig (saw R ..) y}
    (hz : z.Represented) (hw : w.Represented)

def glass (z : Rig (saw R ..) x) (hz : z.Represented) :
    Rig (X.hear b B) ((H.haze b (B ∘ Prod.fst)).obj x) :=
  Ovate.into (X.muted z hz)

lemma ap_glass (f) :
    (X.glass z hz).ap (X.glass w hw) ((X.grows b B).map f) =
      (H.haze b (B ∘ Prod.fst)).map ((z.extract hz).ap (w.extract hw) f) := by
  let g := (X.alter _ _).map f
  refine Eq.trans (b := (X.muted z hz).ap (X.muted w hw) g) ?_ ?_
  · unfold Rig.ap
    exact congrArg (fun a => _ ≫ a ≫ _) (Ovate.read_stem g)
  exact (Rig.ap_after (u := X.tint z hz) (v := X.tint w hw) _ _).trans
    (congrArg _ (Rig.ap_push (u := z.extract hz) (v := w.extract hw) _ f))

lemma lift_glass {f} (h : z.Lift w f) :
    (X.glass z hz).Lift (X.glass w hw) ((H.haze b (B ∘ Prod.fst)).map f) :=
  Ovate.lift_into.mpr ((X.tint_lift hz hw h).after _)

lemma iso_glass {i} (h : z.LIso w i) :
    (X.glass z hz).LIso (X.glass w hw) ((H.haze b (B ∘ Prod.fst)).mapIso i) :=
  ⟨X.lift_glass hz hw h.hom, X.lift_glass hw hz h.inv⟩

end

omit [R.World] in
private lemma pullBlur (q : β → α) {x : H.Ent (α × ℕ)}
    (u : Rig (X.sense b.bump (B ∘ Prod.fst)) x) :
    ((u.after (H.fogQ b)).push (Liminal.tracerPull X.sys X.plot b (X.palette B) q)) =
      ((u.push (X.pullSense _ _ (Prod.map q id) (.refl _))).after (H.fogQ (b.comp q))) := by
  unfold Rig.push Rig.after
  refine congrArg (fun i => Rig.mk _ i) ?_
  change Iso.refl _ ≪≫ (H.pull q).mapIso ((H.fogQ b).mapIso u.iso) =
    (H.fogQ (b.comp q)).mapIso (Iso.refl _ ≪≫ _)
  rw [Iso.refl_trans, Iso.refl_trans]
  exact Iso.ext (H.size.pull_map _ _ u.iso.hom)

lemma glass_pull (q : β → α) {x : Seen R b.bump (B ∘ Prod.fst)}
    (z : Rig (saw R ..) x) (hz : z.Represented) :
    ((X.glass z hz).push (X.mate b B q)).Same
      (X.glass (b := b.comp q) (B := B ∘ q)
        (z.pull (Prod.map q id) (.refl _)) (hz.pull _ _)) := by
  refine (Ovate.push_into _ (X.muted z hz)).same_trans (Ovate.same ?_)
  erw [muted, pullBlur]
  have t := (X.tint_pull (Prod.map q id) (.refl _) hz).after (H.fogQ (b.comp q))
  erw [Functor.mapIso_refl] at t
  exact t

lemma echo_tint {x : Seen R b B}
    (z : Rig (saw R ..) x) (hz : z.Represented) :
    ((X.tint z hz).push (X.sill b B)).Same
      (X.glass (z.pull Prod.fst b.linLe_bump.le) (hz.pull _ _)) := by
  erw [← Liminal.into_expose]
  apply Ovate.same
  have h := (X.tint_pull Prod.fst b.linLe_bump.le hz).after (H.fogQ b)
  erw [Functor.mapIso_refl] at h
  suffices e : Liminal.expose (X.tint z hz) =
      ((X.tint z hz).push (X.pullSense b B Prod.fst b.linLe_bump.le)).after (H.fogQ b) by
    rw [e]; exact h
  refine congrArg (fun i => Rig.mk _ i) ?_
  change _ = (H.fogQ b).mapIso (Iso.refl _ ≪≫ _)
  rw [Iso.refl_trans]
  rfl

variable {S : Drapery.{u,v,w,h} R} {X : Dawn S.toHorizon}

lemma Fits.vitrify (fits : X.Fits (S := S))
    {x y : Seen R b.bump (B ∘ Prod.fst)}
    {z : Rig (saw R ..) x} {w : Rig (saw R ..) y}
    (hz : z.Represented) (hw : w.Represented) {f}
    (h : (S.hazy z).Lift (S.hazy w) f) :
    (X.glass z hz).Lift (X.glass w hw) f :=
  Ovate.lift_into.mpr (fits hz hw h)

end Dawn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
