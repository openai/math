module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Eligible
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Palette
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! # Consequences of Accurate and Play -/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC

variable {p : ℕ} [Fact p.Prime]

open FRep Function TopologicalSpace
variable [PeriodRings] {ι : QpBar p ≃+* ℂ}
variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G]
variable {A : Label p G}
variable {F : Type} [Field F] [NumberField F]
variable {X Y : FRep (QpBar p) (AbsGal F)}


omit [PeriodRings] in
lemma trivial_on {k H : Type} [Field k] [Group H] {U V : FRep k H}
    (e : U.Embeds V) {g} (h : V.ρ g = 1) : U.ρ g = 1 := by
  obtain ⟨f,hf⟩ := e
  exact LinearMap.ext fun x => hf (by rw [f.comm,h]; rfl)

variable [GeoAPI]

@[elab_as_elim]
lemma Eligible.recOn {motive : ∀ X : FRep (QpBar p) (AbsGal F), Eligible X → Prop}
    (x : Eligible X)
    (iso : ∀ (U V : FRep _ (AbsGal F)) (u : Eligible U) (i : U.Iso V), motive U u → motive V (u.iso i))
    (zero : motive 0 eligible_zero)
    (simple : ∀ (U : FRep _ (AbsGal F)) u, U.Simple → motive U u)
    (prod : ∀ U V u v, motive U u → motive V v → motive (U.prod V) (u.prod v)) :
    motive X x :=
  x.induct (P := fun Z => ∀ z, motive Z z)
    (fun U V u i h _ => iso U V u i (h u))
    (fun _ => zero)
    (fun U u s _ => simple U u s)
    (fun U V u v h k _ => prod U V u v (h u) (k v)) x

namespace Accurate
variable (h : Accurate ι A) (e : ClosureHom ℚ F)
include h

lemma iso (x : Eligible X) (eq : X.Iso Y) :
    (A.row e X).Iso (A.row e Y) :=
  (h.iso_iff e x (x.iso eq)).mpr eq

lemma one : (A.row e 1).Iso 1 :=
  (h.mark e eligible_one openKer_one).trans ((map_one_iso _).comp _)

lemma zero : (A.row e 0).Iso 0 := by
  rw [iso_zero_iff,h.dim e eligible_zero,dim_zero]

lemma embeds (y : Eligible Y) (i : X.Embeds Y) :
    (A.row e X).Embeds (A.row e Y) := by
  obtain ⟨Z,s⟩ := i.exists_ses
  have eq := s.split y.2
  obtain ⟨x,z⟩ := eligible_prod.mp (y.iso eq)
  exact (ses_prod ..).embeds.trans
    ((h.iso e y eq).trans (h.prod e x z)).symm.embeds

lemma homDim_simple (x : Eligible X) (y : Eligible Y) (sx : X.Simple) (sy : Y.Simple) :
    (A.row e X).homDim (A.row e Y) = X.homDim Y := by
  by_cases i : X.Iso Y
  · rw [(h.iso e x i).homDim (.refl _), i.homDim (.refl _),
      sy.homDim_self,(h.simple e y sy).homDim_self]

  · rw [sx.homDim_zero sy i]
    exact (h.simple e x sx).homDim_zero (h.simple e y sy) ((h.iso_iff e x y).not.mpr i)

lemma homDim (x : Eligible X) (y : Eligible Y) :
    (A.row e X).homDim (A.row e Y) = X.homDim Y := by
  induction x using Eligible.recOn with
  | iso _ _ u i g => rw [← i.homDim (.refl _), ← (h.iso e u i).homDim (.refl _), g]
  | zero => rw [(h.zero e).homDim (.refl _)]; simp
  | prod _ _ u v g k =>
    rw [(h.prod e u v).homDim (.refl _),homDim_prod_left,g,k,homDim_prod_left]
  | simple X x sx =>
    induction y using Eligible.recOn with
    | iso _ _ u i g =>
      rw [← Iso.homDim (.refl _) i, ← Iso.homDim (.refl _) (h.iso e u i), g]
    | zero => rw [Iso.homDim (.refl _) (h.zero e)]; simp
    | prod _ _ u v g k =>
      rw [Iso.homDim (.refl _) (h.prod e u v),homDim_prod_right,g,k,homDim_prod_right]
    | simple Y y sy => exact h.homDim_simple e x y sx sy

set_option backward.isDefEq.respectTransparency.types false in
omit [GeoAPI] in
lemma at_number (X : FRep (QpBar p) (AbsGal ℚ)) (x : Eligible X) :
    (A.row e (X.galRes e)).Iso
      ((A.atQ X).comp (KF.subtype G e).toMonoidHom) := by
  let a : MotionArc G (.id ℚ) e := .incl _ e rfl
  apply (h.arc x a).trans
  unfold Label.atQ
  rw [FRep.comp_comp]
  have ha k : (a.mapK k : G) = k := by
    rw [MotionArc.coe_mapK]
    simp [a]
  refine (show ∀ f g : KF G e →* KF G (.id ℚ), f = g →
    ((A.row _ X).comp f).Iso ((A.row _ X).comp g) from by rintro _ _ rfl; rfl)
    _ _ (MonoidHom.ext fun k => Subtype.ext (ha k))

end Accurate

namespace Play

variable (h : Play ι A) (e : ClosureHom ℚ F)
include h

lemma detects (g : KF G e)
    (hg : ∀ X, Eligible X → (A.row e X).ρ g = 1) : g = 1 :=
  Subtype.ext (h.inj _ fun X x =>
    trivial_on (h.at_number e X x).symm.embeds (hg _ (x.galRes e)))

variable {H : Type} [Group H] [TopologicalSpace H]
variable (j : H →ₜ* KF G e) (hj : Injective j)
include hj

lemma palette :
    Palette (fun Y => ∃ X, Eligible X ∧
      ((A.row e X).comp j.toMonoidHom).Iso Y) where
  cont := by
    rintro _ ⟨_,x,i⟩
    exact i.isContinuous_iff.mp ((h.continuous e x).comp _ j.continuous)
  separates g hg := by
    apply hj
    rw [map_one]
    exact h.detects e _ fun X x => hg _ ⟨_,x,.refl _⟩
  one := ⟨_,eligible_one, ((h.one e).comp _).trans (by rw [comp_one])⟩
  prod := by
    rintro _ _ ⟨_,x,i⟩ ⟨_,y,k⟩
    refine ⟨_,x.prod y, ((h.prod e x y).comp _).trans ?_⟩
    rw [comp_prod]; exact i.prod k
  tensor := by
    rintro _ _ ⟨_,x,i⟩ ⟨_,y,k⟩
    refine ⟨_,x.tensor y, ((h.tensor e x y).comp _).trans ?_⟩
    rw [comp_tensor]; exact i.tensor k
  dual := by
    rintro _ ⟨_,x,i⟩
    refine ⟨_,x.dual, ((h.dual e x).comp _).trans ?_⟩
    rw [comp_dual]; exact i.dual

lemma exists_pull [IsTopologicalGroup H] [CompactSpace H]
    (simple : ∀ X, Eligible X → X.Simple → ((A.row e X).comp j.toMonoidHom).Simple)
    (U : FRep ℂ H) (hc : U.IsContinuous) (hs : U.Simple) :
    ∃ X, Eligible X ∧ X.Simple ∧ ((A.row e X).comp j.toMonoidHom).Iso U := by
  obtain ⟨V,⟨X,x,i⟩,emb⟩ := (h.palette e j hj).contains hc hs
  have pos := hs.embeds_iff.mp (emb.trans i.symm.embeds)
  clear V i emb
  induction x using Eligible.recOn with
  | iso _ _ y i ih =>
    apply ih
    rwa [← Iso.homDim (.refl _) ((h.iso e y i).comp _)] at pos
  | zero =>
    rw [Iso.homDim (.refl _) ((h.zero e).comp _),comp_zero] at pos
    simp at pos
  | simple X x sx =>
    exact ⟨_,x,sx, ((hs.homDim_pos_iff (simple X x sx)).mp pos).symm⟩
  | prod _ _ y z ih ik =>
    rw [Iso.homDim (.refl _) ((h.prod e y z).comp _),comp_prod,
      homDim_prod_right, Nat.add_pos_iff_pos_or_pos] at pos
    exact pos.elim ih ik

omit hj in
lemma full : Full A where
  simple e _ x sx :=
    ⟨h.continuous e (.of_simple x sx), h.simple e (.of_simple x sx) sx⟩
  exists_iso e Y c sy := by
    obtain ⟨X,x,s,i⟩ := h.exists_pull e (.id _) injective_id
      (fun _ x => h.simple e x) Y c sy
    exact ⟨X,x.1,s,i⟩

omit hj in
lemma onto (Y : FRep ℂ (KF G e)) (c : Y.IsContinuous) :
    ∃ X, Eligible X ∧ (A.row e X).Iso Y := by
  refine c.unitary.semisimple.induction (P := fun Y => Y.IsContinuous →
    ∃ X, Eligible X ∧ (A.row e X).Iso Y) ?_ ?_ ?_ c
  · intro _ _ i ih c
    obtain ⟨X,x,f⟩ := ih (i.isContinuous_iff.mpr c)
    exact ⟨_,x,f.trans i⟩
  · exact fun _ => ⟨_,eligible_zero,h.zero _⟩
  · intro _ _ s _ ih c
    have cx := c.of_embeds (ses_prod ..).embeds
    have cz := c.of_embeds ((ses_prod ..).embeds.trans (prod_comm ..).embeds)
    obtain ⟨X,x,s,i⟩ := h.full.exists_iso e _ cx s
    obtain ⟨_,z,k⟩ := ih cz
    have u := Eligible.of_simple x s
    exact ⟨_,u.prod z,(h.prod e u z).trans (i.prod k)⟩
