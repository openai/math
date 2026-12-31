module

public import OAI.NumberTheory.Langlands.DG.SeqFubini

/-!
# Sequence presentations: fully faithful restriction for realizers

Let P be a class of scripts (sequences in R) containing constants. Let j:R→D
have ScriptCone c, i.e. colimits after j for these scripts. Assume the functor
c.apex (from scripts to D) is a localization, or just that precomposition with
c.apex is fully faithful. Then precomposition with j is fully faithful on
realizers G:D→T (preserving colimits of scripts); lemma `ScriptCone.bijective`.

The constant section enters raw objects as constant scripts, at which c.apex
restricts to j. Thus natural transformations after j determine transformations
after c.apex (between realizers), determined since c.apex tests colimits. And any
transformation after j induces one after c.apex by taking colimits; this thus comes
from a transformation on all objects by the localization assumption; the latter
extends the original as seen at constant scripts.

Instead of talking about the transformations explicitly, the proof checks the
composite (precompose with j, precompose further with scripts and then include into
the cone's constants) is bijective via the given localization and script colimits.
The second step is injective as seen at constant scripts. All reasoning on
transformations here is enhanced.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

open Function

variable {A D : DGCat.{0}} (T : DGCat.{0}) {K : Shape}

/-- Whiskering with a family of sequences, as a functor on enhanced functors. -/
@[instance_reducible]
def whisk (X : Diag K (seq ⤇ D)) :
    (D ⇉ T).Obj ⥤ (K ⤇ seq ⤇ T).Obj :=
  (postFunctor seq D T).h ⋙ (X.pre (seq ⤇ T)).h

lemma whisk_eqn (X : Diag K (seq ⤇ D)) :
    whisk T X = (DG.Family.comp X T).h := by
  unfold whisk
  rw [← Strict.comp_h, pre_postFunctor]

lemma whisk_here (X : Diag K (seq ⤇ D)) :
    whisk T X ⋙ (here K T).h = (((vertZero D).enh.comp X).pre T).h := by
  rw [whisk_eqn, ← Strict.comp_h, Strict.enh_comp]
  unfold here vertZero
  rw [DG.Family.post_vert_comp]

private lemma uncurry_strict_injective {K L : Shape} {D B : DGCat} :
    Injective (fun F : Strict B (K ⤇ L ⤇ D) => (uncurry K L D).comp F) := by
  intro F G e
  have := congrArg ((curry K L D).comp ·) e
  rwa [← Strict.comp_assoc, ← Strict.comp_assoc,
    curry_uncurry, Strict.id_comp, Strict.id_comp] at this

lemma whisk_post (F : Enh A D) (X : Diag K (seq ⤇ A)) :
    whisk T ((F.post seq).comp X) = (F.pre T).h ⋙ whisk T X := by
  rw [whisk_eqn, whisk_eqn, ← Strict.comp_h]
  refine congrArg Strict.h (uncurry_strict_injective ?_)
  beta_reduce
  rw [← Strict.comp_assoc, DG.Family.uncurry_comp, DG.Family.uncurry_comp,
    DGCat.Obj.uncurry_post_comp, DGCat.Obj.comp_pre]

lemma whisk_pre (Y : Enh A (seq ⤇ D)) (X : Diag K A) :
    whisk T Y ⋙ (X.pre (seq ⤇ T)).h = whisk T (Y.comp X) := by
  unfold whisk
  rw [Functor.assoc, ← Strict.comp_h (Y.pre _), DGCat.Obj.comp_pre]

variable {X Y : Diag K (seq ⤇ D)}

section

variable {B C : DGCat.{0}} {x y : Diag K B}

@[instance_reducible]
def preAct (u : x ⟶ y) (F : (B ⇉ C).Obj) : F.comp x ⟶ F.comp y :=
  (F.post K).h.map u

@[instance_reducible]
def preNat (C : DGCat.{0}) (u : x ⟶ y) : (x.pre C).h ⟶ (y.pre C).h where
  app F := preAct u F
  naturality _ _ a := (interchange a u).symm

lemma atV_preAct (P : ∀ {s t : C.Obj}, (s ⟶ t) → Prop)
    (u : x ⟶ y) (F : (B ⇉ C).Obj) (i : K.Obj) :
    P (atV (preAct u F) i) ↔ P (F.h.map (atV u i)) :=
  iff_of_eq (congrArg P (atV_post_enh F u i))

lemma atV_preNat (P : ∀ {s t : C.Obj}, (s ⟶ t) → Prop)
    (u : x ⟶ y) (F : (B ⇉ C).Obj) (i : K.Obj) :
    P (atV ((preNat C u).app F) i) ↔ P (F.h.map (atV u i)) :=
  atV_preAct P u F i

end

@[instance_reducible]
def whiskNat (u : X ⟶ Y) : whisk T X ⟶ whisk T Y :=
  Functor.whiskerLeft (postFunctor seq D T).h (preNat _ u)

lemma atV_whiskNat (P : ∀ {s t : (seq ⤇ T).Obj}, (s ⟶ t) → Prop)
    (u : X ⟶ Y) (F : (D ⇉ T).Obj) (i : K.Obj) :
    P (atV ((whiskNat T u).app F) i) ↔ P ((F.post seq).h.map (atV u i)) :=
  atV_preNat P u ((postFunctor seq D T).h.obj F) i

section

variable {M N C E : Type*} [Category* M] [Category* N] [Category* C] [Category* E]

lemma restrict_criterion (p : M ⥤ N) (i : N ⥤ C)
    {x q : M ⥤ C} (u : x ⟶ q) (e : x = p ⋙ i)
    (w : C ⥤ E) (G H : M)
    (hw : (i ⋙ w).Faithful)
    (hi : IsIso (w.map (u.app H)))
    (test : Test (u.app G) (q.obj H))
    (hq : Bijective (fun a : G ⟶ H => q.map a)) :
    Bijective (fun a : G ⟶ H => p.map a) := by
  subst x
  let r (b : p.obj G ⟶ p.obj H) := i.map b ≫ u.app H
  have inj : Injective r := by
    intro b c h
    apply (i ⋙ w).map_injective
    change w.map (i.map b) = w.map (i.map c)
    apply (cancel_mono (w.map (u.app H))).mp
    erw [← w.map_comp, ← w.map_comp]
    exact congrArg (w.map ·) h
  have k : Bijective (r ∘ (fun a : G ⟶ H => p.map a)) := by
    have : r ∘ (fun a : G ⟶ H => p.map a) = fun a => u.app G ≫ q.map a :=
      funext (fun a => u.naturality a)
    rw [this]
    unfold Test at test
    exact test.comp hq
  refine ⟨fun _ _ h => k.1 (congrArg r h), fun b => ?_⟩
  obtain ⟨a,h⟩ := k.2 (r b)
  exact ⟨a, inj h⟩

lemma bijective_of_post (F : M ⥤ N) (G : N ⥤ C) (X Y : M)
    (h : Bijective (fun a : X ⟶ Y => (F ⋙ G).map a))
    (g : Bijective (fun b : F.obj X ⟶ F.obj Y => G.map b)) :
    Bijective (fun a : X ⟶ Y => F.map a) :=
  (g.of_comp_iff' _).mp h

lemma bij_of_full_faithful (F : M ⥤ N) [F.Full] [F.Faithful] (X Y : M) :
    Bijective (fun a : X ⟶ Y => F.map a) :=
  ⟨F.map_injective, F.map_surjective⟩

end

end OAI.NumberTheory.Langlands.DG.seq

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

open Function

variable {R D T : DGCat.{0}} {P : Diag seq R → Prop}

/--
A section encoding constant scripts.
-/
structure Enter (P : Diag seq R → Prop) where
  raw : Enh R (Scripts P)
  flat : Flat ((inputs P).enh.comp raw)
  value : (vertZero R).enh.comp ((inputs P).enh.comp raw) = R.eta

lemma enter_exists (hp : ∀ n X, Stops n X → P X) : Nonempty (Enter P) := by
  have h : ∃ X : Enh R (seq ⤇ R),
      Flat X ∧ (vertZero R).enh.comp X = R.eta := by
    refine ⟨(swapDiag seq R.bar R).obj (const R.eta), fun i => ?_, ?_⟩
    · rw [ob_swap]
      exact (isConst_const _).post _
    · rw [Strict.enh_comp]
      exact post_vert_swap_obj (const R.eta) (0:ℕ)
  obtain ⟨X,hX,e⟩ := h
  have h : ∀ i, P (X.ob i) := fun i => hp 0 _ (fun j _ => hX i j)
  obtain ⟨a,ha⟩ := Diag.factor_full P X h
  have w : (inputs P).enh.comp a = X := ((inputs P).enh_comp _).trans ha
  clear ha
  subst X
  exact ⟨⟨a,hX,e⟩⟩

lemma Enter.faithful (a : Enter P) (T : DGCat.{0}) :
    (whisk T (inputs P).enh ⋙ (a.raw.pre (seq ⤇ T)).h).Faithful := by
  suffices ((whisk T (inputs P).enh ⋙ (a.raw.pre (seq ⤇ T)).h) ⋙
      (here R.bar T).h).Faithful from Functor.Faithful.of_comp _ (here R.bar T).h
  rw [whisk_pre, whisk_here, a.value, DGCat.Obj.eta_pre, Strict.id_h]
  infer_instance

lemma IsColim.iso_of_const {X Y : Diag seq D} {u : X ⟶ Y}
    (hu : IsColim u) (hx : IsConst X) : IsIso u := by
  obtain ⟨v,e⟩ := (hu.universal X hx).2 (𝟙 X)
  refine ⟨⟨v,e,(hu.universal _ hu.isConst).1 ?_⟩⟩
  change u ≫ v = _ at e
  change u ≫ v ≫ u = u ≫ 𝟙 _
  rw [← Category.assoc,e, Category.id_comp,Category.comp_id]

variable {j : Enh R D}

lemma perform_ob (x : (Scripts P).Obj) : (perform P j).ob x = j.comp x.1 := rfl

lemma Realizes.perform {G : Enh D T} (h : Realizes P j G) (x : (Scripts P).Obj)
    (Y : Diag seq D) :
    ∀ u : (perform P j).ob x ⟶ Y, IsColim u → IsColim ((G.post seq).h.map u) := by
  rw [perform_ob]
  exact h x.1 x.2 Y

lemma ScriptCone.whisk_colim (c : ScriptCone P j) {G : Enh D T}
    (h : Realizes P j G) (x : (Scripts P).Obj) :
    IsColim (atV ((whiskNat T c.u).app G) x) :=
  (atV_whiskNat T IsColim c.u G x).mpr (h.perform x _ _ (c.colim x))

lemma ScriptCone.enter_iso (c : ScriptCone P j) (a : Enter P) (H : Enh D T) :
    IsIso ((a.raw.pre (seq ⤇ T)).h.map ((whiskNat T c.u).app H)) := by
  refine isIso_of_atV _ (fun i => ?_)
  rw [atV_pre]
  apply (atV_whiskNat T (fun f => IsIso f) c.u H (a.raw.ob i)).mpr
  have hx : IsConst ((perform P j).ob (a.raw.ob i)) := (a.flat i).comp j
  have := (c.colim _).iso_of_const hx
  exact (H.post seq).h.map_isIso _

lemma ScriptCone.bijective [Stable T] (c : ScriptCone P j) (a : Enter P)
    [(c.apex.pre T).h.Full] [(c.apex.pre T).h.Faithful]
    (G H : Enh D T) (g : Realizes P j G) (h : Realizes P j H) :
    Bijective (fun u : G ⟶ H => (j.pre T).h.map u) := by
  have y : Flat ((whisk T c.Y).obj G) := fun x => (c.whisk_colim g x).isConst
  have z : Flat ((whisk T c.Y).obj H) := fun x => (c.whisk_colim h x).isConst
  apply restrict_criterion (j.pre T).h (whisk T (inputs P).enh)
    (whiskNat T c.u) (whisk_post T j _) (a.raw.pre (seq ⤇ T)).h G H
    (a.faithful T) (c.enter_iso a H) (test_pointwise (c.whisk_colim g) z)
  apply bijective_of_post (whisk T c.Y) (here _ T).h G H _ (y.bij _)
  rw [whisk_here]
  exact bij_of_full_faithful (c.apex.pre T).h G H

lemma vertZero_post {A : DGCat.{0}} (F : Enh A D) :
    (vertZero D).enh.comp (F.post seq) = F.comp (vertZero A).enh := by
  rw [Strict.enh_comp]
  exact F.vert_post _

lemma Enter.on_perform (a : Enter P) (j : Enh R D) :
    (vertZero D).enh.comp ((perform P j).comp a.raw) = j := by
  unfold perform
  rw [DGCat.Obj.comp_assoc (j.post seq), ← DGCat.Obj.comp_assoc, vertZero_post,
    DGCat.Obj.comp_assoc,a.value,DGCat.Obj.comp_eta]

private lemma entered_iso {X Y : Enh (Scripts P) (seq ⤇ D)} (u : X ⟶ Y) (a : Enter P)
    (hu : ∀ i, IsIso (atV u (a.raw.ob i))) :
    Nonempty (Y.comp a.raw ≅ X.comp a.raw) := by
  have : IsIso ((a.raw.pre (seq ⤇ D)).h.map u) :=
    isIso_of_atV _ (fun i => by rw [atV_pre]; exact hu i)
  exact ⟨(asIso ((a.raw.pre (seq ⤇ D)).h.map u)).symm⟩

lemma ScriptCone.enter (c : ScriptCone P j) (a : Enter P) :
    Nonempty (c.apex.comp a.raw ≅ j) := by
  have h := entered_iso c.u a (fun i => (c.colim _).iso_of_const ((a.flat i).comp j))
  unfold apex
  rw [DGCat.Obj.comp_assoc]
  have k := ((vertZero D).enh.post R.bar).h.mapIso h.some
  exact ⟨k ≪≫ eqToIso (a.on_perform j)⟩

end OAI.NumberTheory.Langlands.DG.seq
