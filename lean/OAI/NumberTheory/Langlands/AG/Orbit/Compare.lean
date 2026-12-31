module

public import OAI.NumberTheory.Langlands.AG.Orbit.Fork
public import OAI.NumberTheory.Langlands.PerfectionPullback

/-!
# Comparing probes through perfection
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}

variable {S T X Y Z : Nest G}
variable {s : Set S.space.Pt} {t : Set T.space.Pt}
variable {u : Set X.space.Pt} {v : Set Y.space.Pt}
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

/-- A perfection diagram, characterized representably on perfect spaces. -/
structure Displays {U V : Space k} (f : U ⟶ V) : Prop where
  src : IsPerfect p U
  hom (T : Space k) [IsPerfect p T] : Function.Bijective (fun a : T ⟶ U => a ≫ f)

namespace Displays

open Langlands

variable {U V : Space k}

lemma refl (U : Space k) [IsPerfect p U] : Displays p (𝟙 U) :=
  ⟨inferInstance, fun _ _ => Function.bijective_id⟩

variable {p} {f : U ⟶ V}

lemma iso (d : Displays p f) [IsPerfect p U] : IsIso (perfection.homLift p f) := by
  obtain ⟨g, e⟩ := (d.hom _).2 (perfection.proj p V)
  change g ≫ f = _ at e
  refine ⟨g, (d.hom _).1 ?_, perfection.hom_ext p ?_⟩
  · simp only [Category.assoc, e, perfection.homLift_proj, Category.id_comp]
  · rw [Category.assoc, perfection.homLift_proj, e, Category.id_comp]

lemma of_iso [IsPerfect p U] (h : IsIso (perfection.homLift p f)) : Displays p f := by
  set j := perfection.homLift p f
  have e : j ≫ perfection.proj p V = f := rfl
  refine ⟨inferInstance, fun T _ => ⟨?_, ?_⟩⟩
  · intro a b g
    rw [← cancel_mono j]
    apply perfection.hom_ext p
    rw [Category.assoc, Category.assoc, e]
    exact g
  · intro a
    refine ⟨perfection.homLift p a ≫ inv j, ?_⟩
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc]
    conv_lhs => rhs; rw [← e, IsIso.inv_hom_id_assoc]
    rfl

lemma pb [IsPerfect p B] {U' V' L M : Space k} {f' : U' ⟶ V'}
    (df : Displays p f) (df' : Displays p f')
    {u : U ⟶ B} {u' : U' ⟶ B} {v : V ⟶ B} {v' : V' ⟶ B}
    {a : L ⟶ U} {a' : L ⟶ U'} {b : M ⟶ V} {b' : M ⟶ V'} {m : L ⟶ M}
    (sx : IsPullback a a' u u') (sy : IsPullback b b' v v')
    (i : f ≫ v = u) (i' : f' ≫ v' = u')
    (e : m ≫ b = a ≫ f) (e' : m ≫ b' = a' ≫ f') : Displays p m := by
  have := df.src; have := df'.src
  refine ⟨sx.isPerfect p, fun T _ => ⟨?_, ?_⟩⟩
  · intro j k r
    exact sx.hom_ext ((df.hom _).1 (by
      simpa only [Category.assoc, e] using congrArg (· ≫ b) r))
      ((df'.hom _).1 (by simpa only [Category.assoc, e'] using congrArg (· ≫ b') r))
  · intro j
    obtain ⟨c, hc⟩ := (df.hom _).2 (j ≫ b)
    obtain ⟨d, hd⟩ := (df'.hom _).2 (j ≫ b')
    change c ≫ f = _ at hc
    change d ≫ f' = _ at hd
    have comm : c ≫ u = d ≫ u' := by
      rw [← i, ← i', ← Category.assoc, ← Category.assoc d, hc, hd,
        Category.assoc, sy.w, Category.assoc]
    refine ⟨sx.lift c d comm, sy.hom_ext ?_ ?_⟩
    · rw [Category.assoc, e, ← Category.assoc, sx.lift_fst, hc]
    · rw [Category.assoc, e', ← Category.assoc, sx.lift_snd, hd]

end Displays

variable {p}

variable {P Q : Probe G} (b : P.self ⟶ Q.self)

def zip (f : X ⟶ Y) : P.on X ⟶ Q.on Y :=
  Q.pair (P.see X ≫ b) (P.proj X ≫ f)

@[reassoc (attr := simp)] lemma zip_proj (f : X ⟶ Y) :
    zip b f ≫ Q.proj Y = P.proj X ≫ f := rfl

@[reassoc (attr := simp)] lemma zip_see (f : X ⟶ Y) :
    zip b f ≫ Q.see Y = P.see X ≫ b := Q.pair_see ..

variable {f : X ⟶ Y}

lemma zip_display [IsPerfect p B] (hb : Displays p b.obj) (hf : Displays p f.obj) :
    Displays p (zip b f).obj :=
  Displays.pb hb hf (P.square X) (Q.square Y) b.objs f.objs
    (congrArg Nest.Hom.obj (zip_see b f)) rfl

lemma zip_cart (hf : f.map.Cart) : (zip b f).map.Cart :=
  GD.Map.Cart.of_trans (D := (Q.proj Y).map) ((P.cart X).trans hf) (Q.cart Y)

lemma zip_fits (h : Fits f u v) : Fits (zip b f) (P.shade X u) (Q.shade Y v) :=
  Fits.of_trans (by rw [zip_proj]; exact (P.fits X u).trans h) (Q.fits Y v)

lemma zip_second (f : X ⟶ Y) :
    zip b (zip b f) ≫ Q.second Y = P.second X ≫ zip b f :=
  Q.ext (by simp [Probe.second]) rfl

end Orbit
end OAI.NumberTheory.Langlands.AG
