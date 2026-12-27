module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelRig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BatchAdj

/-!
# Batches of lifts

Suppose given a batch adjunction pair (`BatchAdj`) between sensing categories
`C` (narrow), `D` (spread): pull `p`, total `t`.

* Two rigs at the bottom, paired with rigs of their pulls at the top,
  have property `Resums` if lifting a family of arrows (top) implies lifting
  their sum (bottom).
* Given rigs at the top, `Cover f` is the batch analogue of `LSE`: the row of
  lifted arrows `f` is split epi with lifting section column.
  We won't usually need a rig for the total itself.
* A `BatchAdj.Hom` for the sensing functors ensures `Resums` (and constructs
  a total rig). In practice we realize this stronger hom only for concentrated
  rigs, and get `Resums` for rigs LIso-equivalent to those.
* Given any rig of a total, lifting inclusion/projection imply lifting of
  row/column morphisms via `Resums`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

variable {C D : Type*} [Category* C] [Category* D] {p : C ⥤ D} {t : D ⥤ C}
    (a : BatchAdj p t)

namespace BatchAdj

variable {x y z : C}

@[reassoc]
lemma sum_post (f : p.obj x ⟶ p.obj y) (g : y ⟶ z) :
    a.sum f ≫ g = a.sum (f ≫ p.map g) := by
  simp [sum, fold_nat]

@[reassoc]
lemma sum_pre (f : x ⟶ y) (g : p.obj y ⟶ p.obj z) :
    f ≫ a.sum g = a.sum (p.map f ≫ g) := by
  simp [sum, diag_nat_assoc]

lemma sum_proj (w : D) (f : w ⟶ p.obj x) :
    a.sum (a.proj w ≫ f) = a.desc f := by
  simp [sum, desc_eq]

lemma sum_incl (w : D) (f : p.obj x ⟶ w) :
    a.sum (f ≫ a.incl w) = a.lift f := by
  simp [sum, lift_eq]

end BatchAdj

namespace P4.Rig

variable {P Q : Type*} [Category* P] [Category* Q] {F : P ⥤ C} {G : Q ⥤ D}
    {x y : C} {z : D}

def Resums (u : Rig F x) (v : Rig F y) (U : Rig G (p.obj x)) (V : Rig G (p.obj y)) :
    Prop :=
  ∀ f, U.Lift V f → u.Lift v (a.sum f)

structure Cover (W : Rig G z) (U : Rig G (p.obj x)) (f : z ⟶ p.obj x) : Prop where
  lift : W.Lift U f
  section_ : ∃ g, U.Lift W g ∧ a.sum (g ≫ f) = 𝟙 _

variable {a} {u : Rig F x} {v : Rig F y} {U : Rig G (p.obj x)} {V : Rig G (p.obj y)}
    {W : Rig G z} {f : z ⟶ p.obj x}

lemma Cover.epi (h : Cover a W U f) : IsSplitEpi (a.desc f) :=
  let ⟨g, _, e⟩ := h.section_
  IsSplitEpi.mk' ⟨a.lift g, by rw [a.lift_desc, e]⟩

lemma Cover.test (h : Cover a W U f) (s : Resums a u v U V)
    {k : x ⟶ y} (hk : W.Lift V (f ≫ p.map k)) : u.Lift v k := by
  obtain ⟨g, hg, e⟩ := h.section_
  refine (s _ (hg.comp hk)).congr ?_
  rw [← Category.assoc, ← a.sum_post, e, Category.id_comp]

lemma Cover.pre {z' : D} {W' : Rig G z'} (h : Cover a W U f)
    {k} (hk : W'.LSE W k) : Cover a W' U (k ≫ f) := by
  obtain ⟨g, hg, e⟩ := h.section_
  obtain ⟨l, hl, el⟩ := hk.exists_sec
  exact ⟨hk.lift.comp h.lift, _, hg.comp hl,
    by rw [Category.assoc, reassoc_of% el, e]⟩

lemma Cover.post (h : Cover a W U f) {k : x ⟶ y} {l : y ⟶ x}
    (hk : U.Lift V (p.map k)) (hl : V.Lift U (p.map l)) (e : l ≫ k = 𝟙 y) :
    Cover a W V (f ≫ p.map k) := by
  obtain ⟨g, hg, eg⟩ := h.section_
  refine ⟨h.lift.comp hk, _, hl.comp hg, ?_⟩
  rw [Category.assoc, ← a.sum_pre, ← Category.assoc g, ← a.sum_post, eg,
    Category.id_comp, e]

lemma Cover.replace {W' : Rig G z} {U' : Rig G (p.obj x)}
    (h : Cover a W U f)
    (hW : W.LIso W' (.refl _)) (hU : U.LIso U' (.refl _)) :
    Cover a W' U' f := by
  obtain ⟨g, hg, e⟩ := h.section_
  exact ⟨h.lift.replace hW hU, g, hg.replace hU hW, e⟩

lemma Resums.replace {u' : Rig F x} {v' : Rig F y}
    {U' : Rig G (p.obj x)} {V' : Rig G (p.obj y)}
    (h : Resums a u v U V)
    (hu : u.LIso u' (.refl _)) (hv : v.LIso v' (.refl _))
    (hU : U.LIso U' (.refl _)) (hV : V.LIso V' (.refl _)) :
    Resums a u' v' U' V' :=
  fun _ hf => (h _ (hf.replace hU.symm hV.symm)).replace hu hv

lemma Resums.post
    {P₀ Q₀ : Type*} [Category* P₀] [Category* Q₀] {I : P₀ ⥤ P} {J : Q₀ ⥤ Q} [J.Full]
    {u : Rig (I ⋙ F) x} {v : Rig (I ⋙ F) y}
    {U : Rig (J ⋙ G) (p.obj x)} {V : Rig (J ⋙ G) (p.obj y)}
    (h : Resums a u v U V) : Resums a u.post v.post U.post V.post :=
  fun _ hf => (h _ (lift_post_iff.mp hf)).post

section Total

variable (a) (W) (T : Rig G (p.obj (t.obj z)))

structure Spans : Prop where
  incl : W.Lift T (a.incl z)
  proj : T.Lift W (a.proj z)

variable {a W T} {r : Rig F (t.obj z)}

lemma Spans.cover (h : Spans a W T) :
    Cover a W T (a.incl z) := by
  refine ⟨h.incl, _, h.proj, ?_⟩
  rw [a.sum_proj]
  simpa using a.desc_incl_pull (𝟙 (t.obj z))

lemma Spans.desc (h : Spans a W T) (s : Resums a r u T U)
    (hf : W.Lift U f) : r.Lift u (a.desc f) :=
  (s _ (h.proj.comp hf)).congr (a.sum_proj ..)

lemma Spans.col (h : Spans a W T) (s : Resums a u r U T)
    {g} (hg : U.Lift W g) : u.Lift r (a.lift g) :=
  (s _ (hg.comp h.incl)).congr (a.sum_incl ..)

lemma Spans.replace {W' : Rig G z} {T' : Rig G (p.obj (t.obj z))}
    (h : Spans a W T)
    (hW : W.LIso W' (.refl _)) (hT : T.LIso T' (.refl _)) :
    Spans a W' T' :=
  ⟨h.incl.replace hW hT, h.proj.replace hT hW⟩

lemma Spans.post
    {Q₀ : Type*} [Category* Q₀] {J : Q₀ ⥤ Q}
    {W : Rig (J ⋙ G) z} {T : Rig (J ⋙ G) (p.obj (t.obj z))}
    (h : Spans a W T) : Spans a W.post T.post :=
  ⟨h.incl.post, h.proj.post⟩

end Total

section Hom

variable {q : P ⥤ Q} {s : Q ⥤ P} {b : BatchAdj q s}
    (H : b.Hom a F G)

lemma ap_sum (k : q.obj u.rep ⟶ q.obj v.rep) :
    u.ap v (b.sum k) =
      a.sum ((u.push H.pullIso).ap (v.push H.pullIso) k) := by
  unfold ap
  rw [H.map_sum, a.sum_post, a.sum_pre]
  congr 1
  change p.map u.iso.inv ≫ ((H.pull u.rep).inv ≫ G.map k ≫ (H.pull v.rep).hom) ≫
      p.map v.iso.hom =
    (p.map u.iso.inv ≫ (H.pull u.rep).inv) ≫ G.map k ≫ (H.pull v.rep).hom ≫ _
  simp

lemma resums (u : Rig F x) (v : Rig F y) :
    Resums a u v (u.push H.pullIso) (v.push H.pullIso) := by
  rintro _ ⟨k, rfl⟩
  exact ⟨_, ap_sum H k⟩

lemma spans (W : Rig G z) :
    Spans a W ((W.push H.totalIso).push H.pullIso) := by
  refine ⟨⟨b.incl _, ?_⟩, b.proj _, ?_⟩ <;> rw [ap_eq_iff]
  · change G.map (b.incl W.rep) ≫ (H.pull _).hom ≫
        p.map ((H.total _).hom ≫ t.map W.iso.hom) = W.iso.hom ≫ a.incl z
    rw [p.map_comp, H.incl_assoc, a.incl_nat]
  · change G.map (b.proj W.rep) ≫ W.iso.hom =
      ((H.pull _).hom ≫ p.map ((H.total _).hom ≫ t.map W.iso.hom)) ≫ a.proj z
    rw [p.map_comp, Category.assoc, Category.assoc, a.proj_nat, H.proj_assoc]

end Hom

section Map

variable {D' : Type*} [Category* D'] {Q' : Type*} [Category* Q']
    {G' : Q' ⥤ D'} {K : D ⥤ D'}
    {C' : Type*} [Category* C'] {p' : C' ⥤ D'} {t' : D' ⥤ C'}
    {a' : BatchAdj p' t'} {L : C ⥤ C'}
    (H : a.Hom a' L K)

lemma Cover.map_sum
    {W' : Rig G' (K.obj z)}
    {U' : Rig G' (p'.obj (L.obj x))}
    (h : Cover a W U f)
    (e : K.obj (p.obj x) ≅ p'.obj (L.obj x))
    (hs : ∀ k, L.map (a.sum k) = a'.sum (e.inv ≫ K.map k ≫ e.hom))
    (h₁ : ∀ k, W.Lift U k → W'.Lift U' (K.map k ≫ e.hom))
    (h₂ : ∀ k, U.Lift W k → U'.Lift W' (e.inv ≫ K.map k)) :
    Cover a' W' U' (K.map f ≫ e.hom) := by
  obtain ⟨g, hg, eq⟩ := h.section_
  refine ⟨h₁ _ h.lift, _, h₂ _ hg, ?_⟩
  rw [Category.assoc, ← K.map_comp_assoc, ← hs, eq, L.map_id]

lemma Cover.map
    {W' : Rig G' (K.obj z)}
    {U' : Rig G' (p'.obj (L.obj x))}
    (h : Cover a W U f)
    (h₁ : ∀ k, W.Lift U k → W'.Lift U' (K.map k ≫ (H.pull x).hom))
    (h₂ : ∀ k, U.Lift W k → U'.Lift W' ((H.pull x).inv ≫ K.map k)) :
    Cover a' W' U' (K.map f ≫ (H.pull x).hom) :=
  h.map_sum _ H.map_sum h₁ h₂

/-- Passing span data to the target of a batch comparison. -/
lemma Spans.map
    {T : Rig G (p.obj (t.obj z))}
    {W' : Rig G' (K.obj z)}
    {T' : Rig G' (p'.obj (L.obj (t.obj z)))}
    {S' : Rig G' (p'.obj (t'.obj (K.obj z)))}
    (h : Spans a W T)
    (he : T'.LIso S' (p'.mapIso (H.total z)))
    (h₁ : ∀ k, W.Lift T k → W'.Lift T' (K.map k ≫ (H.pull _).hom))
    (h₂ : ∀ k, T.Lift W k → T'.Lift W' ((H.pull _).inv ≫ K.map k)) :
    Spans a' W' S' := by
  refine ⟨((h₁ _ h.incl).comp he.hom).congr ?_, (he.inv.comp (h₂ _ h.proj)).congr ?_⟩
  · rw [Functor.mapIso_hom, Category.assoc, H.incl]
  · rw [Functor.mapIso_inv, ← H.proj, Iso.inv_hom_id_assoc]
    simp

end Map

end P4.Rig
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
