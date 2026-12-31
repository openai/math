module

public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
public import OAI.NumberTheory.Langlands.AG.ZariskiDefs
public import OAI.NumberTheory.Langlands.AG.ChowSupport
public import OAI.NumberTheory.Langlands.AG.BivBasic

/-!
# Equivariant operations with support

Elementary approach via groupoid presentations. No stacks or coherence
theorems needed.

For a groupoid in spaces and (in applications) closed invariant subset,
an EO is a rule for all maps from spaces to the groupoid allowing
Zariski-local choices. It returns an operation on the corresponding
closed subset. The family must respect base-change along test maps,
compatible up to natural transformation of local presentations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}


namespace EO

/-- A test includes its support; no canonical preimages required here. -/
structure Test (G : GD X) (s : Set X.Pt) where
  space : Space k
  U : Space k
  cover : U ⟶ space
  surj : ZarSurj cover
  f : U ⟶ X
  map : GD.Map (GD.pair cover) G f
  locus : Set space.Pt
  cart : ptMap cover ⁻¹' locus = ptMap f ⁻¹' s

def Test.Over {s} (t u : Test G s) (f : t.space ⟶ u.space) :=
  ∃ (v : t.U ⟶ u.U) (h : v ≫ u.cover = t.cover ≫ f),
    Nonempty (GD.Transform t.map ((GD.pairMap h).trans u.map))

variable [BM (Space k)] [Biv (Space k)] {s : Set X.Pt}

abbrev Family (G : GD X) (s : Set X.Pt) :=
  (t : Test G s) → Op (locus.incl t.locus)

def Compatible (a : Family G s) : Prop :=
  ∀ ⦃t u : Test G s⦄ ⦃f : t.space ⟶ u.space⦄, t.Over u f →
    ∀ ⦃g⦄ (b : IsPullback g (locus.incl t.locus) (locus.incl u.locus) f),
      (a u).base b = a t

def moduleOf (G : GD X) (s : Set X.Pt) : Submodule ℚ (Family G s) where
  carrier := {a | Compatible a}
  zero_mem' _ _ _ _ _ b := map_zero (Op.baseₗ b)
  add_mem' {_ _} hx hy _ _ _ h _ b := (map_add (Op.baseₗ b) ..).trans
    (congrArg₂ (· + ·) (hx h b) (hy h b))
  smul_mem' _ _ hx _ _ _ h _ b := (map_smul (Op.baseₗ b) ..).trans (congrArg _ (hx h b))

end EO

variable [BM (Space k)] [Biv (Space k)]

abbrev EO (G : GD X) (s : Set X.Pt) := ↥(EO.moduleOf G s)


namespace EO

variable {s : Set X.Pt}

def eval (t : Test G s) : EO G s →ₗ[ℚ] Op (locus.incl t.locus) where
  toFun a := a.1 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mk (a : Family G s) (h : Compatible a) : EO G s := ⟨a,h⟩

@[simp] lemma eval_mk (t : Test G s) (a : Family G s) (h : Compatible a) :
    eval t (mk a h) = a t := rfl

lemma ext {a b : EO G s} (h : ∀ t, eval t a = eval t b) : a = b :=
  Subtype.ext (funext h)

lemma base {t u : Test G s} {f : t.space ⟶ u.space} (a : EO G s)
    (h : t.Over u f)
    {g} (b : IsPullback g (locus.incl t.locus) (locus.incl u.locus) f) :
    (eval u a).base b = eval t a := a.2 h b

def HasDegree (a : EO G s) (i : ℤ) := ∀ t, (eval t a).HasDegree i

end EO

namespace EO

variable {s : Set X.Pt} {s' : Set Y.Pt} {s'' : Set Z.Pt}
  {f f' : X ⟶ Y} {g : Y ⟶ Z}

def Test.post (t : Test G s) (a : GD.Map G H f) (h : ptMap f ⁻¹' s' = s) : Test H s' :=
  { t with
    f := t.f ≫ f, map := t.map.trans a, cart := by
      ext z
      subst s; rw [t.cart]
      simp only [Set.mem_preimage,ptMap_comp] }

omit [BM (Space k)] [Biv (Space k)] in
lemma Test.Over.post {t u : Test G s} {l : t.space ⟶ u.space} (r : t.Over u l)
    (a : GD.Map G H f) (h : ptMap f ⁻¹' s' = s) :
    (t.post a h).Over (u.post a h) l := by
  obtain ⟨v,w,⟨e⟩⟩ := r
  exact ⟨v,w,⟨e.post a⟩⟩

def pull (a : GD.Map G H f) (h : ptMap f ⁻¹' s' = s) : EO H s' →ₗ[ℚ] EO G s where
  toFun x := mk (fun t => eval (t.post a h) x)
    (fun _ _ _ e _ b => base x (e.post a h) b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eval_pull (t : Test G s) (a : GD.Map G H f) (h : ptMap f ⁻¹' s' = s) (x) :
    eval t (pull a h x) = eval (t.post a h) x := rfl


lemma pull_trans (a : GD.Map G H f) (b : GD.Map H I g)
    (h : ptMap f ⁻¹' s' = s) (i : ptMap g ⁻¹' s'' = s')
    (j : ptMap (f ≫ g) ⁻¹' s'' = s) (x : EO I s'') :
    pull (a.trans b) j x = pull a h (pull b i x) := rfl

lemma pull_refl (h : ptMap (𝟙 X) ⁻¹' s = s) (x : EO G s) :
    pull (GD.refl G) h x = x := rfl

lemma pull_eq {a : GD.Map G H f} {a' : GD.Map G H f'} (e : GD.Transform a a')
    (h : ptMap f ⁻¹' s' = s) (h' : ptMap f' ⁻¹' s' = s) :
    pull a h = pull a' h' := by
  refine LinearMap.ext fun x => ext fun t => ?_
  have z : (t.post a h).Over (t.post a' h') (𝟙 _) := ⟨𝟙 _,rfl,⟨e.pre _⟩⟩
  exact (base x z (.id_horiz _)).symm.trans (Op.base_id _)

lemma HasDegree.pull (a : GD.Map G H f) (h : ptMap f ⁻¹' s' = s)
    {x : EO H s'} {i} (hx : HasDegree x i) : HasDegree (pull a h x) i :=
  fun t => hx (t.post a h)

end EO
end OAI.NumberTheory.Langlands.AG
