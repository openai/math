module

public import OAI.NumberTheory.Langlands.AG.EO.Focus

/-!
# Products on supported EO
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace EO

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}
variable {S T U : Space k}
variable [ChowBM k] [Biv (Space k)]

variable {s t : Set X.Pt} {w : Set (locus t).Pt}

lemma compatible_of_profile
    (a : ∀ {S} (P : Profile G S) {u}, P.Cut s u → SupOp u)
    (hs : G.Stable s)
    (ha : ∀ {S T} (P : Profile G S) (Q : Profile G T) {f}, P.Over Q f →
      ∀ {u v} (e : P.Cut s u) (e' : Q.Cut s v) (r : ptMap f ⁻¹' v = u),
        SupOp.pull f r (a Q e') = a P e) :
    Compatible (fun U => a U.profile U.cut) := by
  intro T U f o g sq
  change T.profile.Over U.profile f at o
  rw [← SupOp.pull_eq f (o.cut hs T.cut U.cut) sq]
  exact ha _ _ o _ _ _

def Enlarges (h : s ⊆ t) (F : EO G s →ₗ[ℚ] EO G t) : Prop :=
  ∀ {S} (P : Profile G S) {u v}
    (e : P.Cut s u) (e' : P.Cut t v) (x),
    P.act e' (F x) = SupOp.enlarge (e.mono e' h) (P.act e x)

/-- Support enlargement. -/
def enlarge (h : s ⊆ t) : EO G s →ₗ[ℚ] EO G t := Classical.epsilon (Enlarges h)

def Binds (h : w ⊆ ptMap (incl t) ⁻¹' s)
    (F : EO G t →ₗ[ℚ] EO (G.restrict (incl t)) w →ₗ[ℚ] EO G s) : Prop :=
  ∀ {S} (P : Profile G S) {u v z}
      (e : P.Cut s u) (d : P.Cut t v) (c : (P.focus d).Cut w z) x y,
    P.act e (F x y) = SupOp.bind (c.mono (d.focus e) h) (P.act d x) ((P.focus d).act c y)

/-- Feed one supported operation into a second on its support. -/
def bind (h : w ⊆ ptMap (incl t) ⁻¹' s) :
    EO G t →ₗ[ℚ] EO (G.restrict (incl t)) w →ₗ[ℚ] EO G s :=
  Classical.epsilon (Binds h)

omit [ChowBM k] [Biv (Space k)] in
lemma inter_pre {u : Set X.Pt} (h : t ∩ u ⊆ s) :
    ptMap (incl t) ⁻¹' u ⊆ ptMap (incl t) ⁻¹' s := fun x hx => h ⟨mem x,hx⟩

def mul {u : Set X.Pt} (h : t ∩ u ⊆ s) : EO G t →ₗ[ℚ] EO G u →ₗ[ℚ] EO G s :=
  (bind (inter_pre h)).compl₂ (pull (G.restrictMap (incl t)) rfl)

lemma mul_apply {u : Set X.Pt} (h : t ∩ u ⊆ s) (x : EO G t) (y) :
    mul h x y = bind (inter_pre h) x (pull (G.restrictMap (incl t)) rfl y) := rfl

variable [BMLaws (Space k)] [CycleAPI k]

lemma act_enlarge (hs : Support G s) (ht : Support G t) (h : s ⊆ t)
    {S} (P : Profile G S) {u v} (e : P.Cut s u) (d : P.Cut t v) (x) :
    P.act d (enlarge h x) = SupOp.enlarge (e.mono d h) (P.act e x) := by
  refine Classical.epsilon_spec (p := Enlarges (G := G) h) ?_ P e d x
  let a {S} (P : Profile G S) {v} (d : P.Cut t v) :=
    (SupOp.enlarge ((P.cut hs.stable).mono d h)).comp (P.act (P.cut hs.stable))
  let f (x) : EO G t := mk _ (compatible_of_profile (fun P _ d => a P d x) ht.stable (by
    intro S T P Q f o _ _ d d' r
    have e := P.cut hs.stable
    have e' := Q.cut hs.stable
    dsimp only [a, LinearMap.comp_apply]
    rw [SupOp.pull_enlarge (e'.closed hs.closed) (d'.closed ht.closed) _ f (o.cut hs.stable e e')
      r (e.mono d h), o.act e e']))
  let F : EO G s →ₗ[ℚ] EO G t :=
    ⟨⟨f,fun _ _ => ext fun T => map_add (a _ T.cut) _ _⟩,
      fun _ _ => ext fun T => map_smul (a _ T.cut) _ _⟩
  refine ⟨F, ?_⟩
  intro S P u v e d x
  obtain rfl := e.unique (P.cut hs.stable)
  rfl

lemma act_bind (hs : Support G s) (ht : Support G t) (hw : Support (G.restrict (incl t)) w)
    (h : w ⊆ ptMap (incl t) ⁻¹' s)
    (P : Profile G S) {u v z} (e : P.Cut s u) (d : P.Cut t v) (c : (P.focus d).Cut w z)
    (x) (y) :
    P.act e (bind h x y) = SupOp.bind (c.mono (d.focus e) h) (P.act d x) ((P.focus d).act c y) := by
  refine Classical.epsilon_spec (p := Binds (G := G) h) ?_ P e d c x y
  let a {S} (P : Profile G S) {u} (e : P.Cut s u) :=
    let d := P.cut ht.stable
    let c := (P.focus d).cut hw.stable
    (((SupOp.bind (c.mono (d.focus e) h)).comp (P.act d)).compl₂ ((P.focus d).act c))
  let f (x y) : EO G s := mk _ (compatible_of_profile (fun P _ e => a P e x y) hs.stable (by
    intro S T P Q f o _ _ e e' r
    have d := P.cut ht.stable
    have c := (P.focus d).cut hw.stable
    have d' := Q.cut ht.stable
    have c' := (Q.focus d').cut hw.stable
    have t' := o.cut ht.stable d d'
    have w' := (o.focus d d' t').cut hw.stable c c'
    dsimp only [a,LinearMap.compl₂_apply,LinearMap.comp_apply]
    rw [SupOp.pull_bind (e'.closed hs.closed) (d'.closed ht.closed) (c'.closed hw.closed)
      _ f r t' w' (c.mono (d.focus e) h), o.act d d', (o.focus d d' t').act c c']))
  refine ⟨LinearMap.mk₂ ℚ f
    (fun x y z => ext fun T => DFunLike.congr_fun (map_add (a _ T.cut) x y) z)
    (fun x y z => ext fun T => DFunLike.congr_fun (map_smul (a _ T.cut) x y) z)
    (fun _ _ _ => ext fun T => map_add (a _ T.cut _) _ _)
    (fun _ _ _ => ext fun T => map_smul (a _ T.cut _) _ _), ?_⟩
  intro S P u v z e d c x y
  obtain rfl := d.unique (P.cut ht.stable)
  obtain rfl := c.unique ((P.focus d).cut hw.stable)
  rfl

lemma op_enlarge (hs : Support G s) (ht : Support G t) (h : s ⊆ t) (x : EO G s) :
    op (enlarge h x) = SupOp.enlarge h (op x) :=
  act_enlarge hs ht h (identity G) (identity_cut G s) (identity_cut G t) x

lemma op_bind (hs : Support G s) (ht : Support G t) (hw : Support (G.restrict (incl t)) w)
    (h : w ⊆ ptMap (incl t) ⁻¹' s) (x : EO G t) (y) :
    op (bind h x y) = SupOp.bind h (op x) (op y) := by
  let P := identity G
  let d := identity_cut G t
  have c : (P.focus d).Cut w w := by
    have l := (P.focus d).cut hw.stable
    have eq := (identity_focus G t).cut hw.stable (identity_cut _ w) l
    rw [locus.identity] at eq
    rwa [eq] at l
  rw [← act_identity, act_bind hs ht hw h _ _ d c,
    ← (identity_focus G t).eq (identity_cut _ w) c]
  rfl

variable {s' t' : Set Y.Pt} {f : Y ⟶ X}

lemma pull_enlarge (hs : Support G s) (ht : Support G t) (h : s ⊆ t)
    (m : GD.Map H G f) (es : ptMap f ⁻¹' s = s') (et : ptMap f ⁻¹' t = t')
    (h' : s' ⊆ t') (x) :
    pull m et (enlarge h x) = enlarge h' (pull m es x) := by
  refine ext' ?_
  intro S P v d
  have hs' := hs.pull m es
  have e := P.cut hs'.stable
  rw [Profile.act_pull, act_enlarge hs ht h _ (e.post m es),
    act_enlarge hs' (ht.pull m et) h' _ e, Profile.act_pull]

lemma pull_bind (hs : Support G s) (ht : Support G t) (hw : Support (G.restrict (incl t)) w)
    (h : w ⊆ ptMap (incl t) ⁻¹' s)
    (m : GD.Map H G f) (es : ptMap f ⁻¹' s = s') (et : ptMap f ⁻¹' t = t') {w'}
    (ew : ptMap (change_map f et) ⁻¹' w = w')
    (h' : w' ⊆ ptMap (incl t') ⁻¹' s') (x) (y) :
    pull m es (bind h x y) = bind h' (pull m et x) (pull (subMap m et) ew y) := by
  refine ext' ?_
  intro S P u e
  have ht' := ht.pull m et
  have hw' := hw.pull (subMap m et) ew
  have d := P.cut ht'.stable
  have c := (P.focus d).cut hw'.stable
  rw [Profile.act_pull, act_bind hs ht hw h _ _ (d.post m et) (c.post (subMap m et) ew),
    act_bind (hs.pull m es) ht' hw' h' _ _ d c]
  rfl

lemma pull_mul {u : Set X.Pt} (hs : Support G s) (ht : Support G t) (hu : Support G u)
    (h : t ∩ u ⊆ s)
    (m : GD.Map H G f) (es : ptMap f ⁻¹' s = s') (et : ptMap f ⁻¹' t = t') {u'}
    (eu : ptMap f ⁻¹' u = u') (h' : t' ∩ u' ⊆ s') (x) (y) :
    pull m es (mul h x y) = mul h' (pull m et x) (pull m eu y) := by
  subst u'
  have ew : ptMap (change_map f et) ⁻¹' (ptMap (incl t) ⁻¹' u) =
      ptMap (incl t') ⁻¹' (ptMap f ⁻¹' u) := by
    ext z
    simp only [Set.mem_preimage, ← ptMap_comp, (change f et).w]
  rw [mul_apply, mul_apply, pull_bind hs ht (hu.preimage (G.restrictMap _)) _ m es et ew (inter_pre h')]
  rfl

lemma act_mul {r : Set X.Pt} (hs : Support G s) (ht : Support G t) (hr : Support G r)
    (h : t ∩ r ⊆ s)
    (P : Profile G S) {u v z} (e : P.Cut s u) (d : P.Cut t v) (c : P.Cut r z)
    (x) (y) :
    P.act e (mul h x y) = SupOp.bind ((d.focus c).mono (d.focus e) (inter_pre h))
      (P.act d x) (SupOp.pull (incl v) rfl (P.act c y)) := by
  rw [mul_apply, act_bind hs ht (hr.preimage (G.restrictMap _)) _ _ _ d (d.focus c),
    (P.over_base (incl v)).act (c.base _) c rfl y]
  rfl

end EO
end OAI.NumberTheory.Langlands.AG

