module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver

/-!
# Base change of tame projectives

For a morphism `F : PlotHom L L'` (ring map respecting tame families),
`F.vp` changes the coefficients of virtual projectives. It is strictly
compatible with reindexing, identity, and composition. The license of
a base change admits precisely the presentations coming from licensed
ones before the base change.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
noncomputable section

variable {I J : Type}
variable {R R' R'' : Type*} [Ring R] [Ring R'] [Ring R'']

namespace Presentation

variable (f : R →+* R') {X Y : Raw R}

@[instance_reducible] def baseChange (a : Presentation X) :
    Presentation ((Raw.baseChange f).obj X) where
  n := a.n
  i := Raw.hom (a.i.matrix.map f) (by
        rw [Raw.proj_baseChange, ← Matrix.map_mul, a.i.right_matrix]) (Matrix.one_mul _)
  p := Raw.hom (a.p.matrix.map f) (Matrix.mul_one _) (by
        rw [Raw.proj_baseChange, ← Matrix.map_mul, a.p.left_matrix])
  ip := Proj.Hom.ext_matrix (by
        rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_hom, Proj.Hom.matrix_hom, ← Matrix.map_mul,
            ← Proj.Hom.matrix_comp, a.ip]
        rfl)

@[simp] theorem baseChange_i_matrix (a : Presentation X) :
    (a.baseChange f).i.matrix = a.i.matrix.map f := rfl

@[simp] theorem baseChange_p_matrix (a : Presentation X) :
    (a.baseChange f).p.matrix = a.p.matrix.map f := rfl

theorem encode_baseChange (a : Presentation X) (b : Presentation Y) (g : X ⟶ Y) :
    (a.baseChange f).encode (b.baseChange f) ((Raw.baseChange f).map g)
      = (a.encode b g).map f := by
  simp only [encode, Proj.Hom.matrix_comp, Raw.matrix_baseChange,
    baseChange_i_matrix, baseChange_p_matrix, Matrix.map_mul]

theorem baseChange_over {S : Subring R} {S' : Subring R'} {a : Presentation X}
    (hs : ∀ x ∈ S, f x ∈ S') (ha : a.over S) :
    (a.baseChange f).over S' :=
  ⟨fun i j => hs _ (ha.1 i j), fun i j => hs _ (ha.2 i j)⟩

theorem baseChange_id (a : Presentation X) : a.baseChange (RingHom.id R) = a := rfl

theorem baseChange_comp (g : R' →+* R'') (a : Presentation X) :
    a.baseChange (g.comp f) = (a.baseChange f).baseChange g := rfl

theorem taut_baseChange (X : Raw R) :
    (taut X).baseChange f = taut ((Raw.baseChange f).obj X) := rfl

end Presentation


/-- Ring map respecting tameness. `push` is redundant data used
to have strict identity/composition. -/
structure PlotHom (L : Plot R) (L' : Plot R') where
  f : R →+* R'
  map_tame : ∀ {I : Type} {b : Budget I} {x : I → R},
    L.Tame b x → L'.Tame b (fun i => f (x i))
  push {I : Type} (X : I → Raw R) :
    ((∀ i, Presentation (X i)) → Prop) →
    (∀ i, Presentation ((Raw.baseChange f).obj (X i))) → Prop
  push_iff {I : Type} {X : I → Raw R} {l q} :
    push X l q ↔ ∃ p, l p ∧ q = fun i => (p i).baseChange f

namespace PlotHom

variable {L : Plot R} {L' : Plot R'} {L'' : Plot R''} (F : PlotHom L L') (G : PlotHom L' L'')

@[instance_reducible] def of (f : R →+* R') (h : ∀ {I : Type} {b : Budget I} {x : I → R},
    L.Tame b x → L'.Tame b (fun i => f (x i))) : PlotHom L L' where
  f := f
  map_tame := h
  push _ l q := ∃ p, l p ∧ q = fun i => (p i).baseChange f
  push_iff := Iff.rfl

@[ext] theorem ext {F F' : PlotHom L L'} (h : F.f = F'.f) : F = F' := by
  rcases F with ⟨f,t,p,w⟩
  rcases F' with ⟨g,u,r,s⟩
  change f = g at h
  subst g
  congr
  funext I X l q
  exact propext (w.trans s.symm)


/-- Identity on rings (possibly relaxing the plot). Does not change
the underlying license predicate at all. -/
@[instance_reducible] def relax {L₂ : Plot R}
    (h : ∀ {I : Type} {b : Budget I} {x : I → R}, L.Tame b x → L₂.Tame b x) :
    PlotHom L L₂ where
  f := RingHom.id R
  map_tame := h
  push _ l := l
  push_iff := ⟨fun hp => ⟨_,hp,rfl⟩, by rintro ⟨_,h',rfl⟩; exact h'⟩

@[instance_reducible] def id (L : Plot R) : PlotHom L L := relax fun h => h

@[instance_reducible] def trans : PlotHom L L'' where
  f := G.f.comp F.f
  map_tame h := G.map_tame (F.map_tame h)
  push X l := G.push _ (F.push X l)
  push_iff := by
    intro I X l q
    constructor
    · intro h
      obtain ⟨_,p,rfl⟩ := G.push_iff.mp h
      obtain ⟨_,q,rfl⟩ := F.push_iff.mp p
      exact ⟨_,q,rfl⟩
    · rintro ⟨_,hp,rfl⟩
      exact G.push_iff.mpr ⟨_, F.push_iff.mpr ⟨_,hp,rfl⟩,rfl⟩

@[simp] theorem id_f_apply (x : R) : (id L).f x = x := rfl

@[simp] theorem trans_f_apply (x : R) : (F.trans G).f x = G.f (F.f x) := rfl

@[simp] theorem id_trans : (id L).trans F = F := rfl
@[simp] theorem trans_id : F.trans (id L') = F := rfl

theorem trans_assoc {R''' : Type*} [Ring R'''] {L''' : Plot R'''} (H : PlotHom L'' L''') :
    (F.trans G).trans H = F.trans (G.trans H) := rfl

variable {b : Budget I}

theorem map_good {m n : I → Shape} {x : CMat R m n} (h : L.Good b x) :
    L'.Good b (fun i => (x i).map F.f) :=
  ⟨h.row, h.col, F.map_tame h.tame⟩

theorem map_present {X Y : I → Raw R} {p q} {f : ∀ i, X i ⟶ Y i}
    (h : L.Good b (present p q f)) :
    L'.Good b (present (fun i => (p i).baseChange F.f) (fun i => (q i).baseChange F.f)
      (fun i => (Raw.baseChange F.f).map (f i))) :=
  (F.map_good h).congr fun _ => (Presentation.encode_baseChange ..).symm

variable {S : I → Subring R} {S' : I → Subring R'} (hs : ∀ i x, x ∈ S i → F.f x ∈ S' i)

include hs in
@[instance_reducible] def vpObj (X : VP L b S) : VP L' b S' where
  raw i := (Raw.baseChange F.f).obj (X.raw i)
  over i x y := hs _ _ (X.over i x y)
  license r c h := F.push _ (X.license r c h)
  has := by
    obtain ⟨_,hp⟩ := X.has
    exact ⟨_,F.push_iff.mpr ⟨_,hp,rfl⟩⟩
  supported hpp := by
    obtain ⟨_,hp,rfl⟩ := F.push_iff.mp hpp
    exact fun i => Presentation.baseChange_over _ (hs _) (X.supported hp i)
  compare hpp hqq := by
    obtain ⟨_,hp,rfl⟩ := F.push_iff.mp hpp
    obtain ⟨_,hq,rfl⟩ := F.push_iff.mp hqq
    have h := F.map_present (X.compare hp hq)
    exact h
  license_pull hpp s d le := by
    obtain ⟨_,hp,rfl⟩ := F.push_iff.mp hpp
    exact F.push_iff.mpr ⟨_, X.license_pull hp s le, rfl⟩

include hs in
/-- Coefficient change on virtual projectives. -/
@[instance_reducible] def vp : VP L b S ⥤ VP L' b S' where
  obj := F.vpObj hs
  map f :=
    { raw := fun i => (Raw.baseChange F.f).map (f.raw i)
      over := fun i x y => hs _ _ (f.over i x y)
      good := by
        intro _ _ hpp hqq
        obtain ⟨_,hp,rfl⟩ := F.push_iff.mp hpp
        obtain ⟨_,hq,rfl⟩ := F.push_iff.mp hqq
        have h := F.map_present (f.good hp hq)
        exact h }
  map_id _ := rfl
  map_comp f g := VP.Hom.ext fun i => (Raw.baseChange F.f).map_comp (f.raw i) (g.raw i)

instance : (F.vp (b := b) hs).Additive where
  map_add := VP.Hom.ext fun _ => (Raw.baseChange F.f).map_add


theorem faithful_vp (h : Function.Injective F.f) :
    (F.vp (b := b) hs).Faithful where
  map_injective {_ _ f g} e := by
    apply VP.Hom.ext
    intro i
    have := Raw.faithful_baseChange _ h
    exact (Raw.baseChange F.f).map_injective (congrArg (fun z => z.raw i) e)

@[simp] theorem vp_obj_raw (X : VP L b S) (i : I) :
    ((F.vp hs).obj X).raw i = (Raw.baseChange F.f).obj (X.raw i) := rfl

@[simp] theorem vp_map_raw {X Y : VP L b S} (f : X ⟶ Y) (i : I) :
    ((F.vp hs).map f).raw i = (Raw.baseChange F.f).map (f.raw i) := rfl

theorem license_iff (X : VP L b S) {r : J → I} {c} {h} {q} :
    ((F.vp hs).obj X).license r c h q ↔
      ∃ p, X.license r c h p ∧ q = fun j => (p j).baseChange F.f :=
  F.push_iff

theorem licensed {X : VP L b S} {p} (hp : X.Licensed p) :
    ((F.vp hs).obj X).Licensed (fun i => (p i).baseChange F.f) :=
  (F.license_iff hs X).mpr ⟨p,hp,rfl⟩

theorem isConcrete {X : VP L b S} (h : X.IsConcrete) :
    ((F.vp hs).obj X).IsConcrete := by
  have := F.licensed hs h
  exact this

theorem vp_id : ((id L).vp (b := b) (S := S) (S' := S) (fun _ _ h => h)) = 𝟭 _ := rfl


theorem vp_trans {S'' : I → Subring R''} (hs' : ∀ i x, x ∈ S' i → G.f x ∈ S'' i) :
    F.vp (b := b) hs ⋙ G.vp hs' = (F.trans G).vp (fun i x h => hs' _ _ (hs i x h)) := rfl

theorem vp_pull {T : J → Subring R} {T' : J → Subring R'}
    (ht : ∀ j x, x ∈ T j → F.f x ∈ T' j) (r : J → I) {c} (le : (b.comp r).Le c)
    (h : ∀ j, S (r j) ≤ T j) (h' : ∀ j, S' (r j) ≤ T' j) :
    F.vp hs ⋙ VP.pull r le h' = VP.pull r le h ⋙ F.vp ht := rfl

end PlotHom

namespace Plot

variable (R) in
/-- No restrictions on tameness (only sizes matter). -/
def any : Plot R where
  Tame _ _ := True
  bit _ := trivial
  sub _ _ := trivial
  mul _ _ := trivial
  reindex _ _ _ := trivial
  sum _ _ _ := trivial
  prod _ _ _ := trivial

@[simp] theorem any_tame (b : Budget I) (x : I → R) : (any R).Tame b x := trivial

theorem any_good {b : Budget I} {m n : I → Shape} {x : CMat R m n} :
    (any R).Good b x ↔ b.Fits m ∧ b.Fits n :=
  ⟨fun h => ⟨h.row,h.col⟩, fun h => ⟨h.1,h.2,trivial⟩⟩

end Plot

@[instance_reducible] def PlotHom.toAny (f : R →+* R') (L : Plot R) :
    PlotHom L (Plot.any R') := .of f fun _ => trivial


theorem VP.good_any {b : Budget I} {S : I → Subring R}
    {X Y : VP (Plot.any R) b S} (f : ∀ i, X.raw i ⟶ Y.raw i) :
    X.Good Y f :=
  fun _ _ hp hq => Plot.any_good.mpr ⟨Y.fits hq,X.fits hp⟩

namespace Plot

variable (L : Plot R') (f : R →+* R')

/-- Pullback along a ring map. -/
def comap : Plot R where
  Tame b x := L.Tame b (fun i => f (x i))
  bit h := L.bit fun i => by rcases h i with h | h <;> simp [h]
  sub hx hy := (L.sub hx hy).congr fun _ => (map_sub f _ _).symm
  mul hx hy := (L.mul hx hy).congr fun _ => (map_mul f _ _).symm
  reindex _ hr hx := L.reindex _ hr hx
  sum x n h := (L.sum (fun i j => f (x i j)) n h).congr fun _ => (map_sum ..).symm
  prod x n h := (L.prod (fun i j => f (x i j)) n h).congr fun _ => by
    rw [map_list_prod, List.map_ofFn]
    rfl

theorem comap_tame (b : Budget I) (x : I → R) :
    (L.comap f).Tame b x ↔ L.Tame b (fun i => f (x i)) := Iff.rfl

theorem comap_good (b : Budget I) {m n : I → Shape} (x : CMat R m n) :
    (L.comap f).Good b x ↔ L.Good b (fun i => (x i).map f) :=
  ⟨fun h => ⟨h.row,h.col,h.tame⟩, fun h => ⟨h.row,h.col,h.tame⟩⟩

end Plot
end
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
