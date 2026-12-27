module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Dimension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.RulerCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedBaseChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Zoom

/-!
# The key geometric maneuver for Artin vanishing

`radial` constructs maps:
* `r`, line directions: (t,x) ↦ (t,tx).
* For each chosen direction b, a shear `h`: (t,x) ↦ (t,x+tb);
  also `c`: (s,x) ↦ b+sx.
* On the reciprocal overlap (t,x) ← (t,s,x) → (s,x) with ts=1,
  h factors through r using c:
  (t,x+tb) = (t,t(b+sx)).

`Radial.infinity`: suppose a cohomology class vanishes after pulling by r,
adjunction along the projection (t,x) ↦ x, and pulling back the adjoint by b.
Then if we pull the original class along h, we get one
"vanishing at infinity" upon compactifying in t.
Indeed its adjoint along the open immersion, restricted to
the reciprocal chart, factors via the above other adjoint pulled along c
(`pass_zero`; uses étale localization). And c restricts to b at s=0.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Moon.Wlt
open AlgebraicGeometry CategoryTheory

public lemma finite_zero {k : Type} [Field k] [Countable k] {X : Land}
    {f : X ⟶ spec k} (hf : Ft f) (aff : IsAffine X.scm)
    (hd : topologicalKrullDim X.scm ≤ (0 : ℕ)) : FinMap f := by
  obtain ⟨g,hg,rfl⟩ := exists_finMap hf aff 0 hd
  exact hg.comp (.of_iso _)

public lemma finite_iterated {k : Type} [Field k] [Countable k] {X : Land}
    {f : X ⟶ spec k} (hf : Ft f) (aff : IsAffine X.scm)
    (d : ℕ) (hd : topologicalKrullDim X.scm ≤ (d+1 : ℕ)) :
    ∃ g : X ⟶ affine Unit (affine (Fin d) (spec k)),
      FinMap g ∧ g ≫ axis _ _ ≫ axis _ _ = f := by
  obtain ⟨u,hu,w⟩ := exists_finMap_index hf aff (Fin d ⊕ Unit)
    (by simpa [Nat.card_eq_fintype_card])
  let x := spot (Fin d ⊕ Unit) (spec k)
  let g := coord (coord f (fun i => u.res (x (.inl i)))) (fun i => u.res (x (.inr i)))
  let p := axis Unit (affine (Fin d) (spec k))
  let s := coord (p ≫ axis _ _) (Sum.elim (fun i => p.res (spot _ _ i)) (spot Unit _))
  have e : g ≫ p ≫ axis _ _ = f := by rw [← Category.assoc,coord_axis,coord_axis]
  have hs : SepMap s := .of_comp (c := axis _ _) (by
    rw [coord_axis]; exact (axis_sepMap ..).comp (axis_sepMap ..))
  refine ⟨g, FinMap.of_comp ?_ hs,e⟩
  have : g ≫ s = u := by
    refine affine_ext (by rw [Category.assoc,coord_axis,e,w]) ?_
    rintro (i | i)
    · rw [Land.comp_res_apply,coord_res,Sum.elim_inl,← Land.comp_res_apply,coord_axis,coord_res]
    · rw [Land.comp_res_apply,coord_res,Sum.elim_inr,coord_res]
  rwa [this]

public structure Radial {B Y : Land} (q : Y ⟶ B)
    (r : affine Unit Y ⟶ affine Unit Y) : Prop where
  shift (b : B ⟶ Y) : b ≫ q = 𝟙 _ →
    ∃ (h h' : affine Unit Y ⟶ affine Unit Y) (c : affine Unit Y ⟶ Y),
      h' ≫ h = 𝟙 _ ∧
      coord (𝟙 Y) (fun _ => 0) ≫ c = q ≫ b ∧
      ∀ ⦃Z⦄ (u v : Z ⟶ affine Unit Y),
        u ≫ axis _ _ = v ≫ axis _ _ →
        u.res (spot Unit Y ()) * v.res (spot Unit Y ()) = 1 →
        ∃ d, d ≫ r = u ≫ h ∧ d ≫ axis _ _ = v ≫ c

public lemma radial (B : Land) (I : Type) [Finite I] :
    ∃ r, Radial (axis I B) r := by
  let Y := affine I B
  let L := affine Unit Y
  let p := axis Unit Y
  let q := axis I B
  let f := p ≫ q
  let x := spot I B
  let T := spot Unit Y ()
  let F (y : I → L.Sec) := coord (coord f y) (fun _ : Unit => T)
  have Ff (y) : F y ≫ f = f := by rw [← Category.assoc,coord_axis,coord_axis]
  have Fx (y i) : (F y).res (p.res (x i)) = y i := by
    rw [← Land.comp_res_apply,coord_axis,coord_res]
  have FT (y) : (F y).res T = T := coord_res ..
  have ext {Z : Land} (m n : Z ⟶ L) (hf : m ≫ f = n ≫ f)
      (ht : m.res T = n.res T)
      (hx : ∀ i, m.res (p.res (x i)) = n.res (p.res (x i))) : m = n :=
    affine_ext (affine_ext (by rw [Category.assoc,Category.assoc]; exact hf)
      (by intro i; rw [Land.comp_res_apply,Land.comp_res_apply]; exact hx i)) (fun _ => ht)
  refine ⟨F (fun i => T * p.res (x i)), ⟨fun b w => ?_⟩⟩
  let y i := b.res (x i)
  let c := coord f (fun i => T * p.res (x i) + f.res (y i))
  refine ⟨F (fun i => p.res (x i) + T * f.res (y i)),
    F (fun i => p.res (x i) - T * f.res (y i)), c, ?_, ?_, ?_⟩
  · refine ext _ _ (by simp [Category.assoc,Ff])
      (by rw [Land.id_res_apply, Land.comp_res_apply, FT, FT]) (fun i => ?_)
    rw [Land.id_res_apply,Land.comp_res_apply,Fx,map_add,Fx,map_mul,FT,
      ← Land.comp_res_apply _ f,Ff,sub_add_cancel]
  · have eq : coord (𝟙 Y) (fun _ => 0) ≫ f = q := by
      rw [← Category.assoc,coord_axis,Category.id_comp]
    refine affine_ext (by simpa [Category.assoc,w,c] using eq) (fun i => ?_)
    rw [Land.comp_res_apply,coord_res,map_add,map_mul,coord_res,zero_mul,zero_add,
      ← Land.comp_res_apply _ f,eq,Land.comp_res_apply]
  · intro Z u v uv t
    have eq : u ≫ f = v ≫ f := by rw [← Category.assoc,uv,Category.assoc]
    refine ⟨coord (v ≫ c) (fun _ => u.res T), ext _ _ ?_ ?_ (fun i => ?_), coord_axis ..⟩
    · rw [Category.assoc,Category.assoc,Ff,Ff,eq,← Category.assoc,coord_axis,
        Category.assoc,coord_axis]
    · rw [Land.comp_res_apply,FT,coord_res,Land.comp_res_apply,FT]
    · rw [Land.comp_res_apply,Land.comp_res_apply,Fx,Fx,map_mul,coord_res,
        ← Land.comp_res_apply _ p,coord_axis,Land.comp_res_apply,coord_res,
        map_add,map_mul,mul_add,← mul_assoc,t,one_mul,map_add,map_mul]
      rw [← Land.comp_res_apply u p, uv, Land.comp_res_apply v p,
        ← Land.comp_res_apply u f, eq, Land.comp_res_apply v f]

end BSD.Moon.Wlt

namespace BSD.Moon.Wlt
open Box CategoryTheory Limits

variable {X Y P Z B T : Land}

public noncomputable abbrev wadj (f : X ⟶ Y) {A : Box X} :
    (constant X ℤ ⟶ A) ≃+ (constant Y ℤ ⟶ R f A) :=
  adj (A := constant Y ℤ) f

public lemma deg_wadj {f : X ⟶ Y} {A : Box X} {i : ℤ} {α : constant X ℤ ⟶ A} :
    Deg i (wadj f α) ↔ Deg i α :=
  deg_adj

private lemma const_reindex {f g : X ⟶ Y} (e : f=g) :
    reindex e (constant Y ℤ) = 𝟙 (constant X ℤ) := by
  subst g
  rfl

private lemma wadj_bc {a : Z ⟶ X} {v : Z ⟶ T} {f : X ⟶ Y} {b : T ⟶ Y}
    (w : a ≫ f = v ≫ b) {A : Box X} (α : constant X ℤ ⟶ A) :
    pb b (wadj f α) ≫ bcMap w A = wadj v (pb a α) := by
  have := adj_shiftCart (A := constant Y ℤ) w α
  erw [shiftCart_apply,const_reindex,Category.id_comp] at this
  exact this.symm

private lemma pass_zero {u : Z ⟶ X} {v : Z ⟶ X} {j k : X ⟶ P}
    {d : Z ⟶ X} {a c : X ⟶ Y} {r h : X ⟶ X}
    (w : u ≫ j = v ≫ k) (da : d ≫ a = v ≫ c) (dr : d ≫ r = u ≫ h)
    (s : Y ⟶ X) {A : Box X} (α : constant X ℤ ⟶ A)
    (bc : BC w (pull h A))
    (hb : pb (s ≫ c) (wadj a (pb r α)) = 0) :
    pb (s ≫ k) (wadj j (pb h α)) = 0 := by
  have := bc.isIso
  rw [comp_pb]
  apply (cancel_mono (pb s (bcMap w (pull h A)))).mp
  rw [zero_comp, ← pb_comp, wadj_bc]
  erw [pb_pb u h α]
  change pb s (wadj v (pb (u ≫ h) α)) = 0
  erw [← dr,comp_pb,← wadj_bc da (pb r α),pb_comp,pb_pb s c (wadj a (pb r α)),hb,zero_comp]

@[expose] public def OpenBc : Prop :=
  ∀ {X Y Z T : Land} {f : X ⟶ Y} {b : T ⟶ Y} {a : Z ⟶ X} {v : Z ⟶ T}
    (sq : PB a v f b), Op b → (A : Box X) → BC sq.w A

/-- Translate so the adjoint vanishes at infinity. -/
public lemma Radial.infinity (bc : OpenBc)
    {q : Y ⟶ B} {r : affine Unit Y ⟶ affine Unit Y} (hr : Radial q r)
    {A : Box (affine Unit Y)} {α : constant _ ℤ ⟶ A}
    {b : B ⟶ Y} (w : b ≫ q = 𝟙 _)
    (hb : pb b (wadj (axis Unit Y) (pb r α)) = 0) :
    ∃ (h h' : affine Unit Y ⟶ affine Unit Y) (P : Land)
      (p : P ⟶ Y) (j : affine Unit Y ⟶ P) (i : Y ⟶ P),
      h' ≫ h = 𝟙 _ ∧ IsP p ∧ j ≫ p = axis _ _ ∧ Op j ∧ Cl i ∧
      Set.range i = (Set.range j)ᶜ ∧
      pb i (wadj j (pb h α)) = 0 := by
  obtain ⟨h,h',c,wh,wc,lift⟩ := hr.shift b w
  obtain ⟨P,p,z,hp⟩ := exists_ruler Y
  let j := hp.window false
  let k := hp.window true
  let s := coord (𝟙 Y) (fun _ : Unit => 0)
  refine ⟨h,h',P,p,j,s ≫ k,wh,hp.isP,hp.window_axis _,hp.window_op _,?_,?_,?_⟩
  · refine Cl.of_comp ?_ hp.proper.sepMap
    rw [Category.assoc,hp.window_axis,coord_axis]
    exact Cl.id _
  · have eq (x : (affine Unit Y).Pt) : k x ∉ Set.range j ↔ x ∈ Set.range s := by
      rw [hp.window_overlap (by decide), not_not, (zero_axis Y).range]
    ext x
    rw [Set.mem_compl_iff]
    constructor
    · rintro ⟨y,rfl⟩
      exact (eq _).mpr ⟨_,rfl⟩
    · intro nx
      obtain ⟨i,y,rfl⟩ := hp.window_cover x
      cases i
      · exact absurd ⟨_,rfl⟩ nx
      · obtain ⟨t,rfl⟩ := (eq y).mp nx
        exact ⟨_,rfl⟩
  · obtain ⟨Z,u,v,sq⟩ := (hp.window_op false).ft.pb k
    obtain ⟨d,dr,da⟩ := lift u v
      (by simpa [k,Category.assoc,hp.window_axis] using congrArg (· ≫ p) sq.w)
      (hp.window_recip (by decide) sq.w)
    refine pass_zero sq.w da dr s α (bc sq (hp.window_op _) _) ?_
    rw [wc,comp_pb,hb,map_zero]

end BSD.Moon.Wlt

end OAI.NumberTheory.BirchSwinnertonDyer
