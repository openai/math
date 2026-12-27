module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.R
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull

/-!
# Sections of the Godement resolution

Global hypersections and on subsets. Comparison after pullback.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}
  {U : Set X} {V : Set Y} {W : Set Z}

/-- Global sections of the Godement resolution. -/
abbrev RΓ (A : Sheaf X) : DG := A.R.Γ

/-- Sections of the Godement resolution over a subset, resolving *before*
restricting. Comparison with resolving after restriction is `RCompare`. -/
abbrev RΓOn (A : Sheaf X) (U : Set X) : DG := A.R.ΓOn U

abbrev Map.RΓ (u : A.Map f B i) : A.RΓ.Hom B.RΓ i := u.R.Γ

abbrev Map.RΓOn (u : A.Map f B i) (h : Set.MapsTo f V U) :
    (A.RΓOn U).Hom (B.RΓOn V) i := u.R.ΓOn h

abbrev Map.Ron (u : A.Hom D i) (U : Set X) :
    (A.RΓOn U).Hom (D.RΓOn U) i := u.R.on U

theorem GE.RΓ (h : A.GE i) : A.RΓ.GE i := h.R.Γ

theorem GE.RΓOn (h : A.GE i) (U : Set X) : (A.RΓOn U).GE i :=
  (h.R.pull (.subtype U)).Γ

namespace Map

theorem RΓ_apply (u : A.Map f B i) (s y) : u.RΓ s y = u.R y (s (f y)) := rfl

theorem RΓOn_apply (u : A.Map f B i) (h : Set.MapsTo f V U) (s y) :
    u.RΓOn h s y = u.R y (s ⟨_,h y.property⟩) := rfl

theorem Ron_apply (u : A.Hom D i) (U : Set X) (s x) :
    u.Ron U s x = u.R x (s x) := rfl

@[simp] theorem RΓ_id (A : Sheaf X) : A.id.RΓ = A.RΓ.id := by simp [RΓ]
@[simp] theorem RΓ_cast (u : A.Map f B i) (e : i = j) :
    (u.cast e).RΓ = u.RΓ.cast e := by simp [RΓ]

@[simp] theorem RΓ_rebase (u : A.Map f B i) {f'} (e : f = f') :
    (u.rebase e).RΓ = u.RΓ := by subst f'; rfl

@[simp] theorem RΓ_compose (v : B.Map g C j) (u : A.Map f B i) :
    (v.compose u).RΓ = v.RΓ.compose u.RΓ := by simp [RΓ]

@[simp] theorem RΓ_composeLeft (v : B.Map g C) (u : A.Map f B i) :
    (v.composeLeft u).RΓ = v.RΓ.composeLeft u.RΓ := by simp [RΓ]

@[simp] theorem RΓ_composeRight (v : B.Map g C j) (u : A.Map f B) :
    (v.composeRight u).RΓ = v.RΓ.composeRight u.RΓ := by simp [RΓ]

@[simp] theorem RΓ_comp (v : B.Map g C) (u : A.Map f B) :
    (v.comp u).RΓ = v.RΓ.comp u.RΓ := by simp [RΓ]

def toRΓ : A.Map f B i →+ A.RΓ.Hom B.RΓ i :=
  ΓHom.comp toR

@[simp] theorem RΓ_zero : (0 : A.Map f B i).RΓ = 0 := map_zero toRΓ
@[simp] theorem RΓ_add (u v : A.Map f B i) : (u+v).RΓ = u.RΓ + v.RΓ := map_add toRΓ u v
@[simp] theorem RΓ_neg (u : A.Map f B i) : (-u).RΓ = -u.RΓ := map_neg toRΓ u
@[simp] theorem RΓ_sub (u v : A.Map f B i) : (u-v).RΓ = u.RΓ - v.RΓ := map_sub toRΓ u v
@[simp] theorem RΓ_tw (j) (u : A.Map f B i) : (tw j u).RΓ = tw j u.RΓ := map_tw toRΓ ..

theorem RΓ_sum {I : Type*} (s : Finset I) (u : I → A.Map f B i) :
    (∑ k ∈ s, u k).RΓ = ∑ k ∈ s, (u k).RΓ :=
  map_sum toRΓ ..

@[simp] theorem RΓ_smul [∀ y, Module K (B.stalk y)] [B.Linear K]
    (r : K) (u : A.Map f B i) :
    (r • u).RΓ = r • u.RΓ := by simp [RΓ]

@[simp] theorem RΓ_scale (A : Sheaf X) (K : Type) [CommRing K]
    [∀ x, Module K (A.stalk x)] [A.Linear K] (r) :
    (A.scale K r).RΓ = A.RΓ.scale K r := by simp [RΓ]

@[simp] theorem RΓ_η (u : A.Map f B i) (s) :
    u.RΓ (A.η.Γ s) = B.η.Γ (u.Γ s) :=
  Sheaf.Γ.ext fun y => u.R_η y _

theorem RΓ_congr {u : A.Map f B i} {v : A.Map f B j} (h : ∀ y a, u y a = v y a) (b) :
    u.RΓ b = v.RΓ b :=
  Sheaf.Γ.ext fun y => R_congr h y _

theorem RΓ_comm' {Y' : Type} [TopologicalSpace Y'] {E : Sheaf Y'}
    {f' : CMap Y' X} {g' : CMap Z Y'}
    (u : A.Map f B i) (v : B.Map g C j)
    {k l} (u' : A.Map f' E k) (v' : E.Map g' C l)
    (e : ∀ z, f (g z) = f' (g' z))
    (h : ∀ z a, v z (u (g z) a) = v' z (u' (g' z) (A.move (e z) a))) (b) :
    v.RΓ (u.RΓ b) = v'.RΓ (u'.RΓ b) := by
  have eqn : f.comp g = f'.comp g' := CMap.ext e
  have m := RΓ_congr (u:=v.compose u) (v:=(v'.compose u').rebase eqn.symm)
    (fun z a => by rw [rebase_apply]; exact h z a) b
  rw [RΓ_rebase,RΓ_compose,RΓ_compose] at m
  exact m

theorem RΓ_square {k l} {u : A.Map f B i} {v : B.Hom B' j}
    {u' : A.Hom A' k} {v' : A'.Map f B' l}
    (h : ∀ y a, v y (u y a) = v' y (u' (f y) a)) (b) :
    v.RΓ (u.RΓ b) = v'.RΓ (u'.RΓ b) :=
  RΓ_comm' u v u' v' (fun _ => rfl) h b

@[simp] theorem Ron_id (A : Sheaf X) (U : Set X) :
    A.id.Ron U = (A.RΓOn U).id := by rw [Ron,R_id]; rfl

@[simp] theorem Ron_compose (v : D.Hom E j) (u : A.Hom D i) (U : Set X) :
    (v.compose u).Ron U = (v.Ron U).compose (u.Ron U) := by rw [Ron,R_compose]; rfl

@[simp] theorem Ron_comp (v : D.Hom E) (u : A.Hom D) (U : Set X) :
    (v.comp u).Ron U = (v.Ron U).comp (u.Ron U) := v.Ron_compose u U

theorem RΓOn_compose (v : B.Map g C j) (u : A.Map f B i)
    (k : Set.MapsTo g W V) (h : Set.MapsTo f V U) :
    (v.compose u).RΓOn (h.comp k) = (v.RΓOn k).compose (u.RΓOn h) := by
  rw [RΓOn,R_compose]
  rfl

@[simp] theorem RΓOn_η (u : A.Map f B i) (h : Set.MapsTo f V U) (s) :
    u.RΓOn h (A.η.on U s) = B.η.on V (u.ΓOn h s) :=
  Sheaf.Γ.ext fun y => u.R_η y _

@[simp] theorem Ron_η (u : A.Hom D i) (U) (s) :
    u.Ron U (A.η.on U s) = D.η.on U (u.on U s) :=
  u.RΓOn_η (Set.mapsTo_id U) s

theorem Bijective.RΓ {u : A.Hom D i} (h : u.Bijective) : Function.Bijective u.RΓ :=
  (R_bijective_of_bijective h).Γ

theorem Bijective.Ron {u : A.Hom D i} (h : u.Bijective) (U) :
    Function.Bijective (u.Ron U) :=
  (show (u.R.pull (.subtype U)).Bijective from fun x => R_bijective_of_bijective h x).Γ

variable [∀ x, Module K (A.stalk x)] [A.Linear K] {σ : K →+* L}

theorem Semilinear.RΓ [∀ y, Module L (B.stalk y)] [B.Linear L]
    {u : A.Map f B i} (h : u.Semilinear σ) : u.RΓ.Semilinear σ := h.R.Γ

theorem Semilinear.RΓOn [∀ y, Module L (B.stalk y)] [B.Linear L]
    {u : A.Map f B i} (hu : u.Semilinear σ) (h : Set.MapsTo f V U) :
    (u.RΓOn h).Semilinear σ := hu.R.ΓOn h

theorem Semilinear.Ron [∀ x, Module L (D.stalk x)] [D.Linear L]
    {u : A.Hom D i} (h : u.Semilinear σ) (U) :
    (u.Ron U).Semilinear σ := h.R.on U

end Map

section Evaluation
variable (A)

/-- Projected germ. -/
def evR (x : X) : A.RΓ.Hom (A.stalk x) :=
  (A.projR x).comp (A.R.eval x)

theorem evR_apply (x s) : A.evR x s = A.projR x (s x) := rfl

@[simp] theorem evR_η (x s) : A.evR x (A.η.Γ s) = s x :=
  A.projR_η x _

theorem evR_linear (K : Type) [CommRing K]
    [∀ x, Module K (A.stalk x)] [A.Linear K] (x) :
    (A.evR x).Linear K :=
  (A.projR_linear K x).comp (A.R.eval_linear K x)

theorem evR_bijective [Subsingleton X] (x : X) : Function.Bijective (A.evR x) := by
  apply (A.bijective_η.Γ.of_comp_iff _).mp
  convert A.eval_bijective x using 1
  exact funext (A.evR_η x)

variable {A}
@[simp] theorem Map.evR_RΓ (u : A.Map f B i) (y s) :
    B.evR y (u.RΓ s) = u y (A.evR (f y) s) :=
  u.projR_R y _

end Evaluation

section Compare
variable (A)

/-- Restrict the resolution vs resolve the restriction. -/
def pullRCompare (f : CMap Y X) : (A.R.pull f).Hom (A.pull f).R :=
  (A.toPull f).R.adjoint

theorem pullRCompare_apply (y) : A.pullRCompare f y = (A.toPull f).R y := rfl

theorem pullRCompare_linear (K : Type) [CommRing K] [∀ x, Module K (A.stalk x)]
    [A.Linear K] (f : CMap Y X) :
    (A.pullRCompare f).Linear K := (A.toPull_linear K f).R

/-- Comparison on a subset. -/
def RCompare (U : Set X) : (A.RΓOn U).Hom (A.restrict U).RΓ :=
  (A.pullRCompare (.subtype U)).Γ

theorem RCompare_apply (s) (z : U) :
    A.RCompare U s z = (A.toPull (.subtype U)).R z (s z) := rfl

@[simp] theorem RCompare_η (U : Set X) (s) :
    A.RCompare U (A.η.on U s) = (A.restrict U).η.Γ s :=
  Γ.ext fun z => (A.toPull (.subtype U)).R_η z _

@[simp] theorem RCompare_res (U : Set X) (s) :
    A.RCompare U (A.R.res U s) = (A.toPull (.subtype U)).RΓ s := rfl

theorem RCompare_linear (K : Type) [CommRing K] [∀ x, Module K (A.stalk x)]
    [A.Linear K] (U : Set X) :
    (A.RCompare U).Linear K :=
  (A.pullRCompare_linear K (.subtype U)).Γ

variable {A}
namespace Map

theorem R_factor (u : A.Map (f.comp g) C i) :
    u.R = (u.factor f g).R.composeRight (A.toPull f).R := by
  rw [← R_composeRight]
  rfl

theorem R_adjoint (u : A.Map f B i) :
    u.R = u.adjoint.R.composeRight (A.toPull f).R :=
  R_factor (g:=.id Y) u

theorem R_pull (u : A.Hom D i) (f : CMap Y X) :
    (D.toPull f).R.composeLeft u.R = (u.pull f).R.composeRight (A.toPull f).R := by
  rw [← R_composeLeft, ← R_composeRight]
  rfl

theorem R_restrict (u : A.Map f B i) (h : Set.MapsTo f V U) :
    (B.toPull (.subtype V)).R.composeLeft u.R =
      (u.restrict h).R.composeRight (A.toPull (.subtype U)).R := by
  rw [← R_composeLeft, ← R_composeRight]; rfl

theorem RCompare_RΓOn (u : A.Map f B i) (h : Set.MapsTo f V U) (s) :
    B.RCompare V (u.RΓOn h s) = (u.restrict h).RΓ (A.RCompare U s) :=
  Sheaf.Γ.ext fun y => DFunLike.congr_fun (DFunLike.congr_fun (u.R_restrict h) y) _

theorem RCompare_Ron (u : A.Hom D i) (U) (s) :
    D.RCompare U (u.Ron U s) = (u.pull (.subtype U)).RΓ (A.RCompare U s) :=
  u.RCompare_RΓOn (Set.mapsTo_id U) s

end Map
end Compare

section Post
variable {d : DR A D}

theorem Box.Γ_ext (H : Box d) {s t : D.Γ}
    (p : ∀ x, d.p x (s x) = d.p x (t x))
    (h : ∀ x, d.h x (s x) = d.h x (t x)) :
    s = t :=
  Γ.ext fun x => H.detect_eq (s.good x) (t.good x) (.of_forall fun z => ⟨p z,h z⟩)

theorem Box.ΓOn_ext (H : Box d) (o : IsOpen U) {s t : D.ΓOn U}
    (p : ∀ z : U, d.p z (s z) = d.p z (t z))
    (h : ∀ z : U, d.h z (s z) = d.h z (t z)) :
    s = t := by
  ext x
  simpa using! H.detect_eq (s.pad_good o x.property) (t.pad_good o x.property) (by
    filter_upwards [o.mem_nhds x.property] with z hz
    rw [s.pad_of_mem hz,t.pad_of_mem hz]
    exact ⟨p ⟨z,hz⟩,h ⟨z,hz⟩⟩)

theorem Box.postΓ (H : Box d)
    {a : ∀ x, A.stalk x} {b : ∀ x, D.stalk x}
    (da : ∀ x, (A.stalk x).Deg i (a x)) (db : ∀ x, (D.stalk x).Deg (i-1) (b x))
    (pb : ∀ x, d.p x (b x) = 0) (hb : ∀ x, d.h x (b x) = 0) :
    ∃ s, D.Γ.Deg i s ∧ (∀ x, d.p x (s x) = a x) ∧ (∀ x, d.h x (s x) = b x) := by
  obtain ⟨w,g,h,e,m⟩ := H.post da db pb hb
  exact ⟨Γ.mk w g (DG.joint_of_deg i h), (Γ.deg_iff _).mpr h,e,m⟩

theorem Box.postPartial (H : Box d)
    {a : ∀ z : U, A.stalk z} {b : ∀ z : U, D.stalk z}
    (da : ∀ z : U, (A.stalk z).Deg i (a z))
    (db : ∀ z : U, (D.stalk z).Deg (i-1) (b z))
    (pb : ∀ z : U, d.p z (b z) = 0) (hb : ∀ z : U, d.h z (b z) = 0) :
    ∃ s, D.Γ.Deg i s ∧ (∀ z : U, d.p z (s z) = a z) ∧ (∀ z : U, d.h z (s z) = b z) := by
  classical
  obtain ⟨s,g,p,h⟩ := H.postΓ (i:=i) (a:=fun x => if h : x ∈ U then a ⟨x,h⟩ else 0)
    (b:=fun x => if h : x ∈ U then b ⟨x,h⟩ else 0)
    (fun x => by split; exact da ⟨x,_⟩; exact DG.deg_zero ..)
    (fun x => by split; exact db ⟨x,_⟩; exact DG.deg_zero ..)
    (fun x => by split; exact pb ⟨x,_⟩; exact map_zero _)
    (fun x => by split; exact hb ⟨x,_⟩; exact map_zero _)
  exact ⟨s,g,fun z => (p z).trans (_root_.dite_eq_left z.property),fun z => (h z).trans (_root_.dite_eq_left z.property)⟩

theorem Box.res_surjective (H : Box d) (o : IsOpen U) :
    Function.Surjective (D.res U) := by
  apply DG.Hom.surjective_of_deg
  intro i s ds
  have m (z : U) : (D.stalk z).Deg i (s z) := (Γ.deg_iff s).mp ds z
  obtain ⟨t,_,p,h⟩ := H.postPartial (fun z => (d.p z).deg₀ (m z))
    (fun z => d.h_deg (m z)) (fun _ => d.ph ..) (fun _ => d.hh ..)
  exact ⟨t,H.ΓOn_ext o p h⟩

theorem Box.eval_surjective (H : Box d) (x) : Function.Surjective (D.eval x) := by
  intro b
  obtain ⟨U,o,h,s,rfl⟩ := D.realize_open b
  obtain ⟨t,rfl⟩ := H.res_surjective o s
  exact ⟨t,rfl⟩

theorem R_res_surjective (A : Sheaf X) (o : IsOpen U) :
    Function.Surjective (A.R.res U) :=
  A.box.res_surjective o

theorem R_eval_surjective (A : Sheaf X) (x) : Function.Surjective (A.R.eval x) :=
  A.box.eval_surjective x

theorem evR_surjective (A : Sheaf X) (x) : Function.Surjective (A.evR x) :=
  (A.dr.surjective_p x).comp (A.R_eval_surjective x)

theorem Map.RΓ_faithful : Function.Injective (RΓ : A.Map f B i → _) := by
  intro u v e
  ext y a
  obtain ⟨s,rfl⟩ := A.evR_surjective (f y) a
  rw [← u.evR_RΓ,← v.evR_RΓ,e]

end Post

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
