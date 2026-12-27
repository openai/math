module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.BoxLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.BoxExist

/-!
# Godement resolution: the functor

Choose a postbox for every sheaf. By universal lifting this defines a strict additive
functor on homogeneous maps (over arbitrary continuous maps).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}

structure Postbox (A : Sheaf X) where
  base : Sheaf X
  mod (K : Type) [CommRing K] [∀ x, Module K (A.stalk x)] [A.Linear K] (x : X) :
    Module K (base.stalk x)
  dr : DR A base
  box : Box dr
  compat (K : Type) [CommRing K] [∀ x, Module K (A.stalk x)] [A.Linear K] :
    letI := mod K
    base.Linear K ∧ dr.Scalar K

theorem postbox_nonempty (A : Sheaf X) : Nonempty A.Postbox := by
  obtain ⟨_,d,h⟩ := has_box A
  exact ⟨⟨_,fun K _ _ _ => (h.hasScalar K).choose, d,h,
    fun K _ _ _ => (h.hasScalar K).choose_spec⟩⟩

def postbox (A : Sheaf X) := Classical.choice (postbox_nonempty A)

/-- Normalized Godement resolution. The `rez` is for canonical behavior of
the ℤ-module instance. -/
@[expose, instance_reducible] def R (A : Sheaf X) : Sheaf X :=
  { A.postbox.base with
    stalk := fun x =>
      (A.postbox.base.stalk x).rez (A.postbox.mod ℤ x).smul (int_smul_eq_zsmul _) }

instance [∀ x, Module K (A.stalk x)] [A.Linear K] :
    Module K (A.R.stalk x) := A.postbox.mod K x

instance [∀ x, Module K (A.stalk x)] [A.Linear K] : A.R.Linear K where
  stalk x :=
    let l := (A.postbox.compat K).1.stalk x
    ⟨l.d_smul,l.part_smul⟩
  smul := (A.postbox.compat K).1.smul

theorem exists_dr (A : Sheaf X) :
    ∃ d : DR A A.R, Box d ∧
      ∀ (K : Type) [CommRing K] [∀ x, Module K (A.stalk x)] [A.Linear K], d.Scalar K := by
  let m := A.postbox
  let d : DR A A.R := {
    η := {
      at_ := fun x => {
        toAddMonoidHom := (m.dr.η x).toAddMonoidHom
        map_deg := (m.dr.η x).map_deg
        d_map := fun a => (m.dr.η x).d_map a }
      good' := m.dr.η.good }
    p := fun x => {
      toAddMonoidHom := (m.dr.p x).toAddMonoidHom
      map_deg := (m.dr.p x).map_deg
      d_map := fun b => (m.dr.p x).d_map b }
    h := m.dr.h
    ofDeg := m.dr.ofDeg
    pη := m.dr.pη
    ph := m.dr.ph
    hη := m.dr.hη
    hh := m.dr.hh
    hd := m.dr.hd }
  refine ⟨d, ⟨m.box.detect, m.box.post⟩, ?_⟩
  intro K _ _ _
  let := m.mod K
  exact ⟨(m.compat K).2.η, (m.compat K).2.p, (m.compat K).2.h⟩

def dr (A : Sheaf X) : DR A A.R := A.exists_dr.choose

theorem box (A : Sheaf X) : Box A.dr := A.exists_dr.choose_spec.1

theorem scalarR (A : Sheaf X) (K : Type) [CommRing K]
    [∀ x, Module K (A.stalk x)] [A.Linear K] :
    A.dr.Scalar K :=
  A.exists_dr.choose_spec.2 K

/-- Unit into the Godement resolution. -/
abbrev η (A : Sheaf X) : A.Hom A.R := A.dr.η

/-- Stalkwise retraction of `η`. -/
abbrev projR (A : Sheaf X) (x) : (A.R.stalk x).Hom (A.stalk x) := A.dr.p x

/-- Stalkwise contraction homotopy. -/
abbrev hR (A : Sheaf X) (x) : A.R.stalk x →+ A.R.stalk x := A.dr.h x

theorem GE.R (h : A.GE i) : A.R.GE i := A.box.ge h

theorem injective_η (A : Sheaf X) : A.η.Injective := A.dr.injective_η

theorem bijective_η [DiscreteTopology X] (A : Sheaf X) : A.η.Bijective :=
  fun _ => A.box.bijective_η_isolated (isOpen_discrete _)

theorem projR_η (A : Sheaf X) (x a) : A.projR x (A.η x a) = a :=
  A.dr.pη x a

section
variable (A K) [∀ x, Module K (A.stalk x)] [A.Linear K]

theorem η_linear : A.η.Linear K := (A.scalarR K).η

theorem projR_linear (x) : (A.projR x).Linear K := (A.scalarR K).p x

variable {K}

@[simp] theorem projR_smul (z) (r : K) (b) : A.projR z (r • b) = r • A.projR z b :=
  A.projR_linear K z r b
@[simp] theorem hR_smul (z) (r : K) (b) : A.hR z (r • b) = r • A.hR z b :=
  (A.scalarR K).h z r b

end

namespace Map

/-- Godement functor on coefficients over continuous maps. -/
def R (u : A.Map f B i) : A.R.Map f B.R i :=
  B.box.lift A.dr u

@[simp] theorem R_η (u : A.Map f B i) (y a) :
    u.R.getHere y (A.η.here (no_index (f y)) a) = B.η y (u y a) :=
  B.box.lift_η A.dr u y a

@[simp] theorem projR_R (u : A.Map f B i) (y b) :
    B.projR y (u.R.getHere y b) = u y (A.projR (f y) b) :=
  B.box.p_lift A.dr u y b

@[simp] theorem hR_R (u : A.Map f B i) (y b) :
    B.hR y (u.R.getHere y b) = tw i (u.R y (A.hR (f y) b)) :=
  B.box.h_lift A.dr u y b

theorem R_eq (u : A.Map f B i) (v : A.R.Map f B.R i)
    (p : ∀ y a, B.projR y (v y a) = u y (A.projR (f y) a))
    (h : ∀ y a, B.hR y (v y a) = tw i (v y (A.hR (f y) a))) :
    u.R = v :=
  B.box.lift_eq A.dr u v p h

@[simp] theorem R_cast (u : A.Map f B i) (e : i = j) :
    (u.cast e).R = u.R.cast e := by subst j; rfl

@[simp] theorem R_rebase (u : A.Map f B i) {f'} (e : f = f') :
    (u.rebase e).R = u.R.rebase e := by subst f'; rfl

@[simp] theorem R_id (A : Sheaf X) : A.id.R = A.R.id := A.box.lift_id

@[simp] theorem R_compose (v : B.Map g C j) (u : A.Map f B i) :
    (v.compose u).R = v.R.compose u.R :=
  B.box.lift_compose A.dr u C.box v

@[simp] theorem R_comp (v : B.Map g C) (u : A.Map f B) :
    (v.comp u).R = v.R.comp u.R := v.R_compose u

@[simp] theorem R_composeLeft (v : B.Map g C) (u : A.Map f B i) :
    (v.composeLeft u).R = v.R.composeLeft u.R := by
  rw [composeLeft,R_cast,R_compose]; rfl

@[simp] theorem R_composeRight (v : B.Map g C i) (u : A.Map f B) :
    (v.composeRight u).R = v.R.composeRight u.R := by
  rw [composeRight,R_cast,R_compose]; rfl

@[simp] theorem R_add (u v : A.Map f B i) : (u+v).R = u.R + v.R :=
  B.box.lift_add A.dr u v

@[expose] def toR : A.Map f B i →+ A.R.Map f B.R i :=
  .mk' R R_add

@[simp] theorem R_zero : (0 : A.Map f B i).R = 0 := map_zero toR
@[simp] theorem R_sub (u v : A.Map f B i) : (u-v).R = u.R - v.R := map_sub toR u v
@[simp] theorem R_neg (u : A.Map f B i) : (-u).R = -u.R := map_neg toR u
@[simp] theorem R_tw (j) (u : A.Map f B i) : (tw j u).R = tw j u.R := map_tw toR j u

theorem R_sum {I : Type*} (s : Finset I) (u : I → A.Map f B i) :
    (∑ k ∈ s, u k).R = ∑ k ∈ s, (u k).R := map_sum toR ..

theorem Semilinear.R [∀ x, Module K (A.stalk x)] [A.Linear K]
    [∀ y, Module L (B.stalk y)] [B.Linear L]
    {u : A.Map f B i} {σ : K →+* L} (h : u.Semilinear σ) :
    u.R.Semilinear σ :=
  B.box.lift_semilinear (A.scalarR K) (B.scalarR L) h

@[simp] theorem R_scale (A : Sheaf X) (K : Type) [CommRing K]
    [∀ x, Module K (A.stalk x)] [A.Linear K] (r) :
    (A.scale K r).R = A.R.scale K r :=
  R_eq _ _ (fun _ _ => A.projR_smul _ _ _) (fun _ _ => A.hR_smul _ _ _)

@[simp] theorem R_smul [∀ y, Module K (B.stalk y)] [B.Linear K] (r : K) (u : A.Map f B i) :
    (r • u).R = r • u.R := by
  have : r • u = (B.scale K r).composeLeft u := by ext; rfl
  rw [this,R_composeLeft,R_scale]; ext; rfl

theorem R_faithful : Function.Injective (R : A.Map f B i → _) := by
  intro u v e
  ext y a
  apply B.injective_η y
  rw [← u.R_η,e,v.R_η]

end Map

section Move
variable (A) {x' : X}

theorem move_projR (e : x = x') (a) :
    A.move e (A.projR x a) = A.projR x' (A.R.move e a) := by subst x'; rfl
theorem move_hR (e : x = x') (a) :
    A.R.move e (A.hR x a) = A.hR x' (A.R.move e a) := by subst x'; rfl

end Move

namespace Map

/-- Locality, allowing different maps of spaces whose germs agree. -/
theorem R_congr_local_move (u : A.Map f B i) {f'} (v : A.Map f' B i)
    {y₀} (h : ∀ᶠ y in 𝓝 y₀, ∃ e : f y = f' y, ∀ a, u y a = v y (A.move e a)) :
    ∃ e : f y₀ = f' y₀, ∀ a, u.R y₀ a = v.R y₀ (A.R.move e a) := by
  let P y (b c : B.R.stalk y) :=
    (∀ᶠ z in 𝓝 y, ∃ e : f z = f' z, ∀ a, u z a = v z (A.move e a)) ∧
      ∃ e : f y = f' y, ∃ a, u.R y a = b ∧ v.R y (A.R.move e a) = c
  obtain ⟨e,_⟩ := h.self_of_nhds
  refine ⟨e,fun a => B.box.same P ?_ ?_ ?_ _ _ _ ⟨h,e,a,rfl,rfl⟩⟩
  · rintro y _ _ ⟨k,e,a,rfl,rfl⟩
    obtain ⟨s,g,rfl⟩ := A.R.realize a
    rw [A.R.move_apply]
    refine ⟨_,_,u.R.good g, v.R.good (s:=s) (e ▸ g), rfl, rfl, ?_⟩
    filter_upwards [k.eventually_nhds] with z m
    obtain ⟨e',_⟩ := m.self_of_nhds
    exact ⟨m,e',s (f z),rfl,by rw [A.R.move_apply]⟩
  · rintro y _ _ ⟨k,e,a,rfl,rfl⟩
    obtain ⟨_,m⟩ := k.self_of_nhds
    rw [u.projR_R,v.projR_R,m,A.move_projR]
  · rintro y r ih _ _ ⟨k,e,a,rfl,rfl⟩
    rw [u.hR_R,v.hR_R,map_tw,map_tw,← A.move_hR]
    exact congrArg _ (ih _ _ ⟨k,e,_,rfl,rfl⟩)

theorem R_congr_local (u v : A.Map f B i) {y₀} (h : ∀ᶠ y in 𝓝 y₀, u y = v y) :
    u.R y₀ = v.R y₀ :=
  DG.Hom.ext (u.R_congr_local_move v
    (h.mono fun _ e => ⟨rfl,DFunLike.congr_fun e⟩)).choose_spec

theorem R_zero_local (u : A.Map f B i) {y₀} (h : ∀ᶠ y in 𝓝 y₀, u y = 0) :
    u.R y₀ = 0 := by rw [u.R_congr_local 0 h,R_zero]; rfl

theorem R_congr_local' {u : A.Map f B i} {v : A.Map f B j} {y₀}
    (h : ∀ᶠ y in 𝓝 y₀, ∀ a, u y a = v y a) :
    ∀ a, u.R y₀ a = v.R y₀ a := by
  by_cases e : j = i
  · subst j
    intro a
    rw [u.R_congr_local v (h.mono fun _ => DG.Hom.ext)]
  have z : ∀ᶠ y in 𝓝 y₀, u y = 0 ∧ v y = 0 := by
    filter_upwards [h] with y hy
    have aux (a) : u y a = 0 := by
      induction a using DG.induction with
      | add _ _ m n => simp [m,n]
      | deg k a da =>
        rw [hy, ← ((v y).deg da).eq, ← hy]
        exact ((u y).deg da).eq_zero (by omega)
    exact ⟨DG.Hom.ext aux,DG.Hom.ext fun a => (hy a).symm.trans (aux a)⟩
  intro a
  rw [u.R_zero_local (z.mono fun _ m => m.1),v.R_zero_local (z.mono fun _ m => m.2)]
  rfl

theorem R_congr {u : A.Map f B i} {v : A.Map f B j}
    (h : ∀ y a, u y a = v y a) :
    ∀ y a, u.R y a = v.R y a :=
  fun _ => R_congr_local' (.of_forall h)

theorem R_comm {k l} {B' : Sheaf Y}
    {u : A.Map f B i} {v : B.Map g C j} {u' : A.Map f B' k} {v' : B'.Map g C l}
    (h : ∀ z a, v z (u (g z) a) = v' z (u' (g z) a)) :
    ∀ z a, v.R z (u.R (g z) a) = v'.R z (u'.R (g z) a) := by
  have := R_congr (u:=v.compose u) (v:=v'.compose u') h
  rw [R_compose,R_compose] at this
  exact this

theorem R_square {k l}
    {u : A.Map f B i} {v : B.Hom B' j} {u' : A.Hom A' k} {v' : A'.Map f B' l}
    (h : ∀ y a, v y (u y a) = v' y (u' (f y) a)) :
    ∀ y a, v.R y (u.R y a) = v'.R y (u'.R (f y) a) := by
  have := R_congr (u:=v.compose u) (v:=v'.compose u') h
  rw [R_compose,R_compose] at this
  exact this

theorem R_leftInverse {u : A.Hom A' i} {v : A'.Hom A j}
    (h : ∀ x a, v x (u x a) = a) :
    ∀ x a, v.R x (u.R x a) = a := by
  have := R_congr (u:=v.compose u) (v:=A.id) h
  rw [R_compose,R_id] at this
  exact this

theorem R_bijective_of_bijective {u : A.Hom A' i} (h : u.Bijective) :
    u.R.Bijective := by
  have l : ∀ x a, u.inverse h x (u x a) = a := fun x => (u x).inverse_apply _
  have r : ∀ x a, u x (u.inverse h x a) = a := fun x => (u x).apply_inverse _
  exact fun x => Function.bijective_iff_has_inverse.mpr
    ⟨_,R_leftInverse l x,R_leftInverse r x⟩

end Map

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
