module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Box

/-!
# Universal lift into a postbox

Given a map and D.R.'s on source and target, the latter a postbox, construct the
unique compatible lift. We first construct the underlying graded map, via the
greatest persistent relation respecting the two tags: coinduction proves additivity,
detection proves it's functional, and posting proves it's total by induction on
degree. The chain equation then follows by detection again.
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

namespace Box

namespace Solve

variable (d : DR A A') (e : DR B B') (u : A.Map f B i)

def Op (P : ∀ y, A'.stalk (f y) → B'.stalk y → Prop)
    (y) (a : A'.stalk (f y)) (b : B'.stalk y) : Prop :=
  ∃ s t, A'.Good (f y) s ∧ B'.Good y t ∧ s (f y) = a ∧ t y = b ∧
    ∀ᶠ z in 𝓝 y, e.p z (t z) = u z (d.p (f z) (s (f z))) ∧
      P z (tw i (d.h (f z) (s (f z)))) (e.h z (t z))

def Rel (y) (a : A'.stalk (f y)) (b : B'.stalk y) : Prop :=
  ∃ P, P ≤ Op d e u P ∧ P y a b

theorem mono : Monotone (Op d e u) := by
  rintro P Q h y a b ⟨_,_,g,k,l,m,w⟩
  exact ⟨_,_,g,k,l,m,w.mono fun _ hz => ⟨hz.1,h _ _ _ hz.2⟩⟩

theorem coind (P) (h : P ≤ Op d e u P) : P ≤ Rel d e u :=
  fun _ _ _ k => ⟨P,h,k⟩

theorem out : Rel d e u ≤ Op d e u (Rel d e u) := by
  rintro y a b ⟨P,h,k⟩
  exact mono d e u (coind d e u P h) _ _ _ (h _ _ _ k)

theorem pack : Op d e u (Rel d e u) ≤ Rel d e u :=
  coind d e u _ (mono d e u (out d e u))

theorem zero (y) : Rel d e u y 0 0 := by
  refine coind d e u (fun _ a b => a = 0 ∧ b = 0) ?_ _ _ _ ⟨rfl,rfl⟩
  rintro z _ _ ⟨rfl,rfl⟩
  exact ⟨_,_,A'.good_zero _,B'.good_zero _,rfl,rfl,.of_forall fun _ => by simp⟩

variable {d e u} {y : Y} {a a' : A'.stalk (f y)} {b b' : B'.stalk y}

theorem Rel.add (h : Rel d e u y a b) (k : Rel d e u y a' b') :
    Rel d e u y (a+a') (b+b') := by
  refine coind d e u (fun y a b => ∃ a₁ b₁ a₂ b₂,
    Rel d e u y a₁ b₁ ∧ Rel d e u y a₂ b₂ ∧ a₁+a₂ = a ∧ b₁+b₂ = b) ?_ _ _ _
    ⟨_,_,_,_,h,k,rfl,rfl⟩
  rintro z _ _ ⟨_,_,_,_,m,n,rfl,rfl⟩
  obtain ⟨_,_,g,s,rfl,rfl,o⟩ := out d e u _ _ _ m
  obtain ⟨_,_,g',s',rfl,rfl,o'⟩ := out d e u _ _ _ n
  refine ⟨_,_,g.add g',s.add s',rfl,rfl,?_⟩
  filter_upwards [o,o'] with x h h'
  simp only [Pi.add_apply,map_add,tw_add]
  exact ⟨by rw [h.1,h'.1], _,_,_,_,h.2,h'.2,rfl,rfl⟩

theorem Rel.tags (h : Rel d e u y a b) :
    e.p y b = u y (d.p (f y) a) ∧ Rel d e u y (tw i (d.h (f y) a)) (e.h y b) := by
  obtain ⟨_,_,_,_,rfl,rfl,o⟩ := out d e u _ _ _ h
  exact o.self_of_nhds

theorem extendRight {s} (g : A'.Good (f y) s) (h : Rel d e u y (s (f y)) b) :
    ∃ t, B'.Good y t ∧ t y = b ∧ ∀ᶠ z in 𝓝 y, Rel d e u z (s (f z)) (t z) := by
  obtain ⟨w,t,m,n,r,rfl,o⟩ := out d e u _ _ _ h
  refine ⟨_,n,rfl,?_⟩
  filter_upwards [(f.tendsto y).eventually (m.eq g r),
    (f.tendsto y).eventually m.eventually,n.eventually,o.eventually_nhds]
    with z eqn gw gt k
  exact pack d e u _ _ _ ⟨_,_,gw,gt,eqn,rfl,k⟩

theorem unique (H : Box e) (h : Rel d e u y a b) (k : Rel d e u y a b') :
    b = b' := by
  refine H.same (fun z b c => ∃ a, Rel d e u z a b ∧ Rel d e u z a c)
    ?_ ?_ ?_ _ _ _ ⟨_,h,k⟩
  · rintro z b c ⟨a,m,n⟩
    obtain ⟨s,g,rfl⟩ := A'.realize a
    obtain ⟨_,r,rfl,o⟩ := extendRight g m
    obtain ⟨_,t,rfl,o'⟩ := extendRight g n
    exact ⟨_,_,r,t,rfl,rfl,(o.and o').mono fun _ h => ⟨_,h⟩⟩
  · rintro z b c ⟨a,m,n⟩
    rw [m.tags.1,n.tags.1]
  · rintro z r ih b c ⟨a,m,n⟩
    exact ih _ _ ⟨_,m.tags.2,n.tags.2⟩

variable (d u) (H : Box e)

include H

theorem totalDeg (j) :
    ∀ y a, (A'.stalk (f y)).Deg j a →
      ∃ b, Rel d e u y a b ∧ (B'.stalk y).Deg (j+i) b := by
  obtain ⟨l,bdd⟩ := A'.bdd
  induction j using ascend (bound:=l) with
  | low j k =>
    intro y a da
    rw [bdd _ k da]
    exact ⟨_,zero ..,DG.deg_zero ..⟩
  | step j ih =>
    intro y a da
    obtain ⟨s,g,ds,rfl⟩ := A'.realize_deg da
    choose b r db using fun z => ih z _ ((d.h_deg (ds (f z))).tw i)
    have pb (z) : e.p z (b z) = 0 := by
      rw [(r z).tags.1]
      simp
    have hb (z) : e.h z (b z) = 0 := by
      have k := (r z).tags.2
      simp at k
      exact unique H k (zero ..)
    obtain ⟨t,tg,dt,p,h⟩ := H.post (fun z => (u z).deg ((d.p (f z)).deg₀ (ds (f z))))
      (fun z => (db z).cast (by omega)) pb hb
    refine ⟨t y, pack d e u _ _ _ ⟨_,_,g,tg y,rfl,rfl,.of_forall fun z => ⟨p z,?_⟩⟩,dt y⟩
    rw [h]
    exact r z

theorem total (y a) : ∃ b, Rel d e u y a b := by
  induction a using DG.induction with
  | deg j a h =>
    obtain ⟨b,r,_⟩ := totalDeg d u H j y a h
    exact ⟨b,r⟩
  | add _ _ m n =>
    obtain ⟨_,h⟩ := m
    obtain ⟨_,k⟩ := n
    exact ⟨_,h.add k⟩

theorem exists_lift :
    ∃ v : A'.Map f B' i,
      (∀ y a, e.p y (v y a) = u y (d.p (f y) a)) ∧
      (∀ y a, e.h y (v y a) = tw i (v y (d.h (f y) a))) := by
  choose w r using total d u H
  let v (y) : A'.stalk (f y) →+ B'.stalk y := .mk' (w y) (fun a b =>
    unique H (r y _) ((r y a).add (r y b)))
  have r : ∀ y a, Rel d e u y a (v y a) := r
  have p (y a) : e.p y (v y a) = _ := (r y a).tags.1
  have h (y a) : e.h y (v y a) = tw i (v y (d.h (f y) a)) := by
    rw [← map_tw]
    exact unique H (r y a).tags.2 (r y _)
  have good {y s} (g : A'.Good (f y) s) : B'.Good y (fun z => v z (s (f z))) := by
    obtain ⟨_,k,_,m⟩ := extendRight g (r y _)
    exact k.congr (m.mono fun z hz => unique H hz (r z _))
  have η : ∀ y a, v y (d.η (f y) a) = e.η y (u y a) := by
    refine H.sameUnary A f (fun g => good (d.η.good g)) (fun g => e.η.good (u.good g)) ?_ ?_
    · intro y a; rw [p,d.pη,e.pη]
    · intro y l _ a; rw [h,d.hη,e.hη,map_zero,tw_zero]
  have chain : ∀ y a, (B'.stalk y).d (v y a) = tw i (v y ((A'.stalk (f y)).d a)) := by
    refine H.sameUnary A' f (fun g => (good g).d) (fun g => (good g.d).tw i) ?_ ?_
    · intro y a
      rw [← DG.Hom.d_apply₀,map_tw,p,p,DG.Hom.d_apply,DG.Hom.d_apply₀]
    · intro y l ih a
      rw [e.hd,h,p,map_tw,map_tw,h,tw_tw,d.hd]
      rw [map_sub (v y), map_sub (v y), η]
      simp only [map_sub,map_tw,ih,tw_tw]
  have deg (y) : (A'.stalk (f y)).OfDeg (B'.stalk y) i (v y) := by
    intro j a da
    obtain ⟨b,m,db⟩ := totalDeg d u H j y a da
    rw [unique H (r y a) m]
    exact db
  exact ⟨⟨fun y => ⟨v y,deg y,chain y⟩,good⟩,p,h⟩

end Solve

variable {e : DR B B'} (H : Box e) (d : DR A A') (u : A.Map f B i)

/-- Canonical lift into a postbox. -/
def lift : A'.Map f B' i :=
  Classical.choose (Solve.exists_lift d u H)

theorem p_lift (y a) :
    e.p y (H.lift d u y a) = u y (d.p (f y) a) :=
  (Classical.choose_spec (Solve.exists_lift d u H)).1 _ _

theorem h_lift (y a) :
    e.h y (H.lift d u y a) = tw i (H.lift d u y (d.h (f y) a)) :=
  (Classical.choose_spec (Solve.exists_lift d u H)).2 _ _

theorem lift_η : ∀ y a, H.lift d u y (d.η (f y) a) = e.η y (u y a) := by
  refine H.sameUnary A f (fun k => (H.lift d u).good (d.η.good k))
    (fun k => e.η.good (u.good k)) ?_ ?_
  · intro y a; rw [p_lift,d.pη,e.pη]
  · intro y _ _ a; rw [h_lift,d.hη,e.hη,map_zero,tw_zero]

theorem lift_eq (v : A'.Map f B' i)
    (p : ∀ y a, e.p y (v y a) = u y (d.p (f y) a))
    (h : ∀ y a, e.h y (v y a) = tw i (v y (d.h (f y) a))) :
    H.lift d u = v := by
  apply Map.ext; refine fun y => DG.Hom.ext ?_
  revert y
  refine H.sameUnary A' f (H.lift d u).good v.good ?_ ?_
  · intro y a; rw [p_lift,p]
  · intro y _ ih a; rw [h_lift,h,map_tw,map_tw,ih]

theorem lift_id : H.lift e B.id = B'.id :=
  H.lift_eq _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)

theorem lift_compose {t : DR C C'} (K : Box t) (v : B.Map g C j) :
    K.lift d (v.compose u) = (K.lift e v).compose (H.lift d u) := by
  apply K.lift_eq
  · intro z a; simp [p_lift]
  · intro z a
    simp [h_lift]
    rw [tw_add_apply,tw_comm]

theorem lift_comp {t : DR C C'} (K : Box t) (u : A.Map f B) (v : B.Map g C) :
    K.lift d (v.comp u) = (K.lift e v).comp (H.lift d u) :=
  H.lift_compose d u K v

theorem lift_cast (r : i = j) :
    H.lift d (u.cast r) = (H.lift d u).cast r := by subst j; rfl

theorem lift_add (v : A.Map f B i) :
    H.lift d (u + v) = H.lift d u + H.lift d v := by
  apply H.lift_eq
  · intro y a; simp [p_lift]
  · intro y a; simp [h_lift]

@[expose] def liftAdd : A.Map f B i →+ A'.Map f B' i :=
  .mk' _ (H.lift_add d)

end Box

namespace DR

/-- Compatibility with module structures. -/
structure Scalar (d : DR A D) (K : Type) [CommRing K]
    [∀ x, Module K (A.stalk x)] [∀ x, Module K (D.stalk x)] : Prop where
  η : d.η.Linear K
  p (z) : (d.p z).Linear K
  h (z) (r : K) (b) : d.h z (r • b) = r • d.h z b

theorem Scalar.trans {d : DR A D} {e : DR D E}
    [∀ x, Module K (A.stalk x)] [∀ x, Module K (D.stalk x)] [∀ x, Module K (E.stalk x)]
    (hd : d.Scalar K) (he : e.Scalar K) :
    (d.trans e).Scalar K where
  η := he.η.comp hd.η
  p z := (hd.p z).comp (he.p z)
  h z r b := by simp [he.h,(he.p _).map_smul,hd.h,he.η.map_smul,smul_add]

end DR

namespace Box

variable {d : DR A A'} {e : DR B B'} (H : Box e)

section
variable [∀ x, Module K (A.stalk x)] [∀ x, Module K (A'.stalk x)]
    [∀ y, Module L (B.stalk y)] [∀ y, Module L (B'.stalk y)]
    [A'.Linear K] [B'.Linear L]

theorem lift_semilinear (hd : d.Scalar K) (he : e.Scalar L)
    {u : A.Map f B i} {σ : K →+* L} (hu : u.Semilinear σ) :
    (H.lift d u).Semilinear σ := by
  intro y r; revert y
  refine H.sameUnary A' f (fun g => (H.lift d u).good (g.smul r))
    (fun g => ((H.lift d u).good g).smul (σ r)) ?_ ?_
  · intro y a
    rw [p_lift, (hd.p _).map_smul, hu.map_smul, (he.p _).map_smul, p_lift]
  · intro y _ ih a
    rw [h_lift,hd.h,he.h,h_lift,smul_tw,map_tw,map_tw,ih]

end

section
variable (L) [∀ y, Module L (B.stalk y)] [B.Linear L]

@[expose] def scalarMap (r : L) : B'.Hom B' := H.lift e (B.scale L r)

theorem scalarMap_add (r s : L) :
    H.scalarMap L (r+s) = H.scalarMap L r + H.scalarMap L s := by
  have m : B.scale L (r+s) = B.scale L r + B.scale L s := by
    ext y a
    exact add_smul ..
  rw [scalarMap,m,lift_add]; rfl

theorem scalarMap_mul (r s : L) :
    H.scalarMap L (r*s) = (H.scalarMap L r).comp (H.scalarMap L s) := by
  have m : B.scale L (r*s) = (B.scale L r).comp (B.scale L s) := by
    ext y a
    exact mul_smul ..
  rw [scalarMap,m,H.lift_comp]; rfl

theorem scalarMap_one : H.scalarMap L 1 = B'.id := by
  have m : B.scale L 1 = B.id := by
    ext y a
    exact one_smul L _
  rw [scalarMap,m,lift_id]

theorem scalarMap_zero : H.scalarMap L 0 = 0 := by
  simpa using (H.scalarMap_add L 0 0)

include H in
theorem hasScalar :
    ∃ _ : ∀ y, Module L (B'.stalk y), B'.Linear L ∧ e.Scalar L := by
  let m (y) : Module L (B'.stalk y) := {
    smul := fun r => H.scalarMap L r y
    smul_zero := fun _ => map_zero _
    smul_add := fun _ => map_add _
    one_smul := by intro b; show H.scalarMap L 1 y b = b; rw [scalarMap_one]; rfl
    mul_smul := by intro r s b; change H.scalarMap L (r*s) y b = _; rw [scalarMap_mul]; rfl
    add_smul := by intro r s b; change H.scalarMap L (r+s) y b = _; rw [scalarMap_add]; rfl
    zero_smul := by intro b; change H.scalarMap L 0 y b = _; rw [scalarMap_zero]; rfl }
  refine ⟨m,⟨fun y => ⟨fun r => (H.scalarMap L r y).d_apply₀,
    fun i r => (H.scalarMap L r y).part_apply₀ i⟩,fun k r => (H.scalarMap L r).good k⟩,
    ⟨?_,?_,?_⟩⟩
  · exact fun y r b => (H.lift_η e (B.scale L r) y b).symm
  · exact fun y r b => H.p_lift e (B.scale L r) y b
  · exact fun y r b => H.h_lift e (B.scale L r) y b

end

end Box

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
