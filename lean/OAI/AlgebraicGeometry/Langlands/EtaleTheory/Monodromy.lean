module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Journey

/-! # Finite monodromy realization -/

@[expose] public section

noncomputable section

set_option autoImplicit false

/-!
## Realizing a finite monodromy

On a path base every sufficiently continuous action of the loop group
on a finite abelian group is realized. Here we give the construction
given a single _marker_: a value in some finite locally constant sheaf
whose stabilizer acts trivially on the module.

On the orbit of the marker we get well-defined coordinates between the
base and other stalks; transition functions are locally constant by the
addressable predicate criterion. Valid sections are the ones locally
constant in these coordinates. That is, after every base change giving
a section in the marker orbit, it gives a locally constant section in
the resulting trivialization.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Sh Journey Filter Topology

variable {S : Site} {X U V : Spc} {p q r : S.Pt X} {F : Sh S X}

namespace Realize

variable {M : Type 1} [AddCommGroup M]

/-- Input data for realization. -/
structure Data (p : S.Pt X) (F : Sh S X) (M : Type 1) [AddCommGroup M] where
  base : S.PathBase X
  good : F.FinLisse
  act : Loop p →* AddMonoid.End M
  x : F.pt p
  fix : ∀ a : Loop p, a.map good x = x → act a = 1

namespace Data

variable (D : Data p F M)

def turn (a : Journey q r) : Loop p :=
  ((D.base.route p q).trans a).trans (D.base.route p r).symm

theorem turn_trans {s} (a : Journey q r) (b : Journey r s) :
    D.turn (a.trans b) = D.turn b * D.turn a := by
  ext
  simp [turn]

@[simp] theorem turn_loop (a : Loop p) : D.turn a = a := by
  ext
  simp [turn]

def go (a : Journey q r) : M ≃+ M where
  __ := D.act (D.turn a)
  invFun := D.act (D.turn a)⁻¹
  left_inv m := by
    change (D.act ((D.turn a)⁻¹) * D.act (D.turn a)) m = m
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv m := by
    change (D.act (D.turn a) * D.act ((D.turn a)⁻¹)) m = m
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl

theorem go_trans {s} (a : Journey q r) (b : Journey r s) (m : M) :
    D.go (a.trans b) m = D.go b (D.go a m) := by
  change D.act (D.turn _) m = _
  rw [turn_trans, map_mul]
  rfl

theorem go_loop (a : Loop p) (m : M) : D.go a m = D.act a m :=
  congrArg (fun g => D.act g m) (D.turn_loop a)

/-- Orbit predicate. -/
def Orbit (q) (y : F.pt q) : Prop :=
  ∃ a : Journey p q, a.map D.good D.x = y

theorem orbit_map (a : Journey q r) (y) :
    D.Orbit r (a.map D.good y) ↔ D.Orbit q y := by
  constructor
  · rintro ⟨b,e⟩
    exact ⟨b.trans a.symm, by simp [e]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b.trans a,rfl⟩

open Classical in
def basis (q) (y : F.pt q) : M ≃+ M :=
  if h : D.Orbit q y then D.go h.choose else AddEquiv.refl _

theorem basis_map_x (a : Journey p q) : D.basis q (a.map D.good D.x) = D.go a := by
  have hy : D.Orbit q (a.map D.good D.x) := ⟨a,rfl⟩
  rw [basis,dite_eq_left hy]
  generalize hb : hy.choose = b
  have e : b.map D.good D.x = a.map D.good D.x := hb ▸ hy.choose_spec
  have h : D.act (b.trans a.symm) = 1 := D.fix _ (by simp [e])
  ext m
  calc
    D.go b m = D.go ((b.trans a.symm).trans a) m := by
      rw [show (b.trans a.symm).trans a = b by ext; simp]
    _ = _ := by rw [go_trans, go_loop, h]; rfl

theorem basis_map (a : Journey q r) {y} (hy : D.Orbit q y) (m : M) :
    D.basis r (a.map D.good y) m = D.go a (D.basis q y m) := by
  obtain ⟨b,rfl⟩ := hy
  exact (DFunLike.congr_fun (D.basis_map_x (b.trans a)) m).trans (by rw [basis_map_x, go_trans])

theorem eventually_orbit {u : U ⟶ X} {t} (ht : F.Mem u t) (p : S.Pt U) :
    ∀ᶠ q in 𝓝 p, D.Orbit _ (t q) ↔ D.Orbit _ (t p) :=
  (addressable_iff D.base.refines D.good D.good D.good
    (P := fun _ x _ _ => D.Orbit _ x)).mpr (fun a x _ _ => D.orbit_map a x) ht ht ht p

theorem basis_near (u : U ⟶ X) (r : S.Pt U) :
    r.Near fun f => ∃ t, F.Mem (f ≫ u) t ∧ ∀ q, D.Orbit _ (t q) := by
  suffices ∀ r (y : F.pt (Pt.map r u)), D.Orbit _ y →
      r.Near fun f => ∃ t, F.Mem (f ≫ u) t ∧ ∀ q, D.Orbit _ (t q) from
    this r _ ⟨D.base.route ..,rfl⟩
  refine F.repr_pull u _ (fun _f hf _t ht q k => ?_)
  obtain ⟨_,g,hg,e,s,rfl⟩ := Pt.eventually_iff.mp (D.eventually_orbit ht q)
  exact ⟨_,_,S.comp hg hf, ⟨_,F.mem_pull ht g,fun r => (e r).mpr k⟩,s,rfl⟩

def Mem (u : U ⟶ X) (s : S.Pt U → M) : Prop :=
  ∀ ⦃V⦄ (f : V ⟶ U) ⦃t⦄, F.Mem (f ≫ u) t → ∀ q, D.Orbit _ (t q) →
    ∀ᶠ r in 𝓝 q, (D.basis _ (t r)).symm (s (r.map f)) =
      (D.basis _ (t q)).symm (s (q.map f))

variable {u : U ⟶ X} {s : S.Pt U → M}

theorem mem_pull (h : D.Mem u s) (f : V ⟶ U) :
    D.Mem (f ≫ u) (fun q => s (q.map f)) :=
  fun _ g => h (g ≫ f)

theorem mem_basis {t} (ht : F.Mem u t) (kt : ∀ q, D.Orbit _ (t q)) (m : M) :
    D.Mem u (fun q => D.basis _ (t q) m) := by
  intro V f l hl q k
  let b := (D.basis _ (l q)).symm (D.basis _ (t (q.map f)) m)
  have addr : Addressable (H := F) (fun _ x y _ => D.Orbit _ x → D.Orbit _ y →
      D.basis _ x m = D.basis _ y b) := by
    refine (addressable_iff D.base.refines D.good D.good D.good).mpr ?_
    intro p q a x y z
    rw [D.orbit_map, D.orbit_map]
    refine forall_congr' fun hx => forall_congr' (fun hy => ?_)
    rw [D.basis_map _ hx, D.basis_map _ hy, (D.go a).injective.eq_iff]
  filter_upwards [addr (F.mem_pull ht f) hl hl q,D.eventually_orbit hl q] with r e g
  exact (D.basis _ (l r)).symm_apply_eq.mpr
    (e.mpr (fun _ _ => by simp [b]; rfl) (kt (r.map f)) (g.mpr k))

theorem zero_iff (h : D.Mem u s) (p) :
    ∀ᶠ q in 𝓝 p, s q = 0 ↔ s p = 0 := by
  obtain ⟨_,f,hf,⟨t,ht,k⟩,r,rfl⟩ := D.basis_near u p
  refine Pt.eventually_of_chart hf ?_
  filter_upwards [h f ht r (k _)] with q e
  simpa using (show (D.basis _ (t q)).symm (s _) = 0 ↔
    (D.basis _ (t r)).symm (s _) = 0 from by rw [e])

open NumberTheory.Langlands.AG.Space in
theorem mem_local (h : ∀ p : S.Pt U, p.Near fun f => D.Mem (f ≫ u) (fun q => s (q.map f))) :
    D.Mem u s := by
  intro V f t ht q k
  obtain ⟨_,g,hg,hg',r,e⟩ := h (q.map f)
  obtain ⟨r,rfl,_⟩ := Pt.through e.symm
  refine Pt.eventually_of_chart (S.fst f hg) ?_
  have m : D.Mem ((pb.fst f g ≫ f) ≫ u) (fun p => s (p.map (pb.fst f g ≫ f))) := by
    rw [pb.condition]
    exact D.mem_pull hg' (pb.snd f g)
  exact m (𝟙 _) (F.mem_pull ht (pb.fst f g)) r k

@[instance_reducible]
def sheaf : Sh S X where
  pt _ := Ab.of M
  Mem u := D.Mem u
  laws.zero_mem _ := fun _ _ _ _ _ _ => Eventually.of_forall fun _ => by simp
  laws.sub_mem hs ht := fun _ f _ hl q k => by
    filter_upwards [hs f hl q k, ht f hl q k] with r e g
    rw [Pi.sub_apply, Pi.sub_apply, map_sub,map_sub,e,g]
  laws.mem_pull := D.mem_pull
  laws.mem_local _ := D.mem_local
  laws.zero_local h p e := Pt.eventually_iff.mp ((D.zero_iff h p).mono fun _ g => g.mpr e)
  laws.repr_pull u _ h q m := by
    obtain ⟨_,f,hf,⟨t,ht,k⟩,r,rfl⟩ := D.basis_near u q
    obtain ⟨m,rfl⟩ := (D.basis _ (t r)).surjective m
    exact h f hf _ (D.mem_basis ht k m) r

variable [Finite M]

theorem lisse : D.sheaf.FinLisse where
  finite _ := inferInstanceAs (Finite M)
  card _ := Eventually.of_forall fun _ => rfl
  apart := fun _ _ _ h p hp => (D.zero_iff h p).mono fun _ e => e.not.mpr hp

theorem natural (a : Journey p q) (m : M) :
    a.map D.lisse m = D.go a m := by
  have addr : Addressable (G := F) (H := D.sheaf)
      (fun _ x _ z => D.Orbit _ x → (D.basis _ x).symm z = m) := by
    intro U u s t w hs _ hw q
    by_cases h : D.Orbit _ (s q)
    · filter_upwards [D.eventually_orbit hs q, hw (𝟙 _) hs q h] with r e g
      exact imp_congr e ⟨g.symm.trans,g.trans⟩
    · filter_upwards [D.eventually_orbit hs q] with r e
      simp [e,h]
  rw [← D.basis_map_x]
  refine (D.basis ..).symm_apply_eq.mp
    ((a.preserves D.good D.good D.lisse _ addr D.x D.x m).mpr (fun _ => ?_) ⟨a,rfl⟩)
  apply (D.basis ..).symm_apply_eq.mpr
  have b : D.basis p D.x = D.go (1 : Loop p) := D.basis_map_x 1
  rw [b, D.go_loop, map_one]
  rfl

theorem natural_loop (a : Loop p) (m : M) : a.map D.lisse m = D.act a m :=
  (D.natural a m).trans (D.go_loop a m)

end Data
end Realize
end OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
## A single marker

An open neighborhood of identity in the loop group contains the
stabilizer of some stalk element in a single finite locally constant
sheaf. Use finite products.
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Sh Journey Filter Topology

variable {S : Site} {X : Spc} {p : S.Pt X}

namespace Marker
variable {I : Type} [Finite I] (F : I → Sh S X)

-- Minimal finite product for the marker argument, to keep this file independent
-- of additional constructions in the core API.
@[instance_reducible]
private def prod : Sh S X where
  pt p := Ab.of (∀ i, (F i).pt p)
  Mem u s := ∀ i, (F i).Mem u (fun p => s p i)
  laws.zero_mem _ i := (F i).zero_mem _
  laws.sub_mem h k i := (F i).sub_mem (h i) (k i)
  laws.mem_pull h f i := (F i).mem_pull (h i) f
  laws.mem_local s h i := (F i).mem_local _ (fun p => by
    obtain ⟨_,_,hf,k,e⟩ := h p
    exact ⟨_,_,hf,k i,e⟩)
  laws.zero_local {_ _ s} h p e := (Pt.eventually_iff (P := fun q => s q = 0)).mp (by
    filter_upwards [eventually_all.mpr (fun i => eventually_zero (h i) (congrFun e i))]
      with q hq using funext hq)
  laws.repr_pull u _ h := repr_family F u _ (fun f hf _ hs => h f hf _ hs)

private def proj (i : I) : (prod F).Hom (F i) where
  pt _ := ⟨⟨fun x => x i,rfl⟩,fun _ _ => rfl⟩
  mem h := h i

private theorem lisse (h : ∀ i, (F i).FinLisse) : (prod F).FinLisse := by
  have fin (i) := (h i).finite
  constructor
  · intro p
    exact inferInstanceAs (Finite (∀ i, (F i).pt p))
  · intro p
    let := Fintype.ofFinite I
    have m (q) : (prod F).mass q = ∏ i, (F i).mass q := Nat.card_pi
    filter_upwards [eventually_all.mpr (fun i => (h i).card p)] with q e
    simp only [m,e]
  · intro U u s hs p hp
    have : ∃ i, s p i ≠ 0 := by
      by_contra! e
      exact hp (funext e)
    obtain ⟨i,hi⟩ := this
    filter_upwards [(h i).apart (hs i) p hi] with q e using fun g => e (congrFun g i)

end Marker

theorem Loop.marker {P : Loop p → Prop} (h : ∀ᶠ a in 𝓝 1, P a) :
    ∃ (F : Sh S X) (hF : F.FinLisse) (x : F.pt p), ∀ a : Loop p, a.map hF x = x → P a := by
  obtain ⟨t,ht⟩ := eventually_basis 1 h
  have fin (i : ↥t) := i.val.property.finite p
  let I := Σ i : ↥t, i.val.val.pt p
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin I
  let G (j) := (e.symm j).1.val.val
  have g (j) : (G j).FinLisse := (e.symm j).1.val.property
  have l := Marker.lisse G g
  let x : (Marker.prod G).pt p := fun j => (e.symm j).2
  refine ⟨_,l,x,fun a ha => ht a (fun i hi => ?_)⟩
  have k (y : I) : a.map y.1.val.property y.2 = y.2 := by
    obtain ⟨j,rfl⟩ := e.symm.surjective y
    exact (a.natural l (g j) (Marker.proj G j) x).trans
      (congrArg ((Marker.proj G j).pt p) ha)
  ext y
  exact k ⟨⟨i,hi⟩,y⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
## Finite local systems and monodromy
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Site Sh Journey Filter Topology

variable {S : Site} {X : Spc} {p q r : S.Pt X}

/-- An action trivial on an open neighborhood of the identity. -/
structure Monodromy (p : S.Pt X) (M : Type 1) [AddCommGroup M] where
  act : Loop p →* AddMonoid.End M
  trivial : ∀ᶠ a in 𝓝 1, act a = 1

namespace Monodromy

variable {M N : Type 1} [AddCommGroup M] [AddCommGroup N]

variable (ρ : Monodromy p M) (σ : Monodromy p N) (h : S.PathBase X)

structure Witness where
  F : Sh S X
  good : F.FinLisse
  x : F.pt p
  fix : ∀ a : Loop p, a.map good x = x → ρ.act a = 1

def witness : Witness ρ :=
  Classical.choice (by
    obtain ⟨_,g,x,k⟩ := Loop.marker ρ.trivial
    exact ⟨⟨_,g,x,k⟩⟩)

def data (h : S.PathBase X) : Realize.Data p ρ.witness.F M :=
  ⟨h,ρ.witness.good,ρ.act,ρ.witness.x,ρ.witness.fix⟩

/-- Realizing sheaf, all stalks definitionally M, using chosen journeys
from p as identifications. -/
@[instance_reducible]
def inflate (h : S.PathBase X) : Sh S X :=
  (ρ.data h).sheaf

variable [Finite M] [Finite N]

theorem lisse : (ρ.inflate h).FinLisse := (ρ.data h).lisse

theorem loop (a : Loop p) (m : M) : a.map (ρ.lisse h) m = ρ.act a m :=
  (ρ.data h).natural_loop a m

theorem route (q) (m : M) : (h.route p q).map (ρ.lisse h) m = m := by
  refine ((ρ.data h).natural _ m).trans ?_
  change ρ.act (((h.route p p).trans (h.route p q)).trans (h.route p q).symm) m = _
  rw [show ((h.route p p).trans (h.route p q)).trans (h.route p q).symm = 1 by ext; simp,
    map_one]
  rfl

theorem transport (a : Journey q r) (m : M) :
    a.map (ρ.lisse h) m = ρ.act (((h.route p q).trans a).trans (h.route p r).symm) m := by
  rw [← loop ρ h,trans_map,trans_map,AddEquiv.trans_apply,AddEquiv.trans_apply,
    symm_map,route]
  exact (((h.route p r).map (ρ.lisse h)).symm_apply_eq.mpr (ρ.route h r _).symm).symm

/-- Inflate an intertwiner. -/
def map (f : M →+ N) (comm : ∀ a m, σ.act a (f m) = f (ρ.act a m)) :
    (ρ.inflate h).Hom (σ.inflate h) :=
  Hom.ofNatural h.refines (ρ.lisse h) (σ.lisse h) (fun _ => f)
    (fun _ _ => by rw [transport,transport]; exact comm _ _)

theorem map_pt (f : M →+ N) (comm : ∀ a m, σ.act a (f m) = f (ρ.act a m)) (q) :
    (ρ.map σ h f comm).pt q = f := rfl

end Monodromy

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

/-!
## Permutation packets
-/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Site Journey Filter Topology

variable {S : Site} {X : Spc} {p q r : S.Pt X} {I : Type 1}

/-- A permutation action with open kernel. -/
structure Carousel (p : S.Pt X) (I : Type 1) where
  act : Loop p →* Equiv.Perm I
  trivial : ∀ᶠ a in 𝓝 1, act a = 1

namespace Carousel
variable (C : Carousel p I)

/-- Transitive (including nonemptiness). -/
def Transitive : Prop :=
  Nonempty I ∧ ∀ i j, ∃ a, C.act a i = j

/-- Extend the action using the chosen journeys as identifications. -/
def ride (h : S.PathBase X) (a : Journey q r) : Equiv.Perm I :=
  C.act (((h.route p q).trans a).trans (h.route p r).symm)

@[simp] theorem ride_loop (h : S.PathBase X) (a : Loop p) :
    C.ride h a = C.act a := by
  unfold ride
  congr 1
  ext
  simp

section
variable (M : Type 1) [AddCommGroup M]

/-- Permutation action on functions. -/
def functions : Monodromy p (I → M) where
  act := {
    toFun := fun a => {
      toFun := fun f i => f ((C.act a).symm i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    map_one' := by
      ext f i
      change f ((C.act 1).symm i) = f i
      rw [map_one]
      rfl
    map_mul' := by
      intro a b
      ext f i
      change f ((C.act (a*b)).symm i) = _
      rw [map_mul]
      rfl }
  trivial := by
    filter_upwards [C.trivial] with a e
    ext f i
    change f ((C.act a).symm i) = _
    rw [e]
    rfl

end

@[instance_reducible]
def packet (h : S.PathBase X) (M : Type 1) [AddCommGroup M] : Sh S X :=
  (C.functions M).inflate h

variable (h : S.PathBase X) (M : Type 1) [AddCommGroup M] [Finite I] [Finite M]

theorem lisse : (C.packet h M).FinLisse := (C.functions M).lisse h

theorem packet_transport (a : Journey q r) (f : I → M) (i : I) :
    (a.map (C.lisse h M) f : I → M) i = f ((C.ride h a).symm i) :=
  congrFun ((C.functions M).transport h a f) i

end Carousel

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
