module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.TowerRel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push

/-!
# Comparisons removing passive axes in a measured slot

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BirchSwinnertonDyer

namespace BSD.P2

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat QSlot TowerEnd


variable {I J K : Type} [Finite I] [Finite J] [Finite K] [LinearOrder I] [LinearOrder J]
  [LinearOrder K]
variable {T U V : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E A : Type*} [Category* C] [Category* D] [Category* E] [Category* A]
  [Abelian C] [Abelian D] [Abelian E] [Abelian A]
variable {μ : BiAdd C D E} {τ : TMap₂ T U V}
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}

namespace Grid

abbrev reading (P : C ⥤ A) (X : Sh I T C) (ps : List (Cut T)) (t : T) : A :=
  P.obj ((Γ (QSlot X ps)).obj t)

def along (P : C ⥤ A) {ps qs} (h : Restr X ps qs) {t u : T} (le : t ≤ u) :
    reading P X ps t ⟶ reading P X qs u :=
  P.map ((Γmap (res X ps qs h)).app t ≫ (Γ (QSlot X qs)).map (homOfLE le))

end Grid

namespace Stack
open Grid

variable (S : Stack μ τ X Y Z)
variable (P : C ⥤ A) (Q : E ⥤ A) [P.Additive] [Q.Additive]

/-- A leg intertwines the two tower actions on measured sections
whenever they intertwine the stack (at concentrated twists on the right). -/
def Leg {ps us} {t : T} {v : V}
    (f : reading Q Z us v ⟶ reading P X ps t) : Prop :=
  ∀ ⦃qs rs⦄ ⦃a : TowerEnd X qs⦄ ⦃b : TowerEnd Z rs⦄,
    Regular X qs → Regular Z rs → rs = qs.map (τ.right 0).cut →
    (∀ {u} (hc : Concentrated Y u), (S.right hc).TowerRel a b) →
    ∀ (lx : Live X qs ps) (lz : Live Z rs us),
      (probe Q us lz v b).coeHom ≫ f = f ≫ (probe P ps lx t a).coeHom

/-- A joint comparison: restriction-and-increase on X, and likewise on Z;
legs Z→X at source and target; target legs jointly mono. -/
def Links {ps qs us vs} (hx : Restr X ps qs) (hz : Restr Z us vs)
    {t t' : T} {v v' : V} (tx : t ≤ t') (vz : v ≤ v') : Prop :=
  ∃ (n : ℕ)
    (f : Fin n → (reading Q Z us v ⟶ reading P X ps t))
    (g : Fin n → (reading Q Z vs v' ⟶ reading P X qs t')),
    (∀ i, S.Leg P Q (f i)) ∧
    (∀ i, S.Leg P Q (g i)) ∧
    (∀ i, along Q hz vz ≫ g i = f i ≫ along P hx tx) ∧
    (∀ ⦃B : A⦄ (k : B ⟶ reading Q Z vs v'), (∀ i, k ≫ g i = 0) → k = 0)

/-- Removing passive axes, for pairs of good slots on active axes. -/
def Traces (Good : List (Cut T) → Prop) : Prop :=
  ∀ ⦃ps qs us vs⦄, Good ps → Good qs →
    us = ps.map (τ.right 0).cut → vs = qs.map (τ.right 0).cut →
    ∀ (hx : Restr X ps qs) (hz : Restr Z us vs) (d : Cut T) (e : Cut V),
      e = (τ.right 0).cut d →
    ∀ v : V, ∃ t : T, S.Links P Q hx hz
      (show t ≤ t + d.val from le_add_of_nonneg_right d.2)
      (show v ≤ v + e.val from le_add_of_nonneg_right e.2)

variable {S P Q} {Good : List (Cut T) → Prop}

lemma Traces.shrink (h : S.Traces P Q Good)
    {ps qs us vs} (hp : Good ps) (hq : Good qs)
    (cp : us = ps.map (τ.right 0).cut) (cq : vs = qs.map (τ.right 0).cut)
    (hx : Restr X ps qs) (hz : Restr Z us vs)
    (v : V) : ∃ t, S.Links P Q hx hz (le_refl t) (le_refl v) := by
  obtain ⟨t,l⟩ := h hp hq cp cq hx hz 0 0 (_root_.map_zero (τ.right 0).cut).symm v
  have haux : ∀ (t' v') (_ : t' = t) (_ : v' = v)
      (tx : t ≤ t') (vz : v ≤ v'), S.Links P Q hx hz tx vz →
      S.Links P Q hx hz (le_refl t) (le_refl v) := by
    rintro _ _ rfl rfl _ _ l
    exact l
  exact ⟨t,haux _ _ (add_zero t) (add_zero v) _ _ l⟩

lemma Traces.single (h : S.Traces P Q Good)
    {ps us} (hp : Good ps) (cuts : us = ps.map (τ.right 0).cut)
    (v : V) :
    ∃ (t : T) (n : ℕ) (f : Fin n → (reading Q Z us v ⟶ reading P X ps t)),
      (∀ i, S.Leg P Q (f i)) ∧
      (∀ ⦃B : A⦄ (k : B ⟶ reading Q Z us v), (∀ i, k ≫ f i = 0) → k = 0) := by
  rw [← add_zero v]
  obtain ⟨t,n,_,g,_,leg,_,mono⟩ := h hp hp cuts cuts (.refl _ _) (.refl _ _)
    0 0 (_root_.map_zero (τ.right 0).cut).symm v
  exact ⟨_,n,g,leg,mono⟩

lemma Traces.vanish (h : S.Traces P Q Good)
    {ps us} (hp : Good ps) (cuts : us = ps.map (τ.right 0).cut)
    {qs rs} {a : TowerEnd X qs} {b : TowerEnd Z rs}
    (hq : Regular X qs) (hr : Regular Z rs) (cut' : rs = qs.map (τ.right 0).cut)
    (hrel : ∀ {u} (hc : Concentrated Y u), (S.right hc).TowerRel a b)
    (lx : Live X qs ps) (lz : Live Z rs us)
    (ha : ∀ t, probe P ps lx t a = 0) (v : V) :
    probe Q us lz v b = 0 := by
  obtain ⟨t,n,f,leg,mono⟩ := h.single hp cuts v
  exact mono (probe Q us lz v b).coeHom (fun i => by
    rw [leg i hq hr cut' hrel lx lz, ha]; exact comp_zero)
end Stack

namespace Grid

lemma along_self
    {I : Type} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A]
    {X : Sh I T C} (P : C ⥤ A) {ps : List (Cut T)} {t u : T}
    (le : t ≤ u) :
    along P (.refl X ps) le = P.map ((Γ (QSlot X ps)).map (homOfLE le)) := by
  rw [along, res_self, Γmap_id, NatTrans.id_app, Category.id_comp]

lemma along_refl
    {I : Type} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A]
    {X : Sh I T C} (P : C ⥤ A) {ps qs : List (Cut T)} {t : T}
    (h : Restr X ps qs) :
    along P h (le_refl t) = P.map ((Γmap (res X ps qs h)).app t) := by
  simp [along]

@[reassoc]
lemma along_comp
    {I : Type} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A]
    {X : Sh I T C} (P : C ⥤ A) {ps qs rs : List (Cut T)} {t u v : T}
    (h : Restr X ps qs) (k : Restr X qs rs) (a : t ≤ u) (b : u ≤ v) :
    along P h a ≫ along P k b = along P (h.trans k) (a.trans b) := by
  rw [along, along, along, ← P.map_comp, Category.assoc, NatTrans.naturality_assoc,
    ← Functor.map_comp, ← Category.assoc, ← NatTrans.comp_app, ← Γmap_comp,
    res_comp]
  rfl

@[reassoc]
lemma probe_along
    {I : Type} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C A : Type*} [Category* C] [Category* A] [Abelian C] [Abelian A]
    {X : Sh I T C} (P : C ⥤ A) {ps qs rs : List (Cut T)} {t u : T}
    [P.Additive] (x : TowerEnd X rs)
    (l : Live X rs ps) (h : Restr X ps qs) (a : t ≤ u) :
    (probe P ps l t x).coeHom ≫ along P h a =
      along P h a ≫ (probe P qs (l.res h) u x).coeHom := by
  simp only [probe_coeHom, gamma_coeHom, along, ← P.map_comp]
  rw [Category.assoc, NatTrans.naturality]
  simp only [← Category.assoc, ← NatTrans.comp_app, ← Γmap_comp]
  exact congrArg (fun k => P.map ((Γmap k).app t ≫ (Γ (QSlot X qs)).map (homOfLE a)))
    (res_slot x ps qs l h).symm

end Grid

namespace Stack
open Grid

variable {S : Stack μ τ X Y Z} {P : C ⥤ A} {Q : E ⥤ A} [P.Additive] [Q.Additive]
variable {ps qs : List (Cut T)} {us vs us' vs' : List (Cut V)} {t t' : T} {v v' w w' : V}

lemma Leg.back {f : reading Q Z us' w ⟶ reading P X ps t} (hf : S.Leg P Q f)
    (h : Restr Z us us') (vw : v ≤ w) :
    S.Leg P Q (along Q h vw ≫ f) := by
  intro qs rs a b rq rr cuts rel lx lz
  rw [probe_along_assoc, hf rq rr cuts rel lx (lz.res h), Category.assoc]

lemma Leg.slide {f : reading Q Z us v ⟶ reading P X ps t} (hf : S.Leg P Q f)
    (vw : v ≤ w) [IsIso (along Q (.refl Z us) vw)] :
    S.Leg P Q (inv (along Q (.refl Z us) vw) ≫ f) := by
  intro qs rs a b rq rr cuts rel lx lz
  rw [← cancel_epi (along Q (.refl Z us) vw), ← probe_along_assoc,
    IsIso.hom_inv_id_assoc, hf rq rr cuts rel lx lz, Category.assoc, IsIso.hom_inv_id_assoc]
  exact lz

variable {hx : Restr X ps qs} {hz : Restr Z us vs} {hz' : Restr Z us' vs'}
  {tx : t ≤ t'} {vz : v ≤ v'} {wz : w ≤ w'}

lemma Links.back
    (l : S.Links P Q hx hz' tx wz)
    (hu : Restr Z us us') (hv : Restr Z vs vs') (vw : v ≤ w) (vw' : v' ≤ w')
    (m : Mono (along Q hv vw')) :
    S.Links P Q hx hz tx vz := by
  obtain ⟨n,f,g,hf,hg,e,j⟩ := l
  refine ⟨n, _, _, fun i => (hf i).back hu vw, fun i => (hg i).back hv vw', ?_, ?_⟩
  · intro i
    rw [Category.assoc, ← e, along_comp_assoc, along_comp_assoc]
  · intro B k h
    rw [← cancel_mono (along Q hv vw'), zero_comp]
    exact j _ (fun i => by rw [Category.assoc, h])

lemma Links.slide
    (l : S.Links P Q hx hz tx vz)
    (vw : v ≤ w) (vw' : v' ≤ w')
    (i : IsIso (along Q (.refl Z us) vw)) (i' : IsIso (along Q (.refl Z vs) vw')) :
    S.Links P Q hx hz tx wz := by
  obtain ⟨n,f,g,hf,hg,e,j⟩ := l
  refine ⟨n, _, _, fun i => (hf i).slide vw, fun i => (hg i).slide vw', ?_, ?_⟩
  · intro i
    rw [← cancel_epi (along Q (.refl Z us) vw), along_comp_assoc,
      ← along_comp_assoc Q hz (.refl Z vs) vz vw',
      IsIso.hom_inv_id_assoc, e, Category.assoc, IsIso.hom_inv_id_assoc]
  · intro B k h
    rw [← cancel_mono (inv (along Q (.refl Z vs) vw')), zero_comp]
    exact j _ (fun i => by rw [Category.assoc, h])

variable (S P Q)

/-- The comparison on rectangles with extra passive pins. -/
def RectLinks : Prop :=
  ∀ ⦃ps qs gs us vs⦄ (hx : Restr X ps qs) (hz : Restr Z us vs),
    Regular X ps → Regular X qs → Regular Y gs → Regular Z us → Regular Z vs →
    us = gs.map (τ.left 0).cut ++ ps.map (τ.right 0).cut →
    vs = gs.map (τ.left 0).cut ++ qs.map (τ.right 0).cut →
    ∀ ⦃t t' u⦄ (tx : t ≤ t'), Concentrated (QSlot Y gs) u →
      S.Links P Q hx hz tx (show τ t u ≤ τ t' u from (τ.right u).monotone tx)

end Stack

namespace Grid
lemma append
    {I : Type} [Finite I] [LinearOrder I]
    {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C] [Abelian C] (X : Sh I T C) (ps gs) : Restr X ps (gs ++ ps) :=
  fun _ hp => Restr.refl _ _ _ (List.mem_append_right _ hp)

/-- Can pass from arbitrary ambient reading to rectangle with passive
pins. Geometry criterion for the leg construction. -/
def CanClear (τ : TMap₂ T U V) (X : Sh I T C) (Y : Sh J U D) (Z : Sh K V E)
    (Good : List (Cut T) → Prop) : Prop :=
  ∀ ⦃ps qs us vs⦄, Good ps → Good qs →
    us = ps.map (τ.right 0).cut → vs = qs.map (τ.right 0).cut →
    Regular X ps ∧ Regular X qs ∧
    ∀ (d : Cut T) (e : Cut V), e = (τ.right 0).cut d →
    ∀ v : V, ∃ (gs : List (Cut U)) (hs : List (Cut V)),
      Regular Y gs ∧ hs = gs.map (τ.left 0).cut ∧
      Regular Z (hs ++ us) ∧ Regular Z (hs ++ vs) ∧
      Mono ((Γmap (res Z vs (hs ++ vs) (append Z vs hs))).app (v + e.val)) ∧
      ∃ (t : T) (u : U), Concentrated (QSlot Y gs) u ∧
      ∃ (w w' : V) (_ : w ≤ w') (_ : v ≤ w) (b : v + e.val ≤ w')
        (c : τ t u ≤ w) (c' : τ (t + d.val) u ≤ w'),
        Mono ((Γ (QSlot Z (hs ++ vs))).map (homOfLE b)) ∧
        IsIso ((Γ (QSlot Z (hs ++ us))).map (homOfLE c)) ∧
        IsIso ((Γ (QSlot Z (hs ++ vs))).map (homOfLE c'))


end Grid

namespace Stack
open Grid

lemma RectLinks.traces
    {S : Stack μ τ X Y Z} {P : C ⥤ A} {Q : E ⥤ A} [P.Additive] [Q.Additive]
    [Q.PreservesMonomorphisms]
    (r : S.RectLinks P Q)
    {Good} (geo : CanClear τ X Y Z Good) : S.Traces P Q Good := by
  intro ps qs us vs hp hq cp cq hx hz d e ce v
  obtain ⟨rp,rq,g⟩ := geo hp hq cp cq
  obtain ⟨gs,hs,rg,ch,ru,rv,m,t,u,hcu,w,w',ww,a,b,c,c',mb,ic,ic'⟩ := g d e ce v
  refine ⟨t, ?_⟩
  have hz' : Restr Z (hs++us) (hs++vs) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Restr.refl Z _ _ (List.mem_append_left _ hp)
    · exact hz.trans (append Z vs hs) p hp
  have l := r hx hz' rp rq rg ru rv (by rw [ch, cp]) (by rw [ch, cq])
    (show t ≤ t + d.val from le_add_of_nonneg_right d.2) hcu
  have l' := l.slide (wz := ww) c c'
    (by rw [along_self]; infer_instance) (by rw [along_self]; infer_instance)
  exact l'.back (append _ _ _) (append _ _ _) a b (by rw [along]; infer_instance)

end Stack
end BSD.P2

namespace BSD.P2

open SharedCat


variable {I J K P : Type*}

namespace Grid
open RefinesPole

variable [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [HasOrdinary P]

/-- Full unary pins, all ordinary-supported at v. -/
def Pinned (v : Place ℚ) (ps : List (Cut (Twist I P Seam))) : Prop :=
  ∃ (ls : List I) (c : I → Cut P), ls.Nodup ∧ (∀ i, i ∈ ls) ∧
    ps = ls.map (fun i => unaryCut i (c i)) ∧
    ∀ i, ∃ w, c i ≤ pinCut P v w

lemma Pinned.single {I P : Type*} [AddCommGroup P] [Lattice P]
    [IsOrderedAddMonoid P] [HasOrdinary P] [Subsingleton I] {v : Place ℚ} (i : I) (c : Cut P)
    (h : ∃ w, c ≤ pinCut P v w) : Pinned v [unaryCut i c] :=
  ⟨[i], fun _ => c, by simp, fun j => by simp [Subsingleton.elim j i], rfl, fun _ => h⟩

open P3 TopologicalSpace
open scoped NNReal

lemma pinned_wsector [Subsingleton I] {p : Nat.Primes} (s : Clopens (PhasePlace p))
    (i : I) (d : ℝ≥0) :
    Pinned (.finite (ratPlace p)) [wsector (P := P) s i d] := by
  let c : Cut P := ⟨ordinary P (Pole.wsector s d),
    map_nonneg _ (map_nonneg _ d.coe_nonneg)⟩
  change Pinned _ [unaryCut i c]
  refine Pinned.single _ _ ⟨⟨d * Real.log p, mul_nonneg d.coe_nonneg (Phase.period_pos p).le⟩, ?_⟩
  show ordinary P _ ≤ ordinary P _
  exact (ordinary P).monotone' (by
    simpa [Pole.window_eq] using Pole.wsector_le_window s d d.coe_nonneg)

lemma pinned_window [Subsingleton I] (p : Nat.Primes) (i : I) (d : ℝ≥0) :
    Pinned (.finite (ratPlace p)) [window (P := P) p i d] :=
  pinned_wsector ⊤ i d

end Grid

namespace Twist

variable {S : Type*} [AddCommGroup P] [PartialOrder P]
  [AddCommGroup S] [PartialOrder S] [SeamFlip S]
  [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

/-- Extension on cuts. -/
def extCut (e : I ↪ K) :
    Cut (Twist I P S) →+o Cut (Twist K P S) :=
  (inflateMap 0 e).cut

variable (r : P) (e : I ↪ K) (f : J ↪ K)

theorem inflateMap_cut :
    (inflateMap (S := S) r e).cut = extCut e := rfl
theorem joinMap_cut₁ (u : Twist J P S) :
    ((joinMap r e f).right u).cut = extCut e := rfl
theorem joinMap_cut₂ (t : Twist I P S) :
    ((joinMap r e f).left t).cut = extCut f := rfl

@[simp] theorem val_extCut (x : Cut (Twist I P S)) :
    (extCut e x).val = x.val.extend e := rfl

@[simp] theorem extCut_unary (i : I) (x : Cut P) :
    extCut (S := S) e (unaryCut i x) = unaryCut (e i) x := by
  apply Subtype.ext
  simp

@[simp] theorem extCut_seam (i j : I) (x : Cut S) :
    extCut (P := P) e (seamCut i j x) = seamCut (e i) (e j) x := by
  apply Subtype.ext
  simp

open P3 TopologicalSpace

variable [HasOrdinary P] in
@[simp] theorem extCut_wsector {p : Nat.Primes} (s : Clopens (PhasePlace p))
    (i : I) (d : NNReal) :
    extCut (P := P) (S := S) e (wsector s i d) = wsector s (e i) d := by
  apply Subtype.ext
  simp [coe_wsector]

variable [HasOrdinary P] in
@[simp] theorem extCut_window (p : Nat.Primes) (i : I) (d : NNReal) :
    extCut (P := P) (S := S) e (window p i d) = window p (e i) d :=
  extCut_wsector e ⊤ i d

variable {e f}

lemma restrict_joinMap₁ {I J K P S : Type*} [AddCommGroup P] [PartialOrder P]
    [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
    (r : P) {e : I ↪ K} {f : J ↪ K}
    (h : Disjoint (Set.range e) (Set.range f))
    (t : Twist I P S) (u : Twist J P S) :
    (joinMap r e f t u).restrict e = t := by
  rw [joinMap_apply, restrict_boxplus, restrict_inflate, restrict_inflate_disjoint _ _ _ _ h.symm,
    boxplus_base]

lemma restrict_joinMap₂ {I J K P S : Type*} [AddCommGroup P] [PartialOrder P]
    [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
    (r : P) {e : I ↪ K} {f : J ↪ K}
    (h : Disjoint (Set.range e) (Set.range f))
    (t : Twist I P S) (u : Twist J P S) :
    (joinMap r e f t u).restrict f = u := by
  rw [joinMap_apply, restrict_boxplus, restrict_inflate, restrict_inflate_disjoint _ _ _ _ h,
    base_boxplus]

variable {x y : Twist K P S}

lemma extend_restrict_le_self {I K P S : Type*} [AddCommGroup P] [PartialOrder P]
    [AddCommGroup S] [PartialOrder S] [SeamFlip S] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
    {x : Twist K P S} (e : I ↪ K) (hx : 0 ≤ x) :
    (x.restrict e).extend e ≤ x := by
  constructor
  · intro k
    dsimp only
    by_cases h : k ∈ Set.range e
    · rcases h with ⟨_,rfl⟩; simp
    · rw [pole_extend_outside _ _ h]
      exact hx.1 k
  · intro k l
    dsimp only
    rw [seam_extend]
    by_cases h : k ∈ Set.range e
    · by_cases g : l ∈ Set.range e
      · rcases h with ⟨_,rfl⟩; rcases g with ⟨_,rfl⟩; simp
      · rw [SeamTuple.extend_eq_zero_right _ _ _ g]
        exact hx.2 k l
    · rw [SeamTuple.extend_eq_zero_left _ _ h]
      exact hx.2 k l

private lemma uncap {u : Twist I P S} (h : x ≤ y) (r : x.restrict e = u) :
    x ≤ y - (y.restrict e - u).extend e := by
  have H := extend_restrict_le_self e (sub_nonneg.mpr h)
  rw [restrict_sub,r] at H
  exact le_sub_comm.mp H

lemma common_upper_restrict [IsDirectedOrder (Twist K P S)]
    (h : Disjoint (Set.range e) (Set.range f))
    (he : x.restrict e = y.restrict e)
    (hf : x.restrict f = y.restrict f) :
    ∃ z : Twist K P S, x ≤ z ∧ y ≤ z ∧
      z.restrict e = x.restrict e ∧ z.restrict f = x.restrict f := by
  obtain ⟨z,xz,yz⟩ := exists_ge_ge x y
  let s := z - (z.restrict e - x.restrict e).extend e
  have se : s.restrict e = x.restrict e := by simp [s]
  refine ⟨s - (s.restrict f - x.restrict f).extend f,
    uncap (uncap xz rfl) rfl, uncap (uncap yz he.symm) hf.symm, ?_, by simp⟩
  rw [restrict_sub, se, restrict_eq_zero _ _ (h.mono_right (support_extend_subset _ _)), sub_zero]

end Twist

namespace AxBlock

variable {A I J K : Type}

def part (D : AxBlock A K) (e : I ↪ K) : AxBlock A I := .of (e.trans D.k)

lemma part_sub (D : AxBlock A K) (e : I ↪ K) : (D.part e).Sub e D where
  subset := by rintro _ ⟨i,rfl⟩; exact D.mem _
  eq := fun _ => rfl

lemma part_disjoint (D : AxBlock A K) {e : I ↪ K} {f : J ↪ K}
    (h : Disjoint (Set.range e) (Set.range f)) :
    Disjoint (D.part e).s (D.part f).s := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  exact Set.disjoint_left.mp h ⟨i,rfl⟩ ⟨j, D.k.injective hj⟩

end AxBlock

namespace Grid

abbrev other (e : I ↪ K) : ↥((Set.range e)ᶜ) ↪ K :=
  Function.Embedding.subtype _

lemma disjoint_other (e : I ↪ K) :
    Disjoint (Set.range e) (Set.range (other e)) :=
  Set.disjoint_right.mpr (by rintro _ ⟨x,rfl⟩; exact x.2)

lemma cover_other (e : I ↪ K) (k : K) :
    k ∈ Set.range e ∨ k ∈ Set.range (other e) :=
  or_iff_not_imp_left.mpr (fun h => ⟨⟨k,h⟩,rfl⟩)

end Grid
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
