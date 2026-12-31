module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.Expansion
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

/-! # Shift matrices on cochain complexes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open GAlg

variable {ι κ : Type 1} {d : ι → ℕ} {n : ℕ}

namespace GAlg.Slot

abbrev next (s : Slot d n) : Slot d (n+1) := ⟨s.i,s.j+1,by have := s.eq; omega⟩

/-- A slot in positive degree is either starting here or the successor of another slot. -/
lemma cases_or (s : Slot d (n+1)) :
    (∃ i h, s = ⟨i,0,h⟩) ∨ (∃ t : Slot d n, s = t.next) := by
  rcases s with ⟨i,_|j,e⟩
  · exact .inl ⟨i,e,rfl⟩
  · exact .inr ⟨⟨i,j,by omega⟩,rfl⟩

abbrev reindex (e : κ → ℕ) (r : ι → κ) (s : Slot (e ∘ r) n) : Slot e n :=
  ⟨r s.i,s.j,s.eq⟩

end GAlg.Slot

namespace Cx

variable (A : Cx) {B : Cx}

def slotD : (∀ s : Slot d n, (A.X s.j)) →+ (∀ s : Slot d (n+1), (A.X s.j)) :=
  AddMonoidHom.pi fun
    | ⟨_,0,_⟩ => 0
    | ⟨i,j+1,e⟩ => (A.d j).comp (Pi.evalAddMonoidHom (fun s : Slot d n => (A.X s.j)) ⟨i,j,by omega⟩)

lemma slotD_next (x) (s : Slot d n) : A.slotD x s.next = A.d s.j (x s) := rfl

lemma slotD_start (x) (i : ι) (e : 0+d i=n+1) : A.slotD x ⟨i,0,e⟩ = 0 := rfl

@[instance_reducible]
def slot (d : ι → ℕ) : Cx where
  X n := .of (∀ s : Slot d n, (A.X s.j))
  d _ := A.slotD
  d_d n x := by
    funext s
    change A.slotD (A.slotD x) s = 0
    rcases s.cases_or with ⟨_,_,rfl⟩|⟨s,rfl⟩
    · rfl
    rw [slotD_next]
    rcases s.cases_or with ⟨_,_,rfl⟩|⟨s,rfl⟩
    · rw [slotD_start,map_zero]
    · exact A.d_d _ _

open scoped Classical in
def put (s : Slot d n) : A.X s.j →+ (A.slot d).X n :=
  AddMonoidHom.single (fun s : Slot d n => (A.X s.j)) s

set_option backward.isDefEq.respectTransparency.types false in
lemma put_same (s : Slot d n) (x) : A.put s x s = x := by
  classical
  simp [put,AddMonoidHom.single]

set_option backward.isDefEq.respectTransparency.types false in
lemma put_ne (s : Slot d n) (x) {t} (h : t ≠ s) : A.put s x t = 0 := by
  classical
  simp [put,AddMonoidHom.single,h]

lemma d_put (s : Slot d n) (x) :
    (A.slot d).d n (A.put s x) = A.put s.next (A.d s.j x) := by
  funext t
  change A.slotD (A.put s x) t = _
  rcases t.cases_or with ⟨_,_,rfl⟩|⟨t,rfl⟩
  · rw [put_ne,slotD_start]
    intro e
    exact Nat.succ_ne_zero _ (congrArg Slot.j e.symm)
  rw [slotD_next]
  by_cases h : t = s
  · subst t; rw [put_same,put_same]
  · rw [put_ne _ _ _ h, map_zero,put_ne]
    exact fun e => h (Slot.i_injective (congrArg (Slot.i (n:=n+1)) e))

def look (s : Slot d n) : (A.slot d).X n →+ A.X s.j where
  toFun x := x s
  map_zero' := rfl
  map_add' _ _ := rfl

lemma put_sum [Finite ι] (x : (A.slot d).X n) :
    ∑ s : Slot d n, A.put s (A.look s x) = x := by
  funext t
  change A.look t (∑ s : Slot d n, A.put s (A.look s x)) = _
  rw [map_sum, Fintype.sum_eq_single t]
  · exact A.put_same ..
  · exact fun s h => A.put_ne s _ (Ne.symm h)

lemma put_ext [Finite ι] {G : Type*} [AddCommGroup G]
    (f g : (A.slot d).X n →+ G)
    (h : ∀ (s : Slot d n) x, f (A.put s x) = g (A.put s x)) (x) : f x = g x := by
  rw [← A.put_sum x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun s _ => h s _

lemma put_closed (s : Slot d n) {x} (h : A.d s.j x = 0) :
    (A.slot d).d n (A.put s x) = 0 := by rw [d_put,h,map_zero]

def putCycles (s : Slot d n) : A.cycles s.j →+ (A.slot d).cycles n :=
  ((A.put s).comp (A.cycles _).subtype).codRestrict _ fun x => A.put_closed s x.2

lemma put_kills (s : Slot d n) :
    A.Kills (((A.slot d).π n).comp (A.putCycles s)) := by
  cases n with
  | zero =>
    rcases s with ⟨i,_|j,e⟩
    · trivial
    · omega
  | succ n =>
    rcases s.cases_or with ⟨_,_,rfl⟩|⟨s,rfl⟩
    · trivial
    · intro x
      exact ((A.slot d).cls_congr (A.d_put s x).symm).trans ((A.slot d).cls_d _)

def putH (s : Slot d n) : A.H s.j →+ (A.slot d).H n :=
  A.lift _ (A.put_kills s)

lemma putH_cls (s : Slot d n) (x h) :
    A.putH s (A.cls x h) = (A.slot d).cls (A.put s x) (A.put_closed s h) :=
  A.lift_cls ..

lemma look_closed (s : Slot d n) {x} (h : (A.slot d).d n x = 0) :
    A.d s.j (A.look s x) = 0 :=
  congrFun h s.next

def lookCycles (s : Slot d n) : (A.slot d).cycles n →+ A.cycles s.j :=
  ((A.look s).comp ((A.slot d).cycles _).subtype).codRestrict _ fun x => A.look_closed s x.2

def lookH (s : Slot d n) : (A.slot d).H n →+ A.H s.j :=
  (A.slot d).lift ((A.π s.j).comp (A.lookCycles s)) (by
    cases n with
    | zero => trivial
    | succ n =>
      intro x
      rcases s.cases_or with ⟨_,_,rfl⟩|⟨s,rfl⟩
      · exact A.cls_zero
      · exact A.cls_d (x s))

lemma lookH_cls (s : Slot d n) (x h) :
    A.lookH s ((A.slot d).cls x h) = A.cls (A.look s x) (A.look_closed s h) :=
  (A.slot d).lift_cls ..

lemma lookH_putH (s : Slot d n) (x) :
    A.lookH s (A.putH s x) = x := by
  induction x using A.induction
  rw [putH_cls,lookH_cls]
  exact A.cls_congr (A.put_same ..)

lemma lookH_putH_ne (s : Slot d n) (x) {t} (h : t ≠ s) :
    A.lookH t (A.putH s x) = 0 := by
  induction x using A.induction
  rw [putH_cls,lookH_cls]
  exact (A.cls_congr (A.put_ne s _ h)).trans A.cls_zero

lemma putH_sum [Finite ι] (x : (A.slot d).H n) :
    ∑ s : Slot d n, A.putH s (A.lookH s x) = x := by
  induction x using (A.slot d).induction with
  | cls x hx =>
    let z : (A.slot d).cycles n := ⟨x,hx⟩
    have e : ∑ s : Slot d n, A.putCycles s (A.lookCycles s z) = z := by
      apply Subtype.ext
      change ((A.slot d).cycles n).subtype (∑ s : Slot d n, A.putCycles s (A.lookCycles s z)) = x
      rw [map_sum]
      exact A.put_sum x
    simp only [lookH_cls,putH_cls]
    change ∑ s : Slot d n, (A.slot d).π n (A.putCycles s (A.lookCycles s z)) = _
    rw [← map_sum, e]; rfl

lemma putH_bijective [Finite ι] (d : ι → ℕ) (n) :
    Function.Bijective (fun x => ∑ s : Slot d n, A.putH s (x s) :
      (∀ s : Slot d n, (A.H s.j)) → (A.slot d).H n) :=
  Function.bijective_iff_has_inverse.mpr ⟨fun x s => A.lookH s x, fun x => by
    dsimp only
    funext t
    rw [map_sum,Fintype.sum_eq_single t,lookH_putH]
    exact fun s h => A.lookH_putH_ne s _ (Ne.symm h), A.putH_sum⟩

variable {A}

def Hom.slot (f : A.Hom B) (d : ι → ℕ) : (A.slot d).Hom (B.slot d) where
  f n := AddMonoidHom.pi (fun s : Slot d n => (f.f s.j).comp (A.look s))
  comm n x := by
    funext s
    rcases s.cases_or with ⟨_,_,rfl⟩|⟨s,rfl⟩
    · exact (map_zero (f.f 0)).symm
    · exact f.comm s.j (x s)

lemma Hom.slot_apply (f : A.Hom B) (x) (s : Slot d n) :
    (f.slot d).f n x s = f.f s.j (x s) := rfl

lemma Hom.slot_put (f : A.Hom B) (s : Slot d n) (x) :
    (f.slot d).f n (A.put s x) = B.put s (f.f s.j x) := by
  funext t
  rw [Hom.slot_apply]
  by_cases h : t = s
  · subst t; rw [put_same,put_same]
  · rw [A.put_ne s _ h,map_zero,B.put_ne s _ h]

lemma Hom.slot_putH (f : A.Hom B) (s : Slot d n) (x) :
    (f.slot d).H n (A.putH s x) = B.putH s (f.H s.j x) := by
  induction x using A.induction
  rw [putH_cls,H_cls,H_cls,putH_cls]
  exact (B.slot d).cls_congr (f.slot_put ..)

lemma Hom.slot_lookH (f : A.Hom B) (s : Slot d n) (x) :
    B.lookH s ((f.slot d).H n x) = f.H s.j (A.lookH s x) := by
  induction x using (A.slot d).induction
  rw [H_cls,lookH_cls,lookH_cls,H_cls]; rfl

section

variable [Finite ι]
  (f : ∀ n (s : Slot d n), A.X s.j →+ B.X n)
  (h : ∀ n (s : Slot d n) (x), B.d n (f n s x) = f _ s.next (A.d s.j x))

def foldTerm (n) : (A.slot d).X n →+ B.X n :=
  ∑ s : Slot d n, (f n s).comp (A.look s)

lemma foldTerm_put (s : Slot d n) (x) :
    foldTerm f n (A.put s x) = f n s x := by
  rw [foldTerm,AddMonoidHom.finsetSum_apply,Fintype.sum_eq_single s]
  · exact congrArg (f n s) (A.put_same s x)
  · intro t ht
    exact (congrArg (f n t) (A.put_ne s x ht)).trans (map_zero _)

include h in
lemma foldTerm_d (x) :
    B.d n (foldTerm f n x) = foldTerm f _ ((A.slot d).d n x) := by
  refine A.put_ext ((B.d n).comp _) ((foldTerm f _).comp _) (fun s x => ?_) x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,d_put,foldTerm_put,foldTerm_put,h]

def fold (h : ∀ n (s : Slot d n) (x), B.d n (f n s x) = f _ s.next (A.d s.j x)) :
    (A.slot d).Hom B :=
  ⟨foldTerm f, fun _ => foldTerm_d f h⟩

lemma fold_put (s : Slot d n) (x) :
    (fold f h).f n (A.put s x) = f n s x :=
  foldTerm_put ..

end

end Cx

namespace Coeff

open CategoryTheory

variable {X U : Spc} (A : Coeff X) {B : Coeff X}

abbrev slot (d : ι → ℕ) : Coeff X where
  val u := (A.val u).slot d
  r u g := (A.r u g).slot d
  laws :=
    { r_id := fun u _ x => funext fun s => A.r_id u s.j (x s)
      r_r := fun u f g _ x => funext fun s => A.r_r u f g s.j (x s) }

variable {A}

def Hom.slot (f : A.Hom B) (d : ι → ℕ) : (A.slot d).Hom (B.slot d) where
  app u := (f.app u).slot d
  natural u g _ x := funext fun s => f.natural u g s.j (x s)

lemma put_ext [Finite ι] (f g : (A.slot d).Hom B)
    (h : ∀ {U} (u : U ⟶ X) {n} (s : Slot d n) x,
      (f.app u).f n ((A.val u).put s x) = (g.app u).f n ((A.val u).put s x)) :
    f = g := by
  ext U u n x
  exact (A.val u).put_ext _ _ (h u) x

variable (A)

def putH (s : Slot d n) : (A.H s.j).Hom ((A.slot d).H n) where
  app u := (A.val u).putH s
  natural u g := (A.r u g).slot_putH s

def lookH (s : Slot d n) : ((A.slot d).H n).Hom (A.H s.j) where
  app u := (A.val u).lookH s
  natural u g x := ((A.r u g).slot_lookH s x).symm

section

variable {A} [Finite ι]

structure SlotMap (d : ι → ℕ) (A B : Coeff X) where
  app {U : Spc} (u : U ⟶ X) (n : ℕ) (s : Slot d n) : (A.val u).X s.j →+ (B.val u).X n
  comm {U : Spc} (u : U ⟶ X) (n : ℕ) (s : Slot d n) (x : _) :
    (B.val u).d n (app u n s x) = app u _ s.next ((A.val u).d s.j x)
  natural {U V : Spc} (u : U ⟶ X) (g : V ⟶ U) (n : ℕ) (s : Slot d n) (x : _) :
    (B.r u g).f n (app u n s x) = app _ n s ((A.r u g).f s.j x)

variable (F : SlotMap d A B)

def SlotMap.fold : (A.slot d).Hom B where
  app u := Cx.fold (F.app u) (F.comm u)
  natural u g n x := by
    refine (A.val u).put_ext (((B.r u g).f n).comp _)
      (AddMonoidHom.comp _ (((A.r u g).slot d).f n)) (fun s x => ?_) x
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Cx.Hom.slot_put,Cx.fold_put,Cx.fold_put]
    exact F.natural ..

lemma SlotMap.fold_put (u : U ⟶ X) (s : Slot d n) (x) :
    (F.fold.app u).f n ((A.val u).put s x) = F.app u n s x :=
  Cx.fold_put _ (F.comm u) s x

end

section

variable (e : κ → ℕ) (r : ι → κ)

def reindexMap : SlotMap (e ∘ r) A (A.slot e) where
  app u _ s := (A.val u).put (s.reindex e r)
  comm _ _ _ _ := Cx.d_put ..
  natural u g _ s := (A.r u g).slot_put (s.reindex e r)

variable [Finite ι]

def reindex : (A.slot (e ∘ r)).Hom (A.slot e) :=
  (A.reindexMap e r).fold

lemma reindex_put (u : U ⟶ X) (s : Slot (e ∘ r) n) (x) :
    ((A.reindex e r).app u).f n ((A.val u).put s x) =
      (A.val u).put (s.reindex e r) x :=
  SlotMap.fold_put ..

lemma reindex_putH (u : U ⟶ X) (s : Slot (e ∘ r) n) (x) :
    ((A.reindex e r).app u).H n ((A.val u).putH s x) =
      (A.val u).putH (s.reindex e r) x := by
  induction x using (A.val u).induction
  rw [Cx.putH_cls,Cx.Hom.H_cls,Cx.putH_cls]
  exact Cx.cls_congr _ (A.reindex_put ..)

lemma reindex_id (d : ι → ℕ) :
    A.reindex d _root_.id = (A.slot d).id :=
  put_ext _ _ fun {_} u {_} s => A.reindex_put d _ u s

lemma reindex_comp [Finite κ] {τ : Type 1} (b : τ → ℕ) (q : κ → τ) :
    (A.reindex b q).comp (A.reindex (b ∘ q) r) = A.reindex b (q ∘ r) := by
  apply put_ext
  intro U u n s x
  change ((A.reindex b q).app u).f n
    (((A.reindex (b ∘ q) r).app u).f n ((A.val u).put s x)) = _
  rw [reindex_put,reindex_put]
  exact (A.reindex_put b (q ∘ r) u s x).symm

lemma lookH_reindex (hr : Function.Injective r) (u : U ⟶ X)
    (s : Slot (e ∘ r) n) (x) :
    (A.val u).lookH (s.reindex e r) (((A.reindex e r).app u).H n x) =
      (A.val u).lookH s x := by
  rw [← (A.val u).putH_sum x,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [reindex_putH]
  by_cases h : s = t
  · subst t; rw [Cx.lookH_putH,Cx.lookH_putH]
  rw [Cx.lookH_putH_ne _ _ _ h,Cx.lookH_putH_ne]
  intro h'
  apply h
  exact Slot.i_injective (hr (congrArg (Slot.i (d:=e)) h'))

lemma reindex_H_injective (hr : Function.Injective r) (u : U ⟶ X) (n) :
    Function.Injective (((A.reindex e r).app u).H n) := by
  intro x y h
  rw [← (A.val u).putH_sum x,← (A.val u).putH_sum y]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← A.lookH_reindex e r hr u s x, h, lookH_reindex _ _ _ hr]

end

end Coeff

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
