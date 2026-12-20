module

public import OAI.NumberTheory.BSD.C02.Mark.Canvas
public import OAI.NumberTheory.BSD.C02.Shear.Fmt

/-!
# Symmetries of Tiles

Binarily multiplying tiles or taking a finite product gives the same up to
rack permutations and format matching. These are exactly the identifications
we use to get a commutative monoid for price minimization.
-/

@[expose] public noncomputable section

open Filter
open scoped Classical

namespace OAI.NumberTheory.BSD.C02

variable {J : Type} [Fintype J] [DecidableEq J]

namespace Rack.Iso

variable {S : Type} {D : Catalog S}

def piEmpty [IsEmpty J] (r : J → Rack D) : (Rack.pi r).Iso 1 :=
  ofPos (Equiv.equivOfIsEmpty (Σ j, (r j).Pos) Empty) (fun i => isEmptyElim i.1)

def sigmaSplit (A : J → Type) (a : J) :
    (Σ j, A j) ≃ A a ⊕ (Σ j : {j // j ≠ a}, A j) where
  toFun p := if h : p.1 = a then Sum.inl (cast (congrArg A h) p.2)
    else Sum.inr ⟨⟨p.1,h⟩,p.2⟩
  invFun := Sum.elim (fun x => ⟨a,x⟩) (fun p => ⟨p.1.val,p.2⟩)
  left_inv := by
    rintro ⟨j,x⟩
    by_cases h : j = a
    · subst j; simp
    · simp [h]
  right_inv := by
    rintro (x|⟨⟨j,h⟩,x⟩)
    · simp; rfl
    · simp [h]

def piSplitAt (r : J → Rack D) (a : J) :
    (Rack.pi r).Iso (r a * Rack.pi (fun j : {j // j ≠ a} => r j)) where
  pos := sigmaSplit _ a
  perm := Equiv.piSplitAt a (fun j => r j)
  kind_eq := by
    intro x
    obtain ⟨y, rfl⟩ := (sigmaSplit _ a).symm.surjective x
    rw [Equiv.apply_symm_apply]
    cases y <;> rfl
  comm := by
    intro z x
    obtain ⟨y, rfl⟩ := (sigmaSplit _ a).symm.surjective x
    rw [Equiv.apply_symm_apply]
    cases y <;> rfl

end Rack.Iso

namespace Tile

variable {I : Type*} {K : Type} [Field K] {U : Ultrafilter I} {D : Catalog Arena2}
  {R S H G : Rack D}

/-- Eventual match on the ordinary formats; same rack. -/
def Match (U : Ultrafilter I) (x y : Tile I K R) : Prop :=
  ∀ᶠ i in U, (x.fmt i).Match (y.fmt i) (x.data i) (y.data i)

/-- Same up to a (fixed) rack relabeling. -/
def Like (U : Ultrafilter I) (x : Tile I K R) (y : Tile I K S) : Prop :=
  ∃ e : R.Iso S, Match U (x.via e) y

namespace Match

variable {x y z : Tile I K R}

theorem refl (U : Ultrafilter I) (x : Tile I K R) : Match U x x :=
  Eventually.of_forall fun _ => .refl ..

theorem symm (h : Match U x y) : Match U y x :=
  h.mono fun _ h => h.symm

theorem trans (h : Match U x y) (k : Match U y z) : Match U x z :=
  (h.and k).mono fun _ p => p.1.trans p.2

theorem via (h : Match U x y) (e : R.Iso S) : Match U (x.via e) (y.via e) :=
  h.mono fun _ h => h.post (fun f r => f (e.perm.symm r)) rfl

theorem like (h : Match U x y) : Like U x y :=
  ⟨.refl _, h⟩

theorem prod (h : Match U x y) {v w : Tile I K S} (k : Match U v w) :
    Match U (x.prod v) (y.prod w) :=
  (h.and k).mono fun _ p =>
    p.1.prod p.2 (fun f g (r : ↥(R*S)) => f r.1 * g r.2)
      (fun _ => funext fun _ => zero_mul _) (fun _ => funext fun _ => mul_zero _)

end Match

namespace Like

variable {x : Tile I K R} {y : Tile I K S} {z : Tile I K H}

theorem refl (U : Ultrafilter I) (x : Tile I K R) : Like U x x :=
  (Match.refl U x).like

theorem symm (h : Like U x y) : Like U y x := by
  obtain ⟨e, h⟩ := h
  have h' : Match U (y.via e.symm) (x.via (e.trans e.symm)) :=
    h.symm.via e.symm
  rw [Rack.Iso.trans_symm] at h'
  exact ⟨_, h'⟩

theorem trans (h : Like U x y) (k : Like U y z) : Like U x z := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, k⟩ := k
  exact ⟨e.trans f, (h.via f).trans k⟩

theorem prod (h : Like U x y) {w : Tile I K G} (k : Like U z w) :
    Like U (x.prod z) (y.prod w) := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, k⟩ := k
  exact ⟨e.prod f, h.prod k⟩

end Like

/-- Build a symmetry from a rack iso and a coordinate equivalence. -/
theorem like_of_equiv {x : Tile I K R} {y : Tile I K S} (e : R.Iso S)
    (f : ∀ i, x.fmt i ≃ y.fmt i)
    (emb : ∀ i, (x.fmt i).Emb (y.fmt i) (f i))
    (data : ∀ i a r, x.data i a r = y.data i (f i a) (e.perm r)) :
    Like U x y := by
  refine ⟨e, Eventually.of_forall fun i => (emb i).match_equiv fun a => ?_⟩
  funext s
  obtain ⟨r, rfl⟩ := e.perm.surjective s
  change y.data i _ _ = x.data i a (e.perm.symm (e.perm r))
  rw [Equiv.symm_apply_apply, data]

variable (U) (x : Tile I K R) (y : Tile I K S) (z : Tile I K H)

theorem like_via (e : R.Iso S) : Like U x (x.via e) :=
  ⟨e, .refl ..⟩

theorem like_one_prod : Like U ((one I K D).prod x) x :=
  like_of_equiv (.leftUnit R) _ (fun _ => Format.emb_oneMul _)
    (fun _ _ _ => one_mul _)

theorem like_prod_comm : Like U (x.prod y) (y.prod x) :=
  like_of_equiv (.swap R S) _ (fun _ => Format.emb_comm ..)
    (fun _ _ _ => mul_comm ..)

theorem like_prod_assoc : Like U ((x.prod y).prod z) (x.prod (y.prod z)) :=
  like_of_equiv (.assoc R S H) _ (fun _ => Format.emb_assoc ..)
    (fun _ _ _ => mul_assoc ..)

theorem like_pi_split {r : J → Rack D}
    (t : ∀ j, Tile I K (r j)) (a : J) :
    Like U (pi t) ((t a).prod (pi fun j : {j // j ≠ a} => t j)) :=
  like_of_equiv (.piSplitAt r a) _ (fun _ => Format.emb_piSplitAt _ a)
    (fun i x y => Fintype.prod_eq_mul_prod_subtype_ne
      (fun j => (t j).data i (x j) (y j)) a)

theorem like_pi_empty [IsEmpty J] {r : J → Rack D}
    (t : ∀ j, Tile I K (r j)) : Like U (pi t) (one I K D) := by
  let f (i : I) : (pi t).fmt i ≃ (one I K D).fmt i :=
    ⟨fun _ => (), fun _ j => isEmptyElim j, fun _ => funext fun j => isEmptyElim j, fun _ => rfl⟩
  refine like_of_equiv (.piEmpty r) f (fun i => ⟨?_, ?_⟩) ?_
  · exact fun _ _ _ => ⟨fun _ j => isEmptyElim j, fun _ => trivial⟩
  · intro x
    exact (Finset.sum_eq_zero (fun j _ => isEmptyElim j)).symm
  · exact fun _ _ _ => Finset.prod_eq_one (fun j _ => isEmptyElim j)

theorem like_wire (e : R.Iso S) :
    Like U (wire I K R) (wire I K S) := by
  refine like_of_equiv e (fun _ => e.perm) (fun _ => ⟨?_, fun _ => rfl⟩) ?_
  · exact fun _ _ _ => imp_congr Iff.rfl e.perm.injective.eq_iff
  · intro i a r
    exact if_congr e.perm.injective.eq_iff.symm rfl rfl

theorem like_wire_mul (R S : Rack D) :
    Like U (wire I K (R*S)) ((wire I K R).prod (wire I K S)) := by
  refine like_of_equiv (.refl _) (fun _ => Equiv.refl (R × S))
    (fun _ => ⟨?_, fun _ => zero_add _⟩) ?_
  · exact fun _ _ _ => (imp_congr Iff.rfl Prod.ext_iff).trans imp_and |>.symm
  · rintro i ⟨a,b⟩ ⟨r,s⟩
    have h : (wire I K (R*S)).data i (a,b) (r,s) =
        (if a = r ∧ b = s then (1 : K) else 0) := if_congr (Prod.ext_iff (x := (a,b)) (y := (r,s))) rfl rfl
    rw [h]
    change _ = (if a = r then (1 : K) else 0) * (if b = s then 1 else 0)
    by_cases h : a = r <;> simp [h]

theorem like_wire_one :
    Like U (wire I K (1 : Rack D)) (one I K D) := by
  refine like_of_equiv (.refl _) (fun _ => Equiv.refl Unit)
    (fun _ => ⟨fun _ _ _ => iff_of_true trivial (fun _ => rfl), fun _ => rfl⟩) ?_
  exact fun _ _ _ => ite_eq_left rfl

end Tile
end OAI.NumberTheory.BSD.C02
