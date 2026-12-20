module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Residue

/-! # Compact cohomology with vector coefficients -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

def bundle (p : ℕ) (m : ℕ) : AGp (Sp (G p)) :=
  (AGp.exists_VectorCoords _ (Fin m)).choose

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

abbrev column (p : ℕ) [Fact p.Prime] (m : ℕ) : Album p :=
  let c : (bundle p m).VectorCoords (Fin m) :=
    (AGp.exists_VectorCoords _ (Fin m)).choose_spec.some
  { gp := bundle p m
    val := fun {R} _ _ => .of (Fin m → R)
    code := fun _ => c.pt _
    move := fun φ _ => φ.toAddMonoidHom.compLeft _
    natural := fun φ _ x => funext (c.naturality φ _ x) }

namespace Column

def single (i : Fin m) : Law (scalar p) (column p m) :=
  Law.make {
    act {R} _ _ {_} _ := AddMonoidHom.single (fun _ => R) i
    move {R S} _ _ _ _ {_ _} _ _ φ _ x := by
      ext j
      change Pi.single (M := fun _ => S) i (φ x) j = φ ((Pi.single i x : Fin _ → R) j)
      by_cases h : j = i <;> simp [h] }

def proj (i : Fin m) : Law (column p m) (scalar p) :=
  Law.make { act := fun _ => AddMonoidHom.mk' (fun v => v i) (fun _ _ => rfl), move := fun _ _ _ _ _ => rfl }

variable {p}

def dot (z : Fin m → G p) : Law (column p m) (scalar p) :=
  Law.make {
    act {_} _ _ {s} _ := AddMonoidHom.mk' (dotProduct (s ∘ z)) (dotProduct_add _)
    move {_ _} _ _ _ _ {s _} _ _ φ e x := by
      subst_vars; exact (φ.map_dotProduct (s ∘ z) x).symm }

lemma compact_detect {n : ℤ} (x : HC (bundle p m) n)
    (hx : ∀ i, (proj p i).compact n x = 0) :
    x = 0 := by
  have step (T : Finset (Fin m)) :
      ∃ f : Law (column p m) (column p m), f.compact n x = 0 ∧
        ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : G p →+* R}
          (h : Seed s) (a : Fin m → R),
          f.act h a = ∑ i ∈ T, Pi.single i (a i) := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨.zero _ _,by rw [Law.compact_zero]; rfl,fun _ _ => by rw [Finset.sum_empty]; rfl⟩
    | @insert i T hi ih =>
      obtain ⟨f,e,w⟩ := ih
      exact ⟨.add ((single p i).comp (proj p i)) f,by
        rw [Law.compact_add,Law.compact_comp]
        simp [hx,e], fun h _ => by rw [Finset.sum_insert hi, ← w h]; rfl⟩

  obtain ⟨f,e,w⟩ := step Finset.univ
  rw [Law.compact_joint f (.id _) (fun h a =>
    (w h a).trans (Finset.univ_sum_single _)), Law.compact_id] at e
  exact e

lemma high [QCEt] {n : ℤ} (hn : 1 < n) : Subsingleton (HC (bundle p m) n) :=
  subsingleton_of_forall_eq 0 (fun x => compact_detect x
    (fun _ => (ga_high hn).elim _ _))

lemma dot_single (z : Fin m → G p) (i : Fin m) (n : ℤ) (x : HC (GA p) n) :
    (dot z).compact n ((single p i).compact n x) = (scale (z i)).compact n x := by
  rw [← AddMonoidHom.comp_apply, ← Law.compact_comp]
  refine DFunLike.congr_fun (Law.compact_joint _ _ ?_ _) _
  exact fun {_} _ _ {s} _ a => dotProduct_single (s ∘ z) a i

lemma single_dot (i : Fin m) (z : G p) (n : ℤ) (x : HC (bundle p m) n) :
    (dot (Pi.single i z)).compact n x = (scale z).compact n ((proj p i).compact n x) := by
  rw [← AddMonoidHom.comp_apply, ← Law.compact_comp]
  refine DFunLike.congr_fun (Law.compact_joint _ _ ?_ _) _
  intro R _ _ s h a
  change dotProduct (s ∘ Pi.single i z) a = s z * a i
  rw [← single_dotProduct]
  exact congrArg (dotProduct · a) (funext fun j => by by_cases e : j = i <;> simp [e])

lemma dot_add (z w : Fin m → G p) (n : ℤ) :
    (dot (z+w)).compact n = (dot z).compact n + (dot w).compact n := by
  rw [← Law.compact_add]
  refine Law.compact_joint _ _ ?_ _
  intro R _ _ s h a
  change dotProduct (s ∘ (z+w)) a =
    dotProduct (s ∘ z) a + dotProduct (s ∘ w) a
  rw [← add_dotProduct, show s ∘ (z+w) = s ∘ z + s ∘ w from funext fun i => map_add ..]

variable [Syn.Cartier]

def dual (tr : Trace p) (x : HC (bundle p m) 1) : (Fin m → G p) →+ Circ :=
  AddMonoidHom.mk' (fun z => signal tr ((dot z).compact 1 x))
    (fun _ _ => by rw [dot_add,AddMonoidHom.add_apply,map_add])

lemma dual_apply (tr : Trace p) (x : HC (bundle p m) 1) (z : Fin m → G p) :
    dual tr x z = signal tr ((dot z).compact 1 x) := rfl

variable [QCEt] {tr : Trace p} (h : Rich tr)
include h

lemma detect (x : HC (bundle p m) 1) (hx : ∀ z, dual tr x z = 0) :
    x = 0 :=
  compact_detect x fun i => signal_detect h _ fun z => by rw [← single_dot, ← dual_apply,hx]

lemma source (χ : (Fin m → G p) →+ Circ) :
    ∃ x, ∀ z, dual tr x z = χ z := by
  choose x hx using fun i : Fin m => signal_source h
    (χ.comp (AddMonoidHom.single (fun _ => G p) i))
  refine ⟨∑ i, (single p i).compact 1 (x i), fun z => ?_⟩
  rw [dual_apply,map_sum,map_sum]
  refine Eq.trans ?_ (congrArg χ (Finset.univ_sum_single z))
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [dot_single]
  exact hx i _

end Column

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
