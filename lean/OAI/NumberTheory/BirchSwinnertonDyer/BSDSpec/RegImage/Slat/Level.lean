module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Reduced

/-!
# Primitive length filtration

If a block law gives two conjugate inclusions and hence a doubling map,
doubling acts with eigenvalue 2^m (relative to a single inclusion) on the
associated graded in length m. We give an elementary argument by
iterating cross-effects on group homology.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace Slat

variable {G H : Type} [Group G] [Group H] {d : ℕ}

namespace Length

section

variable {I : Type} [DecidableEq I]

def extra (i : I) : (I → G) →* (Option I → G) where
  toFun x j := x (j.getD i)
  map_one' := rfl
  map_mul' _ _ := rfl

def old (i : I) : (I → G) →* (Option I → G) :=
  (reset none).comp (extra i)

def fresh (i : I) : (I → G) →* (Option I → G) :=
  (reset (some i)).comp (extra i)

def cross (i : I) : Hom (I → G) d →ₗ[ℚ] Hom (Option I → G) d :=
  fwd d (extra i) - fwd d (old i) - fwd d (fresh i)

/-- Duplicating slot i minus leaving it in just one place. -/
theorem cross_eq (i : I) (x : Hom (I → G) d) :
    cross i x = fwd d (extra i) x - fwd d (old i) x - fwd d (fresh i) x :=
  rfl

theorem cross_reduced {x : Hom (I → G) d} (hx : Reduced x) (i : I) :
    Reduced (cross i x) := by
  let e : (I → G) →* (Option I → G) := extra i
  let l : (I → G) →* (Option I → G) := old i
  let r : (I → G) →* (Option I → G) := fresh i
  have corner (j : I) :
      (reset (some j)).comp l = l.comp (reset j) := by
    ext y k
    cases k <;> simp [l, old, reset_apply, extra]
  intro j
  change fwd d (reset j) (fwd d e x - fwd d l x - fwd d r x) = 0
  simp only [map_sub, fwd_fwd]
  cases j with
  | none =>
    have h₁ : (reset none).comp e = (reset none).comp l := by
      ext y k
      cases k <;> simp [e, l, old, reset_apply]
    have h₂ : (reset none).comp r = l.comp (reset i) := by
      ext y k
      cases k <;> simp [l, r, old, fresh, extra, reset_apply]
    rw [h₁, h₂, sub_self, ← fwd_fwd, hx i, map_zero, sub_zero]
  | some j =>
    rw [corner, ← fwd_fwd l, hx j, map_zero, sub_zero]
    by_cases h : j = i
    · subst j
      have h₁ : (reset (some i)).comp e = (reset (some i)).comp r := by
        ext y k
        simp [e, r, fresh, reset_apply]
        exact fun h h' => (h' h).elim
      rw [h₁, sub_self]
    · have h₁ : (reset (some j)).comp e = e.comp (reset j) := by
        ext y k
        cases k <;> simp [e, extra, reset_apply, Ne.symm h]
      have h₂ : (reset (some j)).comp r = r.comp (reset j) := by
        ext y k
        cases k <;> simp [r, fresh, extra, reset_apply, Ne.symm h]
        split <;> simp
      rw [h₁, h₂, ← fwd_fwd, ← fwd_fwd, hx j, map_zero, map_zero, sub_zero]

end

def layer (k : ℕ) {I : Type} [DecidableEq I] : Submodule ℚ (Hom (I → G) d) :=
  match k with
  | 0 => ⊥
  | k+1 => ⨅ i : I, (layer k).comap (cross i)

variable {I : Type} [DecidableEq I]

theorem layer_succ (k : ℕ) (x : Hom (I → G) d) :
    x ∈ layer (k+1) ↔ ∀ i, cross i x ∈ layer k := by
  rw [layer, Submodule.mem_iInf]
  rfl

theorem layer_all [Fintype I] (hd : 0 < d) {k : ℕ} (hk : d < Fintype.card I + k)
    {x : Hom (I → G) d} (hx : Reduced x) : x ∈ layer k := by
  induction k generalizing I with
  | zero =>
    rw [reduced_zero hd hk x hx]
    exact zero_mem _
  | succ k ih =>
    rw [layer_succ]
    exact fun i => ih (by rw [Fintype.card_option]; omega) (cross_reduced hx i)

def pointwise (I : Type) (f : G →* H) : (I → G) →* (I → H) where
  toFun x i := f (x i)
  map_one' := funext fun _ => map_one f
  map_mul' _ _ := funext fun _ => map_mul f _ _

theorem cross_fwd (f : G →* H) (i : I) (x : Hom (I → G) d) :
    cross i (fwd d (pointwise I f) x) =
      fwd d (pointwise (Option I) f) (cross i x) := by
  let p := pointwise I f
  let q := pointwise (Option I) f
  have hl : (old i).comp p = q.comp (old i) := by
    ext y k
    simp [p,q,old,pointwise,extra,reset_apply,apply_ite f]
  have hr : (fresh i).comp p = q.comp (fresh i) := by
    ext y k
    simp [p,q,fresh,pointwise,extra,reset_apply,apply_ite f]
  simp only [cross_eq, fwd_fwd, map_sub]
  rw [hl, hr]
  rfl

section Double

variable (b : G × G →* H)

def left : G →* H := b.comp (MonoidHom.inl G G)

def both : G →* H := b.comp (diag G)

def mix (t : Finset I) : (I → G) →* (I → H) where
  toFun x i := if i ∈ t then b (x i, x i) else b (x i, 1)
  map_one' := by ext; simp [Prod.mk_one_one]
  map_mul' x y := by
    ext; simp; split <;> rw [← map_mul] <;> simp

def fold (t : Finset I) (i : I) : (Option I → G) →* (I → H) where
  toFun x j :=
    if j = i then b (x (some i), x none)
    else mix b t (x ∘ some) j
  map_one' := by ext; simp [mix, Prod.mk_one_one]
  map_mul' x y := by
    ext j
    simp only [Pi.mul_apply]
    split
    · rw [← map_mul]; rfl
    · exact congrFun (map_mul (mix b t) (x ∘ some) (y ∘ some)) j

variable (hb : ∃ h : H, ∀ a : G, h * b (a,1) = b (1,a) * h)
include hb

theorem mix_one (x : Hom (I → G) d) (hx : x ∈ layer 1) (t : Finset I) :
    fwd d (mix b t) x = (2 : ℚ)^t.card • fwd d (pointwise I (left b)) x := by
  induction t using Finset.induction_on with
  | empty =>
    have e : mix b (∅ : Finset I) = pointwise I (left b) := by
      ext; simp [mix, pointwise, left]
    rw [e, Finset.card_empty, pow_zero, one_smul]
  | @insert i t hi ih =>
    let w := fold b t i
    have hw : w.comp (extra i) = mix b (insert i t) := by
      ext y j
      by_cases h : j = i <;> simp [w, fold, mix, extra, h]
    have hl : w.comp (old i) = mix b t := by
      ext y j
      by_cases h : j = i <;> simp [w, fold, mix, old, extra, reset_apply, h, hi]
    have hr : fwd d (mix b t) = fwd d (w.comp (fresh i)) := by
      obtain ⟨a, ha⟩ := hb
      refine fwd_conj _ _ (fun j => if j = i then a else 1) fun y => ?_
      ext j
      by_cases h : j = i
      · simpa [w, fold, mix, fresh, extra, reset_apply, h, hi] using ha (y i)
      · simp [w, fold, mix, fresh, extra, reset_apply, h]
    have hz : cross i x = 0 := by
      have := (layer_succ 0 x).mp hx i
      rwa [layer, Submodule.mem_bot] at this
    have he := congrArg (fwd d w) hz
    simp only [cross_eq, map_sub, fwd_fwd, hw, hl, ← hr, map_zero] at he
    rw [sub_sub, sub_eq_zero, ih] at he
    rw [he, Finset.card_insert_of_notMem hi, pow_succ', mul_smul, two_smul]

theorem layer_double [Fintype I] (k : ℕ) (x : Hom (I → G) d) (hx : x ∈ layer (k+1)) :
    fwd d (pointwise I (both b)) x -
      (2 : ℚ)^(Fintype.card I + k) • fwd d (pointwise I (left b)) x ∈ layer k := by
  induction k generalizing I with
  | zero =>
    have e : mix b (Finset.univ : Finset I) = pointwise I (both b) := by
      ext; simp [mix, pointwise, both, diag]
    rw [← e, mix_one b hb x hx, Finset.card_univ, Nat.add_zero, sub_self]
    exact zero_mem _
  | succ k ih =>
    rw [layer_succ]
    intro i
    rw [map_sub, map_smul, cross_fwd, cross_fwd,
      show _ + k.succ = Fintype.card (Option I) + k from by rw [Fintype.card_option]; omega]
    exact ih _ ((layer_succ _ x).mp hx i)

end Double

def solo (G : Type) [Group G] : G →* (Unit → G) where
  toFun x _ := x
  map_one' := rfl
  map_mul' _ _ := rfl

theorem solo_fwd (f : G →* H) (x : Hom G d) :
    fwd d (solo H) (fwd d f x) =
      fwd d (pointwise Unit f) (fwd d (solo G) x) := by
  rw [fwd_fwd, fwd_fwd]; rfl

end Length

open Length

/-- Primitive length filtration. -/
def level (k : ℕ) : Submodule ℚ (Hom G d) :=
  (layer k).comap (fwd d (solo G))

theorem level_all (hd : 0 < d) (x : Hom G d) : x ∈ level d := by
  refine layer_all hd (by simp) (x := fwd d (solo G) x) ?_
  rintro ⟨⟩
  have h : (reset ()).comp (solo G) = 1 := by
    ext a ⟨⟩
    simp [reset_apply]
  rw [fwd_fwd, h, fwd_one hd, LinearMap.zero_apply]

theorem level_double (b : G × G →* H)
    (hb : ∃ h : H, ∀ a : G, h * b (a,1) = b (1,a) * h)
    (k : ℕ) (x : Hom G d) (hx : x ∈ level (k+1)) :
    fwd d (both b) x - (2 : ℚ)^(k+1) • fwd d (left b) x ∈ level k := by
  rw [level, Submodule.mem_comap, map_sub, map_smul, solo_fwd, solo_fwd]
  simpa only [Fintype.card_unit, Nat.add_comm 1] using layer_double b hb k (fwd d (solo G) x) hx

theorem prim_level_one (x : Hom G d) (hx : x ∈ level 1) : x ∈ Prim G d := by
  have hz : cross () (fwd d (solo G) x) = 0 := by
    have := (layer_succ 0 (fwd d (solo G) x)).mp hx ()
    rwa [layer, Submodule.mem_bot] at this
  let p : (Option Unit → G) →* G × G :=
    { toFun := fun y => (y (some ()), y none)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h := congrArg (fwd d p) hz
  simp only [cross_eq, map_sub, map_zero, fwd_fwd] at h
  rw [mem_prim]
  exact h

end Slat
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
