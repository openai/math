module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Reel
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Cuts

/-!
# Preparing a solution reel

From linear rises and CRT to the minimal ABI of `Reel`.
Also generic vanishing-kernel conditions for cutting a solution chamber.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree

section

variable {E : Point} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  [Module E.R X] [Module E.R Y]

/-- The vanishing predicate of an ambient linear measurement cuts any gauge. -/
theorem cuts_zero (A : ACloud E X) (B : ACloud E Y) (f : X →ₗ[E.R] Y) :
    A.Cuts (fun x => f x = 0) := by
  have c : E.Compact {x | f x = 0} :=
    A.stone.equalizer B.stone (f := f) (g := fun _ => 0)
      (fun m x => f.map_smul (E.of m) x) (fun _ _ => (smul_zero _).symm)
  exact
    { zero := map_zero f
      sub := fun _ _ hx hy => by rw [map_sub,hx,hy,sub_zero]
      desmul := fun hn _ hx => B.torsion hn (by simpa using hx)
      compact := fun r => A.stone.inter (A.compact r) c
      move := fun _ hx m => c.stable m hx
      reflect := fun _ => E.valid.reflect A.stone c }

end

variable {E : Point}

section

variable (T : Pin → Tin E)
  (i : ∀ u v, (T u).X →ₗ[E.R] (T v).X)

def Finds (v u p : Pin) (f : (T v).X →ₗ[E.R] (T u).X) : Prop :=
  (∀ x, f (i u v x) = x) ∧
    (0 < span (v - p) → ∀ x, f x = 0 ↔ ∃ y, i (v - p) v y = x)

def loom : Reel E where
  T := T
  i := i
  cut v u p := Classical.epsilon (Finds T i v u p)

variable {T} {i}

theorem loom_splits
    (refl : ∀ u, 0 < span u → ∀ x, i u u x = x)
    (transit : ∀ {u v w}, 0 < span u → u ≤ v → v ≤ w → ∀ x, i v w (i u v x) = i u w x)
    (crt : ∀ {v u p}, Clip v u p → 0 < span (v - p) →
      Function.Bijective ((i u v).coprod (i (v - p) v))) :
    (loom T i).Splits := by
  suffices h : ∀ {v u p}, Clip v u p → Finds T i v u p ((loom T i).cut v u p) from
    ⟨refl,transit,fun c => (h c).1,fun c => (h c).2⟩
  intro v u p c
  refine Classical.epsilon_spec (p := Finds T i v u p) ?_
  rcases eq_or_ne v u with rfl|ne
  · exact ⟨LinearMap.id,refl v c.pos,fun s => by simp [c.eq] at s⟩
  let e := LinearEquiv.ofBijective _ (crt c (c.less ne))
  have ev (x : (T u).X) : e (x,0) = i u v x := by
    change i _ _ x + i _ _ 0 = _
    rw [map_zero,add_zero]
  have ez (y : (T (v - p)).X) : e (0,y) = i (v - p) v y := by
    change i _ _ 0 + i _ _ y = _
    rw [map_zero,zero_add]
  refine ⟨LinearMap.fst _ _ _ ∘ₗ e.symm.toLinearMap,fun x => ?_,?_⟩
  · change (e.symm _).1 = _
    rw [← ev,e.symm_apply_apply]
  · intro _ x
    change (e.symm x).1 = 0 ↔ _
    constructor
    · intro hx
      refine ⟨(e.symm x).2,?_⟩
      rw [← ez, ← hx,e.apply_symm_apply]
    · rintro ⟨y,rfl⟩
      rw [← ez,e.symm_apply_apply]

end

/-- Zero in a CRT pair reflects both zeros. -/
theorem pair_vanish {R : Reel E} (h : R.Splits)
    {v u p} (c : Clip v u p) (s : 0 < span (v - p))
    {x y} (zero : R.i u v x + R.i (v - p) v y = 0) :
    x = 0 ∧ y = 0 := by
  have k := congrArg (R.cut v u p) zero
  rw [map_add,h.left c x,(h.zero c s _).mpr ⟨y,rfl⟩,add_zero,map_zero] at k
  subst x
  rw [map_zero,zero_add] at zero
  obtain ⟨_,c'⟩ := exists_clip s (sub_le_self v c.nn)
  exact ⟨rfl,by rw [← h.left c' y,zero,map_zero]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree
