module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Ren.Defs

/-!
# Renaming tower axes

`T.ren f` sends sections of width `W` to width `W.ren f`, assuming
`f` preserves color on a set supporting `W`. It's defined via eventual
pulls using `QMat.selectOn` on sufficiently many coordinates (with a
modified rename function, identity wherever `f` doesn't match colors).

It is linear on all of `T.A` by construction. Multiplicative on sections;
such properties aren't asserted on the whole algebra, as we didn't assume
the entire algebra finitely supported.

See `Ren` for API.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Tower

open Filter

/- Linear interpolation of all eventual values. -/
private lemma linear_limit {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : Filter ι) [F.NeBot] (p : ι → V →ₗ[K] V) :
    ∃ L : V →ₗ[K] V, ∀ a b, (∀ᶠ i in F, p i a = b) → L a = b := by
  let c : V →ₗ[K] F.Germ V :=
    { toFun := fun x => ↑(fun _ : ι => x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Function.Injective c := by
    intro a b e
    exact (Germ.coe_eq.mp e).exists.choose_spec
  obtain ⟨g,hg⟩ := c.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective hc)
  let q : (ι → V) →ₗ[K] F.Germ V :=
    { toFun := fun x => ↑x
      map_add' := Germ.coe_add
      map_smul' := Germ.coe_smul }
  refine ⟨g.comp (q.comp (LinearMap.pi p)), fun a b e => ?_⟩
  have he : q (LinearMap.pi p a) = c b := Germ.coe_eq.mpr e
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he,
    ← LinearMap.comp_apply, hg, LinearMap.id_apply]

@[expose] public def fixColor (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if color (f i) = color i then f i else i

public noncomputable def ren (T : Tower) (f : ℕ → ℕ) : T.A →ₗ[KB] T.A :=
  (linear_limit atTop (fun I =>
    (T.pull (.selectOn I (fixColor f))).toLinearMap)).choose

public lemma ren_eq_of_eventually {T : Tower} {f : ℕ → ℕ} {a b : T.A}
    (h : ∀ᶠ I in atTop, T.pull (.selectOn I (fixColor f)) a = b) :
    T.ren f a = b :=
  (linear_limit atTop (fun I =>
    (T.pull (.selectOn I (fixColor f))).toLinearMap)).choose_spec a b h

end OAI.NumberTheory.BSD.RADCOM.Tower
