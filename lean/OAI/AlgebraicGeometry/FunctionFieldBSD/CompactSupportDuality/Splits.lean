module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Circ

/-!
# A duality up to divisible kernel
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open Function

variable {X Y Z K L : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [AddCommGroup K] [AddCommGroup L]

structure Splits (d : X →+ Y) : Prop where
  surj : Surjective d
  divide (n : ℕ) (hn : n ≠ 0) : ∀ x, d x = 0 → ∃ z, d z = 0 ∧ n • z = x

lemma Splits.pre {d : X →+ Y} (hd : Splits d) (e : Z ≃+ X) :
    Splits (d.comp e.toAddMonoidHom) := by
  refine ⟨hd.surj.comp e.surjective, fun n hn z hz => ?_⟩
  obtain ⟨x, h, h'⟩ := hd.divide n hn (e z) hz
  obtain ⟨w, rfl⟩ := e.surjective x
  exact ⟨w, h, e.injective (by rwa [map_nsmul])⟩

lemma Splits.solve {d : X →+ Y} (hd : Splits d) (n : ℕ) (hn : n ≠ 0)
    (x : X) (y : Y) (h : d x = n • y) : ∃ z, d z = y ∧ n • z = x := by
  obtain ⟨z, rfl⟩ := hd.surj y
  obtain ⟨w, hw, hw'⟩ := hd.divide n hn (x - n • z) (by rw [map_sub, map_nsmul, h, sub_self])
  exact ⟨w + z, by rw [map_add, hw, zero_add], by rw [smul_add, hw', sub_add_cancel]⟩

namespace Splits

variable {d : X →+ Y →+ Circ}

lemma tors (hd : Splits d) (n : ℕ) [NeZero n]
    (f : K →+ X) (hf : ∀ x, n • x = 0 ↔ ∃ k, f k = x) :
    ∃ p : K →+ Y →+ ZMod n, Surjective p ∧ ∀ k y, Circ.frac n (p k y) = d (f k) y := by
  have h (k : K) (y : Y) : n • d (f k) y = 0 := by
    rw [← AddMonoidHom.nsmul_apply, ← map_nsmul, (hf _).mpr ⟨k, rfl⟩, map_zero]
    rfl
  choose p hp using fun k => Circ.exists_fact_frac n _ (h k)
  refine ⟨{
    toFun := p
    map_zero' := AddMonoidHom.ext fun y => Circ.frac_injective n (by rw [hp]; simp)
    map_add' a b := AddMonoidHom.ext fun y => Circ.frac_injective n (by simp [hp])
  }, fun u => ?_, hp⟩
  obtain ⟨x, hx, hx'⟩ := hd.solve n (NeZero.ne n) 0 ((Circ.frac n).comp u) (by
    rw [map_zero]
    exact AddMonoidHom.ext fun y => (Circ.frac_kill n _).symm)
  obtain ⟨k, rfl⟩ := (hf _).mp hx'
  exact ⟨k, AddMonoidHom.ext fun y =>
    Circ.frac_injective n ((hp k y).trans (DFunLike.congr_fun hx _))⟩

lemma coker (hd : Splits d) (n : ℕ) [NeZero n]
    (g : X →+ L) (hg : ∀ x, g x = 0 ↔ ∃ z, n • z = x) (hs : Surjective g) :
    Nonempty (L ≃+ ((n • AddMonoidHom.id Y).ker →+ Circ)) := by
  let a := n • AddMonoidHom.id Y
  let p : X →+ a.ker →+ Circ := {
    toFun x := (d x).comp a.ker.subtype
    map_zero' := by rw [map_zero]; rfl
    map_add' x y := by rw [map_add]; rfl }
  have hs' : Surjective p := by
    intro c
    obtain ⟨c, rfl⟩ := Circ.extend a.ker.subtype a.ker.subtype_injective c
    obtain ⟨x, rfl⟩ := hd.surj c
    exact ⟨_, rfl⟩
  have hk (x : X) : p x = 0 ↔ g x = 0 := by
    rw [hg]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := Circ.factor a (d x)
        (fun y hy => DFunLike.congr_fun h ⟨y, hy⟩)
      have he : d x = n • c := AddMonoidHom.ext fun y =>
        (DFunLike.congr_fun hc.symm y).trans (map_nsmul c n y)
      obtain ⟨z, _, hz⟩ := hd.solve n (NeZero.ne n) x c he
      exact ⟨_, hz⟩
    · rintro ⟨z, rfl⟩
      exact AddMonoidHom.ext fun y => show d (n • z) y = 0 from by
        have hy : n • (y : Y) = 0 := y.property
        rw [map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, hy, map_zero]
  obtain ⟨e, he⟩ := (g.liftOfSurjective hs).symm.surjective ⟨p, fun x hx => (hk x).mpr hx⟩
  have heq : e.comp g = p := congrArg Subtype.val he
  rw [← heq] at hk hs'
  refine ⟨AddEquiv.ofBijective e ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩⟩
  · intro l
    obtain ⟨x, rfl⟩ := hs l
    exact (hk x).mp
  · intro y
    obtain ⟨x, hx⟩ := hs' y
    exact ⟨_, hx⟩

end Splits
end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
