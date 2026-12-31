module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Scale
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Step.Relay

/-! Root and Rise on scale. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Forms Laurent Laurent.Grid

variable {K : Type} [Field K] {d p m n : ℕ}

open Step

namespace Scene.Scale

variable {Y : Over (spec K)} {S : Scene Y} {P : Skin (Idx d) S.B}
  (c : Scale S P)

variable (S P) in
abbrev fam : Family S.E.left := (P.pull S.j).fam

variable (S P) in
abbrev bud := cell S.E.hom (fam S P)

section

variable (S P) in
def germ (t : K) : (lower S P 0).X 0 :=
  fun _ => ((down K (spot_le 0)).app S.X.hom).f 0 (constant t S.X.hom)

lemma germ_read (t : K) (w : W d 0) :
    (c.tag w).b.see (germ S P t w) = C _ ((c.tag w).b.f t) :=
  (read_down (spot_le 0) S.X.hom (c.tag w).b.x (constant t S.X.hom) (by change 0<1; decide)).trans
    (read_constant ..)

include c

lemma germ_bij : Function.Bijective (germ S P) := by
  let w : W d 0 := Fin.elim0
  have f := (c.base w).bij
  constructor
  · intro t r e
    apply f.1
    apply C_injective (c.tag w).b.f
    rw [← c.germ_read,← c.germ_read,e]
  · intro x
    obtain ⟨a,e⟩ := range_C ((c.tag w).b.grade (x w))
    obtain ⟨t,rfl⟩ := f.2 a
    refine ⟨t,funext fun v => ?_⟩
    obtain rfl : v = w := Subsingleton.elim ..
    exact (c.tag w).b.see_inj ((c.germ_read ..).trans e)

lemma d_germ (t : K) :
    (lower S P 0).alt 0 (germ S P t) = seed S.E.hom (fam S P) t := by
  rw [CoAb.alt_zero]
  funext w
  let α := Δ.empty 1
  let v := w ∘ α
  let a := (c.tag v).b
  let b := (c.tag w).b
  let f := (P.pull S.j).face S.p α w
  apply b.see_inj
  refine (a.see_shift b f (germ S P t v)).trans (Eq.trans ?_
    (read_seed S.E.hom (fam S P) t w b.x).symm)
  rw [c.germ_read,Die.bar,map_C,Die.over]; rfl

lemma root (h : 0 < d) : Root S.E.hom (fam S P) where
  inj t r e := c.germ_bij.1 (sub_eq_zero.mp ((c.pureRow h).zero _ (by
    change (lower S P 0).alt 0 _ = 0
    erw [map_sub,c.d_germ,c.d_germ,e,sub_self])))
  start x z := by
    obtain ⟨y,e⟩ := (c.pureRow h).succ 0 x z
    obtain ⟨t,rfl⟩ := c.germ_bij.2 y
    exact ⟨_,(c.d_germ t).symm.trans e⟩
  fill {i} x z := (c.pureRow h).succ (i+1) x z

lemma high (h : d ≤ p) (x : bud S P p n) : x = 0 :=
  funext fun w => (c.lens w).high h (x w)

end

def eye (w : W d (n+1)) : bud S P p n →+ (c.tag w).b.Ω where
  toFun a := (c.tag w).b.see (a w)
  map_zero' := map_zero _
  map_add' _ _ := map_add ..

lemma eye_inj {a b : bud S P p n} (e : ∀ w, c.eye w a = c.eye w b) : a = b :=
  funext fun w => (c.tag w).b.see_inj (e w)

set_option backward.isDefEq.respectTransparency.types false in
def rise (p) : Rise S.E.hom (fam S P) d p where
  fits x a := ∀ w,
    (c.lens w).window.Raw (x w) (c.eye w a.1) (c.eye w a.2)
  zero w := by
    have h := (c.lens w).window.tor_raw 0
    rw [map_zero,map_zero] at h
    rw [Prod.fst_zero,Prod.snd_zero,map_zero,map_zero]
    exact h
  add h g w := by
    rw [Prod.fst_add,Prod.snd_add,map_add,map_add]
    exact (h w).add (g w)
  neg h w := by
    rw [Prod.fst_neg,Prod.snd_neg,map_neg,map_neg]
    exact (h w).neg
  lift a := by
    choose x hx e using fun w => (c.lens w).window.surj
      ((c.tag w).b.grade (a.1 w)) ((c.tag w).b.grade (a.2 w))
    exact ⟨x,hx,e⟩
  read x hx := by
    choose y hy z hz e using fun w => (c.lens w).window.domain (hx w)
    choose a ea using fun w => got _ (hy w)
    choose b eb using fun w => got _ (hz w)
    refine ⟨(a,b),fun w => ?_⟩
    specialize e w
    rw [← ea,← eb] at e
    exact e
  test {i x a} hx g := by
    constructor
    · rintro rfl w
      apply ((c.lens w).window.kernel (hx w)).mp
      simpa using g w
    · intro h
      have e w := (g w).unique (((c.lens w).window.kernel (hx w)).mpr (h w))
      exact Prod.ext (c.eye_inj fun w => (e w).1.trans (map_zero _).symm)
        (c.eye_inj fun w => (e w).2.trans (map_zero _).symm)

end Scene.Scale
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
