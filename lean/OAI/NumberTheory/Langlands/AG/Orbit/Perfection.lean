module

public import OAI.NumberTheory.Langlands.AG.Orbit.Compare
public import OAI.NumberTheory.Langlands.AG.FrobTower

/-!
# Passing exactness through the perfection tower
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Langlands

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}

variable {S T X Y Z : Nest G}
variable {s : Set S.space.Pt} {t : Set T.space.Pt}
variable {u : Set X.space.Pt} {v : Set Y.space.Pt}
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

structure Clear (X : Nest G) : Prop where
  space : IsPerfect p X.space
  arr : IsPerfect p X.gd.arr

structure Ready (Y : Nest G) : Prop where
  net : Y.gd.GoodNet
  cart : (Y.gd.rootProj p).Cart
  affine : ∀ n, Affine (Y.space.rootStep p n)

structure CompactSupport (Y : Nest G) (v : Set Y.space.Pt) : Prop where
  closed : IsClosed v
  qc : ∀ ⦃A⦄ (y : Y.space A), IsCompact (point y ⁻¹' vᶜ)

lemma CompactSupport.pull (h : CompactSupport Y v) (f : X ⟶ Y) :
    CompactSupport X (ptMap f.obj ⁻¹' v) where
  closed := h.closed.preimage (continuous_ptMap _)
  qc _ y := h.qc (f.obj.app y)

private abbrev F (n : ℕ) : Module.End ℚ (K X u) := WK.frobG p ^ n

omit [PerfectRing k p] in
private lemma Fits.comm {f : X ⟶ Y} (h : Fits f u v) (n) (x) :
    h.wk (F p n x) = F p n (h.wk x) :=
  WK.pullG_frobG_pow ..

variable {p}

private lemma Clear.bij (h : Clear p X) (n : ℕ) :
    Function.Bijective (F p (X := X) (u := u) n) := by
  have := h.space; have := h.arr
  rw [F, Module.End.coe_pow]
  exact (WK.bijective_frobG (G := X.gd) (s := u) p).iterate _

variable (P : Probe G) [IsPerfect p B]

lemma Clear.on (h : Clear p X) (hp : IsPerfect p P.space) : Clear p (P.on X) := by
  have := h.space; have := h.arr
  have x := (P.square X).isPerfect p
  exact ⟨x, (P.cart X).sq.isPerfect p⟩

variable [WK.TowerAPI k]

omit [IsPerfect p B] in
private lemma Fits.fine {f : X ⟶ Y} (h : Fits f u v)
    (df : Displays p f.obj) (hf : f.map.Cart)
    (hx : Clear p X) (hy : Ready p Y) (hv : CompactSupport Y v) :
    (∀ x, h.wk x = 0 → ∃ n : ℕ, F p n x = 0) ∧
      (∀ y, ∃ n : ℕ, ∃ x, h.wk x = F p n y) := by
  have := hx.space; have := hx.arr
  exact WK.of_perfection p hf df.iso hy.net hy.cart hy.affine hv.closed hv.qc h.eq

lemma Probe.exactK_perfection (Q : Probe G) (b : P.self ⟶ Q.self)
    (d : Displays p b.obj) (hx : Clear p X)
    (hr : Ready p (Q.on X)) (hr' : Ready p (Q.on (Q.on X)))
    (hu : CompactSupport X u)
    (e : Q.ExactK X u) : P.ExactK X u := by
  have c := hx.on P d.src
  have v := hu.pull (Q.proj X)
  have j := zip_fits b (fits_id u)
  have j' := zip_fits b j
  have f := zip_display b d (f := 𝟙 X) (@Displays.refl _ _ _ _ _ _ _ hx.space)
  have g := zip_cart b (f := 𝟙 X) (GD.cart_refl _)
  obtain ⟨ker, sur⟩ := j.fine f g c hr v
  have ker' := (j'.fine (zip_display b d f) (zip_cart b g)
    (c.on P d.src) hr' (v.pull _)).1
  have ip := P.fits X u; have iq := Q.fits X u
  have sq := j.k_triangle iq ip rfl
  constructor
  · apply (injective_iff_map_eq_zero ip.wk).mpr
    intro x h
    obtain ⟨n, hn⟩ := ker _ ((sq x).trans h)
    apply (hx.bij n).injective
    exact e.injective (by rw [iq.comm p, hn, map_zero, map_zero])
  · intro y hy
    obtain ⟨n, x, ex⟩ := sur y
    obtain ⟨m, hm⟩ := ker' ((Q.left X u).wk x - (Q.right X u).wk x) (by
      rw [map_sub, sub_eq_zero, j'.k_square _ (P.left X u) j rfl,
        j'.k_square _ (P.right X u) j (zip_second b _), ex,
        (P.left X u).comm p, (P.right X u).comm p, hy])
    rw [map_sub, sub_eq_zero, ← (Q.left X u).comm p, ← (Q.right X u).comm p] at hm
    obtain ⟨z, hz⟩ := e.lift _ hm
    obtain ⟨z₁, rfl⟩ := (hx.bij m).surjective z
    obtain ⟨z₂, rfl⟩ := (hx.bij n).surjective z₁
    refine ⟨z₂, (c.bij n).injective ((c.bij m).injective ?_)⟩
    rw [← ip.comm p, ← ip.comm p, ← sq, hz, j.comm p, ex]

end Orbit
end OAI.NumberTheory.Langlands.AG
