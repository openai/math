module

public import OAI.NumberTheory.Langlands.PairHeart
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.ScaleDef
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.PriceRay
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.BeltHeart

/-!
# Transferring pairability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory
open scoped Ac

section
variable {T U V : Ac.{0}} {B : Belt T} {C : Belt U} {D : Belt V}
  {F : AF T U} {G : AF U V}

theorem Belt.Scales.seq_one (h : B.Scales C F 1) (k : C.Scales D G 1) :
    B.Scales D (F.seq G) 1 where
  deg X := by
    change D.deg (G (F X)) = _
    rw [k.deg, one_mul, h.deg]
  mass_le X := by
    have i := k.mass_le (F X)
    rw [one_mul] at i
    exact i.trans (h.mass_le X)
  hi h' := k.hi (h.hi h')
  lo h' := k.lo (h.lo h')
end

section
variable {E E' T T' : Ac.{0}} [Abel E] [Abel E'] [Abel T] [Abel T'] {σ σ' : Type}
  {D : Duo E T σ} {D' : Duo E' T' σ'}

/-- Transfer across exact maps respecting the numerical data, with a linear
operator matching readings on marks. -/
theorem Duo.Pairable.transfer (h : D'.Pairable) (F : AF E E') (G : AF T T')
    (s : BiAI (D.op.post G) (D'.op.pre F G))
    (eF : F.Exact) (eG : G.Exact)
    (rF : ∀ X, D'.rankE (F X) = D.rankE X)
    (rG : ∀ X, D'.rankT (G X) = D.rankT X)
    (bG : D.belt.Scales D'.belt G 1)
    (L : (σ → ℝ) →ₗ[ℝ] (σ' → ℝ))
    (good : ∀ ⦃f k⦄, D.Good f k → D'.Good (L f) k)
    (match_readings : ∀ ⦃f k⦄, D.Good f k → ∀ X, L f (D'.mark (G X)) = f (D.mark X)) :
    D.Pairable := by
  obtain ⟨C,M,a,b,t,e,q,q',A,⟨d⟩⟩ := h
  have iso : BiAI ((D'.op.post d.pair).pre F G) (D.op.post (G.seq d.pair)) :=
    s.symm.post d.pair
  exact ⟨C,M,a,b,t,e,q,q',A,⟨{
    left := F.seq d.left
    right := G.seq d.right
    pair := G.seq d.pair
    iso := (d.iso.pre F G).trans iso
    left_exact := eF.seq d.left_exact
    right_exact := eG.seq d.right_exact
    pair_exact := eG.seq d.pair_exact
    left_rank := fun X => (d.left_rank _).trans (rF X)
    right_rank := fun X => (d.right_rank _).trans (rG X)
    pair_rank := fun X => (d.pair_rank _).trans (rG X)
    right_scales := bG.seq_one d.right_scales
    pair_scales := bG.seq_one d.pair_scales
    read := d.read.comp L
    read_right := fun h X => (d.read_right (good h) _).trans (match_readings h X)
    read_pair := fun h X => (d.read_pair (good h) _).trans (match_readings h X)
    read_adds := fun h => d.read_adds (good h)
    read_bound := fun h => d.read_bound (good h)
    read_act := fun h => d.read_act (good h)
  }⟩⟩
end

variable {E : Ac.{0}} {Λ : Type} {S T : TriCat.{0}}
    {A : Λ → Reel E S} {B : Λ → Reel E T}
    {P : Price S} {Q : Price T}

/-- An intertwiner of two reels. -/
structure Reel.Bridge (A : Reel E S) (B : Reel E T) (F : S ⥤ T) where
  via (e X) : F.obj (A e X) ≅ B e (F.obj X)
  natural {e e' X Y} (f : Mor e e') (g : X ⟶ Y) :
    F.map (A.map f g) ≫ (via _ _).hom = (via _ _).hom ≫ B.map f (F.map g)

def Reel.Bridge.id (A : Reel E S) : A.Bridge A (𝟭 _) where
  via _ _ := Iso.refl _
  natural _ _ := by simp

variable [Abel E] {r : Length E ℝ}

/-- Transfer across a display (possibly after rotation). -/
theorem Duo.Pairable.transfer_display {l} {h : (A l).Preserves P}
    {j : (B l).Preserves Q} {p q : ℝ}
    (hp : (reelDuo r B l Q j q).Pairable)
    {F : S ⥤ T}
    (d : (P.scale 1 (q-p)).Display Q F)
    (b : (A l).Bridge (B l) F)
    (L : (S → ℝ) →ₗ[ℝ] (T → ℝ))
    (good : ∀ ⦃f k⦄, GoodReading r A P f k → GoodReading r B Q (L f) k)
    (match_readings : ∀ ⦃f k⦄, GoodReading r A P f k → ∀ X, L f (F.obj X) = f X) :
    (reelDuo r A l P h p).Pairable := by
  have ioc : ∀ ⦃X⦄, P.Ioc p (p+1) X → Q.Ioc q (q+1) (F.obj X) := by
    intro X hX
    refine ⟨d.high ?_, d.low ?_⟩
    · rw [Price.scale_high, show q-(q-p) = p by ring]
      exact hX.1
    · rw [Price.scale_low, show q+1-(q-p) = p+1 by ring]
      exact hX.2
  let := d.exact.additive
  let G : AF (P.heart p) (Q.heart q) := Cuts.heartAF F ioc
  have z (X) : Q.Z (F.obj X) = ray (q-p) * P.Z X := by
    rw [d.charge, Price.scale_Z _ one_pos, Complex.ofReal_one, one_mul]
  have a (t) : Price.beltAngle q t - (q-p) = Price.beltAngle p t := by
    unfold Price.beltAngle
    ring
  have scales : (P.belt p).Scales (Q.belt q) G 1 := by
    constructor
    · intro X
      change -turnRe q (Q.Z (F.obj X.1)) = 1 * -turnRe p (P.Z X.1)
      rw [z, turnRe_ray_mul, show q-(q-p) = p by ring, one_mul]
    · intro X
      exact ((d.mass X.1).trans (P.scale_mass one_pos ..)).le
    · intro t X hX
      apply d.ge_iff.mpr
      rw [Price.scale_ge, a]
      exact hX
    · intro t X hX
      apply d.low
      rw [Price.scale_low, a]
      exact hX
  refine hp.transfer (.id E) G
    ⟨fun e X => .heart (b.via e X.1), fun f g => b.natural f g.unheart⟩
    (fun _ _ _ _ _ h => h) ?_ (fun _ => rfl) ?_ scales L good
    (fun _ _ h X => match_readings h X.1)
  · intro X Y Z f g h
    exact Cuts.shortExact_iff.mpr (d.exact (Cuts.shortExact_iff.mp h))
  · intro X
    change Q.sine q (G X) = P.sine p X
    rw [Q.sine_apply, P.sine_apply]
    change turnIm q (Q.Z (F.obj X.1)) = _
    rw [z, turnIm_ray_mul, show q-(q-p) = p by ring]

theorem Duo.Pairable.rotate_bridge {B : Λ → Reel E S} {p q : ℝ} {Q : Price S}
    {l} {h : (A l).Preserves P} {j : (B l).Preserves Q}
    (hp : (reelDuo r B l Q j q).Pairable)
    (rot : Q = P.scale 1 (q-p))
    (b : ∀ l, (A l).Bridge (B l) (𝟭 _)) :
    (reelDuo r A l P h p).Pairable := by
  subst Q
  refine hp.transfer_display ?_ (b l) LinearMap.id ?_ (fun _ _ _ _ => rfl)
  · exact ⟨fun _ _ _ _ _ h => h, fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩
  · intro f k h
    refine ⟨h.nonneg,h.add,?_,?_⟩
    · intro X
      rw [Price.scale_mass _ one_pos, one_mul]
      exact h.bound X
    · intro l e X
      exact (h.add.iso ((b l).via e X).symm).trans (h.scale l e X)

end OAI.NumberTheory.Langlands.Fock
