module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Chrom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Fiber

/-! # Factoring transitions of a nibble over a PID -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle

open CategoryTheory Common Plate Filter
open scoped Analytic

set_option autoImplicit false

variable {k : Type} [Field k] {B : Vista k}
variable {X Y : QP k} {f : X ⟶ Y}
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {i : k →+* R} {x : Y.space.pt i}
variable {ρ : R →+* ℂ} {P : Canopy B Y} {N : ℕ} [NeZero N]
open ZMod (stdAddChar)

def Power (F : Func f x) (n : ℕ) (u : Rˣ) : Prop :=
  ∀ {S : Type} [CommRing S] (ρ : R →+* S) {a}
    (z : X.space.pt a) (hz : At f x ρ z), (F ρ z hz : S) ^ n = ρ u

/-- The prescribed ratios for F over ρ. -/
def Pitch (F : Func f x) (w : Nibble B f (ZMod N)) (ρ : R →+* ℂ) : Prop :=
  ∀ (z y : B.pt X) (hz : At f x ρ z) (hy : At f x ρ y),
    (F ρ y hy : ℂ) = stdAddChar (w.val z y (hz.same hy)) * F ρ z hz

namespace Pitch

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle.Fiber

private abbrev twins (P : Canopy B Y) : QP k :=
  QP.fiberProd P.p P.p (P.cov.fiberSmooth _)

private abbrev Two (P : Canopy B Y) (x : Y.space.pt i) : Sch R :=
  (Obj P.p x).prod (Obj P.p x)

private def pair (P : Canopy B Y) (x : Y.space.pt i) :
    Two P x ⟶ (twins P).space.bc i where
  app _ t := ⟨(t.1.val.1,t.2.val.1), (at_rep t.1).same (at_rep t.2)⟩
  naturality _ _ _ := rfl

private lemma pair_rep (e : ρ.comp i = B.emb)
    {z y : B.pt P.Y} (hz : At P.p x ρ z) (hy : At P.p x ρ y) :
    (twins P).space.map (.id _) e ((pair P x).app _ (rep hz,rep hy)) =
      ⟨(z,y), hz.same hy⟩ := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (P.Y.space.map_map (.id _) e.symm _ e z).trans (Sch.map_id ..)
  · exact (P.Y.space.map_map (.id _) e.symm _ e y).trans (Sch.map_id ..)

private def tint (w : Nibble B P.p (ZMod N)) (t : B.pt (twins P)) : ZMod N :=
  w.val _ _ t.property

omit [NeZero N] in
private lemma steady_tint (w : Nibble B P.p (ZMod N)) : Steady (tint w) := by
  rintro t t' ⟨γ⟩
  let s := P.cov.fiberSmooth P.p
  exact w.path (γ.map ((QP.fiberFst s).hom.continuous_app _))
    (γ.map ((QP.fiberSnd s).hom.continuous_app _)) (fun u => (γ u).property)

private def Dyed (w : Nibble B P.p (ZMod N)) (c : (Two P x).Func)
    (ρ : R →+* ℂ) : Prop :=
  ∀ {z y : B.pt P.Y} (hz : At P.p x ρ z) (hy : At P.p x ρ y),
    (Two P x).eval (rep hz,rep hy) c = stdAddChar (w.val _ _ (hz.same hy))

variable [IsDomain R] [IsPrincipalIdealRing R]

private lemma factor {w : Nibble B P.p (ZMod N)} {c : (Two P x).Func}
    (inj : Function.Injective ρ) (e : ρ.comp i = B.emb) (hc : Dyed w c ρ) :
    ∃ F : Func P.p x, Natural F ∧ ∀ σ, Dyed w c σ → Pitch F w σ := by
  have d (p : (Obj P.p x).pt ρ) : (Two P x).eval (p,p) c = 1 := by
    obtain ⟨z,hz,rfl⟩ := exists_rep e p
    rw [hc, w.self, AddChar.map_zero_eq_one]
  have t (p q r : (Obj P.p x).pt ρ) : (Two P x).eval (p,r) c =
      (Two P x).eval (q,r) c * (Two P x).eval (p,q) c := by
    obtain ⟨_,_,rfl⟩ := exists_rep e p
    obtain ⟨_,_,rfl⟩ := exists_rep e q
    obtain ⟨_,_,rfl⟩ := exists_rep e r
    rw [hc, hc, hc, mul_comm, ← AddChar.map_add_eq_mul, w.cocycle]
  have := ff P.cov x
  obtain ⟨u,hu⟩ := (tester_canopy P x inj e).factor c d t
  refine ⟨play u, play_nat u, fun σ h z y hz hy => ?_⟩
  rw [play_val, play_val, ← h hz hy]
  exact hu ..

lemma power {w : Nibble B P.p (ZMod N)}
    (inj : Function.Injective ρ) (e : ρ.comp i = B.emb)
    {F : Func P.p x} (nat : Natural F) (h : Pitch F w ρ) :
    ∃ v, Power F N v := by
  let G : Func P.p x := fun {_} _ σ {_} z hz => F σ z hz ^ N
  have n : Natural G := by
    intro _ _ _ _ g _ _ _ _ _ _ _ _ e l k
    simp only [G, Units.val_pow_eq_pow_val, map_pow]
    exact congrArg _ (nat g e l k)
  obtain ⟨u,hu⟩ := scalar P inj e G n fun z y hz hy => by
    apply Units.ext
    simp only [G, Units.val_pow_eq_pow_val]
    rw [h z y hz hy, mul_pow, stdAddChar_pow_eq_one, one_mul]
  exact ⟨u,fun σ _ z hz => hu σ z hz⟩

end Pitch

open Pitch

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem exists_pitch (P : Canopy B Y) (w : Nibble B P.p (ZMod N)) (x : Y.space.pt i)
    {L : Type} [Field L] [IsAlgClosed L]
    (j : k →+* L) (σ : L →+* ℂ) (hs : σ.comp j = B.emb)
    (η : L →+* R) (hi : η.comp j = i)
    (wide : ∃ ρ : R →+* ℂ, Function.Injective ρ ∧ ρ.comp η = σ) :
    ∃ (F : Func P.p x) (u : Rˣ), Natural F ∧ Power F N u ∧
      ∀ (ρ : R →+* ℂ), ρ.comp η = σ → Pitch F w ρ := by
  obtain ⟨b,hb⟩ := color_bc (steady_tint w) j σ hs η i hi
  let c := (pair P x).pullFun b
  have e (ρ : R →+* ℂ) (h : ρ.comp η = σ) : ρ.comp i = B.emb := by
    rw [← hi, ← RingHom.comp_assoc, h, hs]
  have hc (ρ : R →+* ℂ) (h : ρ.comp η = σ) : Dyed w c ρ := by
    intro z y hz hy
    dsimp only [c]
    rw [Sch.eval_pullFun, hb ρ h _ (e ρ h), pair_rep]
    rfl
  obtain ⟨ρ,inj,h⟩ := wide
  obtain ⟨F,n,p⟩ := factor inj (e ρ h) (hc ρ h)
  obtain ⟨u,m⟩ := power inj (e ρ h) n (p _ (hc ρ h))
  exact ⟨F,u,n,m,fun r h => p _ (hc r h)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Trickle
