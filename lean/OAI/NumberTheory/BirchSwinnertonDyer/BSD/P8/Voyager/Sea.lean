module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Sail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Net
public import OAI.NumberTheory.BirchSwinnertonDyer.Shore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Character.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSDSpec Conductor
open Polynomial _root_.Function Function

namespace BSD.P8.Voyager
open Common Shoal

variable {E : AV ℚ} {P : Biext E.toGS E.toGS} {y : E.pts ℚ}
  {p q : Nat.Primes} {n m : ℕ} [NeZero n] [NeZero m]
  {χ : Character q n} {Θ : Polynomial ℤ}

structure Haven {E : AV ℚ} (P : Biext E.toGS E.toGS) (y : E.pts ℚ) : Prop where
  iso : Bijective fun k : ℤ => k • y
  sha : Subsingleton E.Sha
  dim : E.dim = 1
  dual : P.IsDuality
  symm : P.flip.linear = P.linear
  clean : E.KillsComponents 1
  prices : E.Prices
  free {q : Nat.Primes} {n : ℕ} (χ : Character q n) : IsAddTorsionFree (E.pts (K q n))

structure Sea (P : Biext E.toGS E.toGS) (y : E.pts ℚ)
    (p q : Nat.Primes) : Prop extends Haven P y where
  good : E.GoodAt (ratPlace q)
  div : ∀ z : E.pts ℚ_[q], ∃ w, p.val • w = z

structure Chart (P : Biext E.toGS E.toGS) (y : E.pts ℚ) (p : Nat.Primes)
    {q : Nat.Primes} {n : ℕ} (χ : Character q n) (Θ : Polynomial ℤ) : Prop extends Sea P y p q where
  pp : PP p n
  theta : χ.IsTheta E.spec Θ

namespace Haven

variable (h : Haven P y)

def shoreEq : ℤ ≃+ E.pts ℚ :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun k : ℤ => k • y) (fun _ _ => add_smul ..)) h.iso

include h

theorem gen (z : E.pts ℚ) : ∃ k : ℤ, k • y = z := h.iso.2 z

theorem rank : E.rank = 1 :=
  h.shoreEq.symm.toIntLinearEquiv.finrank_eq.trans (Module.finrank_self ℤ)

theorem noP (p : Nat.Primes) : NoP (E.pts ℚ) p :=
  NoP.of_free.of_injective h.shoreEq.symm.toAddMonoidHom h.shoreEq.symm.injective

theorem flat (p : Nat.Primes) : NoP E.Sha p := fun _ _ => h.sha.allEq _ _

theorem tame (p : Nat.Primes) : E.ComponentUnit p.val :=
  h.clean.componentUnit (by exact_mod_cast p.prop.not_dvd_one)

theorem firm {V : Wheel E m} (L : (χ.wheel E).Step V) :
    L.Firm := by
  have := h.free χ
  intro x hx
  rw [←sub_eq_zero, ←map_eq_zero_iff _ (χ.pierPts E).injective]
  obtain ⟨k,hk,hx⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp hx
  apply zsmul_right_injective hk
  beta_reduce
  rw [←map_zsmul,hx,map_zero,smul_zero]

end Haven

theorem Sea.cruise (h : Sea P y p q) : Cruise P p q :=
  ⟨h.dual,h.symm,h.good,h.tame p,h.noP p,h.flat p⟩

namespace Chart

variable (c : Chart P y p χ Θ) {V : Wheel E m} (L : (χ.wheel E).Step V)
include c

omit [NeZero n] [NeZero m] in
theorem lower (d : m ∣ n) : Chart P y p (χ.lower d) Θ :=
  ⟨c.toSea,c.pp.of_dvd d,c.theta.lower d⟩

theorem stage : (χ.wheel E).Stage p := ⟨c.pp,c.noP p⟩

theorem hushed : L.Hushed :=
  (χ.wheel_cyclo E).hushed L c.good c.pp (c.tame p) c.div

theorem calm (s : L.Sound) : L.Calm p :=
  (c.hushed L).calm s c.stage c.dual

theorem cycled : ((χ.wheel E).rotor p).Cycled :=
  Wheel.cycled (χ.sound E) c.stage (c.calm _ (χ.sound E)) (c.flat p) c.rank

theorem j_lower (d : m ∣ n) :
    ((χ.lower d).wheel E).J p = ad ((χ.wheel E).J p) (T p m) :=
  ((c.calm _ (χ.sound_layer E d)).slice (χ.sound_layer E d) c.stage).walls c.cycled

theorem norm_slice (s : L.Sound) :
    ((χ.wheel E).rotor p).Slice (L.rotorA p) (L.inA p) (L.relNorm p) :=
  (c.hushed L).norm_slice s c.stage

theorem j_norm (s : L.Sound) : L.JA p = ad ((χ.wheel E).J p) (L.relNorm p) :=
  (c.norm_slice L s).walls c.cycled

theorem rank_pos : (χ.wheel E).X.rank ≠ 0 := by
  have h : E.rank ≤ (χ.wheel E).X.rank := (χ.wheel E).absolute.rank_le
  rw [c.rank] at h
  exact Nat.ne_zero_of_lt h

theorem singleton (e : n = 1) :
    (χ.wheel E).J p = line (T p n) ∧ NoP (χ.wheel E).X.Sha p ∧ (χ.wheel E).X.rank = n := by
  subst n
  have he : fac p 1 = T p 1 := fac_one.trans T_one.symm
  simpa only [he,Nat.totient_one] using
    c.cycled.positive_primitive c.stage.noP c.rank_pos c.pp (by rw [he]; exact Wheel.mem_J)

theorem tiny (e : m = 1) : (χ.wheel E).J p ≤ line (T p m) := by
  have d : m ∣ n := by rw [e]; exact one_dvd _
  rw [←((c.lower d).singleton e).1, c.j_lower d]
  exact le_ad

end Chart

end BSD.P8.Voyager

end OAI.NumberTheory.BirchSwinnertonDyer
