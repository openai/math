module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Step.Quiet.Quiet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Parity

/-!
# The radical on relations

The contact form on a quiet step. Control theorem for a cyclic step
of arbitrary prime-power degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory _root_.Function Function

namespace BSD.Common.Biext

open GS

variable {K : Type} [Field K] [NumberField K] [Places K]
 {A B C D : AV K}
 {P : Biext A.toGS B.toGS} {Q : Biext C.toGS D.toGS} {p : Nat.Primes}

/-- Pull back CT. -/
def ember (P : Biext A.toGS B.toGS) (p : Nat.Primes) :
    A.SelPri p →+ QModZ.Dual (B.SelPri p) :=
  (QModZ.dual (B.selObsSlice (.pri p))).comp (P.ct.comp (A.selObsSlice (.pri p)))

lemma ember_apply (P : Biext A.toGS B.toGS) (x : A.SelPri p) (y : B.SelPri p) :
    P.ember p x y = P.ct (A.selObsSlice (.pri p) x) (B.selObsSlice (.pri p) y) := rfl

lemma IsAdjoint.ember_eq {f : A.Hom C} {g : D.Hom B}
    (h : P.IsAdjoint Q f g) (x : A.SelPri p) (y : D.SelPri p) :
    P.ember p x (g.onSel (.pri p) y) = Q.ember p (f.onSel (.pri p) x) y := by
  rw [ember_apply,ember_apply,selObs_onSel,selObs_onSel,h.ct_eq]

lemma IsDuality.ember_divisible (hd : P.IsDuality) (y : B.SelPri p)
    (hy : ∀ x, P.ember p x y = 0) (a : ℕ) :
    ∃ z, p.val ^ a • z = y := by
  have h (x : A.ShaPrimary p) : P.ct x.val (B.selObsPri p y).val = 0 := by
    obtain ⟨x,rfl⟩ := A.surjective_selObsPri p x
    exact hy x
  have hh (x : A.Sha) : P.ct x (B.selObsPri p y).val = 0 := by
    exact ct_zero_of_primary p _ h x
  exact B.lift_sha_mul p y a (hd.divisible _ hh (p.val ^ a))

end BSD.Common.Biext

namespace BSD.P8.Wheel
open Common GS

attribute [local instance] AV.fg

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m]
  {W : Wheel E n} {V : Wheel E m} (L : Step W V)
  {p : Nat.Primes}

namespace Step

def charPair (P : Biext E.toGS E.toGS) (p : Nat.Primes) :
    L.SA p →+ QModZ.Dual (L.SA p) :=
  (L.PA P).ember p

lemma pair_inv (P : Biext E.toGS E.toGS) (x y : L.SA p) :
    L.charPair P p ((L.ρ p ^ m) x) ((L.ρ p ^ m) y) = L.charPair P p x y := by
  have hm : m ≤ n := Nat.le_of_dvd (NeZero.pos n) L.dvd
  have e : m + ((n-m : ℕ) : ZMod n) = 0 := by
    rw [← Nat.cast_add,Nat.add_sub_of_le hm,ZMod.natCast_self]
  have h : L.charPair P p ((L.ρ p ^ m) x) ((L.ρ p ^ m) y) =
      L.charPair P p x ((L.ρ p ^ (n-m)) ((L.ρ p ^ m) y)) := by
    rw [ρ_pow_eq,ρ_pow_eq]
    exact ((L.pa_pow P m (n-m) e).ember_eq x _).symm
  rw [h, ← Smolder.mul_op, ← pow_add, Nat.sub_add_cancel hm, ρ_pow]; rfl

/-- The left-slot contact test. -/
def Resonates (P : Biext E.toGS E.toGS) (y : V.X.pts ℚ) (hy : L.IsLocal y) :=
  ∀ z, ∀ hz : L.IsLocal z, (L.PA P).ct (L.shaTau y hy) (L.shaTau z hz) = 0

def Perfect (P : Biext E.toGS E.toGS) :=
  ∀ y, ∀ hy : L.IsLocal y, L.Resonates P y hy → Modn.mk L.degree y = 0

variable {L} {P : Biext E.toGS E.toGS}

lemma annihilator_deep (c : Stage W p) (hd : P.IsDuality)
    (y : L.SA p) (hy : ∀ x, L.charPair P p x y = 0) :
    y ∈ Smolder.deep (L.ρ p ^ m - 1) := by
  rw [Smolder.mem_deep]
  intro k
  obtain ⟨a,ha⟩ := c.degree L
  obtain ⟨z,rfl⟩ := (L.pa_isDuality hd).ember_divisible y hy (a*k)
  rw [pow_mul, ← ha]
  exact Smolder.multiple_in_range _ (L.norm_zero p) k z

namespace Quiet

variable (c : L.Quiet p) (hd : P.IsDuality)

include c hd in
lemma orthogonal (x : L.SA p) :
    (∀ y : L.fixedA p, L.charPair P p x y.val = 0) ↔
      x ∈ Smolder.Im (L.ρ p ^ m - 1) := by
  have := c.fin
  rw [← Smolder.orthogonal (L.smolder_ρ c.stage) (L.charPair P p)
    (L.pair_inv P) (annihilator_deep c.stage hd)]
  rw [Subtype.forall]
  simp_rw [mem_fixedA]

lemma contact_mark (a b : L.fixedA p) (y z : V.X.pts ℚ)
    (hy : L.IsLocal y) (hz : L.IsLocal z)
    (ha : c.mark a = Modn.mk _ y) (hb : c.mark b = Modn.mk _ z) :
    (L.PA P).ct (L.shaTau y hy) (L.shaTau z hz) = L.charPair P p a.val b.val := by
  rw [← c.obs_mark a hy ha, ← c.obs_mark b hz hb]; rfl

include hd

/-- The radical is exactly the invariants contained in differences. -/
lemma radical (a : L.fixedA p) (y : V.X.pts ℚ) (hy : L.IsLocal y)
    (ha : c.mark a = Modn.mk _ y) :
    L.Resonates P y hy ↔ a.val ∈ Smolder.Im (L.ρ p ^ m - 1) := by
  rw [← c.orthogonal hd]
  constructor
  · intro h b
    obtain ⟨z,hz,hb⟩ := c.represents b
    rw [← c.contact_mark a b y z hy hz ha hb]; exact h z hz
  · intro h z hz
    obtain ⟨b,hb⟩ := (c.mark_range z).mpr hz
    rw [c.contact_mark a b y z hy hz ha hb]; exact h b

include c

lemma clear_iff_perfect : L.Clear p ↔ L.Perfect P := by
  rw [c.clear_iff]
  constructor
  · intro h y hy hr
    obtain ⟨a,ha⟩ := (c.mark_range y).mpr hy
    have := (c.radical hd a y hy ha).mp hr
    rw [h] at this
    rw [← ha, show a = 0 from Subtype.ext this,map_zero]
  · intro h
    rw [eq_bot_iff]
    intro x
    induction x using (L.smolder_ρ c.stage).induction with
    | zero => exact fun _ => zero_mem _
    | step x ih =>
      intro hx
      let a : L.fixedA p := ⟨x,ih ⟨x,rfl⟩⟩
      obtain ⟨y,hy,ha⟩ := c.represents a
      have hz : a = 0 := c.inj_mark (by
        rw [ha,map_zero]
        exact h y hy ((c.radical hd a y hy ha).mpr hx))
      exact Subtype.ext_iff.mp hz

end Quiet

lemma Ashore.test {v : Place ℚ} (h : L.Ashore v) (s : L.Sound)
    (c : Stage W p) (hd : P.IsDuality) (hs : NoP V.X.Sha p)
    (hf : p.val ∣ L.degree → Ashore.Funnel L v p) :
    L.Clear p ↔ V.X.Berthed v L.degree ∧ L.Perfect P := by
  constructor
  · intro g
    have hb := (h.calm_iff s c hd hs hf).mp g.calm
    exact ⟨hb, ((h.quiet s c hd hs hf hb).clear_iff_perfect hd).mp g⟩
  · rintro ⟨hb,hp⟩
    exact ((h.quiet s c hd hs hf hb).clear_iff_perfect hd).mpr hp

end Step
end BSD.P8.Wheel

end OAI.NumberTheory.BirchSwinnertonDyer
