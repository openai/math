module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Glass.Wide
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Realizer
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

/-! Encoding integral jet systems for étale cohomology. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open CategoryTheory Tower
open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] {d e : ℕ} (X : Spc)

abbrev co (i) := RAdic.co etale p X i

abbrev E := RAdic.alg etale p X

structure Fit : Prop where
  fg (i) : (co p X i).FG
  lean : LeanEcho etale X

lemma cancel {M : Type*} [AddCommGroup M] [Module ℚ_[p] M] (k : ℕ) {x y : M}
    (h : (p^k : ℕ) • x = (p^k : ℕ) • y) : x = y := by
  have hn : ((p^k : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero k (Fact.out : p.Prime).ne_zero
  apply smul_right_injective _ hn
  simpa only [Nat.cast_smul_eq_nsmul]

variable [PeriodRings] [PeriodRingModel]

abbrev Page (d : ℕ) (X : Spc) (i : ℕ) := J p d ⊗[ℚ_[p]] E p X i

abbrev printCup (d : ℕ) (X : Spc) {i j k : ℕ} (e : i+j=k) :
    Page p d X i →ₗ[J p d] Page p d X j →ₗ[J p d] Page p d X k :=
  baseChange₂ _ ((E p X).cup e)

variable {p} {X} {Y : Spc}

abbrev printMap (h : e ≤ d) (g : Gp p) (f : Y ⟶ X) (i) :
    Page p d X i →ₗ[ℚ_[p]] Page p e Y i :=
  across (J.push h g) (RAdic.pull etale p f i)

namespace Realizer

variable (r : Realizer p)

abbrev ink (d n : ℕ) := Glass.box p (r.Obj d) n

def wash {m n} (h : e ≤ d) (l : m ≤ n) (g : Gp p) :
    r.ink d n →+ r.ink e m :=
  (r.rain h l g).ulift.toAddMonoidHom

lemma wash_q {m n} (h : e ≤ d) (l : m ≤ n) (g : Gp p) (x) :
    r.wash h l g (ULift.up (r.q d n x)) = ULift.up (r.q e m (r.act g x)) :=
  ULift.ext _ _ (r.rain_q ..)

lemma wash_step (d n) :
    r.wash (le_refl d) (Nat.le_succ n) 1 = (Glass.tick p _ n).toAddMonoidHom := by
  rw [wash, rain_step, Glass.tick]

variable (d) (X)

abbrev stack (i) := Glass.wide p (r.Obj d) etale X i

abbrev blend {i j k : ℕ} (h : i+j=k) := Glass.blend p (r.Obj d) etale X h

def dye (i) (b : r.B) (x : (co p X i).lim) : (r.stack d X i).lim :=
  Glass.pure p (r.Obj d) etale X i (r.obj d b) x

abbrev dyeMap (d n) (b : r.B) : Ab.residue (p^(n+1)) →+ r.ink d n :=
  Glass.color p _ n (r.obj d b)

lemma dye_one (n) (b : r.B) :
    r.dyeMap d n b 1 = ULift.up (r.q d n b) :=
  Glass.color_one ..

lemma dye_val (i b x n) :
    (r.dye d X i b x).val n =
      echo etale X i (r.dyeMap d n b) (x.val n) := rfl

lemma dye_mul {i j k : ℕ} (h : i+j=k) (s t x y) :
    (r.blend d X h).lim (r.dye d X i s x) (r.dye d X j t y) =
      r.dye d X k (s*t) ((RAdic.intCup etale p X h).lim x y) := by
  simp only [dye, map_mul]
  exact ((Glass.paint_mul _ _ _ _ h _ _).lim x y).symm

variable {X}

lemma inkSound (h : Fit p X) (i) :
    Generates p (r.dye d X i) ∧
      ∃ a : (r.stack d X i).lim →+ Page p d X i,
        ∀ b x, a (r.dye d X i b x) = J.mk p d (r.ι b) ⊗ₜ (co p X i).of x := by
  have := r.complete_obj d r.complete
  obtain ⟨c⟩ := Glass.palette p (r.Obj d) (r.regular_obj d r.complete)
  obtain ⟨gen,a,ha⟩ := (c.window etale X i h.lean).encode (h.fg i)
    ((r.obj d).comp r.σ) (r.realize d) (r.realize_σ d)
  refine ⟨fun P z lift => gen P z ?_, a, fun b x => ?_⟩
  · intro s x
    obtain ⟨s,rfl⟩ := r.obj_surj d s
    exact lift s x
  · rw [dye, ha, realize_obj]

/-- Encode a compatible system with integral jet coefficients. -/
def encode (h : Fit p X) (i) : (r.stack d X i).lim →+ Page p d X i :=
  (r.inkSound d h i).2.choose

lemma encode_dye (h : Fit p X) (i b x) :
    r.encode d h i (r.dye d X i b x) = J.mk p d (r.ι b) ⊗ₜ (co p X i).of x :=
  (r.inkSound d h i).2.choose_spec b x

lemma encode_mul (h : Fit p X) {i j k : ℕ} (l : i+j=k) (x y) :
    r.encode d h k ((r.blend d X l).lim x y) =
      printCup p d X l (r.encode d h i x) (r.encode d h j y) := by
  induction x using (r.inkSound d h i).1
  · simp
  · intro s x
    induction y using (r.inkSound d h j).1
    · simp
    · intro t y
      rw [dye_mul, encode_dye, encode_dye, encode_dye, printCup, baseChange₂_tmul,
        map_mul, map_mul]
      unfold E; rw [RAdic.cup, Tower.Pair.Q_of]
    · intro _ _ ih jh; simp [ih,jh]
    · intro n _ ih; apply cancel p n; simpa using ih
  · intro _ _ ih jh; simp [ih,jh]
  · intro n _ ih; apply cancel p n; simpa using ih

variable {d}

def washing (h : e ≤ d) (g : Gp p) :
    (Glass.tall p (r.Obj d)).Hom (Glass.tall p (r.Obj e)) where
  app _ := r.wash h le_rfl g
  comm n x := by
    change (Glass.tick p _ n).toAddMonoidHom _ = r.wash h _ g ((Glass.tick p _ n).toAddMonoidHom _)
    obtain ⟨x,rfl⟩ := (show ∃ a, ULift.up (r.q d (n+1) a) = x by
      obtain ⟨a,ha⟩ := r.q_surj d (n+1) x.down
      exact ⟨a,ULift.ext _ _ ha⟩)
    rw [← wash_step, ← wash_step, wash_q, wash_q, wash_q, wash_q, act_one]
    rfl

def turn (h : e ≤ d) (g : Gp p) (f : Y ⟶ X) (i) :
    (r.stack d X i).Hom (r.stack e Y i) :=
  ((Adic.constMap etale Y (r.washing h g)).H i).comp
    ((Adic.const etale X _).pullH f i)

lemma turn_val (h : e ≤ d) (g : Gp p) (f : Y ⟶ X) (i x n) :
    ((r.turn h g f i).lim x).val n =
      echo etale Y i (r.wash h le_rfl g) (haul etale i f (x.val n)) := rfl

lemma turn_dye (h : e ≤ d) (g : Gp p) (f : Y ⟶ X) (i b x) :
    (r.turn h g f i).lim (r.dye d X i b x) =
      r.dye e Y i (r.act g b) ((RAdic.intPull etale p f i).lim x) := by
  refine lim.ext' fun n => ?_
  rw [turn_val, dye_val, haul_echo, echo_echo, dye_val]
  have eqn : (r.wash h le_rfl g).comp (r.dyeMap d n b) =
      r.dyeMap e n (r.act g b) :=
    Ab.residue_ext (by rw [AddMonoidHom.comp_apply, dye_one, dye_one, wash_q])
  rw [eqn]
  rfl

lemma encode_turn (hx : Fit p X) (hy : Fit p Y) (h : e ≤ d) (g : Gp p) (f : Y ⟶ X)
    (i x) :
    r.encode e hy i ((r.turn h g f i).lim x) =
      printMap h g f i (r.encode d hx i x) := by
  induction x using (r.inkSound d hx i).1
  · simp
  · intro b x
    rw [turn_dye, encode_dye, encode_dye, printMap, across_tmul,
      J.push_mk, ι_act, RAdic.pull_apply, Tower.Hom.Q_of]
  · intro _ _ ih jh; simp [ih,jh]
  · intro n _ ih; apply cancel p n; simpa using ih

end Realizer
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
