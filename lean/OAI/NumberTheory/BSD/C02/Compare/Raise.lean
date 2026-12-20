module

public import OAI.NumberTheory.BSD.C02.Compare.Song
public import OAI.NumberTheory.BSD.C02.Chime.API
public import OAI.NumberTheory.BSD.C02.Tent.Cloth
import OAI.NumberTheory.RankCircuits.ScoreSector.Move

/-!
# Setting the stage

At an amplification stage we use thermal pressure bells, after choosing
the level, rotating everything, moving the origin and changing units.
The bell associated to any signal sequence; price convergence under safety.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

open RankCircuits Filter Topology
open Angle (Turn)

namespace Wisp

variable (p : Nat.Primes) {α : Type}

def bell (x : ℕ+ → Signal (Cp p) α) : Bell p (α → Cp p) :=
  Silk.bell p fun t => (x t).repr

theorem bell_mk (x : ℕ+ → Silk Arena2 (α → Cp p)) :
    bell p (fun t => mk (x t)) = Silk.bell p x := by
  refine Bell.eq_of_device (.of_forall fun t _ => ?_)
  obtain ⟨e, r, w, v⟩ := mk_eq_iff.mp (mk_repr (mk (x t)))
  exact Bose.Device.same_equiv e (fun _ _ _ h s hs => (r s ..).mp (h s hs)) v w

theorem bell_one : bell p (fun _ => (1 : Signal (Cp p) α)) = 1 := by
  simp only [one_mk, bell_mk, Silk.bell_one]

theorem bell_record (A : Slot) (s : Arena2) :
    bell p (fun _ => record (Cp p) s A) = Bell.record p id (loc s) := by
  rw [record, atom, bell_mk]
  exact Silk.bell_record ..

theorem bell_mul (x y : ℕ+ → Signal (Cp p) α) :
    bell p (fun t => x t * y t) = bell p x * bell p y := by
  have h : (fun t => x t * y t) = (fun t => mk ((x t).repr.prod (y t).repr)) := by
    simp only [← mul_mk, mk_repr]
  rw [h, bell_mk, Silk.bell_prod]
  rfl

theorem bell_pull (x : ℕ+ → Signal (Cp p) α) {β : Type} (f : β → α) :
    bell p (fun t => (x t).pull f) = Bell.pull p f (bell p x) := by
  conv_lhs => arg 2; ext t; rw [← mk_repr (x t), pull, map_mk]
  rw [bell_mk]
  rfl

end Wisp

structure Stage (B : Bench) where
  J : ℝ
  pos : 0 < J
  n : ℕ+
  R : Turn

namespace Stage

open Wisp

variable {B : Bench} (g : Stage B)

def s (l : Gear) : ℝ := B.fuel g.n / l

theorem s_pos (l : Gear) : 0 < g.s l :=
  div_pos (B.fuel_pos _) l.prop

abbrev L : ℝ := g.J ^ 5

def center : Arena2 := Angle.origin g.R g.J (g.J ^ 6)

def set (x : Arena2) : Arena2 := g.R x + g.center

def peg (x : Arena2) : Site := loc (g.set x)

variable (l : Gear)

def atScale (x : Arena2) : Arena2 := g.s l • g.set x

theorem loc_atScale (x : Arena2) :
    loc (g.atScale l x) = g.s l • g.peg x :=
  loc_smul ..

theorem center_scaled :
    g.atScale l 0 = Angle.origin g.R g.J (Angle.D B.grid B.size g.n g.J g.L l) := by
  rw [atScale, set, map_zero, zero_add, center, Angle.origin, ← map_smul, ← map_smul]
  congr 2
  simp only [Angle.D, s, Bench.fuel, L, smul_eq_mul]
  ring

theorem set_wall (k : ℝ) :
    g.atScale l (wall (k * (g.J ^ 6))) =
      Angle.site g.R g.J (Angle.D B.grid B.size g.n g.J g.L l) k := by
  rw [Angle.site, ← center_scaled, atScale, atScale, set, set, map_zero, zero_add, smul_add,
      add_comm, ← map_smul, ← map_smul]
  congr 3
  simp only [Angle.D, s, Bench.fuel, L, smul_eq_mul]
  ring

variable (v : B.V) {α : Type}

def raise (x : ℕ+ → Signal (B.K v) α) : Bell v.val.1 (α → B.K v) :=
  bell _ fun t => ((x t).send (g.atScale l)).scale (g.s l)

theorem raise_one :
    g.raise l v (fun _ => (1 : Signal (B.K v) α)) = 1 := by
  simp only [raise, send_unit, scale_unit, bell_one]

theorem raise_mul (x y : ℕ+ → Signal (B.K v) α) :
    g.raise l v (fun t => x t * y t) = g.raise l v x * g.raise l v y := by
  simp only [raise, send_mul, scale_mul, bell_mul]

theorem raise_prod {ι : Type*} (I : Finset ι) (x : ι → ℕ+ → Signal (B.K v) α) :
    g.raise l v (fun t => ∏ i ∈ I, x i t) = ∏ i ∈ I, g.raise l v (x i) := by
  classical
  induction I using Finset.induction_on <;> simp [*, raise_one, raise_mul]

theorem raise_record (A : Slot) (r : Arena2) :
    g.raise l v (fun _ => record (B.K v) r A) =
      Bell.record v.val.1 id (loc (g.atScale l r)) := by
  simp only [raise, send_record, scale_record, bell_record]

theorem raise_pull (x : ℕ+ → Signal (B.K v) α) {β : Type} (f : β → α) :
    g.raise l v (fun t => (x t).pull f) = Bell.pull v.val.1 f (g.raise l v x) := by
  simp only [raise, send_pull, scale_pull, bell_pull]

open Transcendence.Tensor

theorem spin_sector {p : Nat.Primes} {t : ℕ+} (P : Rot.Hot p t)
    {X : Type} [Finite X] {N : Layout Arena2 X} {w} (hw : N.IsScore w) (T : X → Cp p) :
    P.price.sector ((N.map (g.atScale l)).map loc) w T =
      P.price.sector (N.map (fun x => loc (g.s l • x))) w T := by
  rw [← Layout.map_comp]
  let f (x : Arena2) := loc (g.s l • x)
  have e : loc ∘ g.atScale l = shift (g.s l • g.center) ∘ rot g.R ∘ f := by
    ext1 x
    rw [Function.comp_apply, atScale, set, smul_add, ← map_smul]
    rfl
  have h := P.price.sector_scale P.price N.finite_supp (loc ∘ g.atScale l) f hw T one_pos
    (fun M _ D => by
      rw [one_mul, e, Layout.map_comp, Layout.map_comp, ExtendedRiemannHypothesis.FlexPrice.real,
        P.val_shift, P.val_rot, ExtendedRiemannHypothesis.FlexPrice.real])
  simpa only [one_mul, EReal.coe_one] using h

lemma unpack (a : ℝ) (x : WithBot ℝ) :
    (ScoreSector.embedBot (ExtendedRiemannHypothesis.scaleBot a x)).toReal = a * x.unbotD 0 := by
  induction x <;> simp [-EReal.coe_mul, -WithBot.coe_mul, ExtendedRiemannHypothesis.scaleBot_coe, ScoreSector.embedBot_coe]

def raiseSilk (x : Silk Arena2 (α → B.K v)) :=
  (x.send (g.atScale l)).scale (g.s l)

theorem raise_mk (x : ℕ+ → Silk Arena2 (α → B.K v)) :
    g.raise l v (fun t => Wisp.mk (x t)) = Silk.bell _ (fun t => g.raiseSilk l v (x t)) := by
  simp only [raise, send_mk, scale_mk, bell_mk, raiseSilk]

abbrev quote (S : Stock B) (t : ℕ+) (P : Rot.Hot v.val.1 t) :=
  S.price v l ⟨⟨g.n,t⟩,P⟩

theorem ask (S : Stock B) (t : ℕ+) (x : Silk Arena2 (α → B.K v)) (P : Rot.Hot v.val.1 t) :
    (P.rate.ask (g.raiseSilk l v x).dev).toReal =
      g.s l * (Wisp.mk x).trace.real (g.quote l v S t P) := by
  let T (i : x.slot) := ∑ᶠ a, x.val i a
  change (P.price.sector ((x.loc.map (g.atScale l)).map loc)
    (fun i => g.s l * x.w i) T).toReal = _
  rw [spin_sector g l P (x.isScore.const_mul _), Wisp.trace, map_mk, real, cost_mk]
  exact (congrArg EReal.toReal ((S.ok v l ⟨⟨g.n,t⟩,P⟩).sector x.isScore T)).trans
    (unpack _ _)

theorem heard [Chime.API] [Finite α] [Nonempty α] (S : Stock B)
    (M : Bell.Market v.val.1) (x : ℕ+ → Signal (B.K v) α)
    (h : (g.raise l v x).Safe) :
    Tendsto (fun t => g.s l * (M.mean t).avg (fun P => (x t).trace.real (g.quote l v S t P)))
      divF (𝓝 (M.cost (g.raise l v x))) := by
  have e := g.raise_mk l v (fun t => (x t).repr)
  simp only [mk_repr] at e
  rw [e] at h ⊢
  refine (M.tendsto_cost h).congr (fun t => ?_)
  rw [← Mean.const_mul]
  exact congrArg _ (funext fun P => by rw [g.ask l v S, mk_repr])

end Stage
end OAI.NumberTheory.BSD.C02.Rehearsal
