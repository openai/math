module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ear.Articulate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ear.Range
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Air
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Allowance

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ear
open Cyc FundamentalCurve LatticeModifications Compression Filter Pulse

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
variable {K : LabelKit} {R : RateAtlas K}
variable {S : FieldSetup F} {L : T.Lock}
variable {A : Audition S L R}
variable {M : Lab finiteKit}
variable {J : Type} [Fintype J] [DecidableEq J]

def Hinted (d : A.Ear) (m : Micro) (w : PosReal) (z : Msg S.Main Unit M)
    (song : (J → Pt d.p) → Traj d.p S.Main) (a : J → T.Z)
    (x : (L.prod (Option J)).Flag (A.wire (R w M))) : Prop :=
  ∃ (V : UFrame ℤ) (js : List J), V.f ≤ atTop ∧ js.Nodup ∧
    Hierarchical (d.r.Recovered a (d.signal m w z ∘ song) x)
      V js (tolerance m / 2 * √w)

variable {d : A.Ear} {m : Micro} {k : ℝ} {w : PosReal} {z : Msg S.Main Unit M}
variable {song : (J → Pt d.p) → Traj d.p S.Main} {a : J → T.Z}
variable {x : (L.prod (Option J)).Flag (A.wire (R w M))}

def Room (m : Micro) (J : Type) [Fintype J] : Prop :=
  (2*(Fintype.card J:ℝ)+1) * tolerance m ≤ 1 / 2

lemma room (J : Type) [Fintype J] :
    ∀ᶠ m in comap Micro.M atTop, Room m J :=
  (tolerance_small.const_mul _).eventually (ge_mem_nhds (by simp))

lemma Articulate.detour [L.CanFold] [RankQuotients.{0}] [T.SecantLaws]
    (hd : d.Articulate m) (air : A.Air) (room : Room m J)
    (hz : RipeAt m k z) (hx : A.airy _ w x)
    {b : S.Ledger J} {P : d.l.Stop J} {c : S.Dial} {j : ℝ}
    (h : Airtight b P c j song)
    (ar : ∀ y (u : J → Pt d.p), Arioso (song ∘ Function.update u y))
    (hint : (∀ u, (song u).Bounded k) → d.Hinted m w z song a x) :
    d.Reach m k w z b P c j a x := by
  apply Range.reach (range h (hd.same w hz.valid))
  intro hb
  obtain ⟨V,js,hV,hjs,hier⟩ := hint hb
  let t := tolerance m
  let f := t ^ 2 * √w
  have ht : 0 < t := tolerance_pos m
  have hf : 0 < f := mul_pos (by positivity) (Real.sqrt_pos.mpr w.2)
  let Ls := fun e => e + f
  let Ls' := fun e => e + 2*f
  let e := t / 2 * √w
  have li n : Ls'^[n] e = e + 2*(n:ℝ)*f := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih]; unfold Ls'; push_cast; ring
  have hlen : (2*(js.length:ℝ) + 1) * t ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right ?_ ht.le).trans room
    gcongr
    exact hjs.length_le_card
  have cap : Ls (Ls'^[js.length] e) ≤ t * √w := by
    rw [li]
    unfold Ls e f
    nlinarith [mul_le_mul_of_nonneg_right hlen (show 0 ≤ t * √w by positivity)]
  have cap' := cap
  unfold Ls at cap'
  refine ⟨Ls,Ls',V,js,e, ?_,hier,hV,hjs,(fun _ => by unfold Ls Ls'; linarith),
    (le_add_of_nonneg_right hf.le).trans cap',cap⟩
  intro y r g _
  exact hd.jump hz (h.vocalise y _) (ar y _) (fun _ => hb _) (air.spec hx g)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition.Ear
