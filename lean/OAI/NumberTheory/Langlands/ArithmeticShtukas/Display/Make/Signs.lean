module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Crown

/-!
Gap witnesses. Single matrix for the meet and the shift from the
pricing identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter
open scoped Topology
variable [Serre.Available.{0}] [Brew]
variable {B : Cloud} [B.Central] {D : DiskChart} {P : Pod B D} {a : Band D}
variable {J : Type} {V : UFrame J} {S : Slots B D V} (l : S.Valid P)

local notation "H" => V.brew fun _ => B

variable {I : Type} {U : UFrame I}

variable {K : I → (V.brew fun _ => B).N} (s t : Shot S a U K)
variable {X Y : (U.brew fun _ => B).N} {d : ℝ}

variable [ExtensionKit.{0,0}] [Blend] [U.CI]

namespace Panel
variable (a) (f g : Panel P U X d)

def sign (i : I) : Witness P where
  X := ((f.meet g).cell i).U
  Y := ((f.meet g).cell i).V
  f := ((f.meet g).cell i).M.atPt
  poly := ((f.meet g).cell i).M.poly
  d := ((f.meet g).cell i).w
  pos := ((f.meet g).cell i).pos
  offset := Choir.offset a f g i

local notation "k" => hear l s

variable {a f g}

omit [ExtensionKit] [Blend] [U.CI] in
lemma sign_gauss (hf : f.Level a) (hg : g.Level a) (h : P.Law) :
    Tendsto (fun i => (sign a f g i).gauss a.c) U.f (𝓝 (gap (f.fog a) (g.fog a))) := by
  refine ((Choir.dewning P a U).priced hf.fixed hg.tight).congr (fun i => ?_)
  refine congrArg₂ (· + ·) (one_mul _) ?_
  exact dew_gauss a h ((f.meet g).cell i).M _

omit [ExtensionKit] [Blend] [U.CI] in
lemma sign_ep (hf : f.Level a) (hg : g.Level a) (h : P.Law) (z : a.Ends I) :
    Tendsto (fun i => (sign a f g i).read (z i)) U.f
      (𝓝 (gap ((Choir.ends h z).value f) ((Choir.ends h z).value g))) :=
  ((Choir.ends h z).priced hf.fixed hg.tight).congr
    (fun _ => congrArg₂ (· + ·) (one_mul _) rfl)

omit [ExtensionKit] [Blend] [U.CI] in
lemma sign_slot (hf : f.Level a) (hg : g.Level a) :
    Tendsto (fun i => (sign a f g i).slot S a.c (s.z i) (s.t i)) U.f
      (𝓝 (gap ((k).value f) ((k).value g) / s.scale)) := by
  have h := (k).priced hf.fixed hg.tight
  refine (h.div (k).tends (k).pos.ne').congr' ?_
  filter_upwards [(k).tends.eventually (lt_mem_nhds (k).pos)] with i hi
  let u := (f.meet g).cell i
  have weight : (k).wt i = (H).W.rank (K i) * s.t i :=
    (reed s i).weight l (K i)
  have bill : u.gross ((k).read i) = (H).W.rank (K i) * u.gross ((reed s i).read l) :=
    (reed s i).price l (K i) u.M u.w
  change ((k).wt i * Choir.offset a f g i + u.gross _) / (k).wt i =
    Choir.offset a f g i + u.gross ((reed s i).read l) / s.t i
  change 0 < (k).wt i at hi
  rw [div_eq_iff hi.ne', add_mul, mul_comm ((k).wt i), bill, weight,
    mul_comm ((H).W.rank _ ) (s.t i), ← mul_assoc (_ / s.t i),
    div_mul_cancel₀ _ (s.tpos i).ne', mul_comm ((H).W.rank (K i))]

end Panel

namespace Aerie
variable (N : Aerie P a S)

local notation "M" => N.hall U
local notation "R" => N.slide.rig U

theorem cert (u : (R).actor.Test) :
    ∃ w : I → Witness P, N.slide.Certifies u w := by
  obtain ⟨f,hf⟩ := N.plate u.p
  obtain ⟨g,hg⟩ := N.plate u.q
  refine ⟨Panel.sign a f g, ?_, ?_, ?_⟩
  · have h := Panel.sign_gauss hf.level hg.level N.valid.law
    rw [hf.fog, hg.fog, gap, (M).sub_rk, ← (M).room.extn.sub_inf, (M).sub_rk] at h
    exact h
  · intro J W _ r z
    have n := hf.idx r
    have m := hg.idx r
    have h := Panel.sign_ep n.level m.level N.valid.law z
    rw [← n.ep, ← m.ep] at h
    exact h
  · intro J W _ r K s
    have n := hf.idx r
    have m := hg.idx r
    have h := Panel.sign_slot N.valid s n.level m.level
    rw [← n.slot, ← m.slot] at h
    exact h

end Aerie
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
