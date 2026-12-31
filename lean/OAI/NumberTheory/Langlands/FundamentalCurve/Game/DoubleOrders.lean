module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Native
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Eval
public import OAI.NumberTheory.Langlands.FundamentalCurve.PatternLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Descend

/-! # Binary curve laws, tube and descent -/

@[expose] public section
noncomputable section

/-! ### DoubleOrders -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2
open Sites CategoryTheory
variable {c : Context G.Z}

theorem le_of_origin {I J : (g.stack c).Eqn} (h : I.on (g.origin c) ≤ J.on (g.origin c)) :
    I ≤ J := by
  intro X
  rw [(g.stage c).on_eq I X, (g.stage c).on_eq J X]
  exact Ideal.map_mono h

theorem eq_of_origin {I J : (g.stack c).Eqn} (h : I.on (g.origin c) = J.on (g.origin c)) :
    I = J :=
  le_antisymm (g.le_of_origin h.le) (g.le_of_origin h.ge)

variable [g.GraphRules]

theorem double_on (p b) :
    ((g.double p).ord b).on (g.origin (two G.Z p)) = g.graphIdeal p b :=
  (g.stage _).stackEq_origin _ (fun r => (GraphRules.row r).map _)

theorem double_eval {p} (u : c ⟶ two G.Z p) (r : g.Plan u) (b) :
    ((g.double p).ord b).on ((g.diagram.map u).obj (g.origin c)) =
      (g.graphIdeal p b).map (g.map r) := by
  rw [g.origin_eval _ r,g.double_on]

theorem graph_native (p) : Marks.Native (g.graphIdeal p) where
  zero := GraphRules.zero ..
  anti := g.graphIdeal_anti p
  add := GraphRules.add p
  envelope := GraphRules.envelope
  sandwich {a U} e := by
    obtain ⟨ch⟩ := GraphRules.exists_chain (g:=g) p a
    obtain ⟨n,k⟩ := ch.cofinal U e
    exact ⟨_,ch.mem n,fun _ hx => (ch.gate n).dvd (g.graphIdeal_anti _ k.le hx)⟩

theorem double_chart (p) : (g.double p).Chart (g.origin (two G.Z p)) where
  regular a := by
    obtain ⟨ch⟩ := GraphRules.exists_chain (g:=g) p a
    rw [g.double_on]
    exact ⟨_,ch.mem 0,ch.regular 0⟩
  reach X := ⟨Record.Chart.toChart X⟩

theorem double_regular {p} (u : c ⟶ two G.Z p) (h : (u.label 0).leg ≠ (u.label 1).leg) :
    (g.double p).Regular ((g.diagram.map u).obj (g.origin c)) := by
  intro a
  obtain ⟨ch⟩ := GraphRules.exists_chain (g:=g) p a
  rw [g.double_eval u (g.plan u)]
  exact ⟨_, Ideal.mem_map_of_mem _ (ch.mem 0), GraphRules.regular_map (ch.gate 0) (.inl h) _⟩

theorem playable : g.Playable :=
  fun c u h => g.double_regular u (fun e => h (e ▸ c.part.refl _))

theorem double_fracs (p) : (g.double p).Fracs := by
  apply (g.double_chart p).fracs
  apply (g.double_chart p).law
  rw [funext (g.double_on p)]
  exact g.graph_native p

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

/-! ### DoublePair -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2
open Sites CategoryTheory
variable {c : Context G.Z}

/-- Graph order at a pair of poses. -/
abbrev duo (i j : Label c) (a : Pattern G.Z) : (g.stack c).Eqn :=
  ((g.double ⊥).ord a).restrict (g.diagram.map (pair i j))

variable [g.GraphRules]

theorem duo_eval (i j : Label c) (a) :
    (g.duo i j a).on (g.origin c) =
      (g.graphIdeal ⊥ a).map (g.map (g.plan (pair i j))) :=
  g.double_eval _ _ _

theorem duo_triangle {a b d : Pattern G.Z} (t : a.Triangle b d) (i j l : Label c) :
    g.duo i l d ≤ g.duo i j a ⊔ g.duo j l b := by
  apply g.le_of_origin
  rw [Display.Eqn.sup_on,g.duo_eval,g.duo_eval,g.duo_eval]
  exact GraphRules.triangle t _ _ _

theorem double_shift (x y : G.Z) (a) :
    ((g.double ⊥).ord a).restrict (g.diagram.map (pairShift x y)) =
      (g.double ⊥).ord (a.shift x y) := by
  apply g.eq_of_origin
  rw [Display.Eqn.restrict_on,g.double_eval _ (g.plan _),g.double_on]
  exact (GraphRules.shift x y (fun _ _ => pair_act ..) _).map _

theorem double_flip (a) :
    ((g.double ⊥).ord a).restrict (g.diagram.map (pairSwap G.Z)) =
      (g.double ⊥).ord a.flip := by
  apply g.eq_of_origin
  rw [Display.Eqn.restrict_on,g.double_eval _ (g.plan _),g.double_on]
  refine (GraphRules.flip (fun x y => ?_) _).map _
  rw [pairSwap,pair_act]
  change ![1*y,1*x] = _
  rw [one_mul,one_mul]

theorem duo_shift (i j : Label c) (x y : G.Z) (a) :
    g.duo (x • i) (y • j) a = g.duo i j (a.shift x y) := by
  have e : pair i j ≫ pairShift x y = pair (x • i) (y • j) := comp_pair ..
  rw [duo, ← e, g.diagram.eqn_comp ((g.double ⊥).ord a) (pair i j), g.double_shift]
  rfl

theorem duo_flip (i j : Label c) (a) :
    g.duo j i a = g.duo i j a.flip := by
  have e : pair i j ≫ pairSwap G.Z = pair j i := by
    rw [pairSwap,comp_pair]
    change pair ((1 : G.Z) • j) ((1 : G.Z) • i) = _
    rw [one_smul,one_smul]
  rw [duo, ← e, g.diagram.eqn_comp ((g.double ⊥).ord a) (pair i j), g.double_flip]
  rfl

theorem duo_parallel (i j : Label c) {a}
    (hi : ∀ p : c.Pose, i.eval p / j.eval p ∈ a.carrier) : g.duo i j a = ⊥ := by
  refine g.eq_of_origin ?_
  rw [g.duo_eval,Display.Eqn.bot_on]
  refine bot_unique (Ideal.map_le_iff_le_comap.mpr fun f hf =>
    Ideal.mem_comap.mpr (Ideal.mem_bot.mpr ?_))
  obtain ⟨U,e,t⟩ := GraphRules.mem_iff.mp hf
  refine Shadow.Stage.Chart.ext (fun p => ?_)
  have z : g.read ![i.eval p, j.eval p] f = 0 :=
    (t _ _).zero (e.margin.pos (hi p))
  rw [map_zero]
  change g.read p _ = 0
  rw [read_map,pair_act,z,map_zero]

theorem double_parallel {x y : G.Z} {a} (hx : x / y ∈ a.carrier) :
    ((g.double ⊥).ord a).restrict (g.diagram.map (pairDiag x y)) = ⊥ :=
  g.duo_parallel _ _ fun p => by
    change (x * p 0) / (y * p 0) ∈ _
    rwa [mul_div_mul_right_eq_div]

theorem duo_replace (X : (g.stack c).Test) {i j i' j' : Label c}
    (h : (g.duo i i' (.single 1 0)).on X = ⊥)
    (k : (g.duo j' j (.single 1 0)).on X = ⊥) (a : Pattern G.Z) :
    (g.duo i j a).on X ≤ (g.duo i' j' a).on X := by
  have p := g.duo_triangle (Pattern.triangle_left a) i i' j X
  have q := g.duo_triangle (Pattern.triangle_right a) i' j' j X
  rw [Display.Eqn.sup_on,h,bot_sup_eq] at p
  rw [Display.Eqn.sup_on,k,sup_bot_eq] at q
  exact p.trans q

end OAI.NumberTheory.Langlands.FundamentalCurve.Game

/-! ### Tube -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2
open Sites CategoryTheory
variable {c : Context G.Z}

local notation "O" => (Pattern.single (1 : G.Z) 0)

private theorem O_apply (z : G.Z) : O z = 0 := by
  by_cases e : z=1
  · rw [e,Pattern.single_apply]; rfl
  exact Pattern.of_notMem e

private theorem O_flip : (O).flip = O := by
  refine Pattern.ext' (Set.ext fun _ => ?_) (fun _ => ?_)
  · simp
  · rw [Pattern.flip_apply,O_apply,O_apply,mul_zero]

private theorem O_shift (z : G.Z) : (O).shift z z = O := by
  refine Pattern.ext' (Set.ext fun _ => ?_) (fun _ => ?_)
  · simp [div_eq_one]
  · rw [Pattern.shift_apply,O_apply,O_apply,mul_zero]


variable (res : Bool)
local notation "F" => g.curve res

theorem contact_iff (X : (F).site.Test) (i j) :
    (F).Contact X i j ↔ (g.duo i j O).on ((F).fiber X) = ⊥ := Iff.rfl

variable [g.GraphRules]

theorem tubeLaw : (F).TubeLaw where
  equiv X := by
    refine ⟨fun i => ?_, fun {i j} h => ?_, fun {i j l} h k => ?_⟩
    · rw [contact_iff, g.duo_parallel, Display.Eqn.bot_on]
      exact fun _ => by rw [div_self']; rfl
    · rw [contact_iff,g.duo_flip,O_flip]
      exact h
    · rw [contact_iff] at *
      have t := g.duo_triangle (Pattern.triangle_left O) i j l ((F).fiber X)
      rw [Display.Eqn.sup_on,h,k,bot_sup_eq] at t
      exact le_bot_iff.mp t
  smul z _ _ h := by
    rw [contact_iff,g.duo_shift,O_shift]
    exact h

theorem double_descends (a) :
    (F).Descends (c := C₂) ((g.double ⊥).ord a) := by
  have := g.tubeLaw res
  intro X v w h
  have i := ((F).rel_iff).mp (h 0)
  have j := ((F).rel_iff).mp (h 1)
  have e := Frame.TubeLaw.equiv («F»:=F) X
  rw [← pair_eta v, ← pair_eta w]
  exact le_antisymm (g.duo_replace _ ((g.contact_iff ..).mp i) ((g.contact_iff ..).mp (e.symm j)) a)
    (g.duo_replace _ ((g.contact_iff ..).mp (e.symm i)) ((g.contact_iff ..).mp j) a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
