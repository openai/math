module

public import OAI.NumberTheory.Langlands.Patches
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Leg
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Inside

/-!
# Disjointness of places on the square
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules

open CategoryTheory Sites Context Ground TopologicalSpace
variable {k : Type} [Field k] {G : Ground} {g : Game G k}
  {A : Arena G} {s : Scores A g.R} (h : g.OperatorRules s)

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2
variable [s.Play g.model] [A.Top]

include h

variable [G.Top] [G.Places] [G.OrbitRules] [s.Gates g.model]
  (laws : g.CurveRules s)

include laws

-- Argument adapted from private Leg.leg_gate (P2); integrated with support choice
private theorem slot (i : Fin 2) {v B} (hs : (B : Compacts G.Pt).carrier ⊆ G.place ⁻¹' {v}) :
    ∃ e ∈ (((g.line true s true).m B).restrict
      ((g.curve true).sub true (coord _ i).toOne)).on (g.board true true C₂),
      ∀ p q, ¬ IsUnit (s.tan q (g.read p e)) → ∃ χ, A.inc χ = q ∧ G.place χ = v := by
  obtain ⟨F,U,E,S,x,hx⟩ := h.single_localizes.gate_avoid
    (.baseOn B) (OrbitRules.open_fiber _) hs
  let u := (coord C₂ i).toOne
  rw [g.restrict_sub_on _ (g.plan u), Marks.m, laws.line_board]
  refine ⟨_, Ideal.mem_map_of_mem _ (Shadow.Stage.pass_mem (hx.pass E)), fun p q n => ?_⟩
  have hz : u.act p = fun _ => p i := funext (fun _ => one_mul _)
  rw [read_map, (s.pres_move _).tan ((h.strict x _).strictAt q), hz, h.read_single,
    s.tan_tr _ _ ((h.strict x _).strictAt _)] at n
  obtain ⟨-,w,e,b,k⟩ := hx
  change g.read 1 x = ↑w at e
  rw [e] at n
  have o : s.StrictAt (p i • q) ↑w := e ▸ (h.strict x _).strictAt _
  have t : ¬ 0 ≤ s.depth (p i • q) ↑(w⁻¹) := by
    intro le
    exact n (((s.strictAt_inv_iff o).mp ⟨(s.unit w).rat o.rat,le⟩).map _)

  obtain ⟨ψ,j⟩ : p i • q ∈ Set.range A.inc := by_contra fun ne => t (k _ ne)
  have hh : G.place ψ = v := by
    apply S
    by_contra no
    have l := b ψ
    rw [j,Pattern.of_notMem no,EReal.coe_zero,neg_zero] at l
    exact t l
  exact ⟨(p i)⁻¹ • ψ, by rw [A.inc_smul,j,inv_smul_smul],
    ((OrbitRules.place_eq _ _).mpr ⟨_,smul_inv_smul (p i) ψ⟩).trans hh⟩

private theorem disjoint (t : g.Triple s) (i j : Fin 2) {v w} (hn : v ≠ w)
    {B C : Compacts G.Pt}
    (hb : B.carrier ⊆ G.place ⁻¹' {v})
    (hc : C.carrier ⊆ G.place ⁻¹' {w}) :
    ((g.line true s true).m B).restrict
      ((g.curve true).sub true (coord C₂ i).toOne) ⊔
      ((g.line true s true).m C).restrict
      ((g.curve true).sub true (coord C₂ j).toOne) = ⊤ := by
  suffices ∀ I : ((g.curve true).stage true C₂).Eqn,
      I.on (g.board true true C₂) = ⊤ → I = ⊤ by
    apply this
    rw [Display.Eqn.sup_on]
    obtain ⟨x,xm,xu⟩ := h.slot laws i hb
    obtain ⟨y,ym,yu⟩ := h.slot laws j hc
    refine t _ ![x,y,0] (fun k => ?_) (fun p q => ?_)
    · fin_cases k
      · exact Submodule.mem_sup_left xm
      · exact Submodule.mem_sup_right ym
      · exact Ideal.zero_mem _
    · by_contra! e
      obtain ⟨χ,k,kv⟩ := xu p q (e 0)
      obtain ⟨ψ,l,lw⟩ := yu p q (e 1)
      obtain rfl := A.inc_injective (k.trans l.symm)
      exact hn (kv.symm.trans lw)
  intro I hI
  refine Display.Eqn.ext (fun X => ?_)
  rw [g.on_eq I X,hI,Ideal.map_top]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves

open CategoryTheory Sites Context Forms HeckeLFunctions Lift Hyper CompactlySupported
variable {k : Type} [Field k] [Points k] {G : Ground} [G.Top]
  {g : Game G k} {A : Arena G} {s : Scores A g.R} {o : G.Retained}
  {H : Harmonic G.K} {y : (g.cSetup true s o).Leaf (Legs 1 H)}
  {p : (P : Permission G.Z) → (g.powerSetup true s o P).Leaf (Legs P.n H)}
  (l : g.CurveLeaves s o H y p)
  (rules : g.CurveRules s) {P : Permission G.Z}

variable [G.Places] [G.OrbitRules] [A.Top] [s.Play g.model] [s.Gates g.model]
  (op : g.OperatorRules s)
  (t : g.Triple s)
  {U : Set G.Z} (ho : IsOpen U)
  (i j : Fin 2) {v w} (hn : v ≠ w)
  {a b : C_c(G.Pt, ℝ)}
  (ha : tsupport a ⊆ G.place ⁻¹' {v})
  (hb : tsupport b ⊆ G.place ⁻¹' {w})

local notation "un" => Permission.unary (Permission.pair U ho) G.Pt

include rules op t hn ha hb

lemma cover_away :
    Off.Cover (l.album.D _).J
      (l.album.away (un i a))
      (l.album.away (un j b)) := by
  intro X
  have e := congrArg Display.Eqn.patch
    (op.disjoint rules t i j hn (B := ccSupport a) (C := ccSupport b) ha hb)
  rw [Display.Eqn.patch_sup,Display.Eqn.patch_top] at e
  have m := Display.Patch.locally_or e X
  refine ⟨_,m,fun Y _ h => ?_⟩
  exact (Locally.holds h).imp
    (l.away_unary rules Y i a).mpr (l.away_unary rules Y j b).mpr

theorem contrast [SplitResult] {d₀}
    (pow : l.album.Powers d₀)
    (da : d₀ a ≠ 0) (db : d₀ b ≠ 0) :
    Album.Contrast pow (un i a) (un j b) := by
  have := pow.omega
  exact Album.contrast pow (l.cover_away rules op t ho i j hn ha hb)
    _ _ da db (l.album.quiet_away _) (l.album.quiet_away _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveLeaves
