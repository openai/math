module

public import OAI.NumberTheory.Langlands.ED.Code.Couple
public import OAI.NumberTheory.Langlands.ED.Target.TargetBasic

/-!
# Integer-diagonal frame

Using the coupled evaluation and extension from integer diagonals,
build the candidate pencil diagram with a frame satisfying the wanted
theta coordinates on axes (at integer diagonal starts).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

open scoped Ac

variable {C : Ac} {X : C} {T : Target C}

open bip in
lemma graph_short (h : T.Effective) (f : Mor X X) :
    T.short (lift (aid X) f) (desc (-f) (aid X)) := by
  let e : IsoA (bip X X) (bip X X) := {
    hom := lift fst (fst ≫ₐ f + snd)
    inv := lift fst (-(fst ≫ₐ f) + snd)
    hom_inv := by apply ext_in <;> simp [Mor.seq_add]
    inv_hom := by apply ext_in <;> simp [Mor.seq_add]
  }
  apply h.iso (h.short_inl X X) (.refl _) e (.refl _)
  · apply ext_in <;> simp [e,Mor.seq_add]
  · simp [e,lift_desc]

variable [Division] [TorsionData] [Phases] [Algebra K0 (Mor X X)]
variable {n : Type} [Fintype n] [DecidableEq n]

structure Frame (T : Target C) (A : Diagram n C)
    (F : (n → ℤ) → P → Mor X X)
    (b : ∀ W, Mor X (A W)) : Prop where
  hT : T.Effective
  scalar : ∀ c, T.scalar c X = algebraMap K0 _ c
  coords : Coordinates F
  pencil : IsPencil T Set.univ A
  iso : ∀ W ∈ integerDiag n, (b W).IsIso
  axis : ∀ W ∈ integerDiag n, ∀ i t,
    b W ≫ₐ A.act W (W+Width.sq (axes i)) (thetaAlong (axes i) t)
      = F (axZ i) t ≫ₐ b _
  lift {p} (hp : p ≠ 0) (t) :
    ∃ g, A.Natural A Set.univ g ∧ ∀ W ∈ integerDiag n,
      b W ≫ₐ g W = F p t ≫ₐ b W

abbrev coreDiagram (E : Coupling n (Mor X X)) : Diagram n C where
  obj _ := X
  map {W V} a := E (V-W) (arEval a)

variable [Division.Laws] [TorsionLaws] [InfiniteLaws] [PhaseLaws]
    {F : (n → ℤ) → P → Mor X X}

omit [Division.Laws] in
lemma isCore (hT : T.Effective) (hs : ∀ c, T.scalar c X = algebraMap K0 _ c)
    (h : Coordinates F) {E} (hE : Joint F E) :
    IsCore T (integerDiag n) (coreDiagram E) := by
  constructor
  · intro W _
    change E (W-W) _ = aid X
    rw [sub_self, TorsionLaws.eval_id, hE.one]
    rfl
  · intro W V U hw hv hu a b
    change E (U-W) _ = E (V-W) _ ≫ₐ E (U-V) _
    rw [TorsionLaws.eval_comp, show U-W = (V-W) + (U-V) by abel,
      hE.mul (int_sub hv hw) (int_sub hu hv) (arEval_mem _) (arEval_mem _),
      (hE.commute ..).eq, Mor.mul_def]
  · intro W V _ _ a b
    exact map_add ((E (V-W)).comp arEval) a b
  · intro W _ c
    change E (W-W) _ = T.scalar c X
    rw [sub_self, hs, map_smul, map_smul, TorsionLaws.eval_id, hE.one, Algebra.smul_def, mul_one]
  · intro W _ i
    have sq (V : Width n) : E (V+axis i-V) (arEval (Division.s V i)) = aid X := by
      have he : arEval (Division.s V i) =
          thetaAlong (axes i) 0 * thetaAlong (axes i) 0 := by
        funext x
        simp [TorsionLaws.eval_s, thetaAlong, thetaBar, axes, dotProduct,
          Pi.single_apply, pow_two]
      rw [add_sub_cancel_left, he, ← twice_single i, twice, two_smul ℚ,
        hE.mul (axes_int i) (axes_int i) (thetaAlong_mem ..) (thetaAlong_mem ..), hE.theta]
      simp [h.norm (axZ_ne i), Mor.one_def,Mor.mul_def]
    have tx (V : Width n) : E (V+axis i-V) (arEval (Division.t V i)) =
        E (axis i) (fun x => thetaX (x i)) := by
      rw [add_sub_cancel_left, funext (TorsionLaws.eval_t V i)]
    dsimp only [coreDiagram]
    rw [sq,sq,tx,tx]
    exact graph_short hT _

lemma exists_frame (hT : T.Effective) (hs : ∀ c, T.scalar c X = algebraMap K0 _ c)
    (h : Coordinates F) (api : CoreExtension T (integerDiag n) Set.univ) :
    ∃ A b, Frame T A F b := by
  obtain ⟨E,hE⟩ := joint h
  obtain ⟨A,hA,b,c,hb,hc,hbc⟩ := api.lift (isCore hT hs h hE)
  change ∀ W, Mor X (A W) at b
  change ∀ W, Mor (A W) X at c
  refine ⟨A,b,hT,hs,h,hA,fun W hw => ⟨c W,hbc W hw⟩,?_,?_⟩
  · intro W hw i t
    rw [Diagram.act, ← hb hw (int_add hw (axes_int i))]
    dsimp only [coreDiagram]
    rw [arEval_arrowOf (by rw [add_sub_cancel_left]; exact thetaAlong_mem ..),
      add_sub_cancel_left, hE.theta]
    rfl
  · intro p hp t
    have lift : A.Natural A (integerDiag n) (fun W => c W ≫ₐ F p t ≫ₐ b W) := by
      intro W V hw hv a
      rw [← Mor.seq_assoc, hc hw hv, Mor.seq_assoc, Mor.seq_assoc (c W) (_ ≫ₐ _),
        Mor.seq_assoc, ← hb hw hv, ← Mor.seq_assoc ((coreDiagram E).map a)]
      have eq : (coreDiagram E).map a ≫ₐ F p t = F p t ≫ₐ (coreDiagram E).map a :=
        (hE.cross hp t (V-W) (arEval a)).eq
      rw [eq, Mor.seq_assoc]
    obtain ⟨g,hg,e⟩ := api.full hA hA lift
    exact ⟨g,hg,fun W hw => by rw [e W hw, ← Mor.seq_assoc, (hbc _ hw).1, Mor.aid_seq]⟩

end OAI.NumberTheory.Langlands.ED.Code
