module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Screen.Ribbon
public import OAI.NumberTheory.Langlands.BlochKato.SR.Rays

/-!
# Encoding relative readings

The encoder image closure arguments are additive, not requiring
word-linear input. This matters here because we want freedom to use
additive masks of our choice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

open scoped _root_.Matrix

namespace Screen

variable {i : T.I}

def note (T : Screen B S) (i : T.I) (o h : Bool) (g) (y) :=
  if h then T.tilde i o g y else T.O i o g y

theorem note_add (o h g y y') :
    T.note i o h g (y+y') = T.note i o h g y + T.note i o h g y' := by
  cases h
  · exact T.O_add ..
  · exact T.tilde_add ..

theorem note_full (o h g) : Function.Surjective (T.note i o h g) := by
  have hO (g) : Function.Surjective (T.O i false g) := by
    obtain ⟨M,r⟩ := T.cast.hidden.surj _ _ (T.cast.dye _ g)
    intro z
    refine ⟨blowUp n M *ᵥ z, ?_⟩
    change blowUp n (B.Y.O _ g) *ᵥ _ = z
    rw [Matrix.mulVec_mulVec, ← blowUp_mul, r, blowUp_one, Matrix.one_mulVec]
  have ht (g) : Function.Surjective (T.tilde i false g) := by
    intro z
    obtain ⟨y,e⟩ := hO g (T.V i g *ᵥ z)
    exact ⟨y, by rw [tilde_eq,e,Vinv_cancel]⟩
  cases o <;> cases h
  · exact hO g
  · exact ht g
  · exact ht g⁻¹
  · rw [show T.note i true true g = _ from funext (T.tilde_true i g)]
    exact hO _

private def readM (T : Screen B S) (i : T.I) (o h : Bool) (g : T.Label i) :=
  if o ^^ h then B.Y.tilde B.τ _ (if o then g⁻¹ else g) else
    B.Y.O _ (if o then g⁻¹ else g)

private theorem note_eq (o h g y) :
    T.note i o h g y = blowUp n (readM T i o h g) *ᵥ y := by
  cases o <;> cases h
  · rfl
  · rfl
  · rfl
  · exact T.tilde_true ..

private def rep (T : Screen B S) (i : T.I) (e N : ℕ) (v : Bool)
    {α : Type} [AddCommMonoid α] [SMul (T.Letter i) α] (f : T.Label i → α) : Prop :=
  (B.enc N).Realizes _ (fun g => ((B.F.omega _ g).val ^ e) • f (if v then g else g⁻¹))

variable {N e : ℕ} (he : e ∈ Set.Icc B.d N)

include he in
private theorem rep_read (v o h) : rep T i e N v (readM T i o h) := by
  have p := T.cast.palette N
  cases v <;> cases o <;> cases h <;>
    simp only [rep, readM, Bool.false_eq_true, Bool.xor_false, Bool.false_xor,
      Bool.xor_self, ↓reduceIte, inv_inv]
  all_goals first
    | exact p.O _ e he
    | exact p.O_inv _ e he
    | exact p.tilde _ e he
    | exact p.tilde_inv _ e he

include he in
private theorem rep_V (v) :
    rep T i e N v (B.τ.V (T.k i)) := by
  cases v
  · exact (T.cast.palette N).V_inv _ e he
  · exact (T.cast.palette N).V _ e he

theorem twist_unit (v e g) : IsUnit (T.twist i v e g) :=
  (Units.isUnit _).pow e

variable {Y : ALab finiteKit} (v : Bool)

/-- Encoded ribbon for an affine block reading. -/
theorem dye (he : e ∈ Set.Icc B.d N) (o h : Bool) (y : Y →+ T.Y i)
    (a b : Y →+ T.Block i) (c : T.Letter i) :
    ∃ p : T.Ribbon i Y (T.tile i), p.Code v N ∧ ∀ g x,
      p.read g x =
        (c * T.twist i v e g) •
          (T.note i o h g (y x) + a x + T.V i g *ᵥ b x) := by
  let p : T.Ribbon i Y (T.tile i) := ⟨fun g =>
    combine (fun x => (c * T.twist i v e g) •
      (T.note i o h g (y x) + a x + T.V i g *ᵥ b x))
      (fun x x' => by
        rw [map_add,note_add,map_add,map_add,Matrix.mulVec_add,← smul_add]
        rw [add_add_add_comm (T.note _ _ _ _ _) _ (a _), add_add_add_comm])⟩
  refine ⟨p, ?_, fun _ _ => rfl⟩
  obtain ⟨D,hD⟩ := rep_read (T := T) (i := i) he v o h
  obtain ⟨V,hV⟩ := rep_V (T := T) (i := i) he v
  obtain ⟨s,hs⟩ := (T.cast.palette N).scalar (T.k i) e he.2
  let functor M := combine (fun x =>
    c • (blowUp n (D M) *ᵥ y x + s M • a x + blowUp n (V M) *ᵥ b x))
    (fun x x' => by
      rw [map_add,map_add,map_add,Matrix.mulVec_add,Matrix.mulVec_add,smul_add (s _),← smul_add c]
      rw [add_add_add_comm (_ *ᵥ _) _ (s M • _),add_add_add_comm])
  have eq M x : functor M x =
      c • (blowUp n (D M) *ᵥ y x + s M • a x + blowUp n (V M) *ᵥ b x) := rfl
  have add (M M') : functor (M+M') = functor M + functor M' := by
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.add_apply,eq,eq,eq,map_add,map_add,map_add,blowUp_add,blowUp_add,
      Matrix.add_mulVec,Matrix.add_mulVec,add_smul,← smul_add]
    rw [add_add_add_comm (_ *ᵥ _) _ (s M • _),add_add_add_comm]
  refine ⟨combine functor add, fun g => AddMonoidHom.ext fun x => ?_⟩
  have tw : T.twist i v e (if v then g else g⁻¹) = (B.F.omega _ g).val ^ e := by
    cases v <;> simp [twist]
  change (c * T.twist i v e (if v then g else g⁻¹)) •
    (T.note i o h (if v then g else g⁻¹) (y x) + a x + T.V i (if v then g else g⁻¹) *ᵥ b x) =
    functor ((B.enc N).ρ _ g) x
  rw [tw,eq,← hD,← hV,← hs,blowUp_smul,blowUp_smul,
      Matrix.smul_mulVec,Matrix.smul_mulVec,← smul_add,← smul_add,
      smul_smul,note_eq]
  rfl

private theorem single_inj {A : Lab finiteKit} {U V : Type} (k : V → U)
    (hk : Function.Injective k) {f : A → U} {g : A → V}
    (e : ∀ x, f x = k (g x)) :
    Tone.single f 1 = Tone.single g 1 := by
  funext x y
  classical
  exact if_congr (show f x = f y ↔ g x = g y from by rw [e,e,hk.eq_iff]) rfl rfl

theorem upper_dye (o h : Bool) (y : Y →+ T.Y i)
    (a b : Y →+ T.Block i)
    (recover : ∀ z, ∃ x, y x = z ∧ a x = 0 ∧ b x = 0) :
    ∃ p : T.Ribbon i Y (T.tile i), p.Code true B.d ∧ p.Full ∧ ∀ g,
      p.tone g = Tone.single (fun x =>
        T.note i o h g (y x) + a x + T.V i g *ᵥ b x) 1 := by
  obtain ⟨p,cp,e⟩ := dye true (Set.mem_Icc.mpr (show B.d ≤ B.d ∧ B.d ≤ B.d from ⟨le_rfl,le_rfl⟩))
    o h y a b 1
  simp only [one_mul] at e
  refine ⟨p,cp,?_,?_⟩
  · intro g t
    obtain ⟨u,eu⟩ := twist_unit (i := i) true B.d g
    obtain ⟨z,ez⟩ := note_full o h g (u⁻¹ • t)
    obtain ⟨x,ex,ea,eb⟩ := recover z
    refine ⟨x, ?_⟩
    rw [e,ex,ea,eb,Matrix.mulVec_zero,add_zero,add_zero,ez,←eu]
    exact smul_inv_smul u (t : T.Block i)
  · intro g
    obtain ⟨u,eu⟩ := twist_unit (i := i) true B.d g
    apply single_inj (fun z : T.Block i => u • z)
      (Function.LeftInverse.injective (inv_smul_smul u))
    intro x
    rw [e, ← eu]; rfl

end Screen
end OAI.NumberTheory.Langlands.BlochKato.SR
