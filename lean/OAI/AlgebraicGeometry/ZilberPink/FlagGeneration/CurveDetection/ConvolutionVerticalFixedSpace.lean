module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionConfiguration
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionBlockRelations
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignMonodromy

/-!
# Vertical fixed subspace
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient

variable {T H : Hall} {f : Hom T H}
  {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

def hush (f : Hom T H) (V : ArithmeticSystem 2 T n) (x : T.Mark) : Submodule ℂ (n → ℂ) where
  carrier := {v | ∀ p, FixedBase f.pt p → loopMatrix V x p *ᵥ v = v}
  zero_mem' _ _ := mulVec_zero _
  add_mem' h k p hp := by rw [mulVec_add,h p hp,k p hp]
  smul_mem' c _ h p hp := by rw [mulVec_smul,h p hp]

-- Compare CocycleExtension.PairBridge.rough_pair
lemma verticalFixed_le (h : LoopExact f.pt) (V : ArithmeticSystem 2 T n) (x y) :
    hush f V x ≤ hush f V y := by
  intro v hv p hp
  let t := PathConnectedSpace.somePath x y
  let r := t.map T.loc.continuous
  have c : p.map f.pt.continuous = .refl _ := Path.ext (funext hp)
  obtain ⟨q,e,k⟩ := h _ ((r.trans p).trans r.symm) (by
    rw [Path.map_trans,Path.map_trans,← Path.map_symm,c, ← eq]
    simp [-Path.map_symm])
  have a := hv q k
  have b : V.betti x y (mk r) = 1 := V.betti_loc _ _ (mk t)
  rwa [loopMatrix, ← eq.mpr e, mk_trans,mk_trans,mk_symm,
    V.betti_trans _ y, V.betti_trans _ y, V.betti_symm,b,mul_one,inv_one,one_mul] at a

section
variable {p : Pass T H} {V : ArithmeticSystem 2 T n} {W : ArithmeticSystem 2 H k}
variable {L : ArithmeticSystem 2 T (n ⊕ k)}
  (t : BlockExtension V (W.pull p) L)

include t

lemma rear_vert (x r) (h : FixedBase p.pt r) (v) :
    rear n k (loopMatrix L x r *ᵥ v) = rear n k v := by
  obtain ⟨B,e⟩ := tandem_sails t x (loop r)
  have c : r.map p.pt.continuous = .refl _ := Path.ext (funext h)
  have a : (sails (W.pull p) x (loop r)).val = 1 :=
    pull_loopMatrix_null p W x r (by rw [c])
  change rear n k ((sails L x (loop r)).val *ᵥ v) = _
  rw [e, rear_mulVec,a,one_mulVec]

lemma diff_to_verticalFixed (g : GL (n ⊕ k) ℂ) (o : GL k ℂ)
    (b : ∃ B, g.val = fromBlocks 1 B 0 o.val)
    (x) (c : ∀ r, Commute g.val (loopMatrix L x r)) :
    (diff o).range ≤ (hush p.toHom L x).map (rear n k) := by
  obtain ⟨_,b⟩ := b
  rintro _ ⟨w,rfl⟩
  let v := aft n k w
  refine ⟨diff g v, ?_, ?_⟩
  · intro r h
    rw [diff_apply,mulVec_sub,mulVec_mulVec,← (c r).eq,← mulVec_mulVec]
    obtain ⟨u,hu⟩ := exists_fore (v := loopMatrix L x r *ᵥ v - v)
      (by rw [map_sub,rear_vert t x r h,sub_self])
    rw [sub_eq_sub_iff_sub_eq_sub, ← mulVec_sub, ← hu,b,mulVec_fore,one_mulVec]
  · rw [diff_apply,map_sub,b,rear_mulVec,diff_apply]; rfl

end

open Module

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι} {S : P.Strip}

abbrev disk (S : P.Strip) (q : P.H.Pt) : Set ℂ := {z | S.Good q z}

lemma bound {p : Pass S.total.H P.H} (pb : p.toHom = S.base)
    {V : ArithmeticSystem 2 S.total.H n} {W : ArithmeticSystem 2 P.H k} {L : ArithmeticSystem 2 S.total.H (n ⊕ k)}
    (t : BlockExtension V (W.pull p) L) (u : NoVerticalInvariants S.base L)
    (x : S.total.H.Mark) {q} (z : disk S q)
    (e : S.total.H.loc x = onLine S q z)
    {c a : ℂ} (f : Fork z c a)
    (M : Submodule ℂ (n ⊕ k → ℂ))
    (h : ∀ r : Path z z, (∀ i, (r i : ℂ) ∉ segment ℝ c a) →
      ∀ v ∈ M, loopMatrix L x (sailPath (onLine S q) x e r) *ᵥ v = v) :
    finrank ℂ M ≤ Fintype.card n := by
  obtain ⟨g,hg⟩ := f.seed
  let R : GroupAt z →* GL (n ⊕ k) ℂ := rep L (onLine S q) x e
  have eq (r : Path z z) : (R (loop r)).val = loopMatrix L x (sailPath (onLine S q) x e r) :=
    rep_val ..
  let D := front n k ∘ₗ diff (R g) ∘ₗ M.subtype
  suffices Function.Injective D by simpa using LinearMap.finrank_le_finrank_of_injective this
  apply (injective_iff_map_eq_zero D).mpr
  rintro ⟨v,hv⟩ ker
  change front n k (diff (R g) v) = 0 at ker
  have fixed : (R g).val *ᵥ v = v := by
    suffices rear n k (diff (R g) v) = 0 by
      have m := fore_front this
      rw [ker, map_zero,diff_apply] at m
      exact sub_eq_zero.mp m.symm
    obtain ⟨r,er⟩ := all_loops g
    rw [← er,diff_apply,map_sub,eq,rear_vert t,sub_self]
    rw [pb]; exact fixed_cast (onLine_vert q r) _ _
  apply Subtype.ext
  refine u x v fun l hl => ?_
  obtain ⟨r,er⟩ := onLine_loop q z _ (fixed_cast hl e.symm e.symm)
  have er' : sailPath (onLine S q) x e r = l := by rw [sailPath,er]; rfl
  rw [← er',← eq]
  refine hg.generates ((MulAction.stabilizer (GL (n ⊕ k) ℂ) v).comap R)
    fixed (fun r k => ?_) (loop r)
  change (R (loop r)).val *ᵥ v = v
  rw [eq,h r k v hv]

lemma verticals {L : ArithmeticSystem 2 S.total.H (n ⊕ k)}
    (ex : LoopExact S.base.pt) (K : Submodule ℂ (k → ℂ))
    (dim : finrank ℂ K = Fintype.card n)
    (le : ∀ x, K ≤ (hush S.base L x).map (rear n k))
    (hi : ∃ x, finrank ℂ (hush S.base L x) ≤ Fintype.card n) :
    Verticals S L K := by
  obtain ⟨x,hx⟩ := hi
  intro y w
  have eq := Submodule.eq_of_le_of_finrank_le (le y)
    ((Submodule.finrank_map_le ..).trans
      ((Submodule.finrank_mono (verticalFixed_le ex L y x)).trans (hx.trans dim.ge)))
  rw [eq]
  exact exists_congr fun _ => and_comm
