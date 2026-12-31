module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp.CoOp
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PowOp

/-!
# Power warps

Powers of fabric towers and biproduct coordinates compatible with tower transitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Studio.Warp

open DC Fabric

variable {R D : Type} [Ring R] [PartialOrder D] (X : Warp R D) (ι : Type)

/-- Warp endowing each component with the same coefficients. -/
abbrev pow : Warp R D where
  F n := (X.F n).pow ι
  down h := piLift fun i => (X.down h).comp ((X.F _).powProj ι i)
  goes h := fun d _ hx i => X.goes h d (hx i)
  down_self n x := funext fun i => X.down_self n (x i)
  down_down h k x := funext fun i => X.down_down h k (x i)

theorem Flat.pow {X : Warp R D} {p} (h : X.Flat p) : (X.pow ι).Flat p := by
  intro d
  let g : Tower.Hom ((X.pow ι).w d).all (Tower.pi (fun _ : ι => (X.w d).all)) := {
    f n := {
      toFun x i := ⟨x.1 i,x.2 i⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
    }
    down_f _ _ := rfl
  }
  refine Tower.flat_of_bijective' g (fun n => ⟨?_,?_⟩) (.pi fun _ => h d)
  · intro x y e
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  · intro x
    exact ⟨⟨fun i => (x i).1,fun i => (x i).2⟩, rfl⟩

variable [AddCommGroup D] [IsOrderedAddMonoid D]

/-- Biprod coordinates such that `down` is replicated diagonally. -/
structure Spokes (X Y : Warp R D) (ι : Type) [Fintype ι] where
  sp (n : ℕ) : (X.F n).Spokes (Y.F n) ι
  down {m n} (h : m ≤ n) (K) :
    (sp m).repeatOp (sp n) (X.downOp h K) = Y.downOp h K

def powSpokes [Fintype ι] : X.Spokes (X.pow ι) ι where
  sp n := (X.F n).powSpokes ι
  down {m n} h K := by
    apply ((X.F m).powSpokes ι).ext_pr
    intro i
    rw [Fabric.Spokes.pr_repeatOp, powSpokes_pr, powSpokes_pr]
    apply Op.ext_diag
    intro d
    rw [Op.putR_zeroFee, Op.putL_diag, Op.putL_diag, Op.coeff_diag, Op.coeff_diag]
    ext x
    obtain ⟨x,rfl⟩ := ((X.pow ι).F n).rf_surj K d x
    rfl

namespace Spokes

variable {X ι} {Y U V : Warp R D} [Fintype ι] {κ : Type} [Fintype κ]
  (s : X.Spokes Y ι) (t : U.Spokes V κ) {K L : Set D} {r : D}

def proj (K) (i : ι) : Y.CoOp X K 0 where
  op n := (s.sp n).pr K i
  down h := by rw [← s.down h, Op.putR_zeroFee, Fabric.Spokes.pr_repeatOp, Op.putR_zeroFee]

def incl (K) (i : ι) : X.CoOp Y K 0 where
  op n := (s.sp n).inl K i
  down h := by rw [← s.down h, ← Op.putR_zeroFee, Fabric.Spokes.repeatOp_inl, Op.putR_zeroFee]

def entry (f : V.CoOp Y K r) : Matrix ι κ (U.CoOp X K r) :=
  Matrix.of fun i j => ((s.proj K i).putL f).putR (t.incl K j)

theorem entry_op (f : V.CoOp Y K r) (i j n) :
    (s.entry t f i j).op n = (s.sp n).entry (t.sp n) (f.op n) i j := rfl

/-- Entrywise compatibility detects compatibility of the operator. -/
theorem down_of_entry {m n : ℕ} (h : m ≤ n) {a : (V.F m).Op (Y.F m) K r}
    {b : (V.F n).Op (Y.F n) K r}
    (H : ∀ i j, (X.downOp h K).putL ((s.sp n).entry (t.sp n) b i j) =
      ((s.sp m).entry (t.sp m) a i j).putR (U.downOp h K)) :
    (Y.downOp h K).putL b = a.putR (V.downOp h K) := by
  apply (s.sp m).ext_entry (t.sp n)
  intro i j
  rw [← s.down h, ← t.down h]
  simp only [Fabric.Spokes.entry_apply] at *
  rw [← Op.putL_assoc, Fabric.Spokes.pr_repeatOp,
    Op.putR_zeroFee, Op.putL_assoc, Op.put_assoc, H]
  rw [← Op.put_assoc, Op.putR_assoc, Op.putR_assoc, Fabric.Spokes.repeatOp_inl]
  rfl

def block (f : Matrix ι κ (U.CoOp X K r)) : V.CoOp Y K r where
  op n := (s.sp n).block (t.sp n) (Matrix.of fun i j => (f i j).op n)
  down h := s.down_of_entry t h fun i j => by
    rw [Fabric.Spokes.entry_block, Fabric.Spokes.entry_block]
    exact (f i j).down h

theorem block_op (f : Matrix ι κ (U.CoOp X K r)) (n) :
    (s.block t f).op n = (s.sp n).block (t.sp n) (Matrix.of fun i j => (f i j).op n) := rfl

theorem entry_block (f : Matrix ι κ (U.CoOp X K r)) : s.entry t (s.block t f) = f := by
  apply Matrix.ext
  intro i j
  apply CoOp.ext
  intro n
  rw [entry_op, block_op, Fabric.Spokes.entry_block]
  rfl

theorem block_entry (f : V.CoOp Y K r) : s.block t (s.entry t f) = f := by
  apply CoOp.ext
  intro n
  rw [block_op]
  exact (s.sp n).block_entry (t.sp n) _

variable (w : U.Spokes V ι)

def repeatOp (f : U.CoOp X K r) : V.CoOp Y K r where
  op n := (s.sp n).repeatOp (w.sp n) (f.op n)
  down h := by
    classical
    apply s.down_of_entry w
    intro i j
    rw [Fabric.Spokes.entry_repeatOp, Fabric.Spokes.entry_repeatOp]
    split
    · exact f.down h
    · simp

theorem repeatOp_op (f : U.CoOp X K r) (n) :
    (s.repeatOp w f).op n = (s.sp n).repeatOp (w.sp n) (f.op n) := rfl

end Spokes

end Studio.Warp
end OAI.NumberTheory.Langlands.BlochKato.TP
