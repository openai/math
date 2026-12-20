module

public import OAI.NumberTheory.BSD.C11.A.Twin.Defs
public import OAI.NumberTheory.BSD.C11.A.Slate.Blue
import OAI.NumberTheory.BSD.C11.A.Slate.Group

/-!
# Availability of simultaneous realizations

Here the bridge fee comes from the Slate Euler form.
Availability is preserved on grouping any word into one new letter.
Also, all realization properties survive a restriction of probe axes
(more generally, pullback along any matrix). Both are easy pullbacks,
except that the binary properties require using permutation covariance
due to different word frames.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C11.Twins

open ShaFiniteness
open scoped Quaternion

variable {G : PhaseGroup} {D : Deck G} {I : Type}

@[expose] public def Available
    (E : D.Shop I) (β : Set.Ioc (0 : ℝ) 1)
    {X : E.M.Obj} {ι : Type} (S : Slate X ι) : Prop :=
  ∃ T : Twins false E ι X, T.Good S.toScript ∧ T.Claims S.toScript ∧
    T.Weaves S.toScript β S.fee

variable {E : D.Shop I} {β : Set.Ioc (0 : ℝ) 1}
variable {X : E.M.Obj} {ι : Type} {S : Slate X ι}
variable [Fintype ι] [DecidableEq ι]

section Group

variable (h : S.Blue β) (w : Word X ι)

include h in
private theorem fee_group (u v : Word w.obj w.axis) (s x) :
    (S.group w).fee (u.add v) s x = S.fee ((w.bind u).add (w.bind v)) s x := by
  rw [S.group_fee]
  unfold Slate.fee Slate.c
  refine congrArg (_ * ·) (h.e_of_localize _ _ (Equiv.sumProdDistrib ..) ?_ ?_) <;>
    rintro ⟨_ | _, _⟩ <;> rfl

public theorem Available.group [Word.Coherence] (av : Available E β S)
    (h : S.Blue β) (w : Word X ι) :
    Available E β (S.group w) := by
  obtain ⟨T,g,c,e⟩ := av
  let T' : Twins false E w.axis w.obj := ⟨fun u => T.atWord (w.bind u)⟩
  have col (u v : Word w.obj w.axis) :
      (S.group w).col (u.add v) = S.col ((w.bind u).add (w.bind v)) :=
    h.warps.toCovariant.group_add w u v
  refine ⟨T', ?_, fun u => c (w.bind u), ?_⟩
  · refine
      { valid := fun u => g.valid (w.bind u)
        fit := ⟨fun u => g.fit.unary (w.bind u), ?_⟩
        wit := fun u => g.wit (w.bind u)
        pairWit := ?_ }
    · intro u v s f x z f' x' z'
      rw [col]
      exact g.fit.binary (w.bind u) (w.bind v) s f x z f' x' z'
    · intro u v
      rw [col]
      exact g.pairWit (w.bind u) (w.bind v)
  · refine ⟨fun u => e.unary (w.bind u), ?_⟩
    intro u v s f x z f' x' z'
    rw [col, fee_group h]
    exact e.binary (w.bind u) (w.bind v) s f x z f' x' z'

end Group

section Rebase

variable {b : Bool} {κ : Type}

private abbrev rebase (T : Twins b E ι X) (m : Matrix ι κ ℍ) : Twins b E κ X where
  atWord w := {
    toEasel := (T.atWord (w.rebase ι)).toEasel
    pic := fun f x => (T.atWord (w.rebase ι)).pic f (w.up m * x) }

private theorem rebase_rep (T : Twins b E ι X) (m : Matrix ι κ ℍ)
    (w : Word X κ) (f x) :
    ((rebase T m).atWord w).rep f x =
      (T.atWord (w.rebase ι)).rep f (x.map (w.up m * ·)) := by
  cases x <;> rfl

variable [Fintype κ] (h : S.Blue β) (m : Matrix ι κ ℍ)

include h in
private theorem fee_rebase (u v : Word X κ) (s x y) :
    S.fee ((u.add v).rebase ι) s ((u.add v).up m * Matrix.fromRows x y) =
      S.fee ((u.rebase ι).add (v.rebase ι)) s (Matrix.fromRows (u.up m * x) (v.up m * y)) := by
  unfold Slate.fee Slate.c
  refine congrArg (_ * ·) (h.e_of_localize ((u.add v).rebase ι)
    ((u.rebase ι).add (v.rebase ι)) (.refl _) ?_ ?_) <;>
    refine fun i => ((u.add v).localize_up_mul m _ i).trans ?_ <;>
    cases i with
    | inl i => exact (u.localize_up_mul m x i).symm
    | inr i => exact (v.localize_up_mul m y i).symm

variable [Word.Coherence]

include h in
private theorem reg_rebase (u v : Word X κ) (s) :
    (((S.toScript.rebase m).col (u.add v)).d s).reg =
      ((S.col ((u.rebase ι).add (v.rebase ι))).d s).reg :=
  congrArg (fun c => (c.d s).reg) (h.warps.toCovariant.rebase_add m u v 0 0)

include h in
private theorem good_rebase {T : Twins b E ι X} (g : T.Good S.toScript) :
    (rebase T m).Good (S.toScript.rebase m) where
  valid w f x := by
    rw [rebase_rep]
    exact g.valid ..
  wit w s f x U := by
    rw [rebase_rep]
    exact g.wit (w.rebase ι) s f _ U
  pairWit u v s f x x' U := by
    rw [rebase_rep, rebase_rep, reg_rebase h]
    exact g.pairWit (u.rebase ι) (v.rebase ι) s f _ _ U
  fit := {
    unary := by
      intro w s f x z
      rw [rebase_rep, Script.rebase_col, QColumn.d_rebase, QDegree.probe_rebase,
        ← Twin.probe_map_mul]
      exact g.fit.unary (w.rebase ι) s f _ z
    binary := by
      intro u v s f x z f' x' z'
      rw [rebase_rep, rebase_rep, ← QColumn.d_probe, h.warps.toCovariant.rebase_add,
        ← Twin.probe_map_mul, ← Twin.probe_map_mul]
      exact g.fit.binary (u.rebase ι) (v.rebase ι) s f _ z f' _ z'
  }

public theorem Available.rebased (av : Available E β S)
    (h : S.Blue β) (m : Matrix ι κ ℍ) :
    ∃ T : Twins false E κ X, T.Good (S.toScript.rebase m) ∧ T.Claims (S.toScript.rebase m) ∧
      T.Weaves (S.toScript.rebase m) β (fun w s x => S.fee (w.rebase ι) s (w.up m * x)) := by
  obtain ⟨T,g,c,e⟩ := av
  refine ⟨rebase T m, good_rebase h m g, ?_, ?_, ?_⟩
  · exact fun w s x => c (w.rebase ι) s (w.up m * x)
  · intro w s f x z
    dsimp only
    rw [rebase_rep, Script.rebase_col, QColumn.d_rebase, QDegree.probe_rebase,
      ← Twin.probe_map_mul]
    exact e.unary (w.rebase ι) s f _ z
  · intro u v s f x z f' x' z'
    dsimp only
    rw [rebase_rep, rebase_rep, reg_rebase h,
      ← QColumn.d_probe, h.warps.toCovariant.rebase_add, fee_rebase h,
      ← Twin.probe_map_mul, ← Twin.probe_map_mul]
    exact e.binary (u.rebase ι) (v.rebase ι) s f _ z f' _ z'

end Rebase

end OAI.NumberTheory.BSD.C11.Twins
