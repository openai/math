module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Lookout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LC.LCMix

/-!
# Real sector action by evaluation

`scope` meets evaluation of integer-labelled arch expansions;
we obtain the action of real sector scalars. It commutes
with steady motions, by comparing the corresponding pane
actions and using splitting of evaluation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Log P2 P3 P5.Lie Proj.Hom TopologicalSpace
variable {C : Context} (B : Bead C) (p : Nat.Primes)

def slotMat (h : ℝ) (j) :
    LocallyConstant ArchSector ℤ →ₙ+*
      Matrix (B.paneObj h j).shape (B.paneObj h j).shape (End C.R.W.arch) where
  toFun φ := am (B.paneSector h j φ)
  map_zero' := by rw [map_zero, am_zero]
  map_add' _ _ := by rw [map_add, am_add]
  map_mul' φ ψ := by
    have e : B.tint (φ*ψ) = B.tint φ * B.tint ψ := by ext; simp [tint]
    rw [← skim_tint, e, B.skim_mul (B.skims_tint_self h φ) (B.skims_tint_self h ψ),
      skim_tint, skim_tint, am_comp]

lemma slotMat_tame (h : ℝ) (φ) :
    (C.R.lie p).Tame pc (fun j => B.slotMat h j φ) := by
  induction φ using LC.induction with
  | add _ _ hx hy => exact (hx.add hy).congr fun _ => (map_add ..).symm
  | indicator U z =>
    have hm := (B.nice_paneMask (h := h) (fun _ => U) runs_pc).am p
    refine (hm.smul_moderate (.const pc (z : ℝ))).congr fun j => ?_
    change (z:ℝ) • _ = am _
    rw [Int.cast_smul_eq_zsmul, paneSector_indicator]
    exact (map_zsmul (⟨⟨am, am_zero⟩, am_add⟩ : (_ ⟶ _) →+ _) _ _).symm

lemma slotMat_step (h : ℝ) (φ) (j) :
    am (B.paneCrop h (j+1) j) * B.slotMat h (j+1) φ =
    B.slotMat h j φ * am (B.paneCrop h (j+1) j) := by
  change _ * am (B.paneSector h (j+1) φ) =
    am (B.paneSector h j φ) * _
  rw [← am_comp, ← am_comp, ← skim_tint, ← skim_tint,
    B.skim_crop (B.skims_tint_self h φ) (Nat.le_succ j)]

namespace Lookout

variable {B p} {τ : ℕ} {g h : ℝ} (s : B.Lookout τ g) (t : B.Lookout τ h) (p : Nat.Primes)

lemma rel_scope (φ) : (s.port p).Rel (s.port p) (fun j => B.slotMat g j φ)
    (B.scope φ τ).matrix := by
  have hd := (s.good.sector φ).fades (B.msize_pane runs_pc g) (.const _) p
  exact Port.Rel.of_decay (B.slotMat_tame p g φ) (B.slotMat_step g φ)
    (((C.R.lie_good_iff p).mp (shows_scope C B.toSpec φ τ).good).2.2.fit B.x)
    (hd.neg.congr fun _ => neg_sub ..)

lemma detect {f f'}
    {a b : (B.S τ).real ⟶ (B.S τ).real}
    (ra : (s.port p).Rel (t.port p) f a.matrix)
    (rb : (s.port p).Rel (t.port p) f' b.matrix)
    (e : ∀ j, f j = f' j) : a = b := by
  obtain ⟨x,hx⟩ := s.split p
  rw [funext e] at ra
  exact ext_matrix (a.right_matrix.symm.trans (((ra hx).unique (rb hx)).trans b.right_matrix))

end Lookout

variable {τ : ℕ}

def scopeRing (ht : Small τ) :
    LocallyConstant ArchSector ℤ →+* End (B.S τ).real where
  toFun φ := B.scope φ τ
  map_zero' := (B.scope_const 0 τ).trans (zero_zsmul _)
  map_one' := (B.scope_const 1 τ).trans (one_zsmul _)
  map_add' φ ψ := by
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    obtain ⟨_,⟨s⟩⟩ := (Lookout.eventually (B := B) ht).exists
    exact s.detect s q (s.rel_scope q _) ((s.rel_scope q φ).add (s.rel_scope q ψ))
      (fun _ => map_add ..)
  map_mul' φ ψ := by
    let q : Nat.Primes := ⟨2,Nat.prime_two⟩
    obtain ⟨_,⟨s⟩⟩ := (Lookout.eventually (B := B) ht).exists
    exact s.detect s q (s.rel_scope q _) ((s.rel_scope q φ).mul (s.rel_scope q ψ))
      (fun _ => map_mul ..)

lemma scope_act (ht : Small τ) (φ) (m : B.steadyRing) :
    B.scope φ τ ≫ (B.enact m.val τ).toReal =
      (B.enact m.val τ).toReal ≫ B.scope φ τ := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have ev := Lookout.eventually (B := B) ht
  obtain ⟨g,⟨s⟩⟩ := ev.exists
  obtain ⟨h,⟨t⟩,rel⟩ := (ev.and (s.eventually_motion q m)).exists
  obtain ⟨ok,r⟩ := rel t
  refine s.detect t q (r.mul (s.rel_scope q φ)) ((t.rel_scope q φ).mul r) ?_
  intro j
  change _ * am (B.paneSector g j φ) = am (B.paneSector h j φ) * _
  have e : current m.val * B.tint φ = B.tint φ * current m.val := by
    ext γ
    exact (Int.cast_commute (φ γ) m.val).eq.symm
  rw [← am_comp, ← am_comp, ← skim_tint, ← skim_tint,
    ← B.skim_mul ok (B.skims_tint_self g φ),
    ← B.skim_mul (B.skims_tint_self h φ) ok, e]

def scopeMix (ht : Small τ) : LC.Mix ArchSector ℝ (End (B.S τ).real) where
  int := (B.scopeRing ht).toNonUnitalRingHom
  coeff := (algebraMap ℝ _).toNonUnitalRingHom
  unit := (map_one (B.scopeRing ht)).trans (map_one (algebraMap ℝ _)).symm
  commute _ _ := (Algebra.commutes ..).symm

def scopeMap (ht : Small τ) :
    LocallyConstant ArchSector ℝ →ₐ[ℝ] End (B.S τ).real where
  __ := (B.scopeMix ht).act
  map_one' := (B.scopeMix ht).act_one.trans (map_one (algebraMap ℝ (End (B.S τ).real)))
  commutes' := (B.scopeMix ht).act_const

/-- Action of real sector scalars, as matrices. -/
def daylight (ht : Small τ) :
    LocallyConstant ArchSector ℝ →ₙₐ[ℝ] Matrix (B.S τ).shape (B.S τ).shape (End C.R.W.arch) where
  toFun φ := (B.scopeMap ht φ).coeHom.matrix
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl
  map_smul' _ _ := by rw [map_smul]; rfl

lemma daylight_one (ht : Small τ) : B.daylight ht 1 = (B.S τ).real.proj := by
  change (B.scopeMap ht 1).coeHom.matrix = _
  rw [map_one]; rfl

lemma daylight_int (ht : Small τ) (φ : LocallyConstant ArchSector ℤ) :
    B.daylight ht (φ.map Int.cast) = (B.scope φ τ).matrix :=
  congrArg matrix ((B.scopeMix ht).act_int φ)

lemma daylight_act (ht : Small τ) (φ) (m : B.steadyRing) :
    Commute (B.daylight ht φ) (rm (B.enact m.val τ)) := by
  let x : End (B.S τ).real := (B.enact m.val τ).toReal
  have h : Commute x ((B.scopeMix ht).act φ) :=
    (B.scopeMix ht).commute_act (fun ψ => B.scope_act ht ψ m) (fun a => (Algebra.commutes a x).symm) φ
  exact congrArg matrix h.eq.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
