module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Connect
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Stock

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Lookup

variable {I A B : NSA.Obj.{0}}

@[internal] def thenPatch (e : Patch I A) (f : Patch A B) : Patch I B := ★(e.trans f)

theorem raise_trans (e : Patch I A) (f : Patch A B) (p : HPerm I) :
    raise (thenPatch e f) p = raise f (raise e p) := by
  standardize; ext x
  by_cases h : x ∈ Set.range f
  · obtain ⟨x,rfl⟩ := h
    rw [Equiv.Perm.viaEmbedding_apply]
    by_cases k : x ∈ Set.range e
    · obtain ⟨x,rfl⟩ := k
      rw [Equiv.Perm.viaEmbedding_apply]
      exact Equiv.Perm.viaEmbedding_apply p (e.trans f) x
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ k]
    exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨u,w⟩; exact k ⟨u,f.injective w⟩)
  rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
  exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨u,w⟩; exact h ⟨e u,w⟩)

@[internal] def pointPatch : Patch Pairing Dot :=
  ★[q:=first](⟨fun x => (q,x),fun _ _ e => (Prod.mk.inj e).2⟩)

/-- Replica seats live in first block. -/
@[internal] def place (k : Seats I) : FieldPatch J I Dot :=
  thenPatch (thenPatch k active) pointPatch

theorem place_slot (k : Seats I) (j i) :
    slotAt (place k) j i = dot (ipair live (k (ipair j i))) := by standardize; rfl

theorem echo_sew (e : FieldPatch J I A) (p : HPerm I) :
    echo e (sew p) = sew (raise e (reindex p)) := by
  standardize
  apply Equiv.ext; intro x
  let r := Equiv.Perm.viaEmbedding (Equiv.prodCongr (Equiv.refl _) p) e
  funext y
  change _ = x (r.symm y)
  obtain ⟨u,rfl⟩ := r.surjective y
  rw [r.symm_apply_apply]
  by_cases h : u ∈ Set.range e
  · obtain ⟨⟨j,i⟩,rfl⟩ := h
    unfold r; rw [Equiv.Perm.viaEmbedding_apply]
    simp [Local.echo_at,Local.peek,Local.row]
  rw [show r u = u from Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ h]
  exact Local.echo_off _ _ _ _ (fun j i h' => h ⟨(j,i),h'.symm⟩)

/-- Echo for bit-index permutation. -/
theorem sew_place (k : Seats I) (p : HPerm I) :
    echo (place k) (sew p) = sew (raise pointPatch (engage (bankSpin k p))) := by
  rw [echo_sew,place,raise_trans,raise_trans]; rfl

theorem point_image (p : HPerm Pairing) (r : Reads) :
    himage (raise pointPatch p) (ink r) = ink (himage p r) := by
  standardize
  rw [Finset.map_map,Finset.map_map]
  congr 1
  ext1 x; exact Equiv.Perm.viaEmbedding_apply ..

@[simp] theorem image_full (p : HPerm Pairing) : himage p full = full := by
  apply HFinset.ext; intro i; rw [mem_himage]
  simp only [mem_full,true_and,iff_true]
  standardize; exact p.surjective _

theorem image_one (p : HPerm Pairing) (x) : himage p {x} = {p x} := by standardize; simp

theorem image_compl (p : HPerm Pairing) (r : Reads) :
    himage p (oppSet r) = oppSet (himage p r) := by
  standardize; ext x; obtain ⟨x,rfl⟩ := p.surjective x; simp

@[scoped trop_unfold] abbrev tracks := QN 504000000

/-- Get scripts: Dot menu to request for `Produces`. -/
theorem compile [HFinite I] (small : accuracy.Mod (hcard I))
    (m : Menu I) (fee : accuracy.Mod (hlog (HFinset.card m + 1))) :
    ∃ menu : Menu Dot, Scripts m menu tracks := by
  apply scripts
  · have q : hlog (HFinset.card m + 1) + hcard I * hlog 2 ≤ tracks * hlog 2 := by
      trop [hlog_two]
    standardize with q
    apply le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    rw [← Nat.cast_le (α:=ℝ)]
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    exact q
  · xtrop +cash

theorem cost (small : accuracy.Mod (hcard I)) :
    locTier.Mod (hlength tracks (hcard I)) := by
  unfold hlength; xtrop +cash
