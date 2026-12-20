module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Backdrop
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Endpoint
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Stack
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor

/-!
# Slice assembly

Proves display validity, and identifies the record cuts in
terms of the arrows `u` and `v` used in our PP lifting formulas.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Backdrop

open Sheet Arr Ob Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {J Λ : Type} [Fintype J] [Fintype Λ] {keep : Record J → Λ → Prop}
  [∀ r, DecidablePred (keep r)]
  {b : Backdrop C keep} {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J}
  {r : Record J}

structure Arm (b : Backdrop C keep) (t : Test C J) (X : C.Stack Λ)
    (π : Λ → Equiv.Perm J) (r : Record J) (s : Λ) (p : C.Slice) : Prop where
  valid : p.Valid
  host : t.Z * X.part s = p.host
  mid : (b.mid r).widen.part s = p.mid
  obj : (b.stack r).widen.part s = p.obj
  hi : p.hi = t.siteHi (π s) r * (X.part s).full
  lo : p.lo = t.siteLo (π s) r * (X.part s).full
  i : (X.total.swap t.Z ⊚ b.u r) ⊚ (b.mid r).widen.inc s = t.Z.id * X.inc s ⊚ p.i
  p : b.v r ⊚ (b.mid r).widen.inc s = (b.stack r).widen.inc s ⊚ p.p

private theorem Valid.arm_drop (h : b.Valid t X π)
    (s : Λ) (hs : ¬ keep r s) : ∃ p, Arm b t X π r s p := by
  refine ⟨⟨_, 0, 0, Ob.zero 0 (t.Z * X.part s), Ob.id 0⟩,
    ⟨?_, rfl, Stack.widen_part_of_not _ hs, Stack.widen_part_of_not _ hs,
      ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, by simp [Mono], epi_id _⟩
  · simp [h.drop_hi r s hs, Slice.hi]
  · simp [h.drop_lo r s hs, Slice.lo, Slice.pull]
  · rw [Stack.widen_inc_of_not _ hs]
    simp
  · rw [Stack.widen_inc_of_not _ hs, Stack.widen_inc_of_not _ hs]
    simp [(h.v r).tgt]

private theorem Valid.arm_kept [C.Ab] [C.Biexact] (h : b.Valid t X π)
    (s : {s // keep r s}) : ∃ p, Arm b t X π r s p := by
  obtain ⟨q, H⟩ := h.kept r s
  have hi : t.siteHi (π s) r ≤ t.Z.full := by
    rw [← H.hi, ← H.host]; exact H.valid.hi_le
  have lo : t.siteLo (π s) r ≤ t.Z.full := by
    rw [← H.lo, ← H.host]; exact H.valid.lo_le
  let p := (X.part s).whole * q
  have hp : p.Valid := (valid_whole _).mul H.valid
  let f := (X.part s).swap t.Z
  have hf : f :ₒ p.host ⟶ t.Z * X.part s := by
    change f :ₒ X.part s * q.host ⟶ _
    rw [H.host]; exact swap_on ..
  refine ⟨⟨_, p.mid, p.obj, f ⊚ p.i, p.p⟩,
    ⟨⟨hf.comp hp.i, hp.p,
      (mono_swap ..).comp hp.mono (hp.i.tgt.trans hf.src.symm),
      hp.epi⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Stack.widen_part]; exact H.mid
  · rw [Stack.widen_part]; exact H.obj
  · change (_ ⊚ p.i).im = _
    rw [im_comp]
    change f.map ((X.part s).whole * q).hi = _
    rw [Slice.hi_mul, hi_whole, H.hi]
    exact map_swap_mul le_rfl hi
  · change (_ ⊚ p.i).map _ = _
    rw [map_comp]
    change f.map ((X.part s).whole * q).lo = _
    rw [H.valid.lo_whole_mul, H.lo]
    exact map_swap_mul le_rfl lo
  · rw [Stack.widen_inc, comp_assoc, H.u]
    have qt : q.i :ₒ q.mid ⟶ t.Z := by rw [← H.host]; exact H.valid.i
    have e : X.inc s * q.i = X.inc s * t.Z.id ⊚ p.i := by
      change _ = X.inc s * t.Z.id ⊚ (X.part s).id * q.i
      rwₒ [← comp_mul_comp, comp_id, id_comp]
    rw [e, ← comp_assoc, swap_nat_on (X.inc_on s) (show t.Z.id :ₒ t.Z ⟶ t.Z by wt),
        comp_assoc]
  · rw [Stack.widen_inc, Stack.widen_inc]
    exact H.v

public theorem Valid.display [C.Ab] [C.Biexact] (h : b.Valid t X π) :
    (b.display t X π).Valid where
  test := h.test
  shows_at r := by
    have arm (s) : ∃ p, Arm b t X π r s p := by
      by_cases hs : keep r s
      · exact h.arm_kept ⟨s,hs⟩
      · exact h.arm_drop s hs
    choose p hp using arm
    refine h.test.shows_of_bundle (F := p) ?_ (fun s => (hp s).hi) (fun s => (hp s).lo)
    have he : (b.display t X π).slice r =
        Slice.bundleWith p (X.tensorLeft t.Z) (b.stack r).widen (b.mid r).widen := by
      refine Slice.ext rfl rfl rfl ?_ ?_
      · refine (b.mid r).widen.inc_ext ((swap_on ..).comp (h.u r)) (Stack.diag_on ..)
          (fun i => ?_)
        dsimp only [Slice.bundleWith]
        rw [Stack.diag_inc]
        · exact (hp i).i
        · intro s
          rw [Stack.tensorLeft_part, (hp s).mid, (hp s).host]
          exact (hp s).valid.i
      · refine (b.mid r).widen.inc_ext (h.v r) (Stack.diag_on ..) (fun i => ?_)
        dsimp only [Slice.bundleWith]
        rw [Stack.diag_inc]
        · exact (hp i).p
        · intro s
          rw [(hp s).mid, (hp s).obj]
          exact (hp s).valid.p
    rw [he]
    exact Slice.bundleWith_spec (fun s => (hp s).valid)
      (fun s => (hp s).host) (fun s => (hp s).obj) (fun s => (hp s).mid)

/-- Record cuts in terms of the backdrop arrows. -/
public theorem Valid.gradeCut [C.Ab] [C.Biexact] (h : b.Valid t X π)
    (r) {U : C.Cut} (hU : U ≤ X.total.full) :
    (b.display t X π).gradeCut r U =
      (b.v r).map ((b.u r).comap
        (((Finset.univ.filter fun q => q < r).sup fun q => (b.u q).im)
          ⊔ U * t.Z.full)) := by
  have u := h.u
  have prev : t.prev X π r ⊔ t.Z.full * U = (X.total.swap t.Z).map
      (((Finset.univ.filter fun q => q < r).sup fun q => (b.u q).im)
        ⊔ U * t.Z.full) := by
    rw [map_sup, map_swap_mul hU le_rfl, map_finset_sup]
    congr 1
    refine Finset.sup_congr rfl fun q _ => ?_
    rw [← im_comp]
    exact (h.display.shows_at q).hi.symm
  change (b.v r).map ((X.total.swap t.Z ⊚ b.u r).comap
          (t.prev X π r ⊔ t.Z.full * U)) = _
  rw [prev, comap_comp (by wt), (mono_swap ..).comap_map]
  exact sup_le (Finset.sup_le fun q _ => by wt) (by wt)

end OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Backdrop
