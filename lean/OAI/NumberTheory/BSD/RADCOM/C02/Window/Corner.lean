module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Defs
public import OAI.NumberTheory.HeckeWeil.G.DupWeb
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Base
import OAI.NumberTheory.HeckeWeil.G.Stack

/-!
# Corner strengthening by duplication

In an idempotent web satisfying weak window identities, each
point supported on one slot comes from base register. Proof via
tiling the point, using window identities to test mobility and
then idempotence.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02.Cell

open OAI.NumberTheory.HeckeWeil.G SlotsLA

variable {Pt : Slots → Type*} {c : Cell Pt} [∀ I, Lattice (Pt I)]
  {V : Type*} [AddCommGroup V] [Module ℚ V]

private lemma supported (I : Slots) (i : I) (B : Submodule ℚ (I → V))
    (h : B ≤ rect I (I.only i ⊤ ⊥)) :
    ∃ M : Submodule ℚ V, B = rect I (I.only i M ⊥) := by
  let M : Submodule ℚ V := B.map (LinearMap.proj i)
  refine ⟨M, ?_⟩
  have outside (x : I → V) (hx : x ∈ B) (j : I) (hne : j ≠ i) : x j = 0 := by
    simpa [Slots.only, hne] using mem_rect.mp (h hx) j
  ext x
  rw [mem_rect]
  constructor
  · intro hx j
    unfold Slots.only
    split
    · subst j; exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    · exact (Submodule.mem_bot ..).mpr (outside x hx j ‹_›)
  intro hx
  obtain ⟨y, hy, eq⟩ := Submodule.mem_map.mp
    (show x i ∈ M from by simpa [Slots.only] using hx i)
  have : y = x := by
    funext j
    by_cases e : j = i
    · subst j; exact eq
    · rw [outside y hy j e]
      symm
      simpa [Slots.only, e] using hx j
  exact this ▸ hy

private lemma tile {lo hi : ∀ I, Pt I} (d : c.Cover lo hi V)
    (I : Slots) (i : I) {x : Pt I} {M : Submodule ℚ V}
    (hx : d.rel x (rect I (I.only i M ⊥))) :
    ∃ y : Pt I, d.rel y (rect I (fun _ => M)) := by
  classical
  have each (j : I) : ∃ y, d.rel y (rect I (I.only j M ⊥)) := by
    let e := Equiv.swap i j
    have t := d.perm I I e hx
    have eq : (fun k => I.only i M ⊥ (e.symm k)) = I.only j M ⊥ := by
      funext k
      simp only [Slots.only, Equiv.symm_apply_eq, show e i = j from Equiv.swap_apply_left ..]
    rw [rect_relabel I I, eq] at t
    exact ⟨_, t⟩
  let pat (s : Finset I) (k : I) := if k ∈ s then M else ⊥
  have many (s) : ∃ y, d.rel y (rect I (pat s)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨lo I, by simpa [pat, rect_bot] using d.bot I⟩
    | @insert j s fresh ih =>
      obtain ⟨y, hy⟩ := each j
      obtain ⟨z, hz⟩ := ih
      have e : pat (insert j s) = fun k => I.only j M ⊥ k ⊔ pat s k := by
        funext k
        by_cases ek : k = j <;> simp [Slots.only, pat, ek, fresh]
      rw [e, rect_sup]
      exact ⟨_, d.sup hy hz⟩
  simpa [pat] using many Finset.univ

private theorem Win.flooring {X : Type*} {pack : ∀ I : Slots, (I → X) → Pt I}
    {lo hi : X} (h : c.Win (basedEnd pack lo) (basedEnd pack hi))
    (hb : c.Based pack)
    (I : Slots) (i : I) (x : Pt I)
    (hl : basedEnd pack lo I ≤ x) (hu : x ≤ pack I (I.only i hi lo)) :
    ∃ y : Pt I, basedEnd pack lo I ≤ y ∧ y ≤ basedEnd pack hi I ∧
      x = y ⊓ pack I (I.only i hi lo) ∧
      c.perm (I.prod I) (I.prod I) (Equiv.prodComm ..) (c.stack I I (fun _ => y))
        = c.stack I I (fun _ => y) := by
  obtain ⟨V, add, mod, ⟨d⟩⟩ := h
  have ax : d.rel (pack I (I.only i hi lo)) (rect I (I.only i ⊤ ⊥)) := by
    refine d.rel_pack hb I fun j => ?_
    unfold Slots.only
    split
    · exact d.ceiling
    · exact d.bottom
  obtain ⟨B, hx⟩ := d.total x hl (hu.trans (d.bounds ax).2)
  have hx' := d.inf hx ax
  obtain ⟨M, e⟩ := supported I i (B ⊓ rect I (I.only i ⊤ ⊥)) inf_le_right
  rw [inf_eq_left.mpr hu, e] at hx'
  obtain ⟨y, hy⟩ := tile d I i hx'
  refine ⟨y, (d.bounds hy).1, (d.bounds hy).2, ?_, ?_⟩
  · refine d.uniq hx' ?_
    have : I.only i M ⊥ = fun j => M ⊓ I.only i ⊤ ⊥ j := by
      funext j; unfold Slots.only; split <;> simp
    rw [this, rect_inf I (fun _ => M)]
    exact d.inf hy ax
  · have t := d.stack I I (fun _ => hy)
    rw [striped_rect] at t
    have t' := d.perm _ (I.prod I) (Equiv.prodComm ..) t
    rw [rect_relabel (I.prod I) (I.prod I)] at t'
    exact d.uniq t' t

end OAI.NumberTheory.BSD.RADCOM.C02.Cell

namespace OAI.NumberTheory.HeckeWeil.G.Web

open AR Dup OAI.NumberTheory.BSD.RADCOM.C02

variable {F : Frame} [Copies F] {A : F}
  {W : Web F} [Lat W] [Blocks W] [Idempotent W]

private theorem pure_of_tiled (I : Slots) (y : W (F.copy I ▣ A))
    (htile :
      (W.cell A).perm (I.prod I) (I.prod I) (Equiv.prodComm ..)
        ((W.cell A).stack I I (fun _ => y)) = (W.cell A).stack I I (fun _ => y)) :
    ∃ p : W A, y = stack I (fun _ => p) := by
  let T := F.copy I
  let z : W (A ▣ T) := F.swap T A ▷ᵍ y
  suffices Mobile z by
    obtain ⟨p, hp⟩ := Idempotent.pure z this
    refine ⟨p, ?_⟩
    apply (W.act_isometry (F.swap T A)).injective
    rw [Blocks.stack_const, act_swap]
    exact hp
  rw [mobile_iff, Pad.run_left, Pad.run_right]
  let g := F.assoc A T T
  let k :=
    g⁻¹ᵍ ≫ᵍ F.swap (A ▣ T) T ≫ᵍ F.id T ⊠ᵍ F.swap A T ≫ᵍ F.rowsFuse A I I
  apply (W.act_isometry k).injective
  let flip := F.rowsPerm A (I.prod I) (I.prod I) (Equiv.prodComm ..)
  have square : F.id A ⊠ᵍ F.swap T T ≫ᵍ k = k ≫ᵍ flip := by
    refine F.faithful fun ω x => ?_
    obtain ⟨⟨a,u⟩,rfl⟩ := F.pack.surjective x
    obtain ⟨⟨i,j⟩,rfl⟩ := F.pack.surjective u
    obtain ⟨i,rfl⟩ := (F.write I ω).surjective i
    obtain ⟨j,rfl⟩ := (F.write I ω).surjective j
    simp only [flip, k, g, T, Frame.rowsFuse, Frame.rowsPerm, Frame.eval_seq,
      Frame.eval_par, Frame.eval_swap, Frame.eval_inv_assoc, Frame.eval_id, Copies.eval_fuse]
    rw [F.eval_perm (I.prod I) (I.prod I) (Equiv.prodComm I I) ω (j,i)]; rfl
  have formed : k ▷ᵍ g ▷ᵍ (z ⊗ᵍ 0) = (W.cell A).stack I I (fun _ => y) := by
    change _ = F.rowsFuse A I I ▷ᵍ stack I (fun _ => y)
    rw [Blocks.stack_const]
    simp only [k, act_seq, inv_act, act_swap, act_par, act_id, z]
    rw [← Frame.inv_swap (F := F) (A := T), inv_act]
  rw [← act_seq _ (F.id A ⊠ᵍ F.swap T T), square, act_seq _ k flip, formed]
  exact htile.symm

public theorem Windows.corner (h : W.Windows) : W.Corner := by
  intro A a b hab I i x hl hu
  rw [← stack_anchor I (A := A) a] at hl
  obtain ⟨y, yl, yu, eq, tiling⟩ :=
    Cell.Win.flooring (pack := W.pack A)
      (h (anchor a) (anchor b) (anchor_mono hab)) (W.baseData.based A)
      I i x hl hu
  obtain ⟨p, rfl⟩ := pure_of_tiled I y tiling
  have ap : anchor a ≤ p := (stack_le_iff ..).mp yl i
  have pb : p ≤ anchor b := (stack_le_iff ..).mp yu i
  refine ⟨p, ap, pb, ?_⟩
  change x = _ ⊓ stack I _ at eq
  rw [eq, ← Blocks.stack_inf]
  congr 1
  funext j
  unfold Slots.only
  split
  · exact inf_eq_left.mpr pb
  · exact inf_eq_right.mpr ap

end OAI.NumberTheory.HeckeWeil.G.Web
