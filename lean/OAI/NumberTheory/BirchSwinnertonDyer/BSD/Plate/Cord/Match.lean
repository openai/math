module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Notes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest

/-!
# Matching regulator columns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open ExtQ
open scoped TensorProduct ComplexConjugate

variable {V : Cord meshQ}

/-- The columns represent this extension class, by restriction to the
relevant Hodge and Galois arrows; also imposing reality at infinity. -/
def Matches (e : (unit meshQ).Ext V) (y : V.Letter) : Prop :=
  V.real.baseChange ℂ y.arch = changeV conj y.arch ∧
  ∃ r, Ext.mk _ _ r = e ∧
    V.fly (.loop (v := ()) .F) y.arch - y.arch = Edge.note r (.loop (v := ()) .F) ∧
    ∀ ℓ g, changeV (padArch ℓ) (y.z ℓ g) = Edge.note r (.gal ℓ g (joinsQ g))

variable {e e' : (unit meshQ).Ext V} {y y' : V.Letter}

theorem Matches.add (h : Matches e y) (h' : Matches e' y') :
    Matches (e + e') (y + y') := by
  obtain ⟨hr,r,rfl,ha,hg⟩ := h
  obtain ⟨hr',r',rfl,ha',hg'⟩ := h'
  refine ⟨by simp [hr,hr'], r+r', map_add .., ?_, fun ℓ g => ?_⟩
  · rw [Letter.arch_add, map_add, add_sub_add_comm, ha, ha']
    rfl
  · rw [Letter.z_add,Pi.add_apply,Pi.add_apply,map_add,hg,hg']
    rfl

theorem Matches.smul (h : Matches e y) (q : ℚ) :
    Matches (q • e) (q • y) := by
  obtain ⟨hr,r,rfl,ha,hg⟩ := h
  refine ⟨by simp [map_rat_smul,hr], q • r, map_smul .., ?_, fun ℓ g => ?_⟩
  · rw [Letter.arch_smul,map_rat_smul,← smul_sub,ha,map_smul]; rfl
  · rw [Letter.z_smul,Pi.smul_apply,Pi.smul_apply,map_rat_smul,hg,map_smul]; rfl

theorem matches_zero (hv : V.Negative) (c : V.Letter) :
    Matches 0 c ↔ ∃ w, V.real w = w ∧ Letter.loop V w = c := by
  constructor
  · rintro ⟨hr,r,h,ha,hg⟩
    obtain ⟨w,hw⟩ := (Ext.mk_unit_zero _).mp h
    have he : emb ℂ (w ()) = c.arch := by
      rw [← sub_eq_zero]; apply hv.fly_F
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub,ha,hw]
    refine ⟨w (), ?_, Letter.ext he ?_⟩
    · apply emb_injective ℂ
      rw [← baseChange_emb, he, hr, ← he, changeV_emb]
    · funext ℓ g
      apply changeV_injective (padArch ℓ)
      rw [Letter.z_loop,hg,map_sub,← changeL_emb,
        ← (hv.flight ℓ g).gal,changeV_emb,← hw]; rfl
  · rintro ⟨w,hr,rfl⟩
    refine ⟨?_, Edge.ofNotes (fun {_ _} e => V.fly e (emb ℂ w) - emb ℂ w), ?_, ?_, ?_⟩
    · rw [Letter.arch_loop, baseChange_emb, hr, changeV_emb]
    · rw [Ext.mk_unit_zero,Edge.note_ofNotes]
      exact ⟨fun _ => w, fun _ => rfl⟩
    · rw [Edge.note_ofNotes]; rfl
    · intro ℓ g
      rw [Edge.note_ofNotes,Letter.z_loop,map_sub,
        ← changeL_emb,← (hv.flight ℓ g).gal,changeV_emb]; rfl

theorem Matches.fiber (hv : V.Negative) (h : Matches e y) (c) :
    Matches e c ↔ ∃ w, V.real w = w ∧ y + Letter.loop V w = c := by
  constructor
  · intro hc
    have hz := hc.add (h.smul (-1))
    rw [neg_one_smul, neg_one_smul, add_neg_cancel, matches_zero hv] at hz
    obtain ⟨w,hr,hw⟩ := hz
    exact ⟨w,hr,by rw [hw]; abel⟩
  · rintro ⟨w,hr,rfl⟩
    simpa using h.add ((matches_zero hv _).mpr ⟨w,hr,rfl⟩)

namespace Chip
variable (C : V.Chip)

theorem fly_fil : C.U.fly (.loop (v := ()) .F) C.fil = C.fil := by
  refine C.seq.F_ext C.neg C.honest ?_ C.arch (C.seq.right.aug_fly ..)
  rw [C.honest.mh.loop_apply]
  exact C.honest.good.op_f _ _ _ C.arch

theorem certified : Matches C.cls C.col := by
  let lift : ℂ ⊗[ℚ] C.U.space := emb ℂ C.lift
  have hy (e : meshQ.E () ()) :
      ∃ v, C.i.baseChange ℂ v = C.U.fly e lift - lift :=
    (C.seq.bc_ex ℂ () _).mp (by erw [map_sub,C.seq.right.aug_fly,sub_self])
  choose v hv using hy
  let n : V.Notes := fun {_ _} e => v e
  refine ⟨C.real_arch, Edge.ofNotes n, ?_, ?_, ?_⟩
  · symm; rw [cls, C.seq.cls_iff_unit, Edge.note_ofNotes]
    exact ⟨fun _ => C.lift, fun _ => C.p_lift, fun e => (hv e).symm⟩
  · apply C.seq.bc_inj ℂ ()
    rw [map_sub,C.seq.left.comm,Edge.note_ofNotes,hv,
      eq_comm, sub_eq_sub_iff_sub_eq_sub, ← map_sub]
    exact C.fly_fil
  · intro ℓ g
    apply C.seq.bc_inj ℂ ()
    rw [← changeV_baseChange, ← C.gal, map_sub, ← changeL_emb,
      ← (C.honest.flight ℓ g).gal, changeV_emb,Edge.note_ofNotes,hv]
    rfl

theorem nudge (c) (hc : Matches C.cls c) :
    ∃ z, C.p z = 1 ∧ C.U.real z = z ∧
      emb ℂ z - C.i.baseChange ℂ c.arch ∈ C.U.hodge.F 0 ∧
      ∀ ℓ g, C.U.gal ℓ g (emb _ z) - emb _ z = C.i.baseChange _ (c.z ℓ g) := by
  obtain ⟨w,hr,rfl⟩ := (Matches.fiber C.neg C.certified c).mp hc
  refine ⟨C.lift + C.i w, ?_, ?_, ?_, ?_⟩
  · erw [map_add, C.p_lift, C.seq.zero (), add_zero]
  · rw [map_add, C.real_lift, ← C.seq.left.real C.neg.toHonest C.honest, hr]
  · rw [map_add, Letter.arch_add, Letter.arch_loop, map_add, baseChange_emb,
      add_sub_add_right_eq_sub]
    exact C.arch
  · intro ℓ g
    simp only [Letter.z_add, Pi.add_apply, Letter.z_loop, map_add]
    rw [add_sub_add_comm, C.gal, map_sub, C.seq.left.gal C.neg.toHonest C.honest, baseChange_emb]

theorem adjust (c) (hc : Matches C.cls c) :
    ∃ D : V.Chip, D.cls = C.cls ∧ D.col = c := by
  obtain ⟨z,p,r,a,g⟩ := C.nudge c hc
  exact ⟨{ C with lift := z, p_lift := p, real_lift := r, col := c,
                  arch := a, gal := g }, rfl, rfl⟩

end Chip

theorem SeqQ.matches_iff {U : Cord meshQ} {i} {p : U.space →ₗ[ℚ] ℚ}
    (h : V.SeqQ U (unit meshQ) i p)
    (hv : V.Negative) (hu : U.Honest) (c) :
    Matches h.cls c ↔
    ∃ z, p z = 1 ∧ U.real z = z ∧
      emb ℂ z - i.baseChange ℂ c.arch ∈ U.hodge.F 0 ∧
      ∀ ℓ g, U.gal ℓ g (emb _ z) - emb _ z = i.baseChange _ (c.z ℓ g) := by
  constructor
  · obtain ⟨v,hp,hr⟩ := h.exists_real_lift hu
    obtain ⟨d,ha,hg⟩ := h.chip_col hu v hp
    exact Chip.nudge ⟨U,i,p,h,hv,hu,v,hp,hr,d,ha,hg⟩ c
  · rintro ⟨z,hp,hr,ha,hg⟩
    exact Chip.certified ⟨U,i,p,h,hv,hu,z,hp,hr,c,ha,hg⟩

theorem matches_smul_iff (q : ℚ) (hq : q ≠ 0) :
    Matches (q • e) (q • y) ↔ Matches e y := by
  refine ⟨fun h => ?_, fun h => h.smul q⟩
  simpa [hq] using h.smul q⁻¹

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
