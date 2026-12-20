module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Extend
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

public section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet Sheet.Arr

private theorem Coh.Clear.projection {W : Coh} {A : W.C.Ob} {X Y : W.G.Cut}
    (hx : W.Clear A X) (hy : W.Clear A Y) (h : Disjoint X Y)
    (hs : X ⊔ Y = (W.η.ob A).full) :
    ∃ p : W.G.Arr, p.Proj (W.η.ob A) ∧ p.ker = Y ∧ p.im = X ∧ W.Integral A A p := by
  have j : Disjoint (W.sat A X) (W.sat A Y) := by
    rw [disjoint_iff, ← hx.sat_inf hy.toReg, h.eq_bot, hx.bundle.sat_bot]
  have b : W.sat A X ⊔ W.sat A Y = A.full := by
    rw [← hx.sat_sup hy, hs, W.sat_full]
  let f := A.project (W.sat A X) (W.sat A Y)
  have hf : f.ProjOn A (W.sat A X) := Ob.projOn_project j b
  refine ⟨W.η.arr f, ⟨?_,?_⟩, ?_, ?_, W.integral_eta hx.bundle hx.bundle hf.toOn⟩
  · wt
  · rwₒ [← W.η.arr_compT, hf.idem]
  · rw [← W.η.cut_kerT, show f.ker = _ from Ob.ker_project j b, hy.eta_sat]
  · rw [← W.η.cut_imT, hf.im, hx.eta_sat]

namespace ST.Coset
open PhaseRF

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup} (F : PhaseRF W P G)

structure Blind (w : ℝ) (m : Set (Z G)) (x : W.G.Cut) : Prop where
  clear : W.Clear (F.fam.T w) x
  le (B : Box) : x ≤ F.ker w (B.profile.piece m)
  eq : ∃ B : Box, F.ker w (B.profile.piece m) = x

/-- The tomography condition: complementary masks give complementary,
neutral generic cuts. -/
@[expose] def Tomography (m : Set (Z G)) (w : ℝ) : Prop :=
  ∃ x y, Blind F w m x ∧ Blind F w mᶜ y ∧ Disjoint x y ∧
    x ⊔ y = (W.η.ob (F.fam.T w)).full

@[expose] def Integral (m : Set (Z G)) : Prop :=
  ∃ f, F.fam.IsHom F.fam f ∧ ∀ B w, W.η.arr (f (.slot B w)) = F.proj B w m

variable {F} [KernelTheory] (h : F.Valid) {m : Set (Z G)}
include h

private theorem Blind.rad {u v : ℝ} {x y : W.G.Cut}
    (hx : Blind F u m x) (hy : Blind F v m y) {q} (hq : q ∈ P) (hu : u ≤ v) :
    (W.η.arr (F.fam.tape.rad q u v)).map x ≤ y := by
  obtain ⟨B, hb⟩ := hy.eq
  refine (map_mono _ (hx.le B)).trans ?_
  rw [← hb, ← h.k.comap_ker_rad hq hu, map_comap]
  exact inf_le_right

private theorem Blind.eval {w} {x} (hx : Blind F w m x) (hm : MeasurableSet m) (B : Box) :
    (W.η.arr (F.fam.eval B w)).map x ≤ (F.proj B w m).ker := by
  refine (map_mono _ (hx.le B)).trans ?_
  rw [h.k.ker_of_le_box B.profile.piece_le, h.k.slotKer_proj B w hm, map_comap]
  exact inf_le_right

omit h [KernelTheory] [W.Here] in
private theorem Tomography.projection {w} (hw : Tomography F m w) :
    ∃ p : W.G.Arr, p.Proj (W.η.ob (F.fam.T w)) ∧ W.Integral (F.fam.T w) (F.fam.T w) p ∧
      Blind F w m p.ker ∧ Blind F w mᶜ p.im := by
  obtain ⟨x,y,hx,hy,d,s⟩ := hw
  rw [sup_comm] at s
  obtain ⟨p,v,rfl,rfl,i⟩ := hy.clear.projection hx.clear d.symm s
  exact ⟨p,v,i,hx,hy⟩

/-- Given the tomography condition at every width, the projectors arise from an
integral RF endomorphism. -/
theorem integral_of_tomography (full : F.fam.IsRF P) (hm : MeasurableSet m)
    (tm : ∀ w, Tomography F m w) : Integral F m := by
  choose p hp hi hx hy using fun w ↦ (tm w).projection
  let f : SlotV → W.G.Arr
    | .tape w => p w
    | .slot B w => F.proj B w m
  suffices a : (W.η.table F.fam).IsHom (W.η.table F.fam) f by
    have i := full.integral full.toSharpRF a hi
    exact ⟨_, a.integral_lift full.valid full.valid i, fun _ _ ↦ (i _).eta_lift⟩
  apply Table.isHom_rf
  · refine Table.isHom_radial (fun w ↦ (hp w).toOn) ?_
    intro q u v
    symm
    have on : W.η.arr (F.fam.tape.rad q u v) :ₒ
        W.η.ob (F.fam.T u) ⟶ W.η.ob (F.fam.T v) :=
      W.η.arr_on (full.valid.tape.rad q u v)
    refine ((hp u).intertwine_iff (hp v) on).mpr ?_
    by_cases hv : q ∈ P ∧ u ≤ v
    · exact ⟨(hy u).rad h (hy v) hv.1 hv.2, (hx u).rad h (hx v) hv.1 hv.2⟩
    · rw [full.tape_laws.rad_zero hv, W.η.arr_zeroT]
      simp
  · intro B
    exact Table.isHom_radial (fun _ ↦ F.proj_on ..) (fun q u v ↦ h.proj_rad B q u v hm)
  · intro B w
    have a : (F.proj B w m).Proj (W.η.ob (F.fam.S B w)) :=
      ⟨F.proj_on .., by rw [← h.proj_inter _ _ hm hm, Set.inter_self]⟩
    symm
    apply ((hp w).intertwine_iff a (W.η.arr_on (full.valid.eval B w))).mpr
    refine ⟨?_, (hx w).eval h hm B⟩
    have e : F.proj B w mᶜ = (F.proj B w m).rest := by
      rw [h.proj_compl _ _ hm, Arr.rest, a.src]
    rw [← a.ker_rest, ← e]
    exact (hy w).eval h hm.compl B
  · exact fun B A w ↦ h.proj_res B A w hm

theorem tomography_nonpos {w} (hw : w ≤ 0) : Tomography F m w := by
  have r := h.rf
  have he : (W.η.ob (F.fam.T w)).full = ⊥ := by
    rw [← W.η.cut_fullT, show (F.fam.T w).full = ⊥ from r.tape.obj_full_nonpos hw]
    simp
  have b n : Blind F w n ⊥ := by
    refine ⟨(r.neutral_T w).clear_bot, fun _ ↦ bot_le, default, ?_⟩
    exact eq_bot_iff.mpr ((h.k.host_ker ..).le.trans he.le)
  exact ⟨⊥, ⊥, b _, b _, disjoint_bot_left, by rw [he, sup_idem]⟩

end ST.Coset
end OAI.NumberTheory.BSD.RADCOM
