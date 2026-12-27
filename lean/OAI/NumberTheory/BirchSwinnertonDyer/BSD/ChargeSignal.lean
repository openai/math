module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Broadcast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Dial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Region.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Bandpass.Beam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient

/-!
# Constructing a Mask with broadcast signal
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

/-! ### Local pole on a modified lattice -/

variable {A : Arith} {X : A.C}

variable {ι : Type*} [Fintype ι] (R : Region A ι)
open Filter Topology
open scoped SimpleScore

private theorem band_quot (d : Depth A) (L : Subobject X) :
    d.bandFee L.quot = deg X - subdeg (d.down X ⊔ L) := by
  rw [Depth.bandFee_eq, deg_quot, ← d.push_down_of_epi L.proj, subdeg_push, L.kernel_proj]
  linarith only [subdeg_modular (d.down X) L]

private theorem index_modify [Bundle X]
    {f : ι → SimpleScore (Cut X)}
    (hf : ∀ i, (f i).Rational) (hn : ∀ i, f i ≤ 0) (i : ι) :
    (R.shift i).zone.index (R.modify f) = - (R.weight i * (f i).trace) := by
  have := (liftCut_eq_top _).mp (R.liftCut_modify f)
  refine (tendsto_nhds_unique ((R.shift i 1).tends_zone _) (tendsto_const_nhds.congr' ?_))
  obtain ⟨d,hc,hp⟩ := R.local_modify f i
  obtain ⟨r,hr⟩ := (f i).exhaustive
  have han (n : ℕ) : n • R.shift i 1 = R.shift i (n:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ih, Nat.cast_succ, (R.shift i).map_add (by positivity) zero_le_one]
  filter_upwards [eventually_ge_atTop ⌈-r⌉₊] with n h
  have eq : (R.shift i (n:ℝ)).down X ⊔ R.modify f = (R.shift i).patch (f i) := by
    apply le_antisymm (sup_le ?_ (R.modify_le_patch ..))
    · exact ((hc n).symm.onSub_sup _).ge.trans (sup_le_sup (Depth.onSub_le_down ..) hp)
    · rw [← neg_neg (n:ℝ)]
      refine (R.shift i).down_le_patch ?_
      exact (SimpleScore.const_mono (neg_le.mp ((Nat.ceil_le.mp h)))).trans
        ((SimpleScore.const_le_iff ..).mpr hr)
  rw [band_quot, han, eq, (R.shift i).subdeg_patch (hf i) (hn i)]
  abel

open Subobject in
private theorem pole_index {S T : Subobject X}
    (hs : liftCut S = ⊤) (ht : liftCut T = ⊤) (h : S ≤ T)
    (e : X ⟶ X) (he : S.push e ≤ T) (m : Meter A) :
    ((RIso.lattice T ht).symm.conj (RHom.map e)).pole m ≤ m.index S - m.index T := by
  let g := (RIso.lattice T ht).symm.conj (RHom.map e)
  have d : imageSubobject (ofLE S T h) ≤ g.dom := by
    apply g.image_le_dom (q := T.factorThru (S.arrow ≫ e) (image_le_iff.mp he))
    change _ = RHom.map _ ≫ᵣ RHom.map T.arrow ≫ᵣ RHom.map e ≫ᵣ (RIso.lattice T ht).inv
    rw [← RHom.assoc, ← RHom.map_comp, ofLE_arrow, ← RHom.assoc, ← RHom.map_comp]
    conv => rhs; rw [← T.factorThru_arrow _ (image_le_iff.mp he), RHom.map_comp, RHom.assoc,
      ← RIso.lattice_hom T ht, RIso.hom_inv, RHom.comp_one]
  change m.index g.dom ≤ _
  rw [le_sub_iff_add_le, ← m.index_push_arrow ht g.lift_dom]
  exact m.index_anti hs (by
    have := push_mono T.arrow d
    rwa [← image_comp, ofLE_arrow, image_arrow] at this)

private theorem pole_modify [Bundle X]
    {f : ι → SimpleScore (Cut X)}
    (hf : ∀ i, (f i).Rational) (hn : ∀ i, f i ≤ 0) (i : ι) (e : X ≅ X) :
    ((RIso.lattice _ (R.liftCut_modify f)).symm.conj (RHom.map e.hom)).pole (R.shift i).zone ≤
      R.weight i * (e ▶ₐ f i).d₁ (f i) := by
  let g (j : ι) := f j ⊓ (e.symm ▶ₐ f j)
  have hg j : (g j).Rational := (hf j).inf ((hf j).slideIso _)
  have h0 j : g j ≤ 0 := le_trans inf_le_left (hn _)
  apply (pole_index (R.liftCut_modify g) _ (R.modify_mono hg hf fun _ => inf_le_left)
    e.hom (R.push_modify_le hg hf _ (by
      intro j s
      exact ((SimpleScore.slideIso_mono e (show g j ≤ _ from inf_le_right)).trans_eq
        (SimpleScore.slideIso_slideIso_symm ..)) s)) _).trans
  rw [index_modify R hg h0, index_modify R hf hn, neg_sub_neg, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (R.shift i).weight_pos.le
  rw [← SimpleScore.d₁_slideIso e.symm, SimpleScore.slideIso_symm_slideIso,
    SimpleScore.d₁_trace]
  exact sub_le_sub (SimpleScore.trace_mono le_sup_left) le_rfl

end BSD.P2.H

namespace BSD.FullSha

open P2 P2.H Obs Bandpass Geo Filter Topology
open scoped SimpleScore

/-- Archimedean signal for the dial. -/
public theorem Dial.signal (k : Knob) :
    ∀ᶠ s in k.life, ∀ (A : Arith) [Shifts A] [TensorSlope A] (D : BitDeck A)
      (Z : A.C) [Neutral Z] (_hm : mass Z = 1)
      (d : Dial s) (K : Level) (game : BinGame s K d.Y) (bins : IPlace K → d.Bin)
      (_hb : game.bin = fun v => (bins v).read) (α : Type) [BitSpace α],
      ∃ m : Mask (D.mark Z α) (D.obj (d.Y × ZMod s.r)) α game,
        Broadcast D Z d.tick m.W ∧ m.gate = D.shift Z (ZMod s.r) := by
  filter_upwards [calibration k] with s hs
  obtain ⟨η,c,hη⟩ := (hs.and (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < s.P ^ (-((k.u : ℝ)^3)) by positivity)))).exists
  intro A _ _ D Z _ hm d K game bins hb α _
  let := Fintype.ofFinite (IPlace K)
  let T := channel D (Region.arch A K) bins (Region.sum_weight_arch A K) c
  have b : Broadcast D Z d.tick T.send :=
    broadcast D Z hm _ _ _ _
  refine ⟨⟨D.shift Z (ZMod s.r), D.shift_zero .., fun _ _ => D.shift_add ..,
    T.send, b.rational, b.nonneg, b.cap, T.lattice _, ⟨?_, T.R.liftCut_modify _, ?_, ?_⟩⟩, b, rfl⟩
  · rw [buffer, ← Region.sum_arch A K]
    apply T.depth_le_lattice
    change 2 * strength s * s.L ≤ _
    linarith only [mul_pos s.L_pos (wpos s)]
  · exact (T.tune (show mass (D.mark Z α) = 1 by simp [hm])).trans
      (mul_le_mul_of_nonneg_left hη.le T.wpos.le)
  · intro j v f h
    let e := D.shift Z (ZMod s.r) f
    apply (pole_modify T.R T.localInk_rat (T.localInk_nonpos _) v e).trans
    have m : T.R.weight v = _ := Region.weight_arch A K v
    rw [SimpleScore.d₁_comm, T.localInk_disp, ← m, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (T.R.shift v).weight_pos.le
    apply mul_le_mul_of_nonneg_left _ (wpos s).le
    apply quiet D Z hm (bins v) c f j
    simpa [BinGame.Quiet, hb] using h

end BSD.FullSha

end OAI.NumberTheory.BirchSwinnertonDyer
