module
public import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Spec
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.J
import OAI.NumberTheory.HeckeWeil.AR.Angle
import OAI.NumberTheory.HeckeWeil.AR.Idempotent
import OAI.NumberTheory.HeckeWeil.G.Height
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap

/-!
# Reading specialization

For a local window lattice, item degree differences compute
intersection lengths against specializations. Taking that lattice
itself equal to a specialization in the stage, force its realization
to be the categorical specialization; then obtain pairwise
intersection lengths.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting
open OAI.NumberTheory.HeckeWeil AR G Sheet
variable {P : Type} {ν : P → ℝ} {W : Coh} [W.Strict] {S : Stage ν}
    {shift : P → ℝ → W.C.Ob → W.C.Ob} {A : S.F} {B : W.C.Ob}
    (d : Item S shift A B)
    (p : P) (v : W.Place) (hs : shift p = v.shift) (hw : v.weight = ν p)
    {t : ℝ} (ht : 0 ≤ t)

include d hs ht in
lemma pairing (z : S.Y p A) (hz : InCap 0 t z) :
    ∃ U ≤ (v.win 0 t B).full,
      ∀ x : S.X A, IsInd x → S.h x ≠ ⊤ →
        W.charge (v.winSpec 0 t B (d.cut x) ⊓ U) =
          ν p * W.r B * charge (S.R p) x z := by
  obtain ⟨C, lo, hi, fee⟩ := d.form p t ht z hz
  rw [hs] at hi
  have b : v.Bound 0 t B C := ⟨ht, d.bundle, by simpa using lo, hi⟩
  refine ⟨_, v.latticeCut_le 0 t B C, fun x hx fx => ?_⟩
  have r := d.reg hx fx
  specialize fee x hx fx
  rwa [r.deg_lat b.lat, add_right_inj, (r.dom v).J_eq b, zero_mul, zero_add,
    mul_div_cancel₀ _ v.pos.ne'] at fee

include ht in
lemma cap {y : S.X A} (hy : IsInd y) :
    InCap 0 t (S.R p (dil t y)) := by
  apply (S.arith.ordered p).inCap
  simpa using hy.cap.dil ht

include hw ht in
lemma forced {y : S.X A} (hy : IsInd y) (fy : S.h y ≠ ⊤)
    {U} (u : U ≤ (v.win 0 t B).full)
    (hu : ∀ x : S.X A, IsInd x → S.h x ≠ ⊤ →
      W.charge (v.winSpec 0 t B (d.cut x) ⊓ U) =
        ν p * W.r B * charge (S.R p) x (S.R p (dil t y))) :
    v.winSpec 0 t B (d.cut y) = U := by
  have solar := S.arith.ordered (X := S.X A) p
  have len := hu _ isInd_one (by rw [S.h_anchor]; simp)
  rw [d.cut_one, v.winSpec_full ht d.bundle, inf_of_le_right u,
    solar.charge_anchor_left, one_mul] at len
  specialize hu y hy fy
  rw [solar.charge_len_of_square hy.1 hy.2.1 hy.2.2 ht (cap p ht hy), inf_idem] at hu
  have dom := (d.reg hy fy).dom v
  have tor := (v.tor_win ht B).strict
  have eq := tor.eq_of_eq u inf_le_right (hu.trans len.symm)
  refine Eq.trans ?_ eq
  symm
  apply tor.eq_of_eq (dom.winSpec_le ht) inf_le_left
  rw [hu, dom.charge_winSpec ht, hw, d.len_cut hy, solar.len, len_dil ht]
  ring

public theorem specTheory : SpecTheory where
  inter := by
    intro P ν W _ S shift A B d p v hs hw t ht x y hx hy fx fy
    obtain ⟨U, u, hu⟩ := pairing d p v hs ht _ (cap p ht hy)
    rw [← forced d p v hw ht hy fy u hu] at hu
    specialize hu x hx fx
    rw [Coh.Place.winSpec, Coh.Place.winSpec, sub_zero, ← v.shiftCut_inf] at hu
    rw [← hu]
    exact ((v.tor_red ht B).charge_shiftCut v t
      (inf_le_left.trans (((d.reg hx fx).dom v).spec_le ht))).symm
  eq := by
    intro P ν W _ S shift A B d p v hs hw t ht x y hx hy fx fy e
    obtain ⟨U, u, hu⟩ := pairing d p v hs ht _ (cap p ht hy)
    have yy := forced d p v hw ht hy fy u hu
    rw [← e] at hu
    have h := (forced d p v hw ht hx fx u hu).trans yy.symm
    rw [Coh.Place.winSpec, Coh.Place.winSpec, sub_zero] at h
    exact v.shiftCut_injective t h

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
