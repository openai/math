module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Concert
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Reciprocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Smooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.FlagPeriod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Negative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Trail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern.Shines
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeHodge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Basic

/-!
# Building the concert from a high track

For the period calculation: lift a high-log product to the slant
cone. Use a pair of forms, product form on the product, zero on the
source. This works by degree, and gives a filtered lift. The real
Deligne calculation (Echo) then gives shining.

Feed in the analytic theorem `Polar.high` using the single-tile
classes to supply the forms. This gives our pairing formula, so
one extension with both readouts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

section

open CategoryTheory Plate Sing Echo
open scoped Common.Analytic

variable {X Y : QP ℚ} {n : ℤ}

private lemma high_pull_zero (hd : ∀ x, ((X.scene here).cdim x : ℤ) < n)
    {a} (ha : Y.HighLog here n a) (f : Dia.of X ⟶ᵈ Dia.of Y) :
    f.eval music a = 0 := by
  refine (f.get_eval music a ()).trans ?_
  refine Word.All.run_zero (P := fun _ ↦ True) (.of_forall fun _ ↦ trivial) ?_
  rintro ⟨_,g⟩ -
  change X ⟶ Y at g
  have hz := (ha.pull g).high
  rw [Scene.dRF_bot _ hd, DG.Sub.mem_bot] at hz
  exact hz

private lemma high_lift (hd : ∀ x, ((X.scene here).cdim x : ℤ) < n)
    {a} (ha : Y.HighLog here n a) (f : Dia.of X ⟶ᵈ Dia.of Y) :
    ∃ b, ∃ hb : (f.cone.eval music).Cycle b,
      (f.toFiber music b).1 = a ∧ (f.toFiber music b).2 = 0 ∧
        (f.cone.map venue).globPer ((f.cone.eval music).cl b hb) ∈
          (f.cone.MH here).F n := by
  have hc : (f.eval music).Fiber.Cycle (a,0) := by
    rw [DG.Hom.Fiber.cycle_iff]
    exact ⟨ha.cycle, (high_pull_zero hd ha f).trans (map_zero _).symm⟩
  refine ⟨_, (f.fromFiber music).cycle hc, ?_, ?_, ?_⟩
  · exact congrArg Prod.fst (f.view.toFiber_fromFiber music _)
  · exact congrArg Prod.snd (f.view.toFiber_fromFiber music _)
  apply Dia.mh_mem_of_highLog
  rintro (_|_)
  · rw [Dia.Hom.get_fromFiber_inl]
    exact QP.HighLog.zero ..
  · rw [Dia.Hom.get_fromFiber_inr]
    exact ha

private lemma high_meter (hd : ∀ x, ((X.scene here).cdim x : ℤ) < n)
    {a} (ha : Y.HighLog here n a) (f : Dia.of X ⟶ᵈ Dia.of Y) :
    ∃ b, ∃ hb : (f.cone.eval music).Cycle b,
      (f.toFiber music b).1 = a ∧ (f.toFiber music b).2 = 0 ∧
        let z := meter f.cone ((f.cone.eval music).cl b hb)
        z ∈ (f.cone.MH here).F n ∧
        (f.ι.pt here).B ℂ z = (hall Y).period a.val := by
  obtain ⟨b,c,e,h,hF⟩ := high_lift hd ha f
  refine ⟨_,c,e,h,hF,?_⟩
  rw [← meter_natural, Dia.Hom.ev_cl, meter_of]
  have ei : f.ι.eval music b = a :=
    (f.view.toFiber_fst music _).symm.trans e
  subst ei
  exact ((hall Y).period_val ha.cycle).symm

open Polar Edge ProdCat

private lemma product_period {m : ℕ} {x y : X.B here ℚ} {α β}
    (hx : Shape X m x α) (hy : Shape X m y β) :
    (hall (X ×ᶜ X)).period (aPull (fst X X) α * aPull (snd X X) β) =
      bCup _ ℂ
        ((fst X X).B here ℂ (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom x))
        ((snd X X).B here ℂ (bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom y)) := by
  have h := (hx.pull (fst X X)).cup (hy.pull (snd X X))
  refine h.period.trans ?_
  rw [bCoeff_bCup, QP.Hom.B_bCoeff, QP.Hom.B_bCoeff]

private lemma lift_F (l : Lantern X) (z : l.C ℂ) (hz : z ∈ (l.slant.cone.MH here).F n) :
    ∃ u ∈ (l.slant.cone.realize (algebraMap ℚ Qbar)).F n, l.inflateC ℂ u = z := by
  obtain ⟨u,rfl⟩ := (l.slant.cone.inflate_bijective ℂ here).2 z
  exact ⟨u,(Dia.mem_realize_F ..).mpr hz,rfl⟩

variable {D t : ℕ} [NeZero D] {b : Book D t (X.scene here)} {l : Lantern X}
    {Ad : Submodule ℚ (X.scene here).Form}

private theorem radiant (h : Flash b l) (r q : Rime b Ad) {x y}
    (hx : Shape X (t+1) x r.α) (hy : Shape X (t+1) y q.α) :
    (X.scene here).Holds (pair r q) ∧
    (X.scene here).Deg (2*((t:ℤ)+1)-1) (pair r q) ∧
    l.Shines (2*(t+1) : ℕ) x y (-(X.scene here).period (pair r q)) := by
  have hd : ∀ x, ((X.scene here).cdim x : ℤ) < ((2*(t+1) : ℕ) : ℤ) := by
    intro x
    rw [b.cdim]
    omega
  have hp := (hx.pull (fst X X)).cup (hy.pull (snd X X))
  rw [← two_mul] at hp
  obtain ⟨a,ha,h1,h2,hF,hq⟩ := high_meter hd hp.high l.slant
  have h1' := congrArg Subtype.val h1
  obtain ⟨c,hc,dc,hc',he⟩ := h.echo r q
    hx.holds.good hx.holds.d (by simpa using hx.deg)
    hy.holds.good hy.holds.d (by simpa using hy.deg)
    a ha h1' h2
  obtain ⟨u,hu,eu⟩ := lift_F l _ hF
  rw [← hc']
  refine ⟨(hall X).holds_val hc,(hall X).dR_deg.mp dc,
    l.shines_of_product hu ?_ ?_⟩
  · rw [eu]
    exact hq.trans (product_period hx hy)
  · rw [eu, (hall X).period_val hc]
    exact he

end

open CategoryTheory Plate Common Spray Garden Sing ExtQ Edge Polar
open scoped Common.Analytic TensorProduct Real

namespace Octave

variable {E : EC ℚ} {D t : ℕ} [Tall D]

private lemma string_flag (t : ℕ) (y : E.cofShape → ℤ)
    (v : ℂ ⊗[ℚ] (E.qp.B here ℚ).slice 1) :
    BC.row (string t y) v =
      (E.space.scene here).orientation.classic (X := E.pt here) ℂ
        (bCup _ ℂ (inflateN _ ℂ 1 v).val
          ((E.space.scene here).period (E.flageta here y))) := by
  rw [string, row_beam, E.coordinates_send, EC.brace_comm,
    EC.period_flageta]
  exact (E.classic_port_fetch here _ _).symm

private lemma string_test {X : QP ℚ} {f : X ⟶ E.qp}
    (h : (X.scene here).Feeds (E.qp.scene here) t (0 : E.pt here) (f.pt here))
    (y : E.cofShape → ℤ) {γ} (hg : (X.scene here).Holds γ)
    (v : ℂ ⊗[ℚ] (E.qp.B here ℚ).slice 1)
    (e : (inflateN _ ℂ 1 v).val = h.pour ℂ (-(X.scene here).period γ)) :
    BC.row (string t y) v =
      -(X.scene here).integral (γ * aPull f (E.flageta here y)) := by
  rw [← neg_eq_iff_eq_neg, ← map_neg, string_flag, map_neg]
  have e' : (-(inflateN _ ℂ 1 v)).val = h.pour ℂ ((X.scene here).period γ) := by
    change -((inflateN _ ℂ 1 v).val) = _
    rw [e, map_neg, neg_neg]
  rw [e']
  exact Scene.Feeds.classic_pour_period (E := E.pt here) h
    (f.hol_pt here).smooth hg (E.holds_flageta here y) (E.deg_flageta here y) (E.van_flageta here y)

variable {ι : Type} [Fintype ι] [Nonempty ι]

private lemma pale {P : Tile D} (h : Sound t P) (ht : t = 0) : Apale P :=
  fun f hf ↦ (h.2 ht).sum_zero f fun p hp hd R Q hR e ↦ hf p hp hd R hR ⟨Q,e⟩

theorem recital (a : SwanD D E) (y : E.cofShape → ℤ)
    {P : ι → Tile D} {Q : Tile D} {Λ : ℂ → ℂ}
    (ht : Tracks (t+1) (fun i ↦ dot (P i)) (fun _ ↦ dot Q) (fun _ _ ↦ 1) (a.K0 y) Λ)
    (hp : ∀ i, Sound t (P i)) (hq : Sound t Q) :
    Nonempty (Concert a.pose t y P Q Λ) := by
  have hm : Matches (book _ t here) (a.K0 y)
      (aPull (a.pose.high t) (E.flageta here y)) := a.matchesHigh y t
  have hs (R : Tile D) (hR : R ≠ 0) : ∃ α ∈ Shape.ok (vine D t) (t+1),
      Fits (book D t here) α (dot R) := by
    obtain ⟨_,h,hf⟩ := (droplet t hR).fits
    exact ⟨_,⟨_,h⟩,hf⟩
  obtain ⟨r,q,hf,hg,eq⟩ := Polar.high (w := fun _ ↦ 1)
    Tall.tall (by simpa using ht) hs (fun i ↦ pale (hp i)) (pale hq) hm
  simp only [one_smul] at eq
  have hx : Shape _ (t+1) (∑ i, raw t (P i)) (∑ i, r i).α := by
    rw [Rime.α_sum]
    exact Shape.sum fun i _ ↦ raw_shape (hf i)
  have hb := raw_shape hg
  obtain ⟨hc,-,hz⟩ := radiant (lamp_flash D t) _ _ hx hb

  have h := a.pose.feedsHigh t here
  obtain ⟨T,hT,harch,hfin⟩ := reciprocity h (lamp_dark D t) hx.precious hb.precious E.qp_proj
    (0 : E.pt (.id ℚ)) (map_zero (E.toGS.map here rfl))
  have hbk : T.seq.cls ∈ PathMark.backlot E (t+2) := by
    rw [hT.unique (hue_casts (fun i ↦ (hp i).1) hq.1 a.pose)]
    exact hue_backlot (fun i ↦ (hp i).1) hq.1 a.pose
  refine ⟨⟨hp,hq,fun i ↦ (droplet t (hp i).1).ray,(droplet t hq.1).ray,T,hT,
    harch _ hz _ _ ?_, ?_, hbk, ?_, ?_⟩⟩
  · intro v e
    erw [string_test h y hc v e, eq, tune]
  · intro p z hm'
    apply hfin p (fun g ↦ ∑ i, z i g)
    simpa using (lamp D t).lit_sum h p (fun _ ↦ 1) hm'
  · exact RegImage.pathed_reg E (t+2) (by omega) T.seq
      (RegImage.backlot_le_reg E (t+2) (by omega) hbk)
  · exact T.link_exists (E.qp.cordOne_negative (t+2) (by omega))

end Octave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
