module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.PlaceIndex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.Cassels
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Costs

/-!
# Comparison: trace pairing and cyclic window
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Wheel

open Common _root_.CategoryTheory CategoryTheory BSDSpec.Abelian
open scoped Classical
attribute [local instance_reducible] Common.Weil.BC Common.Weil.BC.left Common.Weil.BC.right Common.Weil.BC.map RingPushout.desc
  Points.WR.Tensor Points.WR.left Points.WR.right Points.WR.desc

local notation "Ω" => AlgebraicClosure ℚ

variable (E : AV ℚ)
  {n : ℕ} [NeZero n] {K : Type} [Field K] [Algebra ℚ K]
  [FiniteDimensional ℚ K] [IsGalois ℚ K]
  (κ : Gal(K/ℚ) ≃* Multiplicative (ZMod n))
  (o : K →ₐ[ℚ] AlgebraicClosure ℚ)
  (C : Completions ℚ)
  (P : Biext E.toGS E.toGS)

local notation "H" => hub E κ o
local notation "W" => res E κ o
local notation "X" => AV.toGS (Wheel.X W)
local notation "L" => absolute W
local notation "A" => AV.toGS (Step.A L)

lemma inducedX : (H).InducedX P.spec ((W).PX P).spec := by
  intro i
  obtain ⟨k,rfl⟩ := (spoke_bijective κ o).2 i
  rw [hub_proj, hub_incl]
  exact (Biext.spec_isAdjoint ..).mpr ((W).px_proj P k)

lemma inducedX_unique (Q : Biext X X) (h : (H).InducedX P.spec Q.spec) :
    Q.linear = ((W).PX P).linear := by
  refine (W).px_ext P fun k => (Biext.spec_isAdjoint ..).mp ?_
  rw [← hub_proj, ← hub_incl]
  exact h _

lemma inducedA : (H).InducedA P.spec ((L).PA P).spec :=
  ⟨_, inducedX E κ o P, (Biext.spec_isAdjoint ..).mpr ((L).pa_i P)⟩

lemma inducedA_unique (R : Biext A A) (h : (H).InducedA P.spec R.spec) :
    R.linear = ((L).PA P).linear := by
  obtain ⟨Q,hQ,hR⟩ := h
  obtain ⟨Q,rfl⟩ := Biext.spec_surjective (G := X) («H» := X) Q
  apply (L).pa_ext P
  rw [Biext.isAdjoint_iff_linear, ← inducedX_unique _ _ _ _ Q hQ,
    ← Biext.isAdjoint_iff_linear]
  exact (Biext.spec_isAdjoint ..).mp hR

lemma isContact_iff (y z) (v : QModZ) :
    (H).IsContact C P.spec y z v ↔
      (L).IsLocal y ∧ (L).IsLocal z ∧ (W).contact P y z = v := by
  constructor
  · rintro ⟨R,hR,c,hc,x,x',hx,hx',rfl⟩
    obtain ⟨R,rfl⟩ := Biext.spec_surjective (G := A) («H» := A) R
    rw [isTauClass_iff] at hx hx'
    have hy := ((L).tau_mem_sha y).mp (hx ▸ (Sel.toSha A C x).property)
    have hz := ((L).tau_mem_sha z).mp (hx' ▸ (Sel.toSha A C x').property)
    refine ⟨hy,hz,?_⟩
    have e := ((R.isAdjoint_id_iff _).mpr (inducedA_unique E κ o P R hR)).ct_eq
      (Sel.toSha A C x) (Sel.toSha A C x')
    rw [GS.onSha_id, AddMonoidHom.id_apply, AddMonoidHom.id_apply] at e
    refine ((W).contact_eq P hy hz).trans ?_
    refine Eq.trans ?_ (((R.spec_isPairing ..).mp hc x x').trans e).symm
    exact congrArg₂ (fun a b => ((L).PA P).ct a b) (Subtype.ext hx) (Subtype.ext hx')
  · rintro ⟨hy,hz,rfl⟩
    obtain ⟨x,hx⟩ := (Sel.toSha A C).surjective ((L).shaTau y hy)
    obtain ⟨x',hx'⟩ := (Sel.toSha A C).surjective ((L).shaTau z hz)
    exact ⟨_,inducedA E κ o P,_,((L).PA P).specPairing_ok C,x,x',
      (isTauClass_iff ..).mpr (congrArg Subtype.val hx.symm),
      (isTauClass_iff ..).mpr (congrArg Subtype.val hx'.symm),
      (congrArg₂ (fun a b => ((L).PA P).ct a b) hx hx').trans ((W).contact_eq P hy hz).symm⟩

namespace Window

variable {E κ o C P} {y z : E.pts ℚ} {h : (P.obj (algebraMap ℚ ℚ)).E}
  (F : (res E κ o).Window P y z h)

private lemma spec_coord {M : Type} [Field M] [Algebra ℚ M]
    (j : Ω →ₐ[ℚ] AlgebraicClosure M) (x : (X).pts M) (k) :
    (((H).proj (Hub.slot κ o k)).mapOver j).onBase ((X).extend M (AlgebraicClosure M) x) =
      (W).tuple j k x := by
  rw [show Hub.slot κ o k = spoke κ o k from rfl, hub_proj]
  rw [← GS.NatHom.spec_mapOver]
  rfl

private lemma spec_formula :
    (H).Formula P.spec y z h ((L).PA P).spec
      (fun σ => (A).galPtsEquiv ((W).rep0 y σ))
      (fun σ => (A).galPtsEquiv ((W).rep0 z σ))
      ((W).slot (.id _ _) 0 (E.extend ℚ Ω y)) F.bridge.app := by
  refine ⟨o, ?_⟩
  intro M _ _ j x hx
  dsimp only
  obtain ⟨t,ht,he⟩ := (W).exists_origin j x hx
  let w := (W).weight.restrict j
  refine ⟨t, GalAbs.restrict j, (W).χj j, fun σ τ => Br.carry (w.val σ) (w.val τ),
    ?_, ?_, ?_, ?_, ?_⟩
  · change (X).extend M (AlgebraicClosure M) x = (X).mapPts j _ + _
    rw [← he, map_slot W (.id _ _) j j 1 rfl, χm_one, add_zero, GS.mapPts_extend, add_comm]
    rfl
  · intro σ k a
    exact DFunLike.congr_fun (spoke_gal κ o (GalAbs.restrict j σ) k) a
  · intro σ τ
    have e (g) : Hub.value ((W).χj j g) = w.val g := (QModZ.ofZMod_val _ _).symm
    rw [e, e, e, Br.Char.val_mul]
    exact Br.cast_carry ..
  · obtain ⟨s,hf,hs,hg⟩ := (W).tuple_frames P j x z
    refine ⟨s,fun k => Prod.ext ?_ (hs k),hg⟩
    exact (hf k).trans (spec_coord ..).symm
  · rintro s ⟨f,g⟩
    obtain ⟨a,ha,hg⟩ := F.gauge j t ht s
      (fun k => by rw [he]; exact (congrArg Prod.fst (f k)).trans (spec_coord ..))
      (fun k => congrArg Prod.snd (f k)) g
    refine ⟨a,?_,?_⟩
    · rw [← FrameGrid.Side.spec_sum] at ha
      exact ha
    · exact (F.bridge.spec_gauge_iff ..).mpr hg

lemma spec (C : Completions ℚ) (hy : (L).IsLocal y) (hz : (L).IsLocal z)
    (hf : (P.obj (algebraMap ℚ ℚ)).fst h = y)
    (hs : (P.obj (algebraMap ℚ ℚ)).snd h = z) :
    (H).Window C P.spec y z h (fun v => F.cost (placeEquivIndex.symm v)) ((W).contact P y z) := by
  rw [contact_eq _ _ hy hz]
  have hα := (Sel.locallySplit_iff A C ((W).rep0 y)).mpr ((W).rep0_mem hy)
  have hβ := (Sel.locallySplit_iff A C ((W).rep0 z)).mpr ((W).rep0_mem hz)
  refine ⟨Prod.ext hf hs,_,inducedA ..,_,((L).PA P).specPairing_ok C,_,_,_,F.bridge.app,hα,hβ,
    rep0_isLift E κ o y,⟨_,rep0_isLift E κ o z⟩,?_,?_,F.spec_formula,?_⟩
  · exact congrArg₂ (fun x y => ((L).PA P).ct x y)
      (Subtype.ext ((Sel.toSha_shaCl A C _ hα).trans ((W).mk_rep0 y)))
      (Subtype.ext ((Sel.toSha_shaCl A C _ hβ).trans ((W).mk_rep0 z)))
  · exact F.bridge.spec_closed
  · intro v
    have h' := F.bridge.spec_charge C ((W).rep0_mem hy) ((W).rep0_mem hz) (placeEquivIndex.symm v)
    rw [Equiv.apply_symm_apply] at h'
    exact h'

end Window

theorem hub_ok : (H).Ok := by
  constructor
  · exact hub_av ..
  · intro C y x x' hx hx'
    rw [isTauClass_iff] at hx hx'
    exact (Sel.toSha A C).injective (Subtype.ext (hx.symm.trans hx'))
  · intro P
    obtain ⟨P,rfl⟩ := Biext.spec_surjective P
    exact ⟨_,inducedA ..⟩
  · intro P R R' h h'
    obtain ⟨P,rfl⟩ := Biext.spec_surjective P
    obtain ⟨R,rfl⟩ := Biext.spec_surjective (G := A) («H» := A) R
    obtain ⟨R',rfl⟩ := Biext.spec_surjective (G := A) («H» := A) R'
    exact (Biext.spec_isAdjoint ..).mpr ((Biext.isAdjoint_id_iff ..).mpr
      ((inducedA_unique E κ o P R h).trans (inducedA_unique E κ o P R' h').symm))
  · intro P R h hd
    obtain ⟨P,rfl⟩ := Biext.spec_surjective P
    obtain ⟨R,rfl⟩ := Biext.spec_surjective (G := A) («H» := A) R
    rw [Biext.spec_isDuality, Biext.isDuality_iff, inducedA_unique E κ o P R h, ← Biext.isDuality_iff]
    exact (L).pa_isDuality (P.spec_isDuality.mp hd)
  · intro C C' P y z v v' h h'
    obtain ⟨P,rfl⟩ := Biext.spec_surjective P
    rw [isContact_iff] at h h'
    exact h.2.2.symm.trans h'.2.2
  · intro C P y z v c h hpt
    obtain ⟨P,rfl⟩ := Biext.spec_surjective P
    obtain ⟨hy,hz,rfl⟩ := (isContact_iff ..).mp c
    obtain ⟨F⟩ := (W).window_nonempty P h (congrArg Prod.fst hpt) (congrArg Prod.snd hpt)
    exact ⟨_, F.spec C hy hz (congrArg Prod.fst hpt) (congrArg Prod.snd hpt)⟩

end BSD.P8.Wheel

namespace BSDSpec.Abelian
open BSD.P8.Wheel

theorem hubOk : HubOk := by
  intro X hX K _ _ _ _ n _ κ
  let E := hX.av
  let o : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  exact ⟨⟨hub E κ o⟩, ⟨fun H H' => (hub_unique E κ o H).trans (hub_unique E κ o H').symm⟩,
    fun H => (hub_unique E κ o H).symm ▸ hub_ok E κ o⟩

end BSDSpec.Abelian

end OAI.NumberTheory.BirchSwinnertonDyer
