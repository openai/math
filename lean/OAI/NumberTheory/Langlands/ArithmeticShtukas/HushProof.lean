module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BranchData
public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hushing
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SubtotalAnchor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Kernel
import OAI.NumberTheory.Langlands.FinitePlace
import OAI.NumberTheory.Langlands.AdeleDiscrete

/-! Picard images. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open FundamentalCurve Tower

variable [HaveStabCompat] {B : Base} [B.Valid]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
  [HasContact T.K] [ArtinContact T.K]
variable {F : Type} [Field F] [NumberField F]

open GlobalLanglandsGroup

variable [B.R.Grouping] [B.R.GroupingEval] [HasPicard T.K] [PicardFinite T.K]

private lemma hush (g : Config F) {S : Finset Nat.Primes} (h : g.S₀ ⊆ S)
    (k : T.K) (hk : k ∈ subtotal T.K S) :
    ∃ (hm : k ∈ KF T.K g.i) (y : Idele g.E), y ∈ Idele.finiteUnits g.E ∧
      (∀ v : FinPlace g.E, v.p ∈ S → y v.toPlace = 1) ∧
      IdeleClass.mk g.E y = picard T.K g.i (1,⟨k,hm⟩) := by
  let s := {v : Place g.E | ∃ w : FinPlace g.E, w.p ∈ S ∧ v = w}
  let f := (picard T.K g.i).comp (ContinuousMonoidHom.inr _ _)
  let H := ((Idele.finiteUnitsOutside s).map (IdeleClass.mk g.E)).comap f.toMonoidHom
  have hc : IsClosed (H : Set (KF T.K g.i)) :=
    ((Idele.isCompact_finiteUnitsOutside s).image (IdeleClass.mk g.E).continuous).isClosed.preimage
      f.continuous
  suffices subtotal T.K S ≤ H.map (KF.subtype T.K g.i) by
    obtain ⟨x, ⟨y,⟨hy,hz⟩,he⟩,rfl⟩ := this hk
    exact ⟨x.property,y,hy,fun v hv => hz v (not_not.mpr ⟨v,hv,rfl⟩),he⟩
  refine subtotal_generated
    (hc.isCompact.image (KF.subtype T.K g.i).continuous).isClosed ?_
  intro p hp ω x hx
  have xe := (g.frob_one _).mp (inertia_fixed T g (fun e => hp (h e)) ω x hx)
  refine ⟨⟨x,xe⟩, ?_,rfl⟩
  let v := B.sector p ω g.split
  have vp : v.p = p := B.p_sector ..
  rw [ω.stab_anchor] at hx
  obtain ⟨a,ha,he⟩ := PicardFinite.exists_single v ω.anchor
    (ι := g.i) (ω.anchor_sector g.split) (z := (1,⟨x,xe⟩)) hx
  change _ = (0 : ℝ) at ha
  have r := (mul_eq_zero.mp ha).resolve_right (Place.finite_period_pos v).ne'
  refine ⟨Idele.single v.toPlace a, ⟨?_, ?_⟩, he⟩
  · refine (Idele.single_mem_finiteUnits ..).mpr ((v.mem_ringUnits_iff_ordInt _).mpr ?_)
    exact_mod_cast r
  · intro w hw
    apply Idele.single_of_ne
    rintro rfl
    obtain ⟨u,hu,e⟩ := not_not.mp hw
    exact hp (vp ▸ ((Place.finite.inj e).symm ▸ hu))

theorem hushing : Hushing T where
  small g _ h k hk := (hush T g h k hk).choose
  units g _ h x hx := by
    obtain ⟨_,y,hy⟩ := hush T g h _ hx
    exact ⟨y,hy⟩
  single g P d h k x e := by
    have hx : x ∈ d.ω.anchor.DF g.i := by
      change ZF.subtype _ _ x ∈ d.ω.anchor.D.toSubgroup
      rw [e, ← d.ω.stab_anchor]
      exact d.ω.stab.zpow_mem d.mem _
    obtain ⟨a,r,he⟩ := PicardFinite.exists_single _ _
      (d.ω.anchor_sector g.split) hx
    refine ⟨a,r.trans ?_,he⟩
    change (ZF.subtype _ _ x).1.toAdd = _
    simp [e,d.time,Donor.P]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
