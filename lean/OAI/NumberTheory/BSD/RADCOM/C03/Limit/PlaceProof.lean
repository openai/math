module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Tasks
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LineProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.SpecProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

/-! Finishing the place laws -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.PlaceProofs
open Sheet Filter Topology

section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable {v : ∀ i, (W i).Place} {w : V.Place}

open OAI.NumberTheory.HeckeWeil.AR

variable [L.FractionLaws]
variable (p : L.Lines v w) {h k : ℝ} {hh : 0 ≤ h} {a b : L.BLink}
variable {Y Y' : V.G.Cut} {R R' S : V.C.Cut}

/-- Chosen specialization, accepting all proposals. -/
private def chosen (h : ℝ) (A : V.C.Ob) (Y : V.G.Cut) : V.C.Cut :=
  Classical.epsilon fun R => ∃ (hh : 0 ≤ h) (a : L.BLink),
    A = a.tgt ∧ Proposal p hh a Y R

private def Accepts : Prop :=
  ∀ {h : ℝ} {hh : 0 ≤ h} {a : L.BLink} {Y R},
    Proposal p hh a Y R → w.spec h a.tgt Y = R

variable {p}
variable [∀ i, (W i).Strict] [V.Strict] [L.CutLaws]

private theorem Proposal.mul (x : Proposal p hh a Y R) (y : Proposal p hh b Y' R') :
    Proposal p hh (a * b) (Y * Y') (R * R') := by
  obtain ⟨X, xc, xd, xr⟩ := x
  obtain ⟨Z, yc, yd, yr⟩ := y
  refine ⟨X*Z, xc.mul yc, (xd.and yd).mono fun _ q => q.1.mul q.2, ?_⟩
  rw [← p.red_mul_red]
  exact (xr.mul yr).congr ((xd.and yd).mono fun _ q => (q.1.spec_mul hh q.2).symm)

variable [L.ArrowLaws]

private theorem Proposal.down (x : Proposal p hh a Y R) (hk : 0 ≤ k) (l : k ≤ h) :
    Proposal p hk a Y ((w.down h k a.tgt).map R) := by
  obtain ⟨X, xc, xd, xr⟩ := x
  exact ⟨X, xc, xd, ((p.arr_down hk l a).map xr).congr
    (xd.mono fun _ q => q.down_spec hk l)⟩

variable [L.BundleLaws]

private theorem Proposal.exchange (x : Proposal p hh a Y R)
    (b : L.BLink) (s : S ≤ (w.red h b.tgt).full) :
    R * (w.red h b.tgt).full ⊓ (w.red h a.tgt).full * S = R * S ∧
    V.charge (R * S) = len Y * V.charge S := by
  obtain ⟨X, xc, xd, xr⟩ := x
  obtain ⟨F, f⟩ := surjRed p hh b s
  have ev := (xd.and b.bundle_src).and f.host
  constructor
  · exact ((xr.mul (TLink.Cut.full (p.red hh b))).inf
      ((TLink.Cut.full (p.red hh a)).mul f)).eq_of (xr.mul f)
        (ev.mono fun _ q => q.1.1.exchange hh q.1.2 q.2)
  · exact tendsto_nhds_unique (xr.mul f).charge ((xc.len.mul f.charge).congr'
      (ev.mono fun _ q => (q.1.1.charge_mul hh q.1.2 q.2).symm))

private theorem Proposal.chosen_eq (x : Proposal p hh a Y R) :
    chosen p h a.tgt Y = R := by
  have t : ∃ (hh : 0 ≤ h) (b : L.BLink),
      a.tgt = b.tgt ∧ Proposal p hh b Y (chosen p h a.tgt Y) := by
    unfold chosen
    exact Classical.epsilon_spec (show ∃ R', ∃ (hh : 0 ≤ h) (b : L.BLink),
      a.tgt = b.tgt ∧ Proposal p hh b Y R' from ⟨R, hh, a, rfl, x⟩)
  obtain ⟨_, _, e, z⟩ := t
  exact z.unique x e.symm

private theorem getAccepts (p : L.Lines v w) :
    ∃ (w' : V.Place) (p' : L.Lines v w'), Accepts p' := by
  let w' := { w with
    spec := chosen p
    spec_reg := by
      intro h A X hk x
      obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
      exact (proposedReg p hk a x).chosen_eq.trans (w.spec_reg hk x)
  }
  exact ⟨w', ⟨p.weight, p.pass⟩, fun {_ hh _ _ _} x => Proposal.chosen_eq (hh := hh) (p := p) x⟩

variable (acc : Accepts p) (e : ∀ᶠ i in U, (v i).Extended)
include acc e

omit [V.Strict] [L.BundleLaws] [L.ArrowLaws] in
private theorem total (hh : 0 ≤ h) (a : L.BLink) (y : V.Host a.tgt Y) :
    Proposal p hh a Y (w.spec h a.tgt Y) := by
  obtain ⟨X, xc⟩ := a.cut_surj y
  have xd := (e.and (a.host_src xc)).mono fun _ q => q.1.dom q.2
  obtain ⟨R, r⟩ := CutLaws.total (p.red hh a)
    (F := fun i => (v i).spec h (a.src i) (X i)) (xd.mono fun _ z => z.spec_le hh)
  have z : Proposal p hh a Y R := ⟨X, xc, xd, r⟩
  rwa [acc z]

private theorem extended : w.Extended where
  spec_le hh x := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    exact (total acc e hh a x).le
  charge_spec hh x := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    exact (total acc e hh a x).charge
  map_spec hh x y f l := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    obtain ⟨b, rfl⟩ := L.surj_tgt y.bundle
    exact (total acc e hh a x).map (total acc e hh b y) f l
  down_spec hk l x := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    exact (acc ((total acc e (hk.trans l) a x).down hk l)).symm
  spec_mul hh x y := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    obtain ⟨b, rfl⟩ := L.surj_tgt y.bundle
    exact acc ((total acc e hh a x).mul (total acc e hh b y))
  exchange hh x bd s := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    obtain ⟨b, rfl⟩ := L.surj_tgt bd
    exact ((total acc e hh a x).exchange b s).1
  charge_mul hh x bd s := by
    obtain ⟨a, rfl⟩ := L.surj_tgt x.bundle
    obtain ⟨b, rfl⟩ := L.surj_tgt bd
    exact ((total acc e hh a x).exchange b s).2

private theorem specializes : L.Specializes v w where
  toLines := p
  left := e
  right := extended acc e
  spec {_} hh a {_ _} xc :=
    (total acc e hh a (a.host_tgt xc)).cut xc
      ((e.and (a.host_src xc)).mono fun _ q => q.1.dom q.2)

end

public theorem placeTheory : PlaceTheory := by
  intro ι _ _ U _ W _ V _ L _ _ _ _
  exact {
    exists_lines := getLines L
    coprime := coprime
    red_surj {_ _} p {_} hh a := surjRed p hh a
    spec_reg {_ _} p {_} hh a {_ _} xc xd y := (proposedReg p hh a y).cut xc xd
    exists_specializes v r hr e := by
      obtain ⟨w, p⟩ := getLines L v r hr
      obtain ⟨w', _, acc⟩ := getAccepts p
      exact ⟨w', specializes acc e⟩
  }

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.PlaceProofs
