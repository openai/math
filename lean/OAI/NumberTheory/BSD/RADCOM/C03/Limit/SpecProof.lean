module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Span
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Lattice

/-!
# Specialization in limits

Reductions are cut-surjective. We propose a specialization at target
cuts by specializing representatives and taking the limit. This
works on Dom representatives, always available at rational cuts,
and available everywhere if the source specializations are extended.
The proposal is unique; it is also natural
under *any* bundle arrow by the span lemma.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.PlaceProofs
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable {v : ∀ i, (W i).Place} {w : V.Place}

open OAI.NumberTheory.HeckeWeil.AR

variable [L.FractionLaws]
variable (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink)

/-- Proposed specialization of Y. -/
@[expose] public def Proposal (Y : V.G.Cut) (R : V.C.Cut) : Prop :=
  ∃ X, a.g.Cut X Y ∧ (∀ᶠ i in U, (v i).Dom (a.src i) (X i)) ∧
    (p.red hh a).Cut (fun i => (v i).spec h (a.src i) (X i)) R

variable {p hh a} {b : L.BLink} {Y Y' : V.G.Cut} {R R' : V.C.Cut}

public theorem Proposal.host (h : Proposal p hh a Y R) : V.Host a.tgt Y := by
  obtain ⟨_, x, _⟩ := h
  exact a.host_tgt x

public theorem Proposal.le (x : Proposal p hh a Y R) :
    R ≤ (w.red h a.tgt).full := by
  obtain ⟨_, _, _, r⟩ := x; exact r.le

variable [L.CutLaws] [∀ i, (W i).Strict]

public theorem Proposal.charge (x : Proposal p hh a Y R) :
    V.charge R = w.weight * h * len Y := by
  obtain ⟨X, y, d, c⟩ := x
  refine tendsto_nhds_unique c.charge ((y.len.const_mul (w.weight*h)).congr' ?_)
  filter_upwards [d, p.weight] with i b e
  rw [b.charge_spec hh, e]

variable [L.BundleLaws] [L.ArrowLaws] [V.Strict]

omit [L.BundleLaws] [L.ArrowLaws] in
private theorem Proposal.iso (x : Proposal p hh a Y R) (z : Proposal p hh b Y' R')
    {f} (on : f :ₒ a.tgt ⟶ b.tgt) (iso : f.Iso)
    (e : (V.η.arr f).map Y = Y')
    (l : (w.redArr h f).map R ≤ R') :
    (w.redArr h f).map R = R' := by
  have same : len Y = len Y' := by
    have m : (V.η.arr f).Mono := by wt
    rw [← e, m.len_map]
    rw [V.η.src_arr, on.src]; exact x.host.le
  by_contra ne
  have lt := (p.red hh b).tor_tgt.strict.mono_lt z.le (lt_of_le_of_ne l ne)
  rw [Charge.map_mono_arr _ (w.iso_redArr h iso).mono
    ((w.redArr_on h on).src.symm ▸ x.le), x.charge, z.charge, same] at lt
  exact lt_irrefl _ lt

public theorem Proposal.map (x : Proposal p hh a Y R) (z : Proposal p hh b Y' R')
    {f} (on : f :ₒ a.tgt ⟶ b.tgt) (l : (V.η.arr f).map Y ≤ Y') :
    (w.redArr h f).map R ≤ R' := by
  obtain ⟨c, g, g', k, G, K, iso⟩ := a.span b on
  have mid := G.tgt.trans on.src.symm
  obtain ⟨X, xc, xd, xr⟩ := id x
  obtain ⟨Z, zc, zd, zr⟩ := z
  -- Pull both representatives back to c and intersect.
  let T := fun i => ((W i).η.arr (g i)).comap (X i) ⊓ ((W i).η.arr (k i)).comap (Z i)

  have tc : c.g.Cut T ((V.η.arr g').comap Y) := by
    have le : Y ≤ (V.η.arr f).comap Y' :=
      (Arr.map_le_iff_le_comap (by rw [V.η.src_arr, on.src]; exact x.host.le)).mp l
    have cut := (G.eta.comap xc).inf (K.eta.comap zc)
    rw [V.η.arr_compT mid, Arr.comap_comp (by rw [V.η.tgt_arr, V.η.src_arr, mid]),
      inf_eq_left.mpr (Arr.comap_mono _ le)] at cut
    exact cut
  have td : ∀ᶠ i in U, (v i).Dom (c.src i) (T i) := by
    filter_upwards [xd, zd, c.bundle_src, G.host, K.host] with i u v d g k
    exact (u.comap d g).inf (v.comap d k)
  obtain ⟨S, tr⟩ := CutLaws.total (p.red hh c)
    (F := fun i => (v i).spec h (c.src i) (T i))
    (td.mono fun _ d => d.spec_le hh)
  have t : Proposal p hh c ((V.η.arr g').comap Y) S := ⟨T, tc, td, tr⟩
  -- Both reductions send this specialization into the desired ones.
  have gl := ((G.red p hh).map tr).mono xr (by
    filter_upwards [td, xd, G.host] with i d b gi
    exact d.map_spec hh b gi ((Arr.map_mono _ inf_le_left).trans
      (by rw [Arr.map_comap]; exact inf_le_right)))
  have kl := ((K.red p hh).map tr).mono zr (by
    filter_upwards [td, zd, K.host] with i d b ki
    exact d.map_spec hh b ki ((Arr.map_mono _ inf_le_right).trans
      (by rw [Arr.map_comap]; exact inf_le_right)))

  have epi : (V.η.arr g').Epi := by wt
  have eq := t.iso x G.on iso
    (epi.map_comap (by rw [V.η.tgt_arr, G.tgt]; exact x.host.le)) gl
  rw [← eq, ← Arr.map_comp, ← w.redArr_comp h mid]
  exact kl

private theorem Proposal.leOf (x : Proposal p hh a Y R) (z : Proposal p hh b Y R')
    (e : a.tgt = b.tgt) : R ≤ R' := by
  have l := x.map z (f := a.tgt.id) (by rw [← e]; wt)
    (by rw [V.η.arr_idT, Ob.map_id]; exact inf_le_left)
  rwa [w.redArr_id, Ob.map_id, inf_eq_left.mpr x.le] at l

public theorem Proposal.unique (x : Proposal p hh a Y R) (z : Proposal p hh b Y R')
    (e : a.tgt = b.tgt) : R = R' :=
  le_antisymm (x.leOf z e) (z.leOf x e.symm)

public theorem Proposal.cut (x : Proposal p hh a Y R) {X} (c : a.g.Cut X Y)
    (d : ∀ᶠ i in U, (v i).Dom (a.src i) (X i)) :
    (p.red hh a).Cut (fun i => (v i).spec h (a.src i) (X i)) R := by
  obtain ⟨S, s⟩ := CutLaws.total (p.red hh a)
    (F := fun i => (v i).spec h (a.src i) (X i)) (d.mono fun _ z => z.spec_le hh)
  have e := x.unique (b := a) (R' := S) ⟨X, c, d, s⟩ rfl
  rwa [e]

variable (p hh a)

public theorem proposedReg (y : V.Reg a.tgt Y) :
    Proposal p hh a Y (w.spec h a.tgt Y) := by
  obtain ⟨X, k⟩ := a.exists_recover y
  refine ⟨X, k.cut, k.ev.mono fun _ z => z.dom _, ?_⟩
  rw [← y.im_red_inc w hh]
  exact (k.inc.red p hh).im.congr
    (k.ev.mono fun _ z => z.im_red_inc _ hh)

/-- All cuts on a reduction can be obtained as limits. -/
public theorem surjRed (l : R ≤ (w.red h a.tgt).full) :
    ∃ F, (p.red hh a).Cut F R := by
  obtain ⟨b, e⟩ := L.surj_tgt (w.bundle_modif hh a.bundle_tgt R)
  let f := V.incl b.tgt a.tgt
  have on : f :ₒ b.tgt ⟶ a.tgt := V.incl_bundle_on ..
  obtain ⟨c, g, g', k, G, K, iso⟩ := b.span a on
  have eq : (w.redArr h (f ⊚ g')).im = R := by
    rw [w.redArr_comp h (G.tgt.trans on.src.symm),
      (w.iso_redArr h iso).epi.im_comp
        ((w.redArr_on h G.on).tgt.trans (w.redArr_on h on).src.symm),
      ← (w.epi_reduce h b.tgt).im_comp (g := w.redArr h f) (by wt),
      w.redArr_reduce h on, Arr.im_comp]
    change w.modifCut h a.tgt b.tgt = R
    rw [e]
    exact w.modifCut_modif hh a.bundle_tgt l
  rw [← eq]
  exact ⟨_, (K.red p hh).im⟩

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.PlaceProofs
