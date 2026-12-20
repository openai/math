module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Relax
public import OAI.NumberTheory.BSD.RADCOM.C11.Compare.CallsDef
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
import OAI.NumberTheory.BSD.RADCOM.Pressure.Host
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Helper lemmas for prefix transfer

* At recovering intervals for a bundle limit, the lower optimizer
  represents the limiting optimizer, in case of uniqueness.
* Visibility of a candidate when available relative to two such
  representatives.
* If a call optimizer is visible, and we have CallsAgree on the
  object lattice, the vertical call equals the horizontal one.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter Topology

namespace Coh.Ultra.BLink.Recover

variable {ι : Type*} [Small.{1} ι] [UPTheory]
  {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
  [∀ i, (W i).Metric] [V.Metric] {L : Ultra U W V}
  {b : L.BLink} {xs ys : ∀ i, (W i).G.Cut} {x y z : V.G.Cut} {t : ℝ}

theorem lo_onSeg (hx : b.Recover xs x) (hy : b.Recover ys y)
    (le : ∀ᶠ i in U, xs i ≤ ys i) :
    let d := (V.D b.tgt).onSeg x y
    d.lo t = d.hi t → d.Opt t z →
      b.g.Cut (fun i => (((W i).D (b.src i)).onSeg (xs i) (ys i)).lo t) z := by
  intro d hu hz
  let e i := ((W i).D (b.src i)).onSeg (xs i) (ys i)
  let p i := (e i).lo t
  have ho : ∀ᶠ i in U, (e i).Opt t (p i) := by
    filter_upwards [hx.ev, le, b.bundle_src] with i h l g
    exact (g.good.closedLaw.restrict_Icc ⟨_, h, le_rfl, l⟩).lo_opt t
  have hp : b.g.Cut p (b.g.cut p) := b.g.cut_self
    ((ho.and hy.cut.host).mono fun _ h => h.1.1.2.2.trans h.2)
  have hc := (hx.opt_onSeg hy hp tendsto_const_nhds ho).2
  have hd : d.ClosedLaw :=
    b.bundle_tgt.good.closedLaw.restrict_Icc ⟨_, hz.1⟩
  have eq {a} (ha : d.Opt t a) : d.lo t = a :=
    (hd.lo_le ha).antisymm ((hd.le_hi ha).trans hu.ge)
  rw [← eq hz, eq hc]
  exact hp

end Coh.Ultra.BLink.Recover

namespace Sheet.Map.UPLink
variable [UPTheory] {u : Ultrafilter ℕ} {C : ℕ → Sheet} {D : Sheet}
  [∀ i, (C i).Length] [D.Length] [D.Complete]
  {F : (UP u C).Map D} [F.PP] [F.LengthPreserving]
  {l : F.UPLink} {p q c : ∀ i, (C i).Cut} {x : D.Cut}

theorem Cut.visible (hp : l.Cut p x) (hq : l.Cut q x) (hc : l.Cut c x)
    (hu : (u : Filter ℕ) ≤ atTop)
    {vis : ∀ i, (C i).Cut → Prop}
    (h : ∀ᶠ i in u, ∀ ε : ℝ, 0 < ε →
      ∃ z, z ≤ (l.src i).full ∧ vis i z ∧
        dist (p i) z ≤ dist (p i) (c i) + dist (q i) (c i) + ε) :
    ∃ z, l.Cut z x ∧ ∀ᶠ i in u, vis i (z i) := by
  let ε (i : ℕ) := 1 / ((i : ℝ) + 1)
  have he : Tendsto ε u (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hu
  obtain ⟨z, hz⟩ := skolem.mp (h.mono fun i hi =>
    hi (ε i) (by dsimp [ε]; positivity))
  have hw := l.cut_self (hz.mono fun _ hi => hi.1)
  have eq : x = l.cut z := by
    have le := le_of_tendsto_of_tendsto (hp.dist hw)
      (((hp.dist hc).add (hq.dist hc)).add he) (hz.mono fun _ hi => hi.2.2)
    apply dist_le_zero.mp
    simpa using le
  rw [eq]
  exact ⟨_, hw, hz.mono fun _ hi => hi.2.1⟩

end Sheet.Map.UPLink

namespace Deg
variable {C : Sheet} [C.Length] [C.Complete] (X : C.Ob)
  (d h : Deg C.Cut ℝ) (vis : C.Cut → Prop)

theorem call_of_visible
    (q : (d.comap Subtype.val).CallsAgree (h.comap Subtype.val)
      {x : X.Lat | vis x.val})
    {a b} (ha : d.Reg a) (hb : d.Reg b) (le : a ≤ b) (hb' : b ≤ X.full)
    (g : h.Good) {t x} (hx : (h.onSeg a b).Opt t x) (hv : vis x) :
    (d.onSeg a b).H t = (h.onSeg a b).H t := by
  have H (e : Deg C.Cut ℝ) : ((e.onSeg a b).comap (Subtype.val : X.Lat → _)).H =
      (e.onSeg a b).H :=
    H_comap_Iic (fun _ hy => hy.2.2.trans hb') (fun _ => rfl)
  have he : (d.onSeg a b).H = ((h.restrict vis).onSeg a b).H := by
    rw [← H, ← H]
    exact q.absolute (a := ⟨a, le.trans hb'⟩) (b := ⟨b, hb'⟩) ha hb le
  rw [he]
  have gh : (h.onSeg a b).ClosedLaw := g.closedLaw.restrict_Icc ⟨_,hx.1⟩
  refine IsGreatest.csSup_eq ⟨⟨x, ⟨⟨hx.1.1, hv⟩, hx.1.2⟩, hx.2⟩, ?_⟩
  rintro _ ⟨y, ⟨⟨hy,_⟩, mem⟩,rfl⟩
  exact gh.score_le_H t ⟨hy,mem⟩

end Deg
end OAI.NumberTheory.BSD.RADCOM
