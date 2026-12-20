module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Band
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.AdmOps
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Forms

/-!
# Full-rank cuts in bundle limits

Inside an interval all cuts pass to limits (by admissibility
of intermediate forms), and meet and join also pass, by
preservation of the form gap, seen via recovery of the graph.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

namespace BLink.FullCut

variable {a b : L.BLink} {F H : ∀ i, (W i).C.Cut} {G K : V.C.Cut}

def sub (h : a.FullCut F G) : L.BLink := ⟨_, _, _, h.pass⟩

omit [UPTheory] in
open OAI.NumberTheory.HeckeWeil.AR in
private theorem of_eta {S : Coh} {X} {A} (b : S.Bundle A)
    (l : X ≤ A.full) (e : S.η.ob (A.sub X) = S.η.ob A) :
    S.FullCut A X :=
  ⟨b, l, eq_of_len_eq (by wt) (by rw [← S.r_sub l, Coh.r, e]; rfl)⟩

theorem full_src (h : a.FullCut F G) :
    ∀ᶠ i in U, (W i).FullCut (a.src i) (F i) := by
  filter_upwards [a.bundle_src, h.host, h.sub.eta_src, a.eta_src] with i b l e e'
  exact of_eta b l (e.trans e'.symm)

theorem full_tgt (h : a.FullCut F G) : V.FullCut a.tgt G :=
  of_eta a.bundle_tgt h.le (h.sub.eta_tgt.trans a.eta_tgt.symm)

variable [L.BundleLaws]

theorem charge (h : a.FullCut F G) :
    Tendsto (fun i => (W i).charge (F i)) U (𝓝 (V.charge G)) := by
  rw [← V.d_sub h.le]
  exact h.sub.d.congr' (h.host.mono fun i l => (W i).d_sub l)

variable [∀ i, (W i).Strict] [V.Strict]

theorem mono (h : a.FullCut F G) (k : a.FullCut H K)
    (l : ∀ᶠ i in U, F i ≤ H i) : G ≤ K :=
  (h.full_tgt.below_iff k.full_tgt).mp
    (h.sub.below k.sub rfl (by
      filter_upwards [h.full_src, k.full_src, l] with i x y r
      exact (x.below_iff y).mpr r))

theorem of_below (e : b.g = a.g)
    (lo : ∀ᶠ i in U, (W i).Below (b.src i) (a.src i)) :
    a.FullCut (fun i => ((W i).incl (b.src i) (a.src i)).im) (V.incl b.tgt a.tgt).im where
  host := lo.mono fun _ _ => Below.im_le ..
  le := Below.im_le ..
  pass := by
    rw [(b.below a e lo).sub_im, ← e]
    exact b.pass.congr (lo.mono fun _ h => h.sub_im.symm)

theorem total_of_adm (h : ∀ᶠ i in U, (W i).FullCut (a.src i) (F i))
    (adm : Adm U W (fun i => (a.src i).sub (F i))) :
    ∃ G, a.FullCut F G := by
  let b := L.mkBLink adm a.g ((h.and a.eta_src).mono fun _ p => p.1.eta_sub.trans p.2)
  exact ⟨_, (of_below (b := b) (a := a) rfl (h.mono fun _ p => p.below)).congr
    (h.mono fun _ p => p.im_incl)⟩

variable [∀ i, (W i).Metric]

theorem total (h : a.FullCut F G) (lo : ∀ᶠ i in U, F i ≤ H i)
    (hi : ∀ᶠ i in U, H i ≤ (a.src i).full) :
    ∃ K, a.FullCut H K := by
  have z := ((h.full_src.and lo).and hi).mono fun _ p => p.1.1.of_le p.1.2 p.2
  exact total_of_adm z (h.sub.adm.of_between a.adm
    (((h.full_src.and lo).and z).mono fun _ p => (p.1.1.below_iff p.2).mpr p.1.2)
    (z.mono fun _ p => p.below))

omit [UPTheory] [Small.{1} ι] [L.BundleLaws] [V.Strict] in
private theorem between
    {A B C : ∀ i, (W i).C.Ob} {X : ∀ i, (W i).G.Cut}
    (a : Adm.Pieces U W A X) (c : Adm.Pieces U W C X)
    (lo : ∀ᶠ i in U, (W i).Below (A i) (B i))
    (hi : ∀ᶠ i in U, (W i).Below (B i) (C i)) :
    Adm.Pieces U W B X := by
  have r := (lo.and a.reg).mono fun _ p => p.1.reg_iff.mp p.2
  exact ⟨r,
    a.pre.of_between c.pre
      ((lo.and a.reg).mono fun _ p => p.1.pre p.2)
      ((hi.and r).mono fun _ p => p.1.pre p.2),
    a.post.of_between c.post
      ((lo.and a.reg).mono fun _ p => p.1.post p.2)
      ((hi.and r).mono fun _ p => p.1.post p.2)⟩

omit [L.BundleLaws] [V.Strict] in
private theorem idPieces {b : L.BLink}
    (h : ∀ᶠ i in U, (W i).η.ob (a.src i) = (W i).η.ob (b.src i)) :
    Adm.Pieces U W (b.plus b).src (fun i => ((W i).η.ob (a.src i)).id.graph) := by
  apply (b.adm.pieces_graph b.adm (f := fun i => (b.src i).id)
    (Eventually.of_forall fun i => by wt)).congr
  filter_upwards [h] with i hi
  rw [(W i).η.arr_idT, hi]

omit [V.Strict] in
private theorem gap_between (s t : L.BLink) (e : a.g = b.g)
    (sa : ∀ᶠ i in U, (W i).Below (s.src i) (a.src i))
    (sb : ∀ᶠ i in U, (W i).Below (s.src i) (b.src i))
    (ta : ∀ᶠ i in U, (W i).Below (a.src i) (t.src i))
    (tb : ∀ᶠ i in U, (W i).Below (b.src i) (t.src i)) :
    Tendsto (fun i => (W i).formGap (a.src i) (b.src i)) U (𝓝 (V.formGap a.tgt b.tgt)) := by
  have p : Adm.Pieces U W (a.plus b).src (fun i => ((W i).η.ob (a.src i)).id.graph) :=
    between (idPieces (b := s) (a := a) (sa.mono fun _ h => h.eta.symm))
      (idPieces (b := t) (a := a) (ta.mono fun _ h => h.eta))
      ((sa.and sb).mono fun _ h => h.1.plus h.2)
      ((ta.and tb).mono fun _ h => h.1.plus h.2)
  have r := BLink.recover_of_adm (a := a.plus b) (a.id_eta b e).graph p.reg p.pre p.post
  exact a.d.sub r.lim

variable {R : ∀ i, (W i).C.Cut} {S : V.C.Cut}
    (h : a.FullCut F G) (k : a.FullCut H K) (z : a.FullCut R S)
    (lh : ∀ᶠ i in U, R i ≤ F i) (lk : ∀ᶠ i in U, R i ≤ H i)

include h k z lh lk

theorem gap :
    Tendsto (fun i => (W i).charge.gap (F i) (H i)) U (𝓝 (V.charge.gap G K)) := by
  have l := gap_between (a := h.sub) (b := k.sub) z.sub a rfl
    (((z.full_src.and h.full_src).and lh).mono fun _ p => (p.1.1.below_iff p.1.2).mpr p.2)
    (((z.full_src.and k.full_src).and lk).mono fun _ p => (p.1.1.below_iff p.1.2).mpr p.2)
    (h.full_src.mono fun _ p => p.below) (k.full_src.mono fun _ p => p.below)
  rw [← h.full_tgt.formGap k.full_tgt]
  exact l.congr' ((h.full_src.and k.full_src).mono fun _ p => p.1.formGap p.2)

theorem inf : a.FullCut (F ⊓ H) (G ⊓ K) := by
  obtain ⟨M, m⟩ := z.total (H := F ⊓ H) ((lh.and lk).mono fun _ p => le_inf p.1 p.2)
    (h.host.mono fun _ p => inf_le_left.trans p)
  have c := tendsto_nhds_unique (h.charge.sub m.charge) (h.gap k z lh lk)
  have x := h.full_tgt.inf k.full_tgt
  have e := V.eq_of_charge_le
    (le_inf (m.mono h (Eventually.of_forall fun _ => inf_le_left))
      (m.mono k (Eventually.of_forall fun _ => inf_le_right)))
    x.le (m.full_tgt.eta.trans x.eta.symm) (sub_right_inj.mp c).ge
  rwa [← e]

theorem sup : a.FullCut (F ⊔ H) (G ⊔ K) := by
  obtain ⟨M, m⟩ := h.total (H := F ⊔ H) (Eventually.of_forall fun _ => le_sup_left)
    ((h.host.and k.host).mono fun _ p => sup_le p.1 p.2)
  have g := h.gap k z lh lk
  simp only [Charge.gap_eq_sup] at g
  have c := tendsto_nhds_unique (m.charge.sub k.charge) g
  have x := h.full_tgt.sup k.full_tgt
  have e := V.eq_of_charge_le
    (sup_le (h.mono m (Eventually.of_forall fun _ => le_sup_left))
      (k.mono m (Eventually.of_forall fun _ => le_sup_right)))
    m.le (x.eta.trans m.full_tgt.eta.symm) (sub_left_inj.mp c).le
  rwa [e]

end BLink.FullCut
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
