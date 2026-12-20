module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.RigTasks
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
import OAI.NumberTheory.BSD.RADCOM.C07.D.Exact
import OAI.NumberTheory.BSD.RADCOM.C07.D.Width
import OAI.NumberTheory.BSD.RADCOM.C07.D.Splitter
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Permanent readout

The normalized generic counts under simultaneous phase and clock
observations agree across widths and boxes, so all the cells of an epoch
yield one film. Thus each labeling defines phase masks throughout the epoch.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig
open Sheet Arr

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)
variable {j : ℕ} {A A' : HMat ℕ} {B B' : Box} {u v : ℝ}
open OAI.NumberTheory.HeckeWeil.AR

/-! ## Count as normalized probe length -/

private lemma clip {C : Sheet} [C.Length] {X Y : C.Ob} {p q f : C.Arr}
    (hp : p.Proj X) (hq : q.Proj Y) (hf : f :ₒ X ⟶ Y) (epi : f.Epi)
    (e : q ⊚ f = f ⊚ p) :
    X.rk - len (p.ker ⊔ f.ker) = len q := by
  obtain ⟨a,b⟩ := (hp.intertwine_iff hq hf).mp e.symm
  have sm : SplitMap X Y f p.im p.ker q.im q.ker :=
    ⟨hf, ⟨hp.disjoint.eq_bot,hp.sup⟩, ⟨hq.disjoint.eq_bot,hq.sup⟩, a,b⟩
  rwₒ [sup_comm, ← sm.symm.comap, ← ker_comp, ← epi.len_comp, sub_eq_iff_eq_add,
    len_add_ker, src_comp, hf.src]

variable {r} [Decoder] (hb : r.Built)
include hb


private def count (c : Cell W.G) (b : Box) (M : Set Zraw) :=
  c.mass (c.mask M ⊔ c.clk b)

private lemma count_eq (ha : A.DP (r.y j)) (h : B' ≤ B) (u) {M} (hm : MeasurableSet M) :
    count (r.cell j A B u) B' M = len (r.proj j A B' u M) / (r.rf j A).ρ := by
  rw [count, Cell.mass, ← (hb.decoded ha B u).ker_proj hm]
  exact congrArg (· / _) (clip ((hb.decoded ha B u).proj_spec hm).toProj
    ((hb.decoded ha B' u).proj_spec hm).toProj (r.gres_on j A B B' u)
    ((r.rf_full j A).epi_eta_res h u) (hb.proj_res ha B B' u hm))

private lemma count_extra {t} (ht : r.Extra A t) (B u b) {M} (hm : MeasurableSet M) :
    count (r.extra A B u t) b M = count (r.cell 0 A B u) b M := by
  let c := r.cell 0 A B u
  rw [count, ← (hb.decoded_extra ht B u).ker_proj hm, hb.proj_extra ht B u hm,
    ker_mul_id, proj, (hb.decoded ht.dp B u).ker_proj hm]
  have d := hb.decoded ht.dp B u
  have le : c.mask M ⊔ c.clk b ≤ c.host.full :=
    sup_le (by rw [← d.ker_proj hm, ← (c.proj_on M).src]; exact ker_le_full _)
      ((hb.good ht.dp B u).gen_le _)
  let X := r.o.gx t
  have pos : 0 < X.rk := r.furnished.pos .singleton
  change ((c.host * X).rk - len (c.mask M * X.full ⊔ c.clk b * X.full)) / (c.ρ * X.rk) = _
  rw [Ob.rk_mul, ← Cut.sup_mul_cut, Cut.len_mul le le_rfl, Ob.len_full,
    ← sub_mul, mul_div_mul_right _ _ pos.ne']
  rfl

private lemma len_eq (ha : A.DP (r.y j)) (B u v) {M} (hm : MeasurableSet M) :
    len (r.proj j A B u M) = len (r.proj j A B v M) := by
  wlog h : u ≤ v generalizing u v
  · exact (this v u (le_of_not_ge h)).symm
  obtain ⟨p,hp⟩ := P.exists_mem
  have iso : (r.grad j A B p u v).Iso :=
    (r.rf_full ..).generic_isoRad hp B h
  have := r.grad_on j A B p u v
  have := r.proj_on j A B u M
  have := r.proj_on j A B v M
  rwₒ [← iso.mono.len_comp, ← hb.proj_rad ha B p u v hm, iso.epi.len_comp]

open HMat

private structure Standard (r : Rig T W P) (j : ℕ) (c : Cell W.G) : Prop where
  decoded : c.Decoded
  eq {b} (h : b ≤ c.box) {M} (hm : MeasurableSet M) :
    count c b M =
      len (r.proj j (diagId (r.y j)) b 0 M) / (r.rf j (diagId (r.y j))).ρ

section
variable [WallDetTheory]

private lemma standard (ha : A.DP (r.y j)) (B u) :
    Standard r j (r.cell j A B u) where
  decoded := hb.decoded ha ..
  eq {b} h {_} hm := by
    change b ≤ B at h
    rw [count_eq hb ha h u hm, len_eq hb ha b u 0 hm,
      hb.width_eq ha b 0 hm]

private lemma standard_extra {t} (ht : r.Extra A t) (B u) :
    Standard r 0 (r.extra A B u t) where
  decoded := hb.decoded_extra ht ..
  eq {b} h {_} hm :=
    (count_extra hb ht B u b hm).trans ((standard hb ht.dp B u).eq h hm)

private lemma film_exists (j) :
    ∃ f : Film, ∀ ⦃c⦄, Standard r j c → f.Agrees c :=
  Film.glue (Standard r j)
    (fun B => ⟨_, standard hb (DP.diagId (r.y j)) B 0, rfl⟩)
    (fun _ h => h.decoded)
    (fun _ _ h k _ b b' _ hm => (h.eq b hm).trans (k.eq b' hm).symm)

end

/-! ## Masks -/

private lemma phase_valid (ha : A.DP (r.y j)) {f : Film}
    (hf : ∀ B u, f.Agrees (r.cell j A B u)) (i) :
    ((r.phase j f i).phase A).Valid where
  ρ_pos :=
    -- choose a box
    (hb.good ha (Band.ofEll 0 0.5 (by norm_num) (by norm_num) |>.box 1) 0).ρ_pos
  proj_univ B u := (hb.decoded ha B u).proj_univ
  proj_compl B u {m} hm :=
    (hb.decoded ha B u).proj_compl (hm.preimage i.measurable_label)
  proj_inter B u {m n} hm hn :=
    (hb.decoded ha B u).proj_inter (hm.preimage i.measurable_label)
      (hn.preimage i.measurable_label)
  len_proj B u {m} hm := ((hb.decoded ha B u).len_proj (hm.preimage i.measurable_label)).trans
    (congrArg (_ * ·) ((hf B u).m_piece i hm).symm)
  proj_res B b u {m} hm := hb.proj_res ha B b u (hm.preimage i.measurable_label)
  proj_rad B p u v {m} hm := hb.proj_rad ha B p u v (hm.preimage i.measurable_label)
  rf := (r.rf_full j A).toWeakRF
  specializable {p d} hp hd B u {m} hm :=
    (hb.exact ha hp hd B u).specializable (hm.preimage i.measurable_label)

private lemma masks {f : Film}
    (hf : ∀ ⦃A : HMat ℕ⦄, A.DP (r.y j) → ∀ B u, f.Agrees (r.cell j A B u)) (i) :
    (r.phase j f i).Masks (r.y j) where
  phase ha := phase_valid hb ha (hf ha) i
  proj_packet {_} ha B u {_} hm {_} hk :=
    hb.proj_packet ha B u (hm.preimage i.measurable_label) hk
  proj_map {_ _ _} ha ha' hs B u {_} hm :=
    hb.proj_mark ha ha' hs B u (hm.preimage i.measurable_label)
  proj_wall {_ _ _} ha hk hx hx' B u {_} hm :=
    hb.proj_wall ha (axis_step hk hx hx' 0) (axis_dp ha hk hx hx' 0) B u
      (hm.preimage i.measurable_label)

private lemma readout [WallDetTheory] : ∃ f, r.Reads f := by
  choose f hf using film_exists hb
  exact ⟨f, {
    agrees := fun ha B u => hf _ (standard hb ha B u)
    masks := fun j i => masks hb (fun _ ha B u => hf j (standard hb ha B u)) i
    agrees_extra := fun ht B u => hf 0 (standard_extra hb ht B u)
    proj_extra := fun ht B u _ hm => hb.proj_extra ht B u hm
  }⟩

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig

namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig

public theorem readThm [Decoder] [WallDetTheory] : ReadThm where
  read h := readout h

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
