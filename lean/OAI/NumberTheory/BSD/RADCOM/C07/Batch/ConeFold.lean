module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Movement
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Fold
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD

/-!
# Trial cones as folds

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Arr Cones

theorem net_fold {C : Sheet} [C.Tensor] [C.Rectangle] {Λ : Type*}
    {n : Net Λ C.Cut} {D B sh rank m}
    (h : n.Law B sh rank m (batchPair D))
    (hc : Compatible D) {a : Ask} (ha : a.t ∈ D)
    {X Y : C.Ob} {c : Box → C.Cut} {P Q : Λ → ℝ → C.Cut}
    (hi : n.hi = (X*Y).full)
    (box : ∀ b ≤ B, n.box b = c b * Y.full)
    (y : ∀ i d, n.y a.t.y i d = P i d * Y.full)
    (z : ∀ i d, n.z a.t.z i d = X.full * Q i d)
    (clock : ∀ b ≤ B, c b ≤ X.full)
    (left : ∀ i d, P i d ≤ X.full)
    (right : ∀ i d, Q i d ≤ Y.full) :
    Fold B a X Y c P Q (n.event B (batchPair D) a.cone) := by
  have eq {r : Grant Λ} (hr : r.Valid B a.test.s) :
      n.rect (batchPair D) a.test.s r = foldRect a.t X Y c P Q r := by
    change n.rect _ {a.t.y} r = _
    rw [Net.rect_singleton, batchPair_j, hc.mate_y ha, box _ hr.sub, y, z]
    rfl
  have sub : a.test.s ⊆ (batchPair D : Pairing Λ).s :=
    Finset.singleton_subset_iff.mpr (in_eyes ha)
  exact {
    clock := clock _
    left := left
    right := right
    le := hi ▸ (h.cone_mem le_rfl sub).2
    grant := fun hr => by rw [← eq hr.1]; exact h.cone_le_rect le_rfl sub hr.1 hr.2

    glb := fun hu hg => h.le_cone le_rfl sub (by rw [hi]; exact hu)
      (fun r hr ha => by rw [eq hr]; exact hg r ⟨hr,ha⟩)
  }

namespace Kit
set_option linter.unusedSectionVars false

abbrev litPacket (T : Tower) (W : Coh) [W.Coords] (D : Finset Draw) (t : Draw) :=
  W.hdy T.E .E (scan D) t.z

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
  {k : Kit T W P} {L : Arena T W P} {D : Finset Draw}
  {t : Draw} {a : Ask}

namespace Active

theorem clk_le (L : Arena T W P) (b : Box) : L.clk b ≤ L.gslot.full := by
  rw [Arena.gslot, ← (W.η.arr_on (L.rf.valid.res L.B b L.w)).src]
  exact ker_le_full _

theorem packet_le (h : k.Active L D) (ht : t ∈ D) (i d) : L.packet t i d ≤ L.gslot.full :=
  h.ready.full.le h.dp.wallPD.valid (.axis (h.plays.each ht).y) ..

variable [Coh.HJetAPI]

theorem litPacket_le (T : Tower) (W : Coh) [W.Coords] (ht : t ∈ D) (i d) :
    litPacket T W D t i d ≤ (W.η.ob (litSeat T W D)).full :=
  W.hjet_le T.E (scan_dp D) (in_legs ht) (color_leg (in_legs ht)) i d

variable [W.TorComplete] [LoomTheory]

theorem net_fold_generic (h : k.Active L D) (ha : a.t ∈ D) :
    Fold L.B a L.gslot (W.η.ob (litSeat T W D))
      L.clk (L.packet a.t) (litPacket T W D a.t)
      ((L.net D).event L.B (batchPair D) a.cone) := by
  refine net_fold h.net_law h.compat ha ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun b _ => clk_le L b) (h.packet_le ha) (litPacket_le T W ha)
  rw [Arena.gslot, ← W.η.ob_mulT]
  rfl

variable {p : Nat.Primes} {d : ℝ}

theorem clk_spec (L : Arena T W P) (hp : p ∈ P) (hd : 0 ≤ d) {b} (hb : b ≤ L.B) :
    (W.place p).spec d L.slot (L.clk b) = ((W.place p).redArr d (L.res b)).ker := by
  have he := L.rf.localEpi_res hp hb L.w d hd
  have heq := ((W.extended p).dom ⟨L.rf.bundle_S b L.w,bot_le⟩).spec_comap_of_epi
    hd L.slot_bundle (L.rf.valid.res L.B b L.w) he
  rw [comap_bot] at heq

  rw [(W.place p).spec_bot hd (L.rf.bundle_S ..), comap_bot] at heq
  exact heq

theorem net_fold_local [Coh.HorizontalAPI]
    (h : k.Active L D) (ha : a.t ∈ D) (hp : p ∈ P) (hd : 0 ≤ d) :
    Fold L.B a ((W.place p).red d L.slot) ((W.place p).red d (litSeat T W D))
      (fun b => ((W.place p).redArr d (L.res b)).ker)
      (fun i u => (W.place p).spec d L.slot (L.packet a.t i u))
      (fun i u => (W.place p).spec d (litSeat T W D) (litPacket T W D a.t i u))
      (((L.desk D).locNet L.B L.w p d).event L.B (batchPair D) a.cone) := by
  have lit := (lit_neutral T W D).bundle
  have bdom (b) := (W.extended p).dom ⟨L.slot_bundle, clk_le L b⟩
  have ydom (i u) := (W.extended p).dom ⟨L.slot_bundle, h.packet_le ha i u⟩
  have zdom (i u) := (W.extended p).dom ⟨lit, litPacket_le T W ha i u⟩
  apply net_fold (h.loom.loc _ _ hp hd) h.compat ha
  · rw [(W.place p).red_mul_red]; rfl
  · intro b hb
    rw [← clk_spec L hp hd hb]
    exact (bdom b).spec_mul_red_full hd lit
  · exact fun i u => (ydom i u).spec_mul_red_full hd lit
  · exact fun i u => (zdom i u).spec_red_full_mul hd L.slot_bundle
  · intro b hb
    rw [← clk_spec L hp hd hb]
    exact (bdom b).spec_le hd
  · exact fun i u => (ydom i u).spec_le hd
  · exact fun i u => (zdom i u).spec_le hd

variable [T.CoreBridge]

theorem cone_fold (h : k.Active L D) (ha : a.t ∈ D) :
    Fold L.B a L.gslot (W.η.ob (k.ext D)) L.clk (L.packet a.t)
      (fun i d => litPacket T W D a.t i d * (W.η.ob (k.passive D)).full)
      (k.cone L D a) := by
  rw [ext, W.η.ob_mulT]
  exact (h.net_fold_generic ha).after _

theorem litPacket_union {S : Finset Draw} (T : Tower) (W : Coh) [W.Coords]
    (sep : Separate S D) (ht : t ∈ S) (i d) :
    litPacket T W (S ∪ D) t i d =
      litPacket T W S t i d * (W.η.ob (litSeat T W D)).full := by
  rw [litPacket, scan_union sep]
  exact W.hjet_add_left T.E (scan_dp S) (scan_dp D) sep.legs
    (in_legs ht) (color_leg (in_legs ht)) i d

theorem cone_union [W.Scaled] [Coh.HorizontalAPI] {S}
    (hs : k.Active L S) (hd : Compatible D) (h : k.Active L (S ∪ D))
    (sep : Separate S D) (ha : a.t ∈ S) :
    k.cone L (S ∪ D) a = k.cone L S a * (k.engine.gext D).full := by
  have apart := W.η.apart_obT (Tint.apart (k.passive_tint hs.compat)
    ((lit_tint T W D).mono legs_region) sep)
  have eq (i d) : litPacket T W (S ∪ D) a.t i d *
      (W.η.ob (k.passive (S ∪ D))).full =
      litPacket T W S a.t i d * (W.η.ob (k.passive S)).full * (W.η.ob (k.ext D)).full := by
    rw [litPacket_union T W sep ha, k.passive_union hs.compat hd sep, ext,
      W.η.ob_mulT, W.η.ob_mulT, Ob.full_mul, Ob.full_mul]
    exact (apart.symm.commute_cut le_rfl le_rfl).mul_mul_mul_comm _ _
  have f := h.cone_fold (Finset.mem_union_left _ ha)
  rw [k.ext_union hs.compat hd sep, W.η.ob_mulT, funext (fun i => funext (eq i))] at f
  exact f.unique ((hs.cone_fold ha).after _)

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
