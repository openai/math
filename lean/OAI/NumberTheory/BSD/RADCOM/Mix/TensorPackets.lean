module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
public import OAI.NumberTheory.BSD.RADCOM.Mix.Many
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Tensor products of packets

Finitary cylinder rule; a packet in one factor lifts to a packet
on the joint frame, by tensoring with the full cuts at all other
factors (see `packet_sum`, `dualPacket_sum`). Specializations
to `frames`, `rays`. Pure marker `marks` version.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet

variable {ι : Type*} {a : ℕ} {T : Tower} {W : Coh}

section Cylinder
variable [DecidableEq ι]
  {s : Finset ι} {f : ι → Frame a} {q : ι → HMat ℕ} {i : ι}

/-- Induction principle, allowing one distinguished factor
and computing in a possibly noncommutative monoid. -/
private lemma cylinder {G : Type*} [Monoid G] (F X : Frame a → HMat ℕ → G)
    (unit : F ⊥ 0 = 1)
    (mul : ∀ {b c u v}, Frame.Apart b c → b.OK u → c.OK v →
      F (b⊔c) (u+v) = F b u * F c v)
    (left : ∀ {b c u v}, Frame.Apart b c → b.OK u → c.OK v →
      f i ≤ b → X (b⊔c) (u+v) = X b u * F c v)
    (right : ∀ {b c u v}, Frame.Apart b c → b.OK u → c.OK v →
      f i ≤ c → X (b⊔c) (u+v) = F b u * X c v)
    (h : ∀ j ∈ s, (f j).OK (q j))
    (hd : (s : Set ι).Pairwise fun j k => (f j).Apart (f k))
    (hi : i ∈ s) :
    X (s.sup f) (∑ j ∈ s, q j) =
      s.ten (fun j => if i = j then X (f j) (q j) else F (f j) (q j)) := by
  let Y := fun j => if i = j then X (f j) (q j) else F (f j) (q j)
  suffices ∀ l : List ι, l.Nodup → l.toFinset ⊆ s →
      (if i ∈ l then X else F) (l.toFinset.sup f) (∑ j ∈ l.toFinset, q j) =
      (l.map Y).prod by
    simpa [hi, Finset.ten,Y] using this s.toList s.nodup_toList (by simp)
  intro l
  induction l with
  | nil => simp [unit]
  | cons j l ih =>
    simp only [List.nodup_cons, List.toFinset_cons, Finset.insert_subset_iff, List.mem_cons,
      Finset.sup_insert, List.map_cons, List.prod_cons]
    rintro ⟨hj,hl⟩ ⟨hs,hsub⟩
    rw [Finset.sum_insert (by simpa using hj), ← ih hl hsub]
    unfold Y
    have ha := h _ hs
    have kd := hd.mono hsub
    have hb := Frame.OK.sum (fun _ hx => h _ (hsub hx)) kd
    have hjd : (f j).Apart (l.toFinset.sup f) :=
      Frame.apart_finset_sup ha.valid (fun k hk => hd hs (hsub hk)
        (ne_of_mem_of_not_mem (List.mem_toFinset.mp hk) hj).symm) kd
    by_cases he : i = j
    · subst j
      simpa [hj] using left hjd ha hb le_rfl
    by_cases hil : i ∈ l
    · simpa [he,hil] using right hjd ha hb (Finset.le_sup (List.mem_toFinset.mpr hil))
    simpa [he,hil] using mul hjd ha hb


variable {M : Mix T W a} [W.Zonal] [M.Laws]

lemma PacketLaws.packet_sum (hp : M.PacketLaws)
    (h : ∀ j ∈ s, (f j).OK (q j))
    (hd : (s : Set ι).Pairwise fun j k => (f j).Apart (f k))
    (hi : i ∈ s) {v} (hv : (f i).Row v) (P r) :
    M.packet (s.sup f) (∑ j ∈ s, q j) v P r =
      s.ten (fun j => if i = j then M.packet (f j) (q j) v P r
        else (W.η.ob (M.obj (f j) (q j))).full) := by
  refine cylinder (fun b u => (W.η.ob (M.obj b u)).full)
    (fun b u => M.packet b u v P r) ?_ ?_ ?_ ?_ h hd hi
  · rw [M.unit, W.η.ob_one, Ob.full_one]
  · intro _ _ _ _ d a b
    rw [M.obj_add d a b, W.η.ob_mul, Ob.full_mul] <;> wt
  · exact fun d a b l => hp.packet_add_left d a b (hv.mono l.1)
  · exact fun d a b l => hp.packet_add_right d a b (hv.mono l.1)

variable [BackAPI]

lemma PacketLaws.dualPacket_sum (hp : M.PacketLaws)
    (h : ∀ j ∈ s, (f j).OK (q j))
    (hd : (s : Set ι).Pairwise fun j k => (f j).Apart (f k))
    (hi : i ∈ s) {v} (hv : (f i).Row v) (P r) :
    M.dualPacket (s.sup f) (∑ j ∈ s, q j) v P r =
      s.ten (fun j => if i = j then M.dualPacket (f j) (q j) v P r
        else (M.H (f j) (q j)).full) := by
  refine cylinder (fun b u => (W.η.ob (M.obj b u)).back.full)
    (fun b u => M.dualPacket b u v P r) ?_ ?_ ?_ ?_ h hd hi
  · rw [M.unit, W.η.ob_one, Ob.back_one, Ob.full_one]
  · intro _ _ _ _ d a b
    rw [M.obj_add d a b, W.η.ob_mul, Ob.back_mul, Ob.full_mul] <;> wt
  · exact fun d a b l => hp.dualPacket_add_left d a b (hv.mono l.1)
  · exact fun d a b l => hp.dualPacket_add_right d a b (hv.mono l.1)

end Cylinder

variable [Fintype ι]
variable {p : ι → Post a} {w : ℚ}

/-- Pure marker frame on post markers. -/
def marks (p : ι → Post a) : Frame a := ⟨(frames p).mark, ∅⟩

@[simp] lemma mark_marks (p : ι → Post a) : (marks p).mark = (frames p).mark := rfl

@[simp] lemma slots_marks (p : ι → Post a) : (marks p).slots = ∅ := rfl

section
variable {M : Mix T W a} [W.Zonal] [M.Laws]
variable [DecidableEq ι]

lemma PacketLaws.hpacket_rays (ha : M.PacketLaws) (hp : Spread p)
    (c : ι → ℚ) (hw : 0 < w) (i : ι) (P r) :
    M.hpacket (frames p) (rays p c w) (p i).z P r =
      Finset.univ.ten (fun j =>
        let t := w • (p j).ray (c j)
        if i = j then M.hpacket (p j).fr t (p j).z P r
        else (W.η.ob (M.obj (p j).fr t)).full) := by
  rw [hpacket, frames, rays, ha.packet_sum (fun j _ => ((p j).ok_ray _ hw).ok)
    (fun _ _ _ _ h => hp h) (Finset.mem_univ i) (p i).row]
  apply Finset.ten_congr'
  intro j _
  dsimp
  by_cases h : i = j
  · rw [h]
  · simp [h]

lemma PacketLaws.bpacket_rays [BackAPI] (ha : M.PacketLaws) (hp : Spread p)
    (c : ι → ℚ) (hw : 0 < w) (i : ι) (P r) :
    M.bpacket (frames p) (rays p c w) (p i).z P r =
      Finset.univ.ten (fun j =>
        let t := w • (p j).ray (c j)
        if i = j then M.bpacket (p j).fr t (p j).z P r
        else (M.H (p j).fr t).full) := by
  rw [bpacket, frames, rays, ha.dualPacket_sum (fun j _ => ((p j).ok_ray _ hw).ok)
    (fun _ _ _ _ h => hp h) (Finset.mem_univ i) (p i).row]
  apply Finset.ten_congr'
  intro j _
  dsimp
  by_cases h : i = j
  · rw [h]
  · simp [h]

end

lemma valid_marks (p : ι → Post a) : (marks p).Valid :=
  (frames_valid p).mono ⟨Finset.Subset.refl _, (by simp)⟩

def Post.pure (p : Post a) : Frame a := ⟨{p.z}, ∅⟩

section
variable (t : Post a)

@[simp] lemma Post.mark_pure : t.pure.mark = {t.z} := rfl
@[simp] lemma Post.slots_pure : t.pure.slots = ∅ := rfl
@[simp] lemma Post.axes_pure : t.pure.axes = {t.z} := by simp [pure]

lemma Post.pure_le : t.pure ≤ t.fr := Frame.le_iff.mpr (by simp)

@[simp] lemma Post.valid_pure : t.pure.Valid := t.valid.mono t.pure_le

lemma Post.ok_pure (hw : 0 < w) : t.pure.OK (w • t.sq) :=
  ⟨t.valid_pure, by rw [t.axes_pure]; exact t.width_sq.rat_smul _,
   t.pd_sq.rat_smul hw⟩

lemma Post.row_pure : t.pure.Row (QMat.unitRow t.z) :=
  t.valid_pure.row_unitRow (by simp)
end

lemma marks_eq_sup (p : ι → Post a) : marks p = Finset.univ.sup (fun i => (p i).pure) := by
  apply Frame.ext
  · simp [Frame.mark_finset_sup, frames]
  · ext; simp [Frame.slots_finset_sup]

lemma Spread.pure_apart (hp : Spread p) :
    Set.Pairwise (Finset.univ : Finset ι) (fun i j => (p i).pure.Apart (p j).pure) :=
  fun _ _ _ _ h => (hp h).mono (p _).pure_le (p _).pure_le


variable [T.CoreBridge] [W.Coords] (M : Mix T W a) [M.Core] [MarkerAPI]

lemma obj_pure (t : Post a) (hw : 0 < w) :
    M.obj t.pure (w • t.sq) = W.unary t.z w := by
  rw [t.sq_eq]
  exact M.obj_axis t.color_z hw

lemma obj_marks (hp : Spread p) (hw : 0 < w) :
    M.obj (marks p) (w • HMat.diagId (frames p).mark) =
      Finset.univ.ten (fun j => W.unary (p j).z w) := by
  rw [← hp.sq_sum, Finset.smul_sum, marks_eq_sup,
    M.obj_sum (fun j _ => (p j).ok_pure hw) hp.pure_apart]
  exact Finset.ten_congr' (fun j _ => M.obj_pure (p j) hw)

variable [T.Laws] [M.Energy] [M.Transfer] [PacketAPI]

omit [PacketAPI] in
lemma hpacket_pure (t : Post a) (hw : 0 < w) (P r) :
    M.hpacket t.pure (w • t.sq) t.z P r = W.jet T.E t.z w P r := by
  rw [t.sq_eq]
  exact M.hpacket_axis t.color_z hw _ _

omit [PacketAPI] in
lemma bpacket_pure (t : Post a) (hw : 0 < w) (P r) :
    M.bpacket t.pure (w • t.sq) t.z P r =
      (W.η.ob (W.unary t.z w)).perp (W.jet T.E t.z w P r) := by
  rw [t.sq_eq]
  exact M.bpacket_axis t.color_z hw _ _

variable [DecidableEq ι]

lemma hpacket_marks (hp : Spread p) (hw : 0 < w) (i : ι) (P r) :
    M.hpacket (marks p) (w • HMat.diagId (frames p).mark) (p i).z P r =
      Finset.univ.ten (fun j =>
        if i = j then W.jet T.E (p j).z w P r
        else (W.η.ob (W.unary (p j).z w)).full) := by
  rw [← hp.sq_sum, Finset.smul_sum, marks_eq_sup, hpacket,
    M.packets.packet_sum (fun j _ => (p j).ok_pure hw) hp.pure_apart
      (Finset.mem_univ i) (p i).row_pure]
  apply Finset.ten_congr'
  intro j _
  split
  · subst j
    exact M.hpacket_pure (p i) hw _ _
  · rw [M.obj_pure _ hw]

lemma bpacket_marks [BackAPI] (hp : Spread p) (hw : 0 < w) (i : ι) (P r) :
    M.bpacket (marks p) (w • HMat.diagId (frames p).mark) (p i).z P r =
      Finset.univ.ten (fun j =>
        if i = j then (W.η.ob (W.unary (p j).z w)).perp (W.jet T.E (p j).z w P r)
        else (W.H (W.unary (p j).z w)).full) := by
  rw [← hp.sq_sum, Finset.smul_sum, marks_eq_sup, bpacket,
    M.packets.dualPacket_sum (fun j _ => (p j).ok_pure hw) hp.pure_apart
      (Finset.mem_univ i) (p i).row_pure]
  apply Finset.ten_congr'
  intro j _
  split
  · subst j
    exact M.bpacket_pure (p i) hw _ _
  · rw [H, M.obj_pure _ hw]

end OAI.NumberTheory.BSD.RADCOM.Mix
