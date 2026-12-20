module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Knit
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Vertical
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.Pencil.Constant
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Check

/-!
# Packet compatibility after rebasing

Flat cuts on slices transport by the coupon law. For the packet
of any axis, at a depth less than width, use its flat cut
to get compatibility with the rebased action on the active slice
(and detection for the active packet). At greater depths the cut vanishes.
Compatibility for passive steps immediate.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot.Drill

open Sheet Pen Filter
open scoped Quaternion

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {G : QGroup}
variable (p : Drill T W P G)
variable {Y : Tests T W.G} {U : W.N.Ob} {l : Filter (RStep T W P p.r U)}
variable (R : RStep T W P p.r U)
variable {A A' d d' b b' : HMat ℕ}

open HMat

/-! Special case of coupon law for a flat cut. -/

variable [T.Laws] [Pen.Laws]

section
variable {D : Set (HMat ℕ)}

private lemma fine_one : (constant T (1 : W.G.Ob)).Fine :=
  ⟨constant_ex _,constant_linear _ _,⟨0,rfl⟩⟩

private lemma prod_eq {F : Pen T W.G} (hf : F.Fine) (hD : D ⊆ F.dom) :
    (((constant T 1).prod F).over D).EqOn (F.over D) D := by
  have hp := fine_one.product hf (by simp)
  have hz : 0 ∈ (constant T (1 : W.G.Ob)).dom := rfl
  constructor
  · intro d hd
    simpa using hp.obj hz (hD hd)
  · intro d d' s hd hd' hs
    simpa [fine_one.map_one hz, Ob.id_one] using hp.map hz hz (hD hd) (hD hd') (T.one_at 0) hs

private lemma event_flat (h : Series Y p.r U l) (hb : b.DP p.passive)
    (hg : Grid {p.x} D) (hne : D.Nonempty) (sub : D ⊆ dpDom {p.x}) {B w X}
    (hf : ((((p.voter b).pen).push (W.gv P (.slot B w))).over D).FlatCut X)
    (hs : ∀ j i d, d ∈ D →
      (p.v.proj (d+b) B w (p.bucket j ⁻¹' {i})).map (X d) ≤ X d) :
    ∀ᶠ R in l, ((p.leftG R b B w).over D).FlatCut (fun d => X d * (W.νη.ob U).full) := by
  let c : Coupon T W.G := ⟨constant T 1,D,X⟩
  have hv := p.voter_valid hb
  have hz : 0 ∈ c.Z.dom := rfl
  have hc : c.Valid (W.gv P (.slot B w)) (p.voter b) :=
    { fine := fine_one
      card := by simp [c]
      axes := by simp [c]
      grid := by simpa [c, hv.supp]
      nonempty := hne
      subset := fun _ hd => ⟨0,hz,_,sub hd,(zero_add _).symm⟩
      flat := hf.change (Set.Subset.refl D) (prod_eq (hv.pushT _) sub).symm
      stable := by
        intro j i d hd
        unfold Coupon.pieceMap
        rw [← zero_add d, uncurryBox_add fine_one.toWidths hv.toWidths
          (by simp) _ hz (sub hd), zero_add, p.voter_slot (sub hd) hb]
        simpa [c, Ob.id_one] using hs j i d hd }
  filter_upwards [h.fine hv,h.coupon hv hc] with R hf hr
  exact FlatCut.change hr.1 (Set.Subset.refl D)
    (prod_eq (hf.pushT _) (by simpa [R.dom]))

end

/-! Sliced packet compatibility. -/

def tail (b : HMat ℕ) (i : ℕ) (a : ℝ) :=
  dpDom {p.x} ∩ {d : HMat ℕ | d.Width {p.x} ∧ d+b ∈ VMark.packetTail p.y i a}

omit [T.Laws] [Pen.Laws] in
lemma mem_tail {i a} (hd : d.DP {p.x}) (hb : b.DP p.passive)
    (ha : a < (d+b).diagonal i) :
    d ∈ p.tail b i a :=
  ⟨hd,hd.width,(dp_add p.hx hd hb).width,d+b,⟨dp_add p.hx hd hb,ha⟩,le_rfl⟩

def Tails : Prop :=
  ∀ b i B w g a, HMat.DP b p.passive → i ∈ p.y → (p.tail b i a).Nonempty →
    Grid {p.x} (p.tail b i a) ∧
    ((p.leftG R b B w).over (p.tail b i a)).FlatCut
      (fun d => (p.after R).yKer B w i g a (d+b))

lemma tails (h : Series Y p.r U l) (hc : p.v.toVMark.PacketCuts p.y) :
    ∀ᶠ R in l, p.Tails R := by
  unfold Tails
  refine h.all fun b => h.all fun i => h.all fun B => h.all fun w => h.all fun g =>
    h.all fun a => h.imp fun hb => h.imp fun hi => h.imp fun hne => ?_
  have pec := hc.pec hi B w g a
  have dom : Domain p.y (VMark.packetTail p.y i a) := by
    have hd := pec.sound.domain
    change Domain p.v.V.supp _ at hd
    rwa [p.valid.pd.supp] at hd
  have hg : Grid {p.x} (p.tail b i a) :=
    ((unary_domain _).inter (dom.slice (Finset.singleton_subset_iff.mpr p.hx) b)).grid
  refine (p.event_flat (B := B) (w := w) (X := fun d => p.v.yKer B w i g a (d+b))
    h hb hg hne Set.inter_subset_left ?_ ?_).mono (fun _ hf => ⟨hg,hf⟩)
  · exact ((pec.flat.slice {p.x} b).over (D := p.tail b i a) Set.inter_subset_right).congr
      (fun _ hd => hc.dp hi (dp_add p.hx hd.1 hb) ..)
  · exact fun _ _ _ hd => p.masks.proj_packet (dp_add p.hx hd.1 hb) B w (p.piece_meas ..) hi g a

variable [PhaseV.OperationTheory]

namespace Action
variable {p R} (h : p.Action R)
include h

omit [Pen.Laws]

lemma fan (ha : A.DP p.y) {i} (hi : i ∈ p.y) (B w) :
    IsFan ⊥ ((p.after R).q.gS A B w).full (A.diagonal i) ((p.after R).q.axes A i B w) :=
  (h.twin_valid.full.fam (show (WallDom.rat p.y).Valid A from ⟨ha.on,ha.wallPD.rat⟩)
    ha.pd ha.diag B w).fan hi

lemma stable (ht : p.Tails R) {i} (hi : i ∈ p.y) (B w g a) :
    ((gv (p.after R) B w).over (dpDom p.y)).Stable ((p.after R).yKer B w i g a) := by
  have pd := h.gv_pd B w
  refine (dp_grid p.y).stable (fun _ ha => DP.diag ha) pd.ex.toAct pd.linear
    (by rw [pd.dom]; exact dpDom_subset_pdDom) ?_ ?_
  · intro A ha
    rw [h.gv_obj ha]
    exact ((h.fan ha hi B w).mem g a).2
  intro A j q s (ha : A.DP _) hj hq hs
  by_cases hjx : j = p.x
  · subst j
    rcases lt_or_ge a (A.diagonal i) with hsml|hbig
    · obtain ⟨d,b,hd,hb,rfl⟩ := dp_split p.hx ha
      have hm := p.mem_tail hd hb hsml
      obtain ⟨hg,hf⟩ := ht b i B w g a hb hi ⟨_,hm⟩
      have hm' := hg.step hm (Finset.mem_singleton_self _) hq.le
      rw [add_right_comm d b, h.gv_left_map hd hm'.1 hb (by simpa using hs)]
      exact hf.action hm hm' (by simpa using hs)
    · have f := h.fan ha hi B w
      have hz : (p.after R).yKer B w i g a A = ⊥ :=
        bot_unique ((f.anti g hbig).trans_eq (f.full g))
      rw [hz, Arr.map_bot]
      exact bot_le
  · rw [h.gv_step ha hj hjx hq hs]
    exact h.twin_valid.map_packet ha (ha.step hj hq.le) (by simpa using hs) hi B w g a

lemma valid (ht : p.Tails R) : (p.after R).toVMark.Valid p.y 1 p.K where
  pd := h.pd
  obj := h.obj
  full := h.twin_valid.full
  map_packet ha ha' hs hi B w g a := (h.stable ht hi B w g a).action ha ha' hs
  detect_packet := by
    intro A i q s t a ha hi hq hp hsml B w g
    change (gv (p.after R) B w).Detect _ _ _ _ _
    unfold Detect
    by_cases hix : i = p.x
    · subst i
      obtain ⟨d,b,hd,hb,rfl⟩ := dp_split p.hx ha
      have hm := p.mem_tail hd hb hsml
      obtain ⟨hg,hf⟩ := ht b _ B w g a hb hi ⟨_,hm⟩
      have hm' := hg.step hm (Finset.mem_singleton_self _) hq.le
      rw [add_right_comm d b, h.gv_left_map hd hm'.1 hb (by simpa using hp.left),
        h.gv_left_map hd hm'.1 hb (by simpa using hp.right)]
      exact hf.detect hm hm' ((Step.axis _).rat_smul hq.le) hp
    · rw [h.gv_step ha hi hix hq hp.left, h.gv_step ha hi hix hq hp.right]
      exact h.twin_valid.detect_packet ha hi hq hp hsml B w g

end Action

structure Sound : Prop extends p.Action R where
  valid : (p.after R).toVMark.Valid p.y 1 p.K
  masks : (p.after R).Masks p.y

lemma sound [T.Levels] [T.Bridge] [W.TorComplete] [VMark.VerticalTheory]
    (h : Series Y p.r U l) (good : ∀ q ∈ P, T.E.Good q) :
    ∀ᶠ R in l, p.Sound R := by
  filter_upwards [p.action h, p.after_masks h, p.tails h (p.valid.packetCuts good)]
    with R hr hm ht
  exact ⟨hr,hr.valid ht,hm⟩

end OAI.NumberTheory.BSD.RADCOM.Rot.Drill
