module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Panel
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Spectator
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI

/-!
# The calibration coupon, pieces and spectators

The cut is the calibration kernel, swapped. The piece cut is given by
further masking by the bucket. After rebasing the swapped cut is the
spectator cut for exactly this coupon.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Pen Filter
open scoped Quaternion

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {G : QGroup}

open PhaseV HMat

namespace Panel

variable {y : Finset ℕ} {x : ℕ} (g : Panel T y x)
variable {v : PhaseV T W P G} {m : Set (Z G)} {c u d : HMat ℕ}

variable {K : ℝ}

section
variable [T.CoreBridge]

def stencil (v : PhaseV T W P G) (m : Set (Z G)) :=
  uncurryBox (dpDom {g.z}) (dpDom {x}) fun c u =>
    (((g.hor W).obj c).swap (v.q.gS (u+g.b) g.B g.w)).comap (g.ker v m ((u+g.b)+c))

abbrev ticket (v : PhaseV T W P G) (m : Set (Z G)) :=
  g.coupon (g.stencil v m)

lemma swapped : g.Swapped v m (g.stencil v m) :=
  fun _ _ hc hu _ => by
    rw [stencil, uncurryBox_add (dp_grid _).toWidths (dp_grid _).toWidths
    g.sep _ hc.mem hu.mem]

end

variable [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] [MaskTheory]
  (h : Ready v y K)
include h

lemma cut_piece {n} (hm : MeasurableSet m) (hn : MeasurableSet n)
    (hc : c.DP {g.z}) (hu : u.DP {x}) (hd : c+u ∈ g.grid) :
    let X := g.stencil v m (c+u)
    let f := ((g.hor W).obj c).id * v.proj (u+g.b) g.B g.w n
    f.comap X = g.stencil v (m ∩ n) (c+u) ∧ f.map X ≤ X := by
  let H := (g.hor W).obj c
  let Q := v.q.gS (u+g.b) g.B g.w
  let P := v.proj (u+g.b) g.B g.w n
  have pon : P :ₒ Q ⟶ Q := v.proj_on ..
  let d := u+g.b+c
  have eq : P * H.id = v.mask {g.z} g.B g.w n d :=
    ((h.masks.maskLaw h.valid h.good g.cal.room).dp (g.vert hu) hc hn g.B g.w).symm
  dsimp only
  rw [← g.swapped hc hu hd, ← g.swapped (m := m ∩ n) hc hu hd]
  have pd := ((g.vert hu).add_union hc).toPD
  have law := g.cal.masked h.valid h.masks h.good hm
  constructor
  · change (H.id * P).comap ((H.swap Q).comap (g.ker v m d)) = _
    rwₒ [← Arr.comap_comp, Ob.swap_nat_on (show H.id :ₒ H ⟶ H by wt) pon, Arr.comap_comp, eq]
    exact congrArg _ (law.piece hn pd g.w)
  · change (H.id * P).map ((H.swap Q).comap (g.ker v m d)) ≤
      (H.swap Q).comap (g.ker v m d)
    rwₒ [Ob.comap_swap, ← Arr.map_comp, ← Ob.swap_nat_on pon (show H.id :ₒ H ⟶ H by wt), Arr.map_comp, eq]
    exact Arr.map_mono _ (law.stable hn pd g.w)

variable [VMark.JointTheory] [Coh.MarkerAPI]

lemma ker_le (hm : MeasurableSet m) (hc : c.DP {g.z}) (hu : u.DP {x})
    (hd : c+u ∈ g.grid) :
    g.ker v m ((u+g.b)+c) ≤
      (v.q.gS (u+g.b) g.B g.w * (g.hor W).obj c).full := by
  have hf := g.arm_ok h
  rw [← g.match_obj h hf hu, ← (g.joint h hf).obj hu.mem hc.mem,
    show u+g.b+c = c+u+g.b by abel, add_comm u c]
  exact (g.cal.flat h.valid h.masks h.good hm g.w).le (g.grid_cal h hd)

end Panel

namespace Drill
open Panel
variable [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] [MaskTheory]
variable (p : Drill T W P G) (good : ∀ q ∈ P, T.E.Good q)
  {U : W.N.Ob} {R : RStep T W P p.r U} {m : Set (Z G)}

omit [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] [MaskTheory] in
lemma ready (good : ∀ q ∈ P, T.E.Good q) : Panel.Ready p.v p.y p.K := ⟨p.valid,p.masks,good⟩

def Spare := ∀ z, z % 8 = 0 → z ≠ p.r.a ∧ z ≠ p.r.b

section Active

variable (g : Panel T p.y p.x)

abbrev vote := p.voter g.b
abbrev slot := W.gv P (.slot g.B g.w)

include good

lemma piece {c u : HMat ℕ} (hm : MeasurableSet m)
    (hc : c.DP {g.z}) (hu : u.DP {p.x}) (hd : c+u ∈ g.grid) (j i) :
    let t := g.ticket p.v m
    let n := p.bucket j ⁻¹' {i}
    (t.piece (p.slot g) (p.vote g) j i).cut (c+u) = (g.ticket p.v (m ∩ n)).cut (c+u) ∧
      (t.pieceMap (p.slot g) (p.vote g) j i (c+u)).map (t.cut (c+u)) ≤ t.cut (c+u) := by
  let t := g.ticket p.v m
  have map :
      t.pieceMap (p.slot g) (p.vote g) j i (c+u) =
        ((g.hor W).obj c).id * p.v.proj (u+g.b) g.B g.w (p.bucket j ⁻¹' {i}) := by
    unfold Coupon.pieceMap
    refine (uncurryBox_add (dp_grid _).toWidths (dp_grid _).toWidths
      g.sep _ hc.mem hu.mem).trans ?_
    rw [← p.voter_slot hu g.passive j i g.B g.w]
    rfl
  dsimp only [Coupon.piece]
  rw [map]
  exact g.cut_piece (p.ready good) hm (p.piece_meas ..) hc hu hd

variable [VMark.JointTheory] [Coh.MarkerAPI] [Laws]

lemma valid_ticket (sp : p.Spare) (hm : MeasurableSet m) :
    (g.ticket p.v m).Valid (p.slot g) (p.vote g) := by
  have h := p.ready good
  have arm := g.arm_ok h
  have st := g.stage arm (g.stencil p.v m)
  have z : (g.ticket p.v m).Z.supp = {g.z} := g.hor_supp
  refine ⟨st.left,by simp [z],?_,st.grid,st.nonempty,st.subset,
    (g.exhibits h arm hm g.swapped).flat st,?_⟩
  · rw [z]; intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨g.cal.color,g.cal.ne.symm,sp _ g.cal.mod⟩
  · intro j i d hd
    obtain ⟨c,u,hc,hu,rfl⟩ := g.split hd
    exact (p.piece good g hm hc hu hd j i).2

def patch (Y : Tests T W.N) (m : Set (Z G)) (j : ℕ) : ℍ :=
  ∑ i, p.r.q j i * g.cross Y p.v (m ∩ p.bucket j ⁻¹' {i})

lemma ticket_patch [Eul.GramTheory] (hm : MeasurableSet m) {Y : Tests T W.N}
    (hy : Y.g.Good) :
    (g.ticket p.v m).patch (p.slot g) Y.g (p.vote g) g.point g.z = p.patch g Y m := by
  funext j
  unfold patch Coupon.patch
  refine Finset.sum_congr rfl (fun i _ => congrArg (p.r.q j i * ·) ?_)
  have h := p.ready good
  refine g.read (X := ((g.ticket p.v m).piece (p.slot g) (p.vote g) j i).cut)
    h hy (g.arm_ok h) (hm.inter (p.piece_meas ..)) ?_
  intro c u hc hu hd
  rw [(p.piece good g hm hc hu hd j i).1]
  exact g.swapped hc hu hd

end Active

variable [VMark.JointTheory] [Coh.MarkerAPI] [SpectatorTheory]
variable {x : ℕ} (g : Panel T p.y x)

include good

lemma swapped_spect (s : p.Sound R) (hm : MeasurableSet m) :
    g.Swapped (p.after R) m ((g.ticket p.v m).spect (W.νη.ob U)).cut := by
  intro c u hc hu hd
  let H := (g.hor W).obj c
  let Q := p.v.q.gS (u+g.b) g.B g.w
  let N := W.νη.ob U
  let d := u+g.b+c
  have obj : (p.after R).q.gS (u+g.b) g.B g.w = Q * N :=
    W.ob_gv_star ..
  have braid :
      (Q.id * N.swap H).map (g.ker (p.after R) m d) = g.ker p.v m d * N.full :=
    SpectatorTheory.masked p.valid s.valid p.masks s.masks good g.cal.room
      g.cal.pairing g.cal.signed g.cal.valid (g.vert hu) hc hm hm U rfl rfl
  have le : g.ker p.v m d ≤ (Q * H).full :=
    g.ker_le (p.ready good) hm hc hu hd
  rw [obj]
  change (H.swap (Q*N)).comap (g.ker (p.after R) m d) =
    g.stencil p.v m (c+u) * N.full
  rw [← g.swapped hc hu hd]
  rwₒ [Ob.comap_swap, Ob.comap_swap, Ob.swap_mul_left, Arr.map_comp, braid,
    Arr.map_mul_cut, Ob.map_id, inf_idem]

end Drill
end OAI.NumberTheory.BSD.RADCOM.Rot
