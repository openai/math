module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Join
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.SingleClosure
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Align.Condition
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Ren

/-!
# Alignment theorem

The pulses on a frame square are gaps on external squares of
the single pens extracted from the frame. Thus approximate alignment
and single-pen closure give exact alignment.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet Ori
open scoped Quaternion

variable {T : Tower} {C : Sheet} {F G P : Frame T C}

namespace Frame

section
variable {i j : Set Pos} {p q : Finset Pos} {u v : HMat ℕ}

lemma base_split (d : Disjoint p q) :
    u + v - base (p ∪ q) = (u - base p) + (v - base q) := by
  rw [base_union d,add_sub_add_comm]

lemma good_pd (a : (↑p : Set Pos) ⊆ i) (m : u ∈ (F.pd p).dom) :
    Good i (u - base p) :=
  (ok_sub_base.mpr m).good a

lemma Join.pdJoint [C.Linear KB] [C.Tensor] [C.Length]
    (h : Join i j F G P) (a : (↑p : Set Pos) ⊆ i) (b : (↑q : Set Pos) ⊆ j) :
    (P.pd (p ∪ q)).Joint (F.pd p) (G.pd q) := by
  have d := h.apart.disj a b
  refine ⟨marks_union .., ?_, ?_, ?_, ?_⟩
  · exact disjoint_marks d
  · intro u v hu hv; rw [mem_pd_dom,marks_union]; exact HMat.PD.add_union hu hv
  · intro u v hu hv
    rw [pd_obj,base_split d]
    exact h.obj (good_pd a hu) (good_pd b hv)
  · intro u u' v v' s t hu hu' hv hv' hs ht
    rw [pd_map,base_split d,base_split d]
    exact h.map (good_pd a hu) (good_pd b hv) (good_pd a hu') (good_pd b hv')
      (by simpa) (by simpa)

end

variable [T.Laws] [Pen.Laws] [C.Linear KB]

lemma peer_place {x y : Pos} {σ : Equiv.Perm ℕ} (rel : y.recopy σ = x)
    (hx : (F.pd {x}).PD x.face.supp)
    (hy : ((F.recopy σ).pd {y}).PD y.face.supp) :
    ((F.recopy σ).pd {y}).Peer (place (F.pd {x}) x.face y.face) := by
  have k := place_pd hx (show y.face.shape = x.face.shape by simp [← rel])
  have m : y.face.Maps x.face (recopyAxes σ) := rel ▸ y.maps _
  have eq := m.eqOn (y.face.maps_perm x.face)
  have rb : (base {y}).ren (recopyAxes σ) = base {x} := by
    rw [ren_base (by simp),Finset.image_singleton,rel]
  have ew {u : HMat ℕ} (hu : u ∈ ((F.recopy σ).pd {y}).dom) :
      (u - base {y}).ren (recopyAxes σ) =
      u.ren (y.face.perm x.face) - base {x} := by
    rw [HMat.ren_sub,rb,(hy.mem_iff.mp hu).on.ren_congr eq]
  refine .of_eqOn hy.fine k.fine (hy.supp.trans k.supp.symm)
    (fun _ hu => ⟨hu,k.mem (hy.mem_iff.mp hu)⟩) ?_ ⟨?_,?_⟩
  · rw [k.supp]; exact hy.cofinal
  · intro u hu; rw [pd_obj,recopy_obj,ew hu]; rfl
  · intro u v s hu hv hs
    rw [pd_map,recopy_map,ew hu,ew hv,T.ren_congr hs
      ((hy.mem_iff.mp hv).on.sub (hy.mem_iff.mp hu).on) eq]
    rfl

omit [Pen.Laws] in
lemma offset_pd {W : HMat ℕ} {s} (w : W.Width s) (p : 0 ≤ W) :
    (W + (1/2 : ℚ) • HMat.diagId s).PD s := by
  rw [add_comm]
  exact ((HMat.PD.diagId _).rat_smul (by norm_num)).add_nonneg w p

variable [C.Tensor] [C.Length] [C.Ab] [C.Compatible KB] [C.Biexact]

/-- Gap on an external square is a test on the frame square. -/
lemma Square.gap (sq : Square F P) {x y : Pos} (a : x ∈ cloud {0}) (b : y ∈ cloud {1})
    (rel : y.recopy secondPerm = x)
    {q} (test : x.face.Probes y.face q) :
    Ori.gap x.face y.face
      ((F.pd {x}).prod (place (F.pd {x}) x.face y.face)) q =
      x.face.test y.face q P.r := by
  have hx := sq.left.valid.pd (pos_sub a)
  have hy := sq.right.valid.pd (pos_sub b)
  have h := sq.ready.valid.pd (union_sub (pos_sub (.inl a)) (pos_sub (.inr b)))
  have eq : marks ({x} ∪ {y}) = x.face.supp ∪ y.face.supp := by
    rw [marks_union,marks_pos,marks_pos]
  rw [eq] at h
  rw [marks_pos] at hx hy
  have j := sq.pdJoint (pos_sub a) (pos_sub b)
  have d := j.disjoint
  rw [hx.supp,hy.supp] at d
  have peer := (Pen.Peer.joint_prod hx.fine hy.fine j h.fine).trans
    (hx.fine.peer.prod (peer_place rel hx hy) j.disjoint)
  have k := hx.prod (place_pd hx test.shape.symm) d
  apply test.congr
  intro W w p
  have z := offset_pd w p
  rw [← peer.rk (h.mem z) (k.mem z),pd_obj,SF.base,eq,add_sub_cancel_right]

end Frame

namespace Channel

def start (c : Color) (i : ℕ) := (plain c).point i 0
def edge (c : Color) (i : ℕ) := (start c i).face

lemma shape (c i) : (edge c i).shape = ⟨c,.M⟩ := by simp [edge,start]

lemma disjoint (c) : Disjoint (edge c 0).supp (edge c 1).supp :=
  Pos.disjoint.mpr (fun e => zero_ne_one (congrArg Pos.copy e))

lemma point_start (r : Channel) (i) : r.point i 0 = start r.src i := rfl

lemma probes_edge (r : Channel) : (edge r.src 0).Probes (edge r.src 1) r.phase := by
  rw [edge,edge, ← point_start, ← point_start]
  exact r.probes ..

variable [C.Linear KB] [C.Tensor] [C.Length]

/-- Gap for a channel's two standard edges. -/
def score (A : Pen T C) (r : Channel) :=
  Ori.gap (edge r.src 0) (edge r.src 1)
    (A.prod (place A (edge r.src 0) (edge r.src 1))) r.phase

lemma score_frame [T.Laws] [Pen.Laws] [C.Ab] [C.Compatible KB] [C.Biexact]
    (sq : Frame.Square F P) (r : Channel) :
    r.score (F.pd {start r.src 0}) = r.pulse 0 1 0 P.r := by
  rw [score,pulse,point_start,point_start,edge,edge]
  apply sq.gap
  · rfl
  · rfl
  · rfl
  · exact r.probes_edge

end Channel

open Filter Topology Channel

variable [C.Linear KB] [C.Tensor] [C.Length]

lemma anchors_of_lit {A : Color → Pen T C} (h : ∀ c, Single (edge c 0) (A c))
    (lit : Lit fun r => r.score (A r.src)) :
    Anchors T C := by
  intro c
  refine ⟨_,_,_,shape c 0,shape c 1,disjoint c,h c,?_,?_⟩
  · simpa only [score,src,phase] using lit.zero c
  · rintro rfl
    simpa only [score,src,phase] using lit.pos

variable [T.Laws] [C.Ab] [C.Rectangle] [C.Compatible KB] [C.Biexact]
  [C.ProductLength] [UPTheory] [C.Sat] [SingleClosure]

/-- If a lit target is a limit of single-pen gap scores, then aligned anchors exist. -/
lemma anchors_limit {A : Color → ℕ → Pen T C} (h : ∀ c i, Single (edge c 0) (A c i))
    {b} (lit : Lit b) (lim : ∀ r, Tendsto (fun i => score (A r.src i) r) atTop (𝓝 (b r))) :
    Anchors T C := by
  let U := Ultrafilter.of (atTop (α:=ℕ))
  choose X single conv using fun c => SingleClosure.realize U (by simp [shape]) (disjoint c) (h c)
  have e (r : Channel) : r.score (X r.src) = b r := by
    refine tendsto_nhds_unique ?_ ((lim r).mono_left (Ultrafilter.of_le _))
    unfold score Ori.gap
    apply r.probes_edge.tendsto
    intro W w p
    exact conv r.src _ (Frame.offset_pd w p)
  exact anchors_of_lit single ((funext e).symm ▸ lit)

variable [C.Ranked] [C.FullScale] [Splitting C] [Frame.Laws T C] [Frame.JoinLaws T C] [Pen.Laws]

lemma align (D : Disintegration T C) (seed : Seed T C) :
    Anchors T C := by
  obtain ⟨_, _, scene, lit⟩ := D.beacon seed
  obtain ⟨ε, _, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose G R good sq close using fun i => scene.approximate (pos i)
  have a (c : Color) (i : ℕ) : Single (edge c 0) ((G i).pd {start c 0}) :=
    (good i).single rfl
  refine anchors_limit a lit (fun r => ?_)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [lim.eventually (gt_mem_nhds hδ)] with i hi
  rw [score_frame (sq i), Real.dist_eq]
  exact (close i r).trans_lt hi

end OAI.NumberTheory.BSD.RADCOM.SF

namespace OAI.NumberTheory.BSD.RADCOM.Ori

open SF

public theorem alignTheory [Frame.Theory] [Frame.JoinTheory] [JointTheory]
    [SingleClosure] [Pen.Laws] : AlignTheory where
  anchors := fun T => fun C => fun seed => by
    have := Frame.Theory.build T C
    have := Frame.JoinTheory.build T C
    obtain ⟨D⟩ := JointTheory.exists_disintegration T C
    exact align D seed

end OAI.NumberTheory.BSD.RADCOM.Ori
