module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Move.Compat
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Spectator
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetMap
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map

/-!
# Transport of vertical markers: masked kernels

Exact functors `L` (vertical) and `M` (horizontal) related by a splitting
of L(XY) as L(X)M(Y). We also require horizontal compatibility of M.
On vertical data we need only identify the vertical fiber, subbox
restriction, packets via L.

Then at a DP width the induced scaling lattice homomorphism carries
the net; hence all events, hence the masked kernels if the vertical
projector also transfers. In particular this works with a vertical
spectator, even when the vertical pencil changes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseV.Move

open Sheet Arr Cones OAI.NumberTheory.HeckeWeil.AR

variable {W U : Coh} [W.Coords] [U.Coords] {T : Tower}
  {P : GoodSet} [W.RRegular P] [U.RRegular P] {G G' : QGroup}

abbrev hz (W : Coh) [W.Coords] (T : Tower) (C : HMat ℕ) : W.G.Ob :=
  W.η.ob (W.horiz T.E C)

structure Tail (T : Tower) [T.CoreBridge] (L M : W.G.Map U.G) [L.PP] [M.PP]
    (φ : W.G.Ob → W.G.Ob → U.G.Arr) : Prop where
  on (X Y) : φ X Y :ₒ L.ob (X * Y) ⟶ L.ob X * M.ob Y
  iso (X Y) : (φ X Y).Iso
  nat (f g : W.G.Arr) : φ f.tgt g.tgt ⊚ L.arr (f * g) = (L.arr f * M.arr g) ⊚ φ f.src g.src
  mul {X Y : W.G.Ob} {x y} : x ≤ X.full → y ≤ Y.full →
    (φ X Y).map (L.cut (x * y)) = L.cut x * M.cut y
  scale : ∃ k, 0 ≤ k ∧ ∀ (X : W.G.Ob) (x), x ≤ X.full → len (L.cut x) = k * len x
  hz_ob {C z} : HMat.DP C z → M.ob (hz W T C) = hz U T C
  hz_arr {C C' z t} : HMat.DP C z → HMat.DP C' z → t ∈ T.H (C' - C) →
    M.arr (W.η.arr (W.mark T C C' t)) = U.η.arr (U.mark T C C' t)
  jet {C z i} : HMat.DP C z → i ∈ z → color i = .E →
    ∀ g b, M.cut (W.hdy T.E .E C i g b) = U.hdy T.E .E C i g b

structure Fiber (L : W.G.Map U.G) [L.PP] {E}
    (q : PacketRF W P E) (q' : PacketRF U P E) : Prop where
  ob (A B w) : L.ob (q.gS A B w) = q'.gS A B w
  res (A B D w) : L.arr (W.η.arr ((q.rf A).res B D w)) = U.η.arr ((q'.rf A).res B D w)
  axes (A i B w g b) : L.cut (q.axes A i B w g b) = q'.axes A i B w g b

namespace Tail

variable {L M : W.G.Map U.G} [L.PP] [M.PP] [L.Total] [M.Total]
  {φ : W.G.Ob → W.G.Ob → U.G.Arr}
variable {v : PhaseV T W P G} {u : PhaseV T U P G'}
  {A C : HMat ℕ} {y z : Finset ℕ} {c c' K K' : ℝ}

section

variable [T.CoreBridge] (t : Tail T L M φ)
  (f : Fiber L v.q u.q) (hc : C.DP z)
include t f hc

omit [M.Total] in
lemma scaleNet (A B w) :
    ∃ k, ScaleOn ⊥ ((v.loom A C).net B w).hi len ⊥ ((u.loom A C).net B w).hi len
      ((φ (v.q.gS A B w) (hz W T C)).map ∘ L.cut) k := by
  obtain ⟨k, hk, h⟩ := t.scale
  change ∃ k, ScaleOn ⊥ (W.η.ob (v.q.S A B w * _)).full _
    ⊥ (U.η.ob (u.q.S A B w * _)).full _ _ k
  rwₒ [W.η.ob_mul, U.η.ob_mul]
  change ∃ k, ScaleOn _ _ _ ⊥ (u.q.gS A B w * hz U T C).full _ _ k
  rw [← t.hz_ob hc, ← f.ob]
  refine ⟨1 * k, ((t.iso ..).scaleOn (t.on ..)).comp ?_⟩
  exact {
    lo := L.cut_bot
    hi := L.cut_fullT _
    inf hx hy := L.cut_infT hx.2 hy.2
    sup _ _ := L.cut_sup ..
    nonneg := hk
    scale hx := by simpa using h _ _ hx.2
  }

private lemma carries [Coh.HJetAPI] (hv : v.Valid y c K) (ha : A.DP y)
    (room : VMark.Room .E y z) (B w) :
    ((v.loom A C).net B w).Carries ((u.loom A C).net B w) B (.diag y z A C)
      ((φ (v.q.gS A B w) (hz W T C)).map ∘ L.cut) where
  lo := (t.scaleNet f hc A B w).choose_spec.lo
  hi := (t.scaleNet f hc A B w).choose_spec.hi
  box D _ := by
    have h : W.η.arr ((v.q.rf A).res B D w) :ₒ v.q.gS A B w ⟶ v.q.gS A D w :=
      W.η.arr_on ((W.isRF (v.q.X A)).valid.res B D w)
    change (φ _ _).map (L.cut ((W.η.arr ((v.q.rf A).res B D w)).ker *
      (hz W T C).full)) = _
    rwₒ [t.mul, L.cut_kerT, f.res, M.cut_fullT, t.hz_ob hc]
    rfl
  y i hi g b := by
    change (φ _ _).map (L.cut (v.q.axes A i B w g b * (hz W T C).full)) = _
    rw [t.mul (axes_le hv ha hi B w g b) le_rfl, f.axes, M.cut_fullT, t.hz_ob hc]
    rfl
  z i hi g b := by
    have h : W.hdy T.E .E C i g b ≤ (hz W T C).full :=
      W.hjet_le T.E hc hi (room.color hi) _ _
    change (φ _ _).map (L.cut ((v.q.gS A B w).full * W.hdy T.E .E C i g b)) = _
    rw [t.mul le_rfl h, t.jet hc hi (room.color hi), L.cut_fullT, f.ob]
    rfl

end

attribute [local wt] src_proj tgt_proj

lemma masked [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] [U.TorComplete]
    [VMark.PECTheory] [MaskTheory] [Coh.HJetAPI]
    (t : Tail T L M φ) (f : Fiber L v.q u.q)
    (hv : v.Valid y c K) (hu : u.Valid y c' K') (hm : v.Masks y) (hm' : u.Masks y)
    (good : ∀ p ∈ P, T.E.Good p) (room : VMark.Room .E y z)
    {m : Pairing T.E.dyadic} {B} {e : Event}
    (pair : m.Valid y z) (signed : m.Signed) (he : e.Valid B m.s)
    (ha : A.DP y) (hc : C.DP z) {w S S'} (hs : MeasurableSet S) (hs' : MeasurableSet S')
    (proj : L.arr (v.proj A B w S) = u.proj A B w S') :
    (φ (v.q.gS A B w) (hz W T C)).map (L.cut (v.maskedKer z B w m e S (A+C))) =
      u.maskedKer z B w m e S' (A+C) := by
  have p := hv.pec good room
  have p' := hu.pec good room
  rw [maskedKer, maskedKer, Pi.sup_apply, Pi.sup_apply, L.cut_sup, Arr.map_sup]
  refine congrArg₂ _ ?_ ?_
  · rw [(p.events pair signed).dp he ha hc, (p'.events pair signed).dp he ha hc]
    exact ((p.loom ha hc pair signed).generic B w).map_event
      (t.carries f hc hv ha room B w) (t.scaleNet f hc A B w).choose_spec
      ((p'.loom ha hc pair signed).generic B w).isRank he
  · rwₒ [(hm.maskLaw hv good room).dp_ker ha hc hs,
      (hm'.maskLaw hu good room).dp_ker ha hc hs',
      t.mul, L.cut_kerT, proj, M.cut_fullT]
    rw [show W.η.ob (W.horiz T.E C) = hz W T C from rfl, t.hz_ob hc]

end Tail


lemma tail_right (T : Tower) [T.CoreBridge] (N : W.G.Ob) :
    Tail T N.tensorRight W.G.idMap (fun X Y => X.id * Y.swap N) where
  on X Y := by
    change _ :ₒ X * Y * N ⟶ X * N * Y
    wt
  iso X Y := by wt
  nat f g := by
    change _ ⊚ (f * g * N.id) = f * N.id * g ⊚ _
    rwₒ [mul_assoc f, mul_assoc f,
      ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id,
      Ob.swap_nat_of_tgt, Ob.src_id]
  mul {X Y x y} hx hy := by
    change Arr.map _ (x * y * N.full) = x * N.full * y
    rwₒ [mul_assoc, map_id_mul hx, Ob.map_swap_mul hy le_rfl, mul_assoc]
  scale := ⟨N.rk, N.rk_nonneg, fun X x hx => by
    rw [Ob.tensorRight_cut, x.len_mul hx le_rfl, N.len_full, mul_comm]⟩
  hz_ob _ := rfl
  hz_arr _ _ _ := rfl
  jet _ _ _ _ _ := rfl

lemma fiber_right (N : W.N.Ob) (v : PhaseV T W P G) :
    Fiber (W.νη.ob N).tensorRight v.q (v.right N).q where
  ob A B w := by
    change _ = W.η.ob (((v.toVMark.right N).q.rf A).S B w)
    rw [v.rf_right]
    exact (W.η.ob_mulT (v.q.S A B w) N.widen).symm
  res A B D w := by
    change _ = W.η.arr (((v.toVMark.right N).q.rf A).res B D w)
    rw [v.rf_right]
    change _ = W.η.arr (((v.q.rf A).res B D w) * N.widen.id)
    rw [W.η.arr_mulT, W.η.arr_idT]
    rfl
  axes _ _ _ _ _ _ := rfl

lemma tail_push [Coh.MarkerAPI] [Coh.HJetAPI] (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    (f : W.Strong U) [f.Coords] :
    Tail T f.g f.g (fun X Y => (f.g.ob (X*Y)).id) where
  on X Y := by rw [← f.g.ob_mulT]; wt
  iso _ _ := by wt
  nat _ _ := by rwₒ [← f.g.arr_mulT, id_comp, comp_id]
  mul hx hy := by
    rwₒ [← f.g.cut_mul, Ob.map_id, inf_eq_left.mpr]
  scale := ⟨1, zero_le_one, fun _ _ hx => by rw [one_mul]; exact f.len_cut hx⟩
  hz_ob hc := (f.eta_ob _).symm.trans (congrArg _ (f.ob_horiz T.E hc.toPD))
  hz_arr h₁ h₂ ht :=
    (f.eta_arr _).symm.trans (congrArg _ (f.arr_mark T h₁.toPD h₂.toPD ht))
  jet hc hi ci g b := f.cut_hjet T.E hc hi ci g b

lemma fiber_push [RFTransport] (f : W.Strong U) [f.Coords] (v : PhaseV T W P G) :
    Fiber f.g v.q (v.push f).q where
  ob A B w := by
    change _ = U.η.ob (((v.toVMark.push f).q.rf A).S B w)
    rw [v.rf_push]
    exact (f.eta_ob _).symm
  res A B D w := by
    change _ = U.η.arr (((v.toVMark.push f).q.rf A).res B D w)
    rw [v.rf_push]
    exact (f.eta_arr _).symm
  axes _ _ _ _ _ _ := rfl

lemma spectator [VMark.JointTheory] [VMark.PECTheory] [MaskTheory] [Coh.HJetAPI] :
    SpectatorTheory where
  masked := by
    intro T _ _ _ W _ _ P _ _ v _ u y z _ _ _ _
      hv hu hm hm' good room m B e pair signed he A C ha hc w S S' hs hs' N hq proj
    have d : A+C ∈ (v.slot z B w).dom := by
      rw [((hv.jointLaw room.disjoint).slot_pd B w).dom]
      exact (ha.add_union hc).toPD
    have x := (((hm.maskLaw hv good room).masked pair signed he hs).pec w).lex.le d
    change _ ≤ (W.η.ob ((v.slot z B w).obj (A+C))).full at x
    rw [(hv.pec good room).obj_dp ha hc, Loom.obj, W.η.ob_mulT] at x
    change _ ≤ (v.q.gS A B w * hz W T C).full at x
    have f : Fiber (W.νη.ob N).tensorRight v.q u.q := by rw [hq]; exact fiber_right _ v
    change ((v.q.gS A B w).id * (W.νη.ob N).swap (hz W T C)).map _ = _
    rwₒ [← (tail_right T _).masked f hv hu hm hm' good room pair signed he ha hc hs hs'
      proj.symm,
      Ob.tensorRight_cut, ← map_comp, ← id_mul_comp, Ob.swap_swap, ← Ob.id_mul, ← mul_assoc,
      Ob.map_id, inf_eq_left.mpr]

end OAI.NumberTheory.BSD.RADCOM.PhaseV.Move
