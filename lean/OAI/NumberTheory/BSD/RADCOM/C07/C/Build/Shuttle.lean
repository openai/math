module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.System
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Loop
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Hom
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.FocusProof
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Killed

/-!
# Vertical shuttle assembly

Assume the basic boxes and projections are represented by
cables. Construct the bench data.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid.Setup.Pin
open Sheet Arr
open scoped Quaternion

variable [EvalTheory] {T : Tower} {W : Coh} [W.Coords] {P : GoodSet}
  [W.RRegular P] {Γ : Setup T W P}

public abbrev cross (s : Γ.Pin) (A B : Box) (c : Widths) : W.C.Arr :=
  (s.phase c).fam.cross Γ.p Γ.d A B s.w

variable [T.CoreBridge]

/-- Basic cable existence. -/
public structure Strung (s : Γ.Pin) : Prop extends valid : s.Valid where
  obj (B) {c} : Above 0 c → (s.cable B).obj c = s.obj B c
  sound (B) : (s.cable B).Sound (Γ.place.Flat Γ.d) {s.y} 0
  grows (B) : (s.cable B).Grows Γ.ω.len s.y
  comm {c} : Above 0 c → (s.phase c).Commutes
  compatible {c} : Above 0 c →
    (s.phase c).Compatible (c s.y) (s.v.q.axes (s.width c) s.y)
  cross {A B} : Box.Cross Γ.p Γ.d A B → (s.cable A).Epic (s.cable B) 0 (s.cross A B)
  mask (B) {m} : MeasurableSet m → (s.cable B).Hom (s.cable B) 0 (s.loc B m)
  packet (B g) : ∃ Q : Cable T W.C,
    Q.Sound (Γ.place.Flat Γ.d) {s.y} 1 ∧ (s.cable B).Hom Q 1 (s.proj B g)

omit [EvalTheory] in
lemma lift {m : Mask} (h : MeasurableSet m) :
    MeasurableSet (Z.s ⁻¹' m : Set (Z ⊤)) := h.preimage Z.continuous_s.measurable

abbrev action (s : Γ.Pin) (B : Box) (m : Masks) (c : Widths) : W.C.Arr :=
  (s.phase c).loop Γ.p Γ.d B s.w (Z.s ⁻¹' m.1) (Z.s ⁻¹' m.2)

namespace Strung

variable {s : Γ.Pin} (h : s.Strung) (B : Box)
include h

local notation "early" A:arg => Box.early A Γ.p Γ.d

lemma action_hom {m} (hm : Borel m) :
    (s.cable (early B)).Hom (s.cable B) 0 (s.action B m) :=
  (h.mask B hm.1).comp ((h.cross (B.cross_mid ..)).toHom.comp
    ((h.mask _ hm.2).comp (h.cross (B.cross_early ..)).toHom))

section

variable {lo hi : T.E.dyadic → T.E.dyadic} (ha : Γ.Adjacent lo hi)

/-- Shuttle landing at B. -/
def shuttle : Shuttle T W.C T.E.dyadic where
  src := s.cable (early B)
  out := s.cable B
  aux := s.cable (early (early B))
  pkt j := (h.packet B (lo j)).choose
  act := s.action B
  sep := s.action (early B)
  r := s.cross (early (early B)) (early B)
  read j := s.proj B (lo j)
  sector j c := W.project (ha.sector j).choose (s.proj B (lo j) c).tgt

lemma proj_local (g c) : Γ.place.Local (s.proj B g c).tgt := by
  rw [proj, Ob.tgt_proj]
  exact (Γ.place.local_red h.pos.le _).quot _

lemma sector_hom (j) :
    ((h.shuttle B ha).pkt j).Hom ((h.shuttle B ha).pkt j) 1
      ((h.shuttle B ha).sector j) := by
  have tgt {c} (hc : Above 1 c) :
      ((h.shuttle B ha).pkt j).obj c = (s.proj B (lo j) c).tgt :=
    ((h.packet B (lo j)).choose_spec.2.on hc).tgt.symm
  constructor
  · intro c hc
    rw [tgt hc]; exact W.project_on ..
  · intro c i q r hc hq _
    exact (W.project_natural _ (h.proj_local ..) (h.proj_local ..)
      (by rw [← tgt hc, ← tgt (hc.step _ hq.le)]; exact Cable.map_on ..)).symm

variable [PhaseRF.LocalTheory]

lemma swift [PhaseRF.BridgeTheory] :
    (h.shuttle B ha).Valid Γ.d Γ.ω s.y where
  src := h.sound _
  out := h.sound _
  aux := h.sound _
  src_grows := h.grows _
  out_grows := h.grows _
  act := h.action_hom B
  add {c} hc := by
    have hv := (h.compatible (hc.mono zero_le_one)).valid
    exact {
      left := fun ha hb _ hd => hv.loop_union_left h.mem h.pos (lift ha) (lift hb)
        (hd.preimage _) _ _ _
      right := fun _ hb hc hd => hv.loop_union_right h.mem h.pos (lift hb) (lift hc)
        (hd.preimage _) _ _ _
    }
  sep := h.action_hom _
  r := h.cross (.of_le (Box.le_early ..))
  same hc hm := by
    have hc' := hc.mono zero_le_one
    exact (h.compatible hc').valid.loop_same h.mem h.pos (h.comm hc')
      (lift hm.1) (lift hm.2) B s.w
  diff hc hm hn dsp := by
    have hc' := hc.mono zero_le_one
    dsimp only [shuttle]
    rw [h.obj _ hc', h.obj _ hc']
    exact (h.compatible hc').valid.loop_diff h.mem h.pos (h.comm hc')
      (lift hm.1) (lift hm.2) (lift hn.1) (lift hn.2)
      (dsp.imp (·.preimage _) (·.preimage _)) B s.w
  pkt j := (h.packet B (lo j)).choose_spec.1
  read j := (h.packet B (lo j)).choose_spec.2
  packet hm hc _ e i :=
    (h.compatible (hc.mono zero_le_one)).packetSplit h.mem h.pos h.toValid.good_p B s.w
      (lift hm.1) (lift hm.2) (by rw [e]; simp) (i.trans ⟨lo,ha.injective⟩)
  sector := h.sector_hom B ha
  sector_rank hc j := by
    dsimp only [shuttle]
    rw [← ((h.packet B (lo j)).choose_spec.2.on hc).tgt]
    exact Γ.ω.len_im_project_of_mem (h.proj_local ..) (ha.sector j).choose_spec.1

lemma visible {a b} (w : s.Lit B a b) :
    (h.shuttle (early B) ha).Visible Γ.ω s.y a.s b.s := by
  obtain ⟨c,hc,hw⟩ := w
  refine ⟨c s.y,hc s.y,?_⟩
  intro c' hc' e m n hm hn h1 h2
  have eq : s.phase c' = s.phase c := by
    simp only [Pin.phase, Pin.width, diag_singleton, e]
  apply (h.compatible hc').valid.bright h.mem h.pos (h.comm hc')
    (lift hm.measurableSet) (lift hn.measurableSet)
  rw [eq]
  exact hw (hm.preimage Z.continuous_s) (hn.preimage Z.continuous_s) h1 h2

end

end Strung

/-! Kernel implications under post/precomposition in the vertical factor. -/

omit [EvalTheory] in
lemma post {C : Sheet} [C.Tensor] {q k a b : C.Arr}
    (hq : q.ker ≤ (a*b).ker) (e : k.src = a.tgt) :
    q.ker ≤ ((k ⊚ a)*b).ker := by
  have eq : (k ⊚ a)*b = (k * b.tgt.id) ⊚ (a*b) := by
    rw [← comp_mul_comp e.symm (by simp), id_comp rfl]
  rw [eq]
  exact hq.trans (ker_le_ker_comp ..)

omit [EvalTheory] in
lemma pre {C : Sheet} [C.Tensor] {q u a b : C.Arr} {X Y}
    (hq : q.ker ≤ (a*b).ker) (e : q.src = X * Y)
    (h1 : a.src = X) (h2 : b.src = Y) (h3 : u.tgt = X) :
    (q ⊚ (u*Y.id)).ker ≤ ((a ⊚ u)*b).ker := by
  have eq : (a ⊚ u)*b = (a*b) ⊚ (u * Y.id) := by
    rw [← comp_mul_comp (h3.trans h1.symm) (by simp [h2]), comp_id h2]
  rw [eq]
  rwₒ [ker_comp, ker_comp]
  exact comap_mono _ hq

namespace Strung

variable {s : Γ.Pin} (h : s.Strung) (ports : Γ.HasPorts) (B : Box)
  {lo hi : T.E.dyadic → T.E.dyadic} (ha : Γ.Adjacent lo hi)
include h ports

local notation "srcB" => Box.early B Γ.p Γ.d
local notation "midB" => Box.mid B Γ.p Γ.d

lemma left [PhaseRF.BridgeTheory] {z} (hz : z % 8 = 0)
    {L : Rail T W.C T.E.dyadic} (hl : L.Horizontal Γ.d Γ.ω z lo) :
    Linked Γ.d Γ.ω Γ.Y.c s.y z (h.shuttle B ha) L Prod.fst := by
  filter_upwards [ports.offer h.valid srcB hz, Filter.eventually_ge_atTop 1]
    with b p hb
  obtain ⟨f,hf,cost,ker⟩ := p
  refine ⟨f,by rw [hl.src]; exact hf,cost,?_⟩
  intro c hc m hm j
  have hc₀ := (hc.mono hb).mono zero_le_one
  obtain ⟨k,src,eq⟩ := (h.compatible hc₀).low h.mem h.pos h.toValid.good_p
    B s.w (h.comm hc₀) (lift hm.1) (lift hm.2) (lo j) (ha.sector j).choose
  change (h.shuttle B ha).signal j m c =
    k ⊚ s.proj srcB (lo j) c ⊚ s.loc srcB m.1 c at eq
  rw [eq, hl.read (hc.mono hb)]
  exact post (ker hc hm.1 (lo j)) (by rw [tgt_comp]; exact src)

lemma right {z} (hz : z % 8 = 0)
    {H : Rail T W.C T.E.dyadic} (hh : H.Horizontal Γ.d Γ.ω z hi) :
    Linked Γ.d Γ.ω Γ.Y.c s.y z (h.shuttle B ha) H Prod.snd := by
  filter_upwards [ports.offer h.valid midB hz, Filter.eventually_ge_atTop 1]
    with b p hb
  obtain ⟨f,hf,cost,ker⟩ := p
  have hb₀ := zero_le_one.trans hb
  let f' : Mask → Port T W.C := fun m =>
    { tgt := (f m).tgt
      q := fun c => (f m).q c ⊚ (s.cross srcB midB c * (Γ.horiz z).id c) }
  have cr := (h.cross (B.cross_early ..)).mono hb₀
  refine ⟨f', ?_, ⟨cost.bound⟩, ?_⟩
  · intro m hm
    rw [hh.src]
    exact ⟨(hf m hm).tgt, (hf m hm).q.comp (cr.mul ((Γ.horiz z).epic_id b))⟩
  intro c hc m hm j
  obtain ⟨k,src,eq⟩ := (h.compatible (hc.mono hb₀)).high h.mem h.pos
    B s.w (lift hm.1) (ha.sector j).choose_spec.2 (Z.s ⁻¹' m.2)
  change (h.shuttle B ha).signal j m c =
    k ⊚ (s.proj midB (hi j) c ⊚ s.loc midB m.2 c) ⊚ s.cross srcB midB c at eq
  rw [eq, hh.read (hc.mono hb)]
  apply post _ (by rw [tgt_comp, tgt_comp]; exact src)
  have ty := (h.mask midB hm.2).on (hc.mono hb₀)
  exact pre (ker hc hm.2 (hi j))
    ((hf _ hm.2).q.on hc).src (by rw [src_comp, ty.src])
    (Ob.src_proj ..) (cr.on hc).tgt

end Strung

public lemma shuttle_of_strung [PhaseRF.BridgeTheory] [PhaseRF.LocalTheory]
    (hs : ∀ s : Γ.Pin, s.Valid → s.Strung)
    (ports : Γ.HasPorts) :
    Γ.HasShuttle where
  get {s} hv {B} _ _ w _ _ ha _ _ hx hz _ _ hl hh := by
    have h := hs s hv
    exact ⟨_, h.swift _ ha, h.visible B ha w, h.left ports _ ha hx hl, h.right ports _ ha hz hh⟩

end OAI.NumberTheory.BSD.RADCOM.Braid.Setup.Pin
