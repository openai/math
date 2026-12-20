module
public import OAI.NumberTheory.EllipticRank.Dense.Dial
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096

attribute [local trop_unfold] Params.Extra

namespace Params

lemma Live.offstage {z : Params} {s} (hs : z.Live s) : z.Extra s := by
  trop [z.ledge_gaps]

lemma Extra.ports {z : Params} {s} (hs : z.Extra s) : s.mu+1 ≤ z.ports := by
  trop [z.ports_bounds]

end Params

variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}

namespace Marquee
include m in
lemma matinee (hs : z.Extra s) : z.Width s.mu := by trop [hs.ports,m.stage]

include m in
lemma session (hs : z.Extra s) : z.Pass s.mu z.ports 1 :=
  (m.matinee hs).pass m.stage (by trop [hs.ports])

end Marquee

namespace Plates
variable (z : Plates true)

/-- Input digit. -/
def jingle (i : z.Ports) := z.vx 1 z.ports (z.parcelNo (hval i))

/-- Column of slot-valued map (return output included in port width). -/
def voice (s : Slot) (f : z.V z.ports ⟶ₕ z.X s) (i : z.Ports) :=
  (z.vx s.mu z.ports 1).comp (f.comp (z.jingle i))

@[legal] lemma legal_jingle : Legal z.jingle := by unfold jingle; legal
@[legal] lemma legal_voice : Legal z.voice := by unfold voice; legal

end Plates

namespace Marquee

variable [Pages z]

/-- Success of all column tests implies preservation. -/
lemma listen (hs : z.Extra s) (f)
    (cue : ∀ i, m.Cue U (z.voice s f i)) :
    f.image (m.reach U z.ports) ≤ m.reach U s.mu := by
  rw [← m.parcel_image U m.stage,Plates.parcel,Hom.image_copi_pi,Hom.image_join f]
  refine Sub.join_le fun i => ?_
  rw [← Hom.image_comp,Hom.image_le_iff]; intro a ha
  apply (m.enter_reach U (m.session hs) _).mp
  rw [← Hom.comp_apply]; exact (cue i).play (Hom.mem_image_of_mem (z.voice ..) ha)

/-- Evaluation preserves cuts at port width. -/
def Hear (m : Marquee z) (U : (z.V 1).Sub) (s : Slot) :=
  (z.ev s z.ports).image (m.reach U z.ports) ≤ m.reach U s.mu

lemma listen_br (h : m.Full U) (hs : z.Live s) (A)
    (cue : ∀ i, m.Cue U (z.voice s ((z.br s A).comp (z.ev s z.ports)) i)) :
    (z.br s A).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  refine le_trans ?_ (listen hs.offstage _ cue)
  have p := m.session hs.offstage
  apply le_trans _ (Hom.image_mono _ (h.vx p))
  rw [Hom.image_comp,← Hom.image_comp (f := z.vx ..),z.ev_vx hs p,z.ev_self hs,
    z.ver_one hs]
  rw [Hom.comp_id,← Hom.image_comp,Hom.comp_id]

variable [PlusPage z]

lemma Hear.low (heard : m.Hear U s) (h : m.Full U) (hs : z.Extra s)
    (wx : z.Width x) (e : x ≤ z.ports) :
    (z.ev s x).image (m.reach U x) ≤ m.reach U s.mu := by
  have p := wx.pass m.stage (by trop)
  rw [← z.plus_ev_one hs p,Hom.image_comp]
  exact (Hom.image_mono _ (h.vx p)).trans heard

omit [PlusPage z] in
lemma Hear.shift (heard : m.Hear U s) (h : m.Full U) (hs : z.Live s) :
    (z.ver s (z.natMat (z.cursor 1))).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  have p := z.pass_cursor zero_le_one hs.mu m.stage (by trop [hs.offstage.ports])
  apply le_trans _ heard
  apply le_trans _ (Hom.image_mono _ (h.vx p))
  rw [← Hom.image_comp,z.ev_vx hs p,z.ev_self hs,Hom.comp_id]

/-- Evaluation leakage. -/
def noise (m : Marquee z) (U : (z.V 1).Sub) (s : Slot) (x : ℝˢ) :=
  ((z.ev s x).image (m.reach U x)).leak (m.reach U s.mu)

/-- Nonincrease by digit split. -/
lemma Hear.step (heard : m.Hear U s) (h : m.Full U) (hs : z.Live s) (wx : z.Width x) :
    m.noise U s (x+1) ≤ m.noise U s x := by
  have w1 : z.Width 1 := by trop
  have ws : z.Width (x+1) := by trop
  let f := z.ver s (z.natMat (z.cursor 1))
  let W := m.reach U s.mu
  let S := (z.ev s x).image (m.reach U x)
  change ((z.ev s _).image _).leak W ≤ S.leak W
  refine le_trans (Sub.leak_mono_left (V := f.image S ⊔ W) ?_ _) ?_
  · rw [← h.splice w1 wx ws (by trop), ← Hom.image_comp,Hom.image_le_iff]
    intro a ha
    obtain ⟨hl,hr⟩ := Sub.mem_prod.mp ha
    rw [Plates.linkUp,Hom.comp_apply,Hom.copair_apply,Hom.apply_add,
      ← Hom.comp_apply, z.plus_ev_one hs.offstage (w1.pass ws (by trop)),
      ← Hom.comp_apply, z.ev_vx hs (z.pass_cursor zero_le_one wx ws (by trop)),Hom.comp_apply]
    have L : f.image S ≤ f.image S ⊔ W := le_sup_left
    have R : W ≤ f.image S ⊔ W := le_sup_right
    refine Sub.add_mem _ (R ?_) (L ?_)
    · exact heard.low h hs.offstage w1 (by trop [hs.offstage.ports]) (Hom.mem_image_of_mem _ hl)
    · exact Hom.mem_image_of_mem _ (Hom.mem_image_of_mem _ hr)
  · rw [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero]
    exact (Sub.leak_anti_right _ (heard.shift h hs)).trans (f.leak_image_le S W)

/-- Hence evaluation preserves cuts at all widths. -/
lemma Hear.ev (heard : m.Hear U s) (h : m.Full U) (hs : z.Live s) (wx : z.Width x) :
    (z.ev s x).image (m.reach U x) ≤ m.reach U s.mu := by
  obtain ⟨n,lo,hi⟩ : ∃ n : ℕˢ, x < n ∧ (n:ℝˢ) ≤ x+1 := by
    have hx := wx.1
    standardize with hx
    exact ⟨⌊x⌋₊+1,by push_cast; exact Nat.lt_floor_add_one x,
      by push_cast; exact add_le_add (Nat.floor_le hx) le_rfl⟩
  have p := wx.pass (y := n) (by trop) (by trop)
  rw [← z.plus_ev_one hs.offstage p, Hom.image_comp]
  apply le_trans (Hom.image_mono _ (h.vx p))
  apply Sub.leak_eq_zero.mp
  apply le_antisymm _ (Sub.leak_nonneg _ _)
  change m.noise U s n ≤ 0
  have b : m.noise U s 0 = 0 :=
    Sub.leak_eq_zero.mpr (heard.low h hs.offstage (by trop) (by trop))
  have l : Legal fun i : ℕˢ => -m.noise U s i := by unfold noise; legal
  have np : 0 < n := by
    have np : (0:ℝˢ) < n := by trop
    standardize with np; exact_mod_cast np
  obtain ⟨i,g,k⟩ := l.nat_step (n := n) np (by trop)
  have g' : (i:ℝˢ) < n := by standardize with g; exact_mod_cast g
  push_cast at k; rtrop [heard.step h hs (x := i) (by trop)]

/-- Integral vertical stability via evaluation at enlarged width. -/
lemma Hear.ver (heard : m.Hear U s) (h : m.Full U) (hs : z.Live s)
    {A} (ok : z.OK A) (cheap : z.d.Mod (z.ht A)) :
    (z.ver s A).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  have p : z.Pass s.mu (s.mu + z.ht A) A := ⟨hs.mu,by trop,ok,by trop⟩
  have e := z.ev_vx hs p
  rw [z.ev_self hs,Hom.comp_id] at e
  rw [← e,Hom.image_comp]
  exact (Hom.image_mono _ (h.vx p)).trans (heard.ev h hs p.right)

end Marquee
end OAI.NumberTheory.RankCircuits.Square
