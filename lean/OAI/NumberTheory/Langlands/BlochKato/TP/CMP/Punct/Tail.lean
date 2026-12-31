module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Band
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Stretch
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Cap.Cross
import Mathlib.Basic.ENNReal.Operations

/-!
# Tail injectivity

The simultaneous key to the Laurent clique calculation.
For a proper set of axes choose a gate interval at each.
Use pair edges with thickness the sum of gate widths.
Then the tail (regions with at most one axis outside its gate)
injects into the clique quotient. This holds also in upper
truncations.

Cf. Synthetic II (around 12157). Here we apply the cross lemma one
axis at a time, then remove a gap hypothesis by finite length in a
bounded quadrant slice.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

section

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X] {p : Submodule E.R X}

omit [Loc E X] in
theorem wt_iInf {ι : Type} [Nonempty ι] (hp : Solid p) (hf : wt p < ⊤)
    (q : ι → Submodule E.R X) (hd : Directed (· ≥ ·) q)
    (hs : ∀ i, Shut (q i)) (hb : ∀ i, q i ≤ p) :
    wt (⨅ i, q i) = ⨅ i, wt (q i) := by
  have hw := hp.stone.length_iInf (B := ⊤) (fun i => (q i).comap p.subtype)
    (fun i j => (hd i j).imp fun _ h =>
      ⟨Submodule.comap_mono h.1,Submodule.comap_mono h.2⟩)
    (fun i => hs i hp.stone p.subtype)
    (fun _ => le_top) (by rw [E.length_top]; exact hf.ne)
  change wt _ = ⨅ i, wt _ at hw
  have h : (⨅ i, q i) ≤ p := iInf_le_of_le (Classical.arbitrary ι) (hb _)
  simpa only [← Submodule.comap_iInf, wt_comap_subtype,
    inf_eq_right.mpr h, fun i => inf_eq_right.mpr (hb i)] using hw

/-- Eliminate an arbitrarily narrow gap at the right of the gate. -/
private theorem trim {Ω : Type} [TopologicalSpace Ω] (D : Screen E X Ω)
    {f : Ω → ℝ} (hc : Continuous f) (a t : ℝ) (ht : 0 < t)
    (h : ∀ x ∈ p, ∀ r, 0 ≤ r → r < t →
      D.cut (strip f (a+r) (a+t)) x = 0 → D.On x (window f a t))
    {x} (hx : x ∈ p) {s} (hs : D.On x s)
    (hp : Solid (D.part s)) (hf : wt (D.part s) < ⊤) :
    D.On x (window f a t) := by
  let I := Set.Ico 0 t
  let j : I := ⟨0,le_rfl,ht⟩
  have : Nonempty I := ⟨j⟩
  let W (r : I) := strip f (a+r) (a+t)
  let q r := D.part s ⊓ D.part (W r)
  have hz : (⨅ r, q r) = ⊥ := by
    refine bot_unique (fun y hy => ?_)
    rw [Submodule.mem_iInf] at hy
    have hu r := D.mem_part.mp (hy r).2
    have hi : D.On y (high f (a+t)) := by
      refine D.on_ge hc _ (fun b hb => ?_)
      let r : I := ⟨max 0 (b-a), le_max_left .., max_lt ht (by linarith)⟩
      exact (hu r).left.hi (by
        change b ≤ a + max 0 (b-a)
        linarith [le_max_right (0:ℝ) (b-a)])
    exact ((hu j).right.inter hi).zero (fun _ hp => (mem_low.mp hp.1).not_ge hp.2)
  have hd : Antitone q :=
    fun _ _ hr => inf_le_inf_left _ (D.part_mono
      (Set.inter_subset_inter_left _ (high_mono (by gcongr))))
  have hw := wt_iInf hp hf q hd.directed_ge
    (fun r => hp.shut.inf (D.shut_part _)) (fun _ => inf_le_left)
  rw [hz, wt_bot] at hw
  let F : Module.End E.R X := 1 - D.cut (window f a t)
  let P := p ⊓ D.part s
  suffices wt (P.map F) = 0 by
    have hm : F x ∈ P.map F := ⟨x, ⟨hx,hs.mem⟩, rfl⟩
    rw [wt_eq_zero.mp this] at hm
    exact (sub_eq_zero.mp hm).symm
  apply nonpos_iff_eq_zero.mp
  rw [hw]
  apply le_iInf
  intro r
  let G := D.cut (W r)
  have kl : P ⊓ G.ker ≤ P ⊓ F.ker :=
    fun y hy => ⟨hy.1, sub_eq_zero.mpr
      (h y hy.1.1 r r.2.1 r.2.2 hy.2).eq.symm⟩
  have mp : P.map G ≤ q r :=
    by rintro _ ⟨y,hy,rfl⟩; exact ⟨((D.mem_part.mp hy.2).cut _).mem,(D.on_cut ..).mem⟩
  have fin : wt (P ⊓ G.ker) < ⊤ :=
    (wt_mono (inf_le_left.trans inf_le_right)).trans_lt hf
  apply le_trans _ (wt_mono mp)
  apply (ENNReal.add_le_add_iff_right fin.ne).mp
  rw [wt_map_add P G, ← wt_map_add P F]
  exact add_le_add le_rfl (wt_mono kl)

end

/-- Tail region. -/
def tail {ι : Type} (S : Finset ι) (a w : ι → ℝ) : Set (ι → ℝ) :=
  {p | ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    p ∈ gate i (a i) (w i) ∨ p ∈ gate j (a j) (w j)}

namespace Radial

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)
  {S : Finset ι} {i j : ι}

/-- Clique kernel. -/
def clique (S : Finset ι) (w : ι → ℝ) :=
  ⨆ i ∈ S, ⨆ j ∈ S, D.K i j (w i+w j)

theorem le_clique (hi : i ∈ S) (hj : j ∈ S) (w) :
    D.K i j (w i+w j) ≤ D.clique S w :=
  le_iSup₂_of_le i hi (le_iSup₂_of_le j hj le_rfl)

end Radial

namespace Cap

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} (C : Cap D)
  {S : Finset ι} {i z : ι} {a w : ι → ℝ} {x : X}

private def starK (S : Finset ι) (w : ι → ℝ) (z : ι) :=
  ⨆ i ∈ S, C.K i z (w i)

private theorem clique_star (pos : ∀ i ∈ S, 0 < w i) (z) :
    D.clique S w ≤ C.starK S w z :=
  iSup₂_le fun i hi => iSup₂_le fun j hj => C.base_le.trans <|
    (C.tri i z j (pos i hi).le (pos j hj).le).trans
      (sup_le (le_iSup₂_of_le i hi le_rfl) (by rw [C.sym]; exact le_iSup₂_of_le j hj le_rfl))

private theorem star_insert [DecidableEq ι] (S i w z) :
    C.starK (insert i S) w z = C.K i z (w i) ⊔ C.starK S w z :=
  Finset.iSup_insert ..

private theorem peel_star (hz : z ∉ S) {p : Submodule E.R X} (hp : C.highPart ≤ p)
    (stable : ∀ i ∈ S, Stable p (C.R i z (w i) (a i)))
    (hg : ∀ i ∈ S, D.On x (gate i (a i) (w i)))
    (hx : x ∈ C.starK S w z ⊔ p) : x ∈ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [starK] using hx
  | @insert i S hi ih =>
    simp only [Finset.mem_insert, not_or] at hz
    rw [Finset.forall_mem_insert] at stable hg
    rw [C.star_insert, sup_assoc] at hx
    apply ih hz.2 stable.2 hg.2
    refine C.peel (.sup ?_ stable.1) (hp.trans le_sup_right) hg.1 hx
    exact stable_iSup fun j => stable_iSup fun hj =>
      C.stable_R (ne_of_mem_of_not_mem hj hi).symm (Ne.symm hz.1)

private theorem slice_clique (hz : z ∉ S) (w b r) :
    Stable (D.clique S w ⊔ C.highPart) (D.slice (axis z) b r) := by
  refine Stable.sup ?_ (fun _ hx => ((D.mem_part.mp hx).slice ..).mem)
  refine stable_iSup (fun i => stable_iSup (fun hi =>
    stable_iSup (fun j => stable_iSup (fun hj => ?_))))
  intro x hx
  rw [← D.zero_R (a := 0)] at hx ⊢
  rw [(D.watch_R (ne_of_mem_of_not_mem hi hz).symm
    (ne_of_mem_of_not_mem hj hz).symm).slice, hx, map_zero]

private theorem shortened (broad : D.Broad) (pos : ∀ i ∈ S, 0 < w i)
    (hz : z ∉ S) (hi : i ∈ S) {r} (hr : 0 ≤ r) (hlt : r < w i)
    (hx : D.On x C.below) (ht : D.On x (tail S a w))
    (hk : x ∈ D.clique S w ⊔ C.highPart)
    (gap : D.cut (strip (axis i) (a i + r) (a i + w i)) x = 0) :
    D.On x (gate i (a i) (w i)) := by
  classical
  let s := gate i (a i) (w i)
  let short := gate i (a i) r
  -- Split into i-gate (thus short) and complement (other gates).
  let y := D.cut sᶜ x
  let u := D.cut s x
  have hy : D.On y sᶜ := D.on_cut ..
  have hu : D.On u short := by
    have hd : D.On x (strip (axis i) (a i + r) (a i + w i))ᶜ := by
      rw [Screen.On, (D.mask_strip (cont_axis i) ..).cut_compl, gap, sub_zero]
    refine ((hd.cut s).inter (D.on_cut ..)).mono (fun _ hp => ?_)
    exact ⟨hp.2.1, mem_low.mpr (lt_of_not_ge (fun ge => hp.1 ⟨ge,hp.2.2⟩))⟩
  have split : u+y = x := (D.mask_gate ..).split x
  suffices y = 0 by
    rw [← split, this, add_zero]
    exact D.on_cut ..
  let T := S.erase i
  have hg (j) (hj : j ∈ T) : D.On y (gate j (a j) (w j)) :=
    let ⟨ne,h⟩ := Finset.mem_erase.mp hj
    ((ht.cut sᶜ).inter hy).mono (fun _ hp => (hp.1 i hi j h ne.symm).resolve_left hp.2)
  have below := hx.cut sᶜ
  obtain ⟨c,d,hb⟩ := D.boxed_axis below i
  have iz : i ≠ z := ne_of_mem_of_not_mem hi hz
  obtain ⟨η,pη,cross⟩ := C.cross broad iz (a i) c d hr hlt
  -- Slice z-narrow. Need only one slice for contradiction.
  by_contra ny
  obtain ⟨b,ne⟩ := (D.boxed_axis below z).exists_slice (cont_axis z) pη ny
  let F := D.slice (axis z) b η
  let p := C.K i z (w i) ⊔ D.part (short ∩ C.below)
  have ph : C.highPart ≤ p := C.high_le.trans le_sup_left
  -- Peel all the other leaves modulo p.
  have pt : F y ∈ p := by
    have zt : z ∉ T := fun h => hz (Finset.mem_erase.mp h).2
    refine C.peel_star zt ph ?_ (fun j hj => (hg j hj).slice ..) ?_
    · intro j hj
      have ji := (Finset.mem_erase.mp hj).1
      have jz := ne_of_mem_of_not_mem hj zt
      refine (C.stable_R ji jz).sup (fun x hx => ?_)
      exact (((C.watch_R ji.symm iz).on (D.mem_part.mp hx).left).inter (C.below_R ..)).mem
    · rw [show y = x - u from by rw [← split,add_sub_cancel_left], map_sub]
      apply Submodule.sub_mem
      · have mono : D.clique S w ⊔ C.highPart ≤ C.starK T w z ⊔ p := by
          refine sup_le ((C.clique_star pos z).trans ?_) (ph.trans le_sup_right)
          rw [show S = insert i T from (Finset.insert_erase hi).symm, C.star_insert]
          exact sup_le (le_sup_left.trans le_sup_right) le_sup_left
        exact mono (C.slice_clique hz w b η hk)
      · exact Submodule.mem_sup_right (Submodule.mem_sup_right
          (((hu.inter (hx.cut s)).slice ..).mem))
  obtain ⟨k,hk,v,hv,eq⟩ := Submodule.mem_sup.mp pt
  have onv := D.mem_part.mp hv
  have he : F y ≡ v [SMOD C.K i z (w i)] := by
    rwa [← eq,SModEq.sub_mem,add_sub_cancel_right]
  have same := cross b v (F y) onv.right (below.slice ..) onv.left
    (D.on_slice ..) (hb.slice ..) he.symm
  have inS : D.On (F y) s := same ▸ onv.left.widen hlt.le
  exact ne ((inS.inter (hy.slice ..)).zero (fun _ hp => hp.2 hp.1))

/-- Tail injectivity in every upper truncation. -/
theorem tail_injective (broad : D.Broad) (pos : ∀ i ∈ S, 0 < w i)
    (hz : z ∉ S) (hx : D.On x C.below) (ht : D.On x (tail S a w))
    (hk : x ∈ D.clique S w ⊔ C.highPart) :
    x = 0 := by
  -- Use all gate constraints and peel.
  suffices x ∈ C.highPart from (C.cut_eq hx).symm.trans (C.zero_cut.mpr this)
  refine C.peel_star (w := w) (a := a) hz le_rfl
    (fun i _ => (C.total_R.keeps _).stable) ?_
    ((sup_le_sup (C.clique_star pos z) le_rfl) hk)
  intro i hi
  let p := D.part (C.below ∩ tail S a w) ⊓ (D.clique S w ⊔ C.highPart)
  obtain ⟨s,hs⟩ := D.cover x
  refine trim D.toScreen (p := p) (cont_axis i) (a i) (w i) (pos i hi) ?_
    ⟨(hx.inter ht).mem,hk⟩ (hs.inter hx) (D.solid_part Set.inter_subset_left) (D.finite _ _)
  intro y hy r hr hlt gap
  exact C.shortened broad pos hz hi hr hlt
    (D.mem_part.mp hy.1).left (D.mem_part.mp hy.1).right hy.2 gap

/-- Reflection of the high part for tails. -/
theorem tail_high (broad : D.Broad) (pos : ∀ i ∈ S, 0 < w i)
    (hz : z ∉ S) (ht : D.On x (tail S a w))
    (hk : x ∈ D.clique S w ⊔ C.highPart) :
    x ∈ C.highPart :=
  C.zero_cut.mp (C.tail_injective broad pos hz (C.on_cut _) (C.keeps_cut _ ht)
    (C.stable_cut le_sup_right hk))

end Cap

namespace Radial

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)

/-- Tail injectivity on the full Laurent module. -/
theorem tail_injective (broad : D.Broad) {S : Finset ι} {w : ι → ℝ}
    (pos : ∀ i ∈ S, 0 < w i) {z} (hz : z ∉ S)
    {x a} (ht : D.On x (tail S a w)) (hk : x ∈ D.clique S w) :
    x = 0 := by
  have h : D.On x (⋂ b, high total b) :=
    (D.on_iInter (fun _ => closed_high cont_total _)).mpr
      (fun b => D.mem_part.mp ((Cap.mk (D := D) b).tail_high broad pos hz ht
        (Submodule.mem_sup_left hk)))
  exact h.zero (fun p hp =>
    (lt_add_one (total p)).not_ge (Set.mem_iInter.mp hp (total p + 1)))

end Radial
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
