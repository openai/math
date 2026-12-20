module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Defs
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Local
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.BridgeTask
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Wt
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Arrows
import OAI.NumberTheory.BSD.RADCOM.Tactic.Chase
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Box
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Wt
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.SubMap
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects

/-!
# Loop calculus

For a commuting system, the two-crossing loops multiply according
to intersection of masks precomposed by ordinary restriction.

This gives both the separation criterion and robustness of the
slightly earlier loop: postcompose with the original loop onto its
image.
-/

namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

open Sheet Arr

private lemma reassoc {C : Sheet} {a b c : C.Arr} (h : a ⊚ b = c) (d : C.Arr) :
    a ⊚ b ⊚ d = c ⊚ d := by rw [← comp_assoc, h]

variable {W : Coh} [W.Here] {P : GoodSet} {G : QGroup}

namespace Valid

variable [LocalTheory] {F : PhaseRF W P G} (h : F.Valid) {p : Nat.Primes} {d : ℝ}
  (hp : p ∈ P) (hd : 0 < d) {m n r s : Set (Z G)}
include h hp hd

private lemma bridge_comp (hn : MeasurableSet n) (hs : MeasurableSet s)
    (B : Box) (w : ℝ) :
    let E := B.early p d
    F.bridge p d B w n ⊚ F.bridge p d E w s =
      F.bridge p d B w (n ∩ s) ⊚ F.fam.cross p d (E.early p d) E w := by
  intro E
  have le : B.mid p d ≤ E.mid p d := Box.mid_mono (B.le_early ..) le_rfl
  have res :
      F.loc p d (B.mid p d) w s ⊚ F.fam.cross p d (E.mid p d) (B.mid p d) w =
        F.fam.cross p d (E.mid p d) (B.mid p d) w ⊚ F.loc p d (E.mid p d) w s := by
    rw [h.rf.cross_of_le hp hd.le le]
    exact (h.local hp hd.le).res _ _ _ hs
  unfold bridge
  simp only [comp_assoc]
  rw [reassoc (h.rf.cross_comp hp hd.le (B.cross_early ..) (E.cross_mid ..) w),
      reassoc res.symm, comp_assoc,
      reassoc (((h.local hp hd.le).masks (B.mid p d) w).inter hn hs).symm,
      h.rf.cross_comp hp hd.le (.of_le le) (E.cross_early ..),
      h.rf.cross_comp hp hd.le (B.cross_early ..) (.of_le (E.le_early ..))]

variable (hc : F.Commutes)
include hc

public lemma loop_comp (hm : MeasurableSet m) (hn : MeasurableSet n)
    (hr : MeasurableSet r) (hs : MeasurableSet s) (B : Box) (w : ℝ) :
    let E := B.early p d
    F.loop p d B w m n ⊚ F.loop p d E w r s =
      F.loop p d B w (m ∩ r) (n ∩ s) ⊚ F.fam.cross p d (E.early p d) E w := by
  intro E
  unfold loop
  rw [comp_assoc, reassoc (hc.commute hp hd B w hr hn).symm, comp_assoc,
    reassoc (((h.local hp hd.le).masks B w).inter hm hr).symm,
    bridge_comp h hp hd hn hs, comp_assoc]

public lemma loop_same (hm : MeasurableSet m) (hn : MeasurableSet n) (B : Box) (w : ℝ) :
    let E := B.early p d
    F.loop p d B w m n ⊚ F.loop p d E w m n =
      F.loop p d B w m n ⊚ F.fam.cross p d (E.early p d) E w := by
  simp only [h.loop_comp hp hd hc hm hn hm hn, Set.inter_self]

public lemma loop_diff (hm : MeasurableSet m) (hn : MeasurableSet n)
    (hr : MeasurableSet r) (hs : MeasurableSet s) (hsep : Disjoint m r ∨ Disjoint n s)
    (B : Box) (w : ℝ) :
    let E := B.early p d
    F.loop p d B w m n ⊚ F.loop p d E w r s =
      ((W.place p).red d (F.fam.S (E.early p d) w)).zero
        ((W.place p).red d (F.fam.S B w)) := by
  intro E
  rw [h.loop_comp hp hd hc hm hn hr hs]
  unfold loop bridge
  rcases hsep with hd'|hd'
  · rw [Set.disjoint_iff_inter_eq_empty.mp hd', ((h.local hp hd.le).masks ..).empty]
    rwₒ [zero_comp, zero_comp]; wt
  · rw [Set.disjoint_iff_inter_eq_empty.mp hd', ((h.local hp hd.le).masks ..).empty]
    rwₒ [zero_comp, comp_zero, comp_zero, zero_comp]; wt

omit hc in
public lemma loop_union_left (hm : MeasurableSet m) (hr : MeasurableSet r)
    (hsep : Disjoint m r) (B : Box) (w : ℝ) (n) :
    F.loop p d B w (m ∪ r) n = F.loop p d B w m n + F.loop p d B w r n := by
  unfold loop
  rwₒ [((h.local hp hd.le).masks B w).union_disjoint hm hr hsep, add_comp]

omit hc in
public lemma loop_union_right (hn : MeasurableSet n) (hs : MeasurableSet s)
    (hsep : Disjoint n s) (B : Box) (w : ℝ) (m) :
    F.loop p d B w m (n ∪ s) = F.loop p d B w m n + F.loop p d B w m s := by
  unfold loop bridge
  rwₒ [((h.local hp hd.le).masks _ w).union_disjoint hn hs hsep, add_comp, comp_add, comp_add]

section
variable [EvalTheory]

omit h hp hd hc [LocalTheory] in
private lemma of_im {a b e : W.C.Arr} (h1 : a.tgt = b.src) (h2 : e.tgt = b.src)
    (he : e.Epi) (eq : b ⊚ a = b ⊚ e)
    (hl : (W.place p).Local b.src)
    {ω : (W.place p).Ev} (hp : 0 < ω.len.arr b) :
    Braid.Bright ω a := by
  refine ⟨b.src.proj b.ker, by simp [h1], ?_, ?_, ?_⟩
  · have src : a.src = e.src := by simpa using congrArg src eq
    chase
  · simpa using hl.quot b.ker
  · rw [Ob.tgt_proj, ω.len.obj_quot (ω.local_full hl) b.ker_le_full,
        ← ω.len.arr_add_ker b (ω.local_full hl), add_sub_cancel_right]
    exact hp

public lemma bright {B : Box} {w : ℝ}
    {ω : (W.place p).Ev} (hm : MeasurableSet m) (hn : MeasurableSet n)
    (hpos : 0 < ω.len.arr (F.component p d B w m n)) :
    Braid.Bright ω (F.loop p d (B.early p d) w m n) := by
  have pos : 0 < ω.len.arr (F.loop p d B w m n) := by
    unfold component at hpos
    unfold loop bridge
    rwₒ [← comp_assoc _ _ (F.fam.cross ..), ← comp_assoc _ _ (F.fam.cross ..),
      ω.len.arr_comp_epi _ (h.rf.epi_cross hp hd.le (B.cross_early ..) w)]
    exact hpos
  refine of_im (by simp) (by rw [src_loop]; wt)
    (h.rf.epi_cross hp hd.le (.of_le (Box.le_early ..)) w)
    (h.loop_same hp hd hc hm hn B w) ?_ pos
  rw [src_loop]
  exact (W.place p).local_red hd.le _

end
end Valid
end OAI.NumberTheory.BSD.RADCOM.PhaseRF

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Arr

section PacketSplit
variable {C : Sheet} [C.Coker] {I : Type*} {n : ℕ} {X : C.Ob}
    {P : I → ℝ → C.Cut}

private lemma selector (h : IsFan ⊥ X.full n P) (e : Fin n ↪ I) (i : Fin n) :
    ∃ f, (f :ₒ X ⟶ X) ∧
      X.proj (P (e i) 1) ⊚ f = X.proj (P (e i) 1) ∧
      ∀ j ≠ i, X.proj (P (e j) 1) ⊚ f = X.zero (X.quot (P (e j) 1)) := by
  classical
  let s := Finset.univ.map e
  have hi : e i ∈ s := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let z := packetMeet X.full P (s.erase (e i)) fun _ => 1
  have hp : FanPair X.full (n : ℝ) P (P (e i) 1) z := by
    refine h.pair_one (by simp) zero_le_one (fun _ _ => zero_le_one) ?_
    simpa [s] using Finset.add_sum_erase s (fun _ => (1:ℝ)) hi
  have cp := (h.compl hp).symm
  refine ⟨_, cp.project.toOn, ?_, ?_⟩
  · chase only [cp.project.toOn, cp.project.idem, cp.ker_project]
  · intro j hji
    have hj : e j ∈ s.erase (e i) := Finset.mem_erase.mpr
      ⟨e.injective.ne hji, Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
    have le : z ≤ P (e j) 1 := packetMeet_le _ _ _ hj
    chase only [cp.project.toOn, cp.project.im, le]

private lemma iso_fan (h : IsFan ⊥ X.full n P) (e : Fin n ↪ I) :
    let p := fun i => X.proj (P (e i) 1)
    ((stack fun i => (p i).tgt).lift X p).Iso := by
  intro p
  let S := stack fun i => (p i).tgt
  let g := S.lift X p
  have pon (i) : p i :ₒ X ⟶ S.part i := by simp [p,S]
  have gon : g :ₒ X ⟶ S.total := S.lift_on ..
  have gp (i) : S.pr i ⊚ g = p i := S.pr_lift pon i
  constructor
  · apply bot_unique
    rw [← h.packetMeet_eq_lo (s := Finset.univ.map e) (d := fun _ => 1)
      (by simp) (by simp)]
    refine le_packetMeet (gon.src ▸ g.ker_le_full) ?_
    intro j hj
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hj
    change g.ker ≤ P (e i) 1
    have eq := gp i
    dsimp [p] at eq
    chase only [eq, gon, S.pr_on i]
  · apply le_antisymm g.im_le_full
    rw [gon.tgt, ← S.box_full]
    apply S.box_le_iff.mpr
    intro i
    obtain ⟨f,hf,he,hz⟩ := selector h e i
    have eq : g ⊚ f = S.inc i ⊚ p i := by
      refine S.pr_ext (gon.comp hf) ((S.inc_on i).comp (pon i)) fun j => ?_
      rw [← comp_assoc, ← comp_assoc _ (S.inc i), gp]
      by_cases hj : j = i
      · subst j; rw [S.pr_inc, id_comp (pon i).tgt]; exact he
      · rw [S.pr_inc_ne hj, zero_comp]
        simpa [p,S] using hz j hj
    have pe : (p i).Epi := X.epi_proj _
    chase only [eq,gon,hf,S.inc_on i,pon i,pe]

private lemma split_fan {Y : C.Ob} {Q : I → ℝ → C.Cut} {a : C.Arr}
    (hp : IsFan ⊥ X.full n P) (hq : IsFan ⊥ Y.full n Q)
    (ha : a :ₒ X ⟶ Y) (map : ∀ g, a.map (P g 1) ≤ Q g 1) (e : Fin n ↪ I) :
    Braid.PacketSplit a (fun i => Y.proj (Q (e i) 1)) where
  src i := by simp [ha.tgt]
  iso := by
    rw [ha.tgt]
    exact iso_fan hq e
  select i := by
    rw [ha.src]
    obtain ⟨f,hf,he,hz⟩ := selector hp e i
    refine ⟨f,hf,?_,?_⟩
    · rw [← ha.quotMap_proj (map _), comp_assoc, he]
    · intro j hj
      rwₒ [← ha.quotMap_proj (map _), comp_assoc, hz j hj, comp_zero]
      simp [ha.tgt]

end PacketSplit

namespace PhaseRF

public section

variable {W : Coh} [W.Zonal] {P : GoodSet} {G : QGroup} {E : Curve}

/-- Packets for a phase system. Only compatibility at depth 1 is needed. -/
structure Compatible (F : PhaseRF W P G) (a : ℝ) (σ : W.RFPacket E) : Prop where
  valid : F.Valid
  packet : F.fam.IsRFPacket P a σ
  mask {m} : MeasurableSet m → ∀ B w g, (F.proj B w m).map (σ B w g 1) ≤ σ B w g 1

namespace Compatible

variable {F : PhaseRF W P G} {a : ℝ} {σ : W.RFPacket E}
    (h : F.Compatible a σ) {p : Nat.Primes} {d : ℝ}
    (hp : p ∈ P) (hd : 0 < d) (he : E.Good p)
    (B : Box) (w : ℝ) {m n : Set (Z G)}

local notation "pkt" A:arg g:arg => F.fam.specPacket p d σ A w g 1
local notation "obj" A:arg => Coh.Place.red (W.place p) d (F.fam.S A w)
local notation "pr" A:arg g:arg => Ob.proj (obj A) (pkt A g)

include h hp hd

private lemma mask_spec (hm : MeasurableSet m) (g) :
    (F.loc p d B w m).map (pkt B g) ≤ pkt B g := by
  have hx := ((h.packet.fan B w).mem g 1).2
  exact (h.valid.specializes hp hd.le _ _ hm).map_spec (W.extended _) hx hx (h.mask hm ..)

section Low

variable [BridgeTheory]
include he

private lemma bridge_spec (hn : MeasurableSet n) (g) :
    (F.bridge p d B w n).map (pkt (B.early p d) g) ≤ pkt B g :=
  BridgeTheory.packet h.valid hp hd.le he h.packet B w hn g 1
    (fun C j => h.mask hn C w j)

/-- At integer width, the loop splits in packet blocks. -/
lemma packetSplit (hm : MeasurableSet m) (hn : MeasurableSet n)
    {N : ℕ} (hN : a = N) (i : Fin N ↪ E.dyadic) :
    Braid.PacketSplit (F.loop p d B w m n) (fun j => pr B (i j)) := by
  subst a
  refine split_fan (h.packet.spec_fan hp hd.le ..) (h.packet.spec_fan hp hd.le ..)
    (F.loop_on ..) (fun g => ?_) i
  unfold loop
  rwₒ [map_comp]
  exact (map_mono _ (h.bridge_spec hp hd he B w hn g)).trans
    (h.mask_spec hp hd B w hm g)

lemma low (hc : F.Commutes) (hm : MeasurableSet m) (hn : MeasurableSet n)
    (g : E.dyadic) (S : Zone p) :
    ∃ k : W.C.Arr, k.src = (pr (B.early p d) g).tgt ∧
      W.project S (pr B g).tgt ⊚ pr B g ⊚ F.loop p d B w m n =
        k ⊚ pr (B.early p d) g ⊚ F.loc p d (B.early p d) w m := by
  refine ⟨W.project S (pr B g).tgt ⊚ (F.bridge p d B w n).quotMap
    (pkt (B.early p d) g) (pkt B g), by simp, ?_⟩
  rw [loop, hc.commute hp hd B w hm hn,
    reassoc ((F.bridge_on ..).quotMap_proj (h.bridge_spec hp hd he B w hn g)).symm]
  simp only [comp_assoc]

end Low

/-- The other packet factorization shifts from low to high;
the labels need to correspond only on the sector. -/
lemma high (hm : MeasurableSet m) {lo hi : E.dyadic} {S : Zone p}
    (send : S.Sends 1 hi lo) (n) :
    ∃ k : W.C.Arr, k.src = (pr (B.mid p d) hi).tgt ∧
      W.project S (pr B lo).tgt ⊚ pr B lo ⊚ F.loop p d B w m n =
        k ⊚ (pr (B.mid p d) hi ⊚ F.loc p d (B.mid p d) w n) ⊚
          F.fam.cross p d (B.early p d) (B.mid p d) w := by
  let M := B.mid p d
  let a := F.loc p d B w m ⊚ F.fam.cross p d M B w
  let z := a ⊚ W.project S (obj M)
  have ha := (F.loc_on p d B w m).comp (F.fam.cross_on p d M B w)
  have hz : z :ₒ obj M ⟶ obj B := ha.comp (W.project_on ..)
  have map : z.map (pkt M hi) ≤ pkt B lo := by
    unfold z a
    rw [comp_assoc]
    rwₒ [map_comp]
    exact (map_mono _ (h.packet.map_cross hp hd.le (B.aligned_mid ..) (by simp) send w 1)).trans
      (h.mask_spec hp hd B w hm lo)
  refine ⟨z.quotMap (pkt M hi) (pkt B lo), by simp [hz.src, M], ?_⟩
  have l : (W.place p).Local (pr B lo).tgt := by
    rw [Ob.tgt_proj]
    exact ((W.place p).local_red hd.le _).quot _
  have eq :
      W.project S (pr B lo).tgt ⊚ pr B lo ⊚ a = pr B lo ⊚ z := by
    have typing : pr B lo ⊚ a :ₒ obj M ⟶ (pr B lo).tgt := by
      rw [Ob.tgt_proj]
      exact (Ob.proj_on ..).comp ha
    rw [W.project_natural _ ((W.place p).local_red hd.le _) l typing, comp_assoc]
  rw [loop, bridge, ← comp_assoc (F.loc ..),
      ← comp_assoc (pr B lo) a, reassoc eq, ← hz.quotMap_proj map]
  simp only [comp_assoc, M]

end Compatible
end
end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
