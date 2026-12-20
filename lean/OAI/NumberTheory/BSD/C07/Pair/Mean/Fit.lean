module
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Vertical
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Statistic
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
import OAI.NumberTheory.BSD.Cat.Grid.Cyl
public import OAI.NumberTheory.BSD.C07.Horiz.Translation
import OAI.NumberTheory.BSD.C14.Tape.DMap
import OAI.NumberTheory.BSD.C14.Dual.Cylinder
import OAI.NumberTheory.BSD.C07.Horiz.Packets.Many

@[expose] public section
noncomputable section

open Set
open OAI.NumberTheory.ShaFiniteness Stage Obj
open OAI.NumberTheory.RankCircuits.EC
namespace OAI.NumberTheory.BSD.C07.Mean

variable {ι : Type} [Fintype ι]

section
variable {C : Stage} [C.Full] [C.Tensor] {V H L : C.Obj}

def patch (B : Box) (l : ℝ)
    (R : Box → (ι → ℝ) → (ι → Dyad) → V.DCut)
    (Z : (ι → Dyad) → ℝ → H.DCut)
    (d : ι → ℝ) (k : ℕ) (t : ℝ) : (V ⊗ₒ H).DCut :=
  ⨆ g : ι → labels k, ⨆ b : Iic B,
    R b d (fun i => g i) ⊗ᵈ Z (fun i => g i) (t - l * b.val.h)

structure Fits (B : Box) (a c : ι → ℝ) (l X : ℝ)
    (R : Box → (ι → ℝ) → (ι → Dyad) → V.DCut)
    (Z : (ι → Dyad) → ℝ → H.DCut)
    (A : ℝ → (V ⊗ₒ H).DCut) : Prop where
  mono : Monotone A
  zmono : Monotone (Z 0)
  zbot {v} : v ≤ 0 → Z 0 v = ⊥
  sandwich {d k δ} : Grid B a c d k δ →
    ∀ t, t + δ ≤ X → patch B l R Z d k t ∈ Icc (A (t - δ)) (A (t + δ))

variable [C.TensorVol] {B : Box} {a c : ι → ℝ} {l X : ℝ}
  {R : Box → (ι → ℝ) → (ι → Dyad) → V.DCut}
  {τ : Type}
  {Z : τ → (ι → Dyad) → ℝ → H.DCut}
  {A : τ → ℝ → (V ⊗ₒ H).DCut}


theorem Fits.test (h : ∀ i, Fits B a c l X R (Z i) (A i)) (s : τ → L.DCut) :
    Fits B a c l X R (fun g v => testedJoin (fun i => Z i g v) s)
      (fun t => (V.assoc H L).symm.hom.dmap (testedJoin (fun i => A i t) s)) where
  mono := fun _ _ le => Hom.dmap_mono _ (iSup_mono fun i =>
    DCut.tens_mono ((h i).mono le) le_rfl)
  zmono := fun _ _ le => iSup_mono fun i => DCut.tens_mono ((h i).zmono le) le_rfl
  zbot hv := by simp [testedJoin, fun i => (h i).zbot hv]
  sandwich {d k δ} hg t ht := by
    have he : patch B l R (fun g v => testedJoin (fun i => Z i g v) s) d k t =
        (V.assoc H L).symm.hom.dmap
          (testedJoin (fun i => patch B l R (Z i) d k t) s) := by
      simp only [patch, testedJoin, DCut.tens_iSup, DCut.iSup_tens,
        Hom.dmap_iSup, dmap_assoc_symm_tens]
      conv_rhs => rw [iSup_comm]; arg 1; ext; rw [iSup_comm]
    rw [he]
    exact ⟨Hom.dmap_mono _ (iSup_mono fun i =>
      DCut.tens_mono ((h i).sandwich hg t ht).1 le_rfl),
      Hom.dmap_mono _ (iSup_mono fun i =>
        DCut.tens_mono ((h i).sandwich hg t ht).2 le_rfl)⟩

end

section

variable {T : AC} [T.Tensor] {H L : T.Bundle}

def Shift (H : T.Bundle) (Z : (ι → Dyad) → ℝ → H.DCut) : Prop :=
  ∀ g, ∃ f : H ⟶ᵦ H, ∀ v, f.fiber.dmap (Z 0 v) = Z g v

def Shifts (H : T.Bundle) {τ : Type} (Z : τ → (ι → Dyad) → ℝ → H.DCut) : Prop :=
  ∀ g, ∃ f : H ⟶ᵦ H, ∀ j v, f.fiber.dmap (Z j 0 v) = Z j g v

variable {τ : Type} {Z : τ → (ι → Dyad) → ℝ → H.DCut}

omit [Fintype ι] [T.Tensor] in
lemma Shifts.shift (h : Shifts H Z) (i : τ) : Shift H (Z i) := by
  intro g
  obtain ⟨f, hf⟩ := h g
  exact ⟨f, hf i⟩

omit [Fintype ι] in
lemma Shifts.test {σ : Type} (h : Shifts H Z) (tag : σ → τ) (s : σ → L.DCut) :
    Shift (H ⊗ᵦ L) (fun g v => testedJoin (fun i => Z (tag i) g v) s) := by
  intro g
  obtain ⟨f, hf⟩ := h g
  refine ⟨f ⊗ₕᵦ L.id, fun v => ?_⟩
  unfold testedJoin
  rw [Hom.dmap_iSup, AC.Bundle.Hom.tens_fiber]
  refine iSup_congr fun i => ?_
  rw [Hom.dmap_tens, hf]
  rfl

end

variable [RFClosed] {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
  (T : Board S E κ η)
  (u : ι → Col κ) (j : ι → η)

def stair (tag g : ι → Dyad) (v : ℝ) : T.horiz.DCut :=
  stairCut (fun i (x : Dyad) => horizPkt S.coord E T.c (j i) x) (g + tag) v

theorem stair_shifts [Horiz.Translation] [Nonempty ι] (hj : Function.Injective j) :
    Shifts T.horiz (stair T j) := by
  classical
  intro g
  obtain ⟨e, he⟩ := horizPkt_shift S.coord E T.c (Function.extend j g 0)
  refine ⟨e.hom, fun tag v => ?_⟩
  change e.fiber.hom.dmap _ = _
  rw [stair, stair, zero_add, stairCut, stairCut, Hom.dmap_iSup]
  refine iSup_congr fun k => ?_
  rw [Hom.dmap_iInf_of_injective (Hom.injective_dapply.mpr e.fiber.surjective)]
  refine iInf_congr fun i => ?_
  rw [he, hj.extend_apply, Pi.add_apply, add_comm (tag i)]

def panelRect (tag g : ι → Dyad) (q : ι → ℝ) : T.horiz.DCut :=
  ⨅ i, horizPkt S.coord E T.c (j i) ((g + tag) i) (q i)

omit [Fintype ι] in
lemma tensor_rect (tag g : ι → Dyad) (b d q) :
    vertRect T.X T.a u T.B T.w b d g ⊗ᵈ panelRect T j tag g q =
      T.slot b ⊓ (⨅ i, T.rect (u i) (j i) (tag i) (g i) (d i) (q i)) := by
  rw [vertRect, ← top_inf_eq (panelRect ..), DCut.inf_tens_inf, pktRect, panelRect,
    DCut.tens_iInf_iInf]
  exact congrArg (T.slot b ⊓ ·) (iInf_congr fun i => DCut.tens_eq_inf ..)

omit [RFClosed] in
private lemma charge_le {B b : Box} {d q : ι → ℝ} {l t δ : ℝ}
    (hd : ∑ i, B.band.upper * d i ≤ δ)
    (h : l * b.h + ∑ i, max (q i - B.band.upper * d i) 0 ≤ t - δ) :
    ∑ i, q i ≤ t - l * b.h := by
  have hs : ∑ i, (q i - B.band.upper * d i) ≤ ∑ i, max (q i - B.band.upper * d i) 0 :=
    Finset.sum_le_sum fun _ _ => le_max_left ..
  rw [Finset.sum_sub_distrib] at hs
  cash

omit [RFClosed] in
private lemma sum_ub {B b : Box} {d q : ι → ℝ} {l t δ : ℝ} (hb : b ≤ B)
    (hd : ∑ i, B.band.upper * d i ≤ δ) (hp : ∀ i, 0 < d i)
    (h : ∑ i, q i ≤ t - l * b.h) :
    l * b.h + ∑ i, (b.band.upper * d i + q i) ≤ t + δ := by
  have hs : ∑ i, b.band.upper * d i ≤ δ := le_trans
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr hb.1.2) (hp i).le) hd
  rw [Finset.sum_add_distrib]
  cash

private lemma stair_bot [Horiz.PktAPI] [Nonempty ι] (hc : ∀ i, 0 < T.c i)
    (tag : ι → Dyad) {v : ℝ} (hv : v ≤ 0) :
    stair T j tag 0 v = ⊥ := by
  apply le_bot_iff.mp
  refine stairCut_le fun k => ?_
  let i : ι := Classical.ofNonempty
  have hd : k.d i ≤ 0 :=
    (Finset.single_le_sum (fun j _ => k.hd j) (Finset.mem_univ i)).trans (k.bound.trans hv)
  refine iInf_le_of_le i ?_
  simp [horizPkt, Horiz.pkt_bot _ (hc _) (Dyad.horiz_algebraic _ _) hd]

theorem fit_cone [Horiz.PktAPI] [Nonempty ι]
    (tag : ι → Dyad) {a c : ι → ℝ} {l X : ℝ}
    (hc : ∀ i, 0 < T.c i) (hs : T.slot T.B = ⊤)
    (hr : ∀ e ≤ X, ConeRules T.B T.slot (fun i => T.v (u i))
      (fun i g => T.h (j i) (g + tag i)) a c l e (T.cone u j tag l e)) :
    Fits T.B a c l X (vertRect T.X T.a u T.B T.w)
      (stair T j tag) (T.cone u j tag l) where
  mono := fun _ _ le => coneCut_mono le_rfl le_rfl le
  zmono := fun _ _ le => stairCut_mono le
  zbot hv := stair_bot T j hc tag hv
  sandwich {d k δ} hg t ht := by
    have hn : 0 ≤ δ := le_trans
      (Finset.sum_nonneg fun i _ => mul_nonneg T.B.band.upper_pos.le (hg.pos i).le)
      hg.bound
    constructor
    · have rule := hr (t - δ) (by cash only [ht, hn])
      have sz (i) : a i + c i / T.B.band.lower ≤ (labels k).card * d i := by
        rw [card_labels]
        push_cast
        exact hg.size i
      have hgrid := rule.grid T.B (fun _ => labels k) d le_rfl hg.pos hg.fine sz
      rw [hs, inf_top_eq] at hgrid
      refine hgrid.trans (iSup_le fun q => ?_)
      unfold patch
      refine le_iSup₂_of_le (fun i => ⟨q.g i, q.mem i⟩) ⟨q.b, q.sub⟩ ?_
      have le : panelRect T j tag q.g q.k ≤ stair T j tag q.g (t - l * q.b.h) :=
        le_stairCut q.hk (charge_le hg.bound q.bound)
      exact (tensor_rect T u j tag q.g q.b d q.k).ge.trans (DCut.tens_mono le_rfl le)
    · refine iSup₂_le fun g b => ?_
      rw [stair, stairCut, DCut.tens_iSup, T.cone_def]
      exact iSup_le fun q =>
        (tensor_rect T u j tag (fun i => g i) b d q.d).le.trans
          (le_coneCut b.prop (fun i => (hg.pos i).le) q.hd
            (sum_ub b.prop hg.bound hg.pos q.bound))

end OAI.NumberTheory.BSD.C07.Mean
