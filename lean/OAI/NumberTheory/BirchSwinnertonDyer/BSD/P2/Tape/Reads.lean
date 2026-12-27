module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.VoiceAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Focus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Tensor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

structure Concert (F : Level) where
  boxes : ℕ → FreqBox
  thin : ThinBox 0 boxes
  start : ∀ n, (boxes n).x = 0
  shrinking : Antitone (fun n ↦ (boxes n).len)

namespace Concert

instance : Nonempty (Concert F) := ⟨{
  boxes := FreqBox.testBox 0
  thin := FreqBox.testBox_thin 0
  start := FreqBox.testBox_x 0
  shrinking := by
    intro m n h
    simp only [FreqBox.testBox_len]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by gcongr)
}⟩

variable (J : Concert F)

def beat (n : ℕ) := (J.boxes n).pulse F 1
def m (n : ℕ) := (J.beat n).mu

lemma regular (n) : (J.beat n).Regular F :=
  ⟨FreqBox.lsc_pulse .., FreqBox.bv_pulse _ _ _, FreqBox.atLevel_pulse _ _ _⟩

lemma pos (n) : 0 < J.m n := FreqBox.mu_pulse_pos ..

lemma tendsto : Tendsto J.m atTop (𝓝 0) :=
  J.thin.tendsto_mu_pulse F 1

lemma within {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, (J.beat n).Within F 1 δ := by
  simpa [beat] using J.thin.within_pulse (z := 1) F hδ

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]

lemma spoken (n) : T.Spoken (J.beat n) := T.spoken_pulse ..

lemma echo (n) : T.Echo (J.beat n) := (J.spoken T n).toEcho

lemma mass_slot (a n) : mass (T.slot a (J.beat n)) = J.m n := (J.echo T n).mass_slot a

lemma iso {n : ℕ} {a : ℝ} (h : J.m n < a) : IsIso (T.toSlot a (J.beat n)) := by
  let r := J.regular n
  have g : T.AffineSlot (J.beat n) (J.beat n).energy :=
    { (J.echo T n) with affine := T.cutDeg_kernel r.nonneg r.compact r.bv }
  exact g.iso_toSlot h

lemma dev {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n =>
      let S := T.slot a (J.beat n)
      (H0 S (-a) + H1 S (-a)) / J.m n) atTop (𝓝 0) := by
  apply (T.tendsto_deviation_face_single F 1 J.thin ha).congr'
  filter_upwards [J.tendsto.eventually (gt_mem_nhds ha)] with n hn
  dsimp only
  have := J.iso T hn
  let e := asIso (T.toSlot a (J.beat n))
  rw [← H0_iso e, ← H1_iso e]
  simp [m, beat, kernel_pulse, FreqBox.width_pole_single, FreqBox.mu_pulse]

lemma little {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n in atTop, H0 (T.slot a (J.beat n)) (-a) ≤ ε * J.m n := by
  filter_upwards [(J.dev T ha).eventually (ge_mem_nhds hε)] with n hn
  exact (le_add_of_nonneg_right (H1_nonneg _ _)).trans ((div_le_iff₀ (J.pos n)).mp hn)

end Concert

variable (T : Tape A) {a b e : ℝ}

/-- The test modulo L costs at most e, in length. -/
def Bleed (W : Cut (T.obj a ⊗ X)) (L : Subobject X) (p : Profile) (e : ℝ) : Prop :=
  GapLE ((sat W).push (T.eval a p ▷ X)) (Subobject.tensor ⊤ L) e

structure Reads (F : Level) (W : Cut (T.obj a ⊗ X)) (L : Subobject X) : Prop where
  clear : Clear W
  leak (J : Concert F) : ∀ ε > 0, ∀ᶠ n in atTop, T.Bleed W L (J.beat n) (ε * J.m n)

variable {T} {W W' : Cut (T.obj a ⊗ X)} {p : Profile} {L L' : Subobject X}

lemma Bleed.mono (h : T.Bleed W L p e) (c : Clear W) (c' : Clear W') (hw : W' ≤ W) (hL : L ≤ L') :
    T.Bleed W' L' p e :=
  GapLE.mono h (Subobject.push_mono _ (c'.rational.sat_mono c.rational hw))
    (Subobject.tensor_mono le_rfl hL)

lemma Bleed.weaken (h : T.Bleed W L p e) {e'} (he : e ≤ e') :
    T.Bleed W L p e' := GapLE.weaken h he

lemma Reads.top (c : Clear W) : T.Reads F W ⊤ := by
  refine ⟨c, fun J ε hε ↦ Eventually.of_forall fun n ↦ ?_⟩
  apply GapLE.weaken _ (mul_pos hε (J.pos n)).le
  apply GapLE.of_le
  simp

lemma Reads.mono (h : T.Reads F W L) (c : Clear W') (hw : W' ≤ W) (hl : L ≤ L') :
    T.Reads F W' L' :=
  ⟨c, fun J ε hε ↦ (h.leak J ε hε).mono fun _ hi ↦ hi.mono h.clear c hw hl⟩

lemma top_tensor_fmap (X : A.C) [Bundle X] (M : Subobject Y) :
    Subobject.tensor (⊤ : Subobject X) M = M.fmap (tensorLeft X) := by
  rw [top_tensor_image]; rfl

lemma top_tensor_inf (Y : A.C) [Bundle Y] (L L' : Subobject X) :
    Subobject.tensor (⊤ : Subobject Y) (L ⊓ L') =
      Subobject.tensor ⊤ L ⊓ Subobject.tensor ⊤ L' := by
  simp only [top_tensor_fmap, Subobject.fmap_inf]

lemma top_tensor_pull (Z : A.C) [Bundle Z] (L : Subobject X) (f : Y ⟶ X) :
    Subobject.tensor (⊤ : Subobject Z) (L.pull f) =
      (Subobject.tensor ⊤ L).pull (Z ◁ f) := by
  simp only [top_tensor_fmap, Subobject.fmap_pull]
  rfl

lemma Bleed.inf {e'} (h : T.Bleed W L p e) (k : T.Bleed W' L' p e') (c : Clear W) (c' : Clear W') :
    T.Bleed (W ⊓ W') (L ⊓ L') p (e+e') := by
  rw [Bleed, c.rational.sat_inf c'.rational, top_tensor_inf]
  exact (GapLE.inf h k).mono (le_inf (Subobject.push_mono _ inf_le_left)
    (Subobject.push_mono _ inf_le_right)) le_rfl

lemma Bleed.sup [Neutral X] [T.Base] {e'} (h : T.Bleed W L p e) (k : T.Bleed W' L' p e')
    (c : Clear W) (c' : Clear W') :
    T.Bleed (W ⊔ W') (L ⊔ L') p (e+e') := by
  rw [Bleed, c.sat_sup c', Subobject.tensor_sup, Subobject.push_sup]
  exact GapLE.sup h k

lemma Bleed.pull (h : T.Bleed W L p e) (c : Clear W) (f : Y ⟶ X) :
    T.Bleed (pullCut (_ ◁ f) W) (L.pull f) p e := by
  rw [Bleed, c.rational.sat_pull, top_tensor_pull, ← gapLE_push_iff, ← Subobject.push_comp,
    ← whisker_exchange, Subobject.push_comp]
  apply GapLE.mono h _ le_rfl
  exact Subobject.push_mono _ (Subobject.push_pull_le ..)

section
variable [Neutral X] [T.Base]

lemma Reads.inf (h : T.Reads F W L) (k : T.Reads F W' L') :
    T.Reads F (W ⊓ W') (L ⊓ L') := by
  refine ⟨h.clear.inf k.clear, fun J ε hε ↦ ?_⟩
  filter_upwards [h.leak J _ (half_pos hε), k.leak J _ (half_pos hε)] with n hn kn
  exact (hn.inf kn h.clear k.clear).weaken (by linarith)

lemma Reads.sup (h : T.Reads F W L) (k : T.Reads F W' L') :
    T.Reads F (W ⊔ W') (L ⊔ L') := by
  refine ⟨h.clear.sup k.clear, fun J ε hε ↦ ?_⟩
  filter_upwards [h.leak J _ (half_pos hε), k.leak J _ (half_pos hε)] with n hn kn
  exact (hn.sup kn h.clear k.clear).weaken (by linarith)

lemma Reads.pull [Neutral Y] (h : T.Reads F W L) (f : Y ⟶ X) :
    T.Reads F (pullCut (_ ◁ f) W) (L.pull f) :=
  ⟨h.clear.pull _, fun J ε hε ↦ (h.leak J ε hε).mono fun _ hn ↦ hn.pull h.clear f⟩

end

private lemma tensor_reflect (f : Y ⟶ Z) {d : Depth A} (hf : IsIso (d.redMap f))
    (h : d.down X ≤ L) :
    (Subobject.tensor ⊤ L).pull (f ▷ X) = Subobject.tensor ⊤ L := by
  have hk := (d.kills_quot_iff L).mpr h
  have := hk.isIso_π_whiskerRight Y
  have := hk.isIso_π_whiskerRight Z
  have : IsIso (f ▷ L.quot) := by
    refine IsIso.of_isIso_fac_right (f := d.π Z ▷ L.quot)
      (h := (d.π Y ▷ L.quot) ≫ (d.redMap f ▷ L.quot)) ?_
    rw [← comp_whiskerRight, ← comp_whiskerRight, d.π_redMap]
  rw [top_tensor_kernel, ← Subobject.kernel_comp, ← whisker_exchange, Subobject.kernel_comp,
    Subobject.kernel_eq_bot_iff.mpr inferInstance, Subobject.pull_bot, top_tensor_kernel]

variable [Shifts A] [H.Good A] [T.Good] {V : Cut (T.obj b ⊗ X)}

lemma Bleed.pull_radix (h : T.Bleed V L p e) (c : Clear V) (hp : T.Spoken p)
    (r : Nat.Primes) (hab : a ≤ b) {d : Depth A}
    (off : ∀ D, d.Coprm (A.shiftP r D)) (hd : d.down X ≤ L) :
    T.Bleed (pullCut (T.radix r a b ▷ X) V) L p e := by
  rw [Bleed, c.rational.sat_pull, ← tensor_reflect _ (hp.iso_red_slotRadix r hab off) hd,
    ← gapLE_push_iff, ← Subobject.push_comp, ← comp_whiskerRight, hp.eval_slotRadix r hab,
    comp_whiskerRight, Subobject.push_comp]
  apply GapLE.mono h _ le_rfl
  exact Subobject.push_mono _ (Subobject.push_pull_le ..)

variable [Neutral X]

lemma Reads.pull_radix (h : T.Reads F V L) (r : Nat.Primes) (hab : a ≤ b) {d : Depth A}
    (off : ∀ D, d.Coprm (A.shiftP r D)) (hd : d.down X ≤ L) :
    T.Reads F (pullCut (T.radix r a b ▷ X) V) L :=
  ⟨h.clear.pull _, fun J ε hε ↦ (h.leak J ε hε).mono fun n hn ↦
    hn.pull_radix h.clear (J.spoken T n) r hab off hd⟩

lemma Reads.push_radix (h : T.Reads F W L) (r : Nat.Primes) (hab : a ≤ b) :
    T.Reads F (pushCut (T.radix r a b ▷ X) W) L := by
  refine ⟨h.clear.push _, fun J ε hε ↦ ?_⟩
  filter_upwards [h.leak J ε hε] with n hn
  rw [Bleed, h.clear.sat_push, ← Subobject.push_comp, ← comp_whiskerRight,
    ← (J.echo T n).eval_slotRadix r hab, comp_whiskerRight, Subobject.push_comp]
  apply (GapLE.push hn _).mono le_rfl
  rw [Subobject.push_tensor_whiskerRight]
  exact Subobject.tensor_mono le_top le_rfl

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
