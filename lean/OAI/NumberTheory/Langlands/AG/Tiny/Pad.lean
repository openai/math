module

public import OAI.NumberTheory.Langlands.AG.ThinTrim
public import OAI.NumberTheory.Langlands.AG.TinyAPI
public import OAI.NumberTheory.Langlands.AG.Extra
import OAI.NumberTheory.Langlands.AG.EtaleAtlas
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QIdealDescent

/-! # Padding reaches radical and swallows fg errors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny

open Langlands



lemma char (hx : Charted X) : Fact (ringChar k).Prime ∧ PerfectRing k (ringChar k) := by
  obtain ⟨_, _, h, _⟩ := hx.atlas
  obtain ⟨p, hp, hc, hq, _⟩ := h.domain
  obtain rfl := (ringChar.eq k p).symm
  exact ⟨hp, hq⟩

lemma fpqc {f : X ⟶ Y} (hf : Etale f) (hs : Function.Surjective (ptMap f)) :
    FpqcSurj f := by
  have j : FpqcJoint (fun _ : Unit => f) :=
    .of_flat_lfp (fun _ => hf.smooth.flat) (fun _ => hf.smooth.locallyFinitePresentation)
      (fun y => ⟨(), hs y⟩)
  intro _ x
  exact (j x).mono (fun _ ⟨_, a⟩ => a)

variable [ChartedAPI k]

lemma affine [ChartedExtra k] (hx : Charted X) :
    ∃ A, ∃ a : Spec A ⟶ X, PQPChart a ∧ FpqcSurj a := by
  obtain ⟨U, b, h, hs⟩ := hx.atlas
  have := h.domain.qcSepScheme
  obtain ⟨A, a, ha, ht⟩ := exists_affine_atlas U
  exact ⟨_, _, ⟨h.domain.etale_affine ha (.spec A), ha.comp h.etale⟩,
    ht.comp (fpqc h.etale hs)⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma eventually_le [ChartedExtra k] (hx : Charted X) {g : ℕ → QIdeal X} (hg : Monotone g)
    (hj : J.FG) (h : J ≤ ⨆ n, g n) : ∀ᶠ n in atTop, J ≤ g n := by
  obtain ⟨A, a, _, hs⟩ := affine hx
  let x := a.app (𝟙 A)
  have e := h x
  rw [QIdeal.val_iSup] at e
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := ((Submodule.fg_iff_compact _).mp (hj x)) _ _ (Set.range_nonempty _)
    (Monotone.directed_le fun _ _ l => hg l x).directedOn_range isLUB_iSup e
  filter_upwards [eventually_ge_atTop n] with m hm
  refine le_trans ?_ (hg hm)
  refine hs.joint.ideal_le fun _ _ y => ?_
  rw [QIdeal.val_pull, QIdeal.val_pull, show a.app y = X.map y x by
    dsimp [x]; rw [← a.naturality]; simp, J.naturality, (g _).naturality]
  exact Ideal.map_mono hn

lemma Center.pb (h : Center I.vanishing z) (hy : Charted Y) (a : Y ⟶ X) :
    Center (I.pull a).vanishing (pb.snd z a) where
  total := hy
  special := h.special.pb hy h.total z a
  closedImm := ChartedAPI.closed_base h.closedImm (pb.isPullback ..)
  range := by rw [(Space.pb.isPullback ..).flip.range_ptMap, h.range, QIdeal.vanishing_pull]

variable [Fact (ringChar k).Prime] [PerfectRing k (ringChar k)]

variable (hx : Charted X)

def pad (hx : Charted X) (I : QIdeal X) : ℕ → QIdeal X :=
  have := hx.isPerfect (ringChar k)
  I.thin (ringChar k)

lemma fg_pad (hi : I.FG) (n) : (pad hx I n).FG := by
  have := hx.isPerfect (ringChar k)
  exact hi.thin (ringChar k) n

lemma le_pad (I : QIdeal X) (n) : I ≤ pad hx I n := by
  have := hx.isPerfect (ringChar k)
  exact I.le_thin (ringChar k) n

lemma vanishing_pad (I : QIdeal X) (n) : (pad hx I n).vanishing = I.vanishing := by
  have := hx.isPerfect (ringChar k)
  exact I.vanishing_thin (ringChar k) n

lemma pull_pad (hy : Charted Y) (a : Y ⟶ X) (I : QIdeal X) (n) :
    (pad hx I n).pull a = pad hy (I.pull a) n := by
  have := hx.isPerfect (ringChar k)
  have := hy.isPerfect (ringChar k)
  exact I.pull_thin (ringChar k) n a

lemma pad_sq (I : QIdeal X) (n) : pad hx I n ≤ pad hx I (n+1) * pad hx I (n+1) := by
  have := hx.isPerfect (ringChar k)
  intro A x
  unfold pad
  rw [← I.map_thin_succ (ringChar k), QIdeal.val_mul, ← pow_two]
  exact Ideal.map_le_iff_le_comap.mpr fun _ ha =>
    Ideal.pow_le_pow_right (Fact.out (p := (ringChar k).Prime)).two_le (Ideal.pow_mem_pow ha _)

variable {hx}

lemma Center.defines (h : Center I.vanishing z) :
    (⨆ n, pad h.total I n).Defines z := by
  have := h.total.isPerfect (ringChar k)
  exact I.defines_thinSum (ringChar k) h.total h.special.reduced h.closedImm h.range

lemma Center.pull_pad (h : Center I.vanishing z) (n) : (pad h.total I n).pull z = ⊥ := by
  refine bot_unique (le_trans (QIdeal.pull_mono _ (le_iSup ..)) ?_)
  intro A x
  have w : (Subsp.range z).mem (z.app x) := ⟨_, rfl⟩
  rw [h.defines.range, QIdeal.mem_zeros] at w
  exact w.le

variable [ChartedExtra k]

lemma Center.swallow (h : Center I.vanishing z) (hj : J.FG) {K : QIdeal X}
    (e : J.pull z ≤ K.pull z) : ∀ᶠ n in atTop, J ≤ K ⊔ pad h.total I n := by
  have := h.total.isPerfect (ringChar k)
  refine eventually_le h.total (fun _ _ l => sup_le_sup_left
    (I.thin_monotone (ringChar k) l) _) hj ?_
  refine le_trans (b := K ⊔ ⨆ n, pad h.total I n) ?_ (sup_le (le_iSup_of_le 0 le_sup_left)
    (iSup_le fun n => le_iSup_of_le n le_sup_right))
  rw [← QIdeal.zeros_le_iff]
  intro A x hx
  rw [QIdeal.mem_zeros, QIdeal.val_sup, sup_eq_bot_iff] at hx
  obtain ⟨y, rfl⟩ : (Subsp.range z).mem x := h.defines.range.symm ▸ hx.2
  exact bot_unique ((e y).trans hx.1.le)

lemma Center.swallow_sq (h : Center I.vanishing z) (hj : J.FG)
    (e : J.pull z = ⊥) : ∀ᶠ n in atTop, J ≤ pad h.total I n * pad h.total I n := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h.swallow hj (K := ⊥) e.le)
  refine eventually_atTop.mpr ⟨n+1, ?_⟩
  rintro (_|m) hm
  · omega
  · exact le_trans (by simpa using hn m (by omega)) (pad_sq ..)

lemma Center.merge (h : Center I.vanishing z) (hj : J.FG) {K : QIdeal X} (hk : K.FG)
    (e : J.pull z = K.pull z) :
    ∀ᶠ n in atTop, J ⊔ pad h.total I n = K ⊔ pad h.total I n := by
  filter_upwards [h.swallow hj e.le, h.swallow hk e.ge] with n l r
  exact (sup_le l le_sup_right).antisymm (sup_le r le_sup_right)


lemma lift_of_fg (hi : I.FG) (h : Center I.vanishing z) (hj : J.FG) :
    Lift I z (J.pull z) (fun n => J ⊔ pad h.total I n) where
  fg n := hj.sup (fg_pad h.total hi n)
  le n := (le_pad _ _ _).trans le_sup_right
  pull n := by rw [QIdeal.pull_sup, h.pull_pad, sup_bot_eq]
  eq {U V} {f g} e v hv F G sf sg d := by
    rw [← QIdeal.pull_comp, ← QIdeal.pull_comp, sf, sg] at d
    filter_upwards [hv.merge (hj.pull f) (hj.pull g) d] with n w
    rw [QIdeal.pull_sup, QIdeal.pull_sup, pull_pad _ hv.total, pull_pad _ hv.total, ← e]
    exact w

end Tiny
end OAI.NumberTheory.Langlands.AG
