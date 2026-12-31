module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Prep
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Length.Recover
import Mathlib.Tactic.LinearCombination

/-!
# Precomposing a column

Normalize the source via precomposition with a static MDS test.
For a column U → Y with domain miss ε, the map Y → U should be
MDS on U/H (H = horizontal kernel). Since Dom/H embeds up to a
quotient into Y, its profile ≤ rank of Y. Thus the induced Y → U/H
misses only ε, so the column image on Y loses only ε.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open bip

section

variable {N C : Ac} [Abel C] [Measured C] {X Y Z : N}
variable (L : AF N C)

def hori (p : Sb (L (bip X Y))) : Sb (L X) :=
  (L.map fst).push (p ⊓ (L.map snd).ker)

def vert (p : Sb (L (bip X Y))) : Sb (L Y) :=
  (L.map snd).push (p ⊓ (L.map fst).ker)

lemma rk_vert (p : Sb (L (bip X Y))) :
    rk ((L.map fst).push p) + rk (vert L p) = rk p := by
  have z : p ⊓ (L.map fst).ker ⊓ (L.map snd).ker = ⊥ := by
    rw [← le_bot_iff]
    rintro v ⟨⟨-,h⟩,k⟩
    rw [Mor.mem_ker] at h k
    rw [Sb.mem_bot]
    exact L.pair_ext (by rw [Mor.map_zero, h]) (by rw [Mor.map_zero, k])
  rw [← rk_push_add (L.map fst) p]
  have r := rk_push_add (L.map snd) (p ⊓ (L.map fst).ker)
  rw [z, Sb.rk_bot, add_zero] at r
  rw [← r]; rfl

omit [Measured C] in
lemma mem_vert {p : Sb (L (bip X Y))} {y} :
    y ∈ vert L p ↔ L.pair 0 y ∈ p := by
  constructor
  · rintro ⟨v,⟨hv,h0⟩,rfl⟩
    rw [Mor.mem_ker] at h0
    rwa [← h0, AF.pair_eta]
  · intro h
    exact ⟨_, ⟨h, Mor.mem_ker.mpr (L.fst_pair ..)⟩, L.snd_pair ..⟩

lemma profile_hori [Depths C] [(len C).DepthBounded] (p : Sb (L (bip X Y))) (t) :
    (len C).profile ((hori L p).proj.push ((L.map fst).push p)).obj t ≤
      (len C).profile (L Y) t := by
  let g := p.incl ≫ₐ L.map snd
  have k : g.factor.ker ≤ (p.incl ≫ₐ L.map fst ≫ₐ (hori L p).proj).ker := by
    rw [Mor.ker_factor]
    intro v hv
    change v ∈ (p.incl ≫ₐ L.map snd).ker at hv
    rw [Mor.mem_ker, Mor.seq_apply] at hv
    rw [Mor.mem_ker, Mor.seq_apply, Mor.seq_apply, ← Mor.mem_ker, Sb.ker_proj]
    exact ⟨_, ⟨p.incl_mem v, Mor.mem_ker.mpr hv⟩, rfl⟩
  rw [← Mor.seq_push, ← p.range_incl, ← Mor.range_seq]
  rw [p.range_incl, ← g.factor_epic.seq_desc _ k, g.factor_epic.range_seq]
  exact ((len C).profile_epic (Mor.factor_epic _) t).trans ((len C).profile_sub ..)

def Pre (p : Sb (L (bip X Y))) (q : Sb (L (bip Z Y))) (m : Mor (L Z) (L X)) : Prop :=
  ∀ x y, L.pair x y ∈ q ↔ L.pair (m x) y ∈ p

variable {L} {p : Sb (L (bip X Y))} {q : Sb (L (bip Z Y))} {m : Mor (L Z) (L X)}

omit [Measured C] in
lemma Pre.fst (h : Pre L p q m) :
    (L.map bip.fst).push q = m.pull ((L.map bip.fst).push p) := by
  ext z
  rw [Mor.mem_pull, Mor.mem_push, Mor.mem_push, L.exists_pair (X := Z),
    L.exists_pair (X := X)]
  unfold Pre at h
  simp [h]

lemma Pre.almost {ε : ℝ} (h : Pre L p q m)
    (k : Almost (L.map (@bip.fst _ X Y)) p ε) :
    Almost (L.map (@bip.fst _ Z Y)) q (2 * ε) := by
  have l : vert L q = vert L p := by
    ext
    rw [mem_vert, h, Mor.map_zero, mem_vert]
  have r := k.dom
  constructor
  · rw [h.fst, ← m.pull_top]
    exact (m.gap_pull ..).trans (r.trans (by linarith [(gap_nonneg _ _).trans r]))
  · have n := gap_nonneg ⊤ ((L.map bip.fst).push q)
    rw [gap_top] at n r
    rw [← rk_vert, l]
    linear_combination k.total + r + n + rk_vert L p

omit [Measured C] in
lemma Pre.snd_le (h : Pre L p q m) :
    (L.map snd).push q ≤ (L.map snd).push p := by
  rintro y ⟨v,hv,rfl⟩
  exact ⟨_, (h ..).mp (by rwa [L.pair_eta]), L.snd_pair _ _⟩

omit [Measured C] in
private lemma pre_more (h : Pre L p q m) :
    (L.map snd).push (p ⊓ (L.map fst ≫ₐ (hori L p).proj).pull (m ≫ₐ (hori L p).proj).range)
      ≤ (L.map snd).push q := by
  rintro y ⟨v,⟨hv,z,hz⟩,rfl⟩
  have hx : (m z - L.map fst v) ∈ hori L p := by
    rw [← (hori L p).ker_proj, Mor.mem_ker, Mor.map_sub, sub_eq_zero]
    rwa [Mor.seq_apply, Mor.seq_apply] at hz
  obtain ⟨w,⟨hw,h0⟩,we⟩ := hx
  have e : w + v = L.pair (m z) (L.map snd v) := by
    apply L.pair_ext
    · rw [Mor.map_add, we, sub_add_cancel, AF.fst_pair]
    · rw [Mor.map_add, Mor.mem_ker.mp h0, zero_add, AF.snd_pair]
  refine ⟨L.pair z _, (h ..).mpr ?_, L.snd_pair ..⟩
  rw [← e]
  exact p.add_mem hw hv

lemma Pre.mds [Depths C] [(len C).DepthBounded] (h : Pre L p q m)
    {d r : ℝ} (hk : Depths.Killed d (L X))
    (hr : ∀ t, (len C).profile (L Y) t ≤ r)
    (hm : ∀ t, (len C).profile (m ≫ₐ (hori L p).proj).range.obj t =
      min ((len C).profile (hori L p).quot t) r) :
    rk ((L.map snd).push p) ≤ rk ((L.map snd).push q) + gap ⊤ ((L.map bip.fst).push p) := by
  have gr : gap ⊤ (m ≫ₐ (hori L p).proj).range ≤ gap ⊤ ((L.map bip.fst).push p) := by
    have mm := (hori L p).proj.gap_push ⊤ ((L.map bip.fst).push p)
    rw [Mor.push_top, (hori L p).proj_epic.range] at mm
    refine le_trans ?_ mm
    rw [gap_top, gap_top, sub_le_sub_iff_left]
    refine (len C).le_of_profile_le ((hk.quot (hori L p)).sub _) ?_
    intro t _ _
    rw [hm]
    exact le_min ((len C).profile_sub ..) ((profile_hori L p t).trans (hr t))
  rw [← sub_le_iff_le_add']
  refine (delta ..).trans ((gap_anti_right (pre_more h) _).trans
    (((L.map snd).gap_push ..).trans ?_))
  change gap p (p ⊓ _) ≤ _
  rw [gap, ← inf_assoc, inf_idem, ← gap, ← Mor.gap_gc]
  exact (gap_mono_left le_top _).trans gr

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
