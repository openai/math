module
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Image
import Mathlib.Tactic.Linarith

/-!
# Rank monotonicity along pencils

Two commuting sections with jointly zero kernel do not decrease length,
in the sense that the sum of their images has length at least that of
the source, also after restriction to any cut. We need an infinite chain
of such sections, not merely one pair.

The proof estimates lengths successively on power kernels; it applies
in any sheet with local length, and requires no supply of scalars.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {ι : Type*}

/-- Commuting sections with jointly zero kernel, moving objects according
to an arbitrary shift of indices. -/
public structure MonoBin (X : ι → C.Ob) (σ : ι → ι) (s t : ι → C.Arr) : Prop where
  left (i) : s i :ₒ X i ⟶ X (σ i)
  right (i) : t i :ₒ X i ⟶ X (σ i)
  comm (i) : s (σ i) ⊚ t i = t (σ i) ⊚ s i
  mono (i) {x} : x ∈ (X i).full → s i x = 0 → t i x = 0 → x = 0

/-- This pair of arrows expands cuts (local length is bounded by length
of image sum, for every local length). -/
@[expose] public def Expands (X : C.Ob) (f g : C.Arr) : Prop :=
  ∀ (ℓ : C.LocLen) ⦃U⦄, ℓ.Local U → U ≤ X.full → ℓ U ≤ ℓ (f.map U ⊔ g.map U)

namespace MonoBin

variable {X : ι → C.Ob} {σ : ι → ι} {s t : ι → C.Arr}

private def K (σ : ι → ι) (s : ι → C.Arr) : ℕ → ι → C.Cut
  | 0, _ => ⊥
  | n+1, i => (s i).comap (K σ s n (σ i))

variable (p : MonoBin X σ s t)
include p

private theorem comm_apply (i) (x : C.El) :
    s (σ i) (t i x) = t (σ i) (s i x) :=
  Arr.congr_apply (p.comm i) _

/-- The second section maps power kernels to power kernels. -/
private theorem action (n : ℕ) (i : ι) (x : C.El) (hx : x ∈ K σ s n i) :
    t i x ∈ K σ s n (σ i) := by
  induction n generalizing i x with
  | zero => simp only [K, Cut.mem_bot] at hx ⊢; rw [hx, map_zero]
  | succ n ih =>
    rw [K, Arr.mem_comap] at hx ⊢
    rw [(p.left _).src, p.comm_apply]
    exact ⟨(p.right i).apply_mem _, ih _ _ hx.2⟩

/-- The second section is injective on each power kernel. -/
private theorem inj (n : ℕ) (i : ι) (x : C.El) (hx : x ∈ K σ s n i) (h : t i x = 0) :
    x = 0 := by
  induction n generalizing i x with
  | zero => rwa [K, Cut.mem_bot] at hx
  | succ n ih =>
    rw [K, Arr.mem_comap, (p.left i).src] at hx
    refine p.mono i hx.1 (ih _ _ hx.2 ?_) h
    rw [← p.comm_apply, h, map_zero]

variable {ℓ : C.LocLen}

private theorem preserves {i n} (U : C.Cut) (hl : ℓ.Local U) (hU : U ≤ (X i).full) (hK : U ≤ K σ s n i) :
    ℓ ((t i).map U) = ℓ U := by
  have hbot : U ⊓ (t i).ker = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact Cut.mem_bot.mpr (p.inj n i x (hK hx.1) hx.2.2)
  simpa only [hbot, LocLen.zero, add_zero] using
    ℓ.map (t i) hl (by rwa [(p.right i).src])

omit p in
private theorem preimBound (f : C.Arr) {U V : C.Cut} (hl : ℓ.Local U)
    (hU : U ≤ f.src.full) (hv : ℓ.Local V) :
    ℓ U + ℓ V - ℓ (f.map U ⊔ V) ≤ ℓ (U ⊓ f.comap V) := by
  have h := ℓ.gap_map f hl hU V
  rw [ℓ.gap_eq_sup (hl.map _) hv, ℓ.gap_eq] at h
  linarith only [h]

private theorem step (n : ℕ) (i : ι) (U : C.Cut) (hl : ℓ.Local U) (hU : U ≤ (X i).full) :
    ℓ U + ℓ (U ⊓ K σ s n i) - ℓ ((s i).map U ⊔ (t i).map U) ≤
      ℓ (U ⊓ K σ s (n+1) i) := by
  rw [← p.preserves (n := n) _ hl.inf_left (inf_le_left.trans hU) inf_le_right]
  refine le_trans ?_ ((preimBound (s i) hl (by rwa [(p.left i).src])
    ((hl.inf_left (V := K σ s n i)).map (t i))).trans ?_)
  · exact sub_le_sub le_rfl (ℓ.mono ((hl.map _).sup (hl.map _))
      (sup_le_sup le_rfl ((t i).map_mono inf_le_left)))
  · have h : (t i).map (U ⊓ K σ s n i) ≤ K σ s n (σ i) :=
      Arr.map_le_iff.mpr fun x hx => p.action n i x hx.2
    rw [K]
    exact ℓ.mono hl.inf_left (inf_le_inf le_rfl ((s i).comap_mono h))

/-- A commuting mono pencil expands every local cut. -/
public theorem expands (i : ι) : Expands (X i) (s i) (t i) := by
  intro ℓ U hl hU
  set V := (s i).map U ⊔ (t i).map U
  have hh (n : ℕ) : n * (ℓ U - ℓ V) ≤ ℓ (U ⊓ K σ s n i) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]; exact ℓ.nonneg hl.inf_left
    | succ n ih =>
      calc
        _ = ℓ U + n * (ℓ U - ℓ V) - ℓ V := by rw [Nat.cast_succ]; ring
        _ ≤ ℓ U + ℓ (U ⊓ K σ s n i) - ℓ V :=
          sub_le_sub (add_le_add le_rfl ih) le_rfl
        _ ≤ _ := p.step n i U hl hU
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (ℓ U / (ℓ U - ℓ V))
  exact ((div_lt_iff₀ (sub_pos.mpr h)).mp hn).not_ge ((hh n).trans (ℓ.mono hl inf_le_left))

end MonoBin

variable {ℓ : C.LocLen}

public theorem Expands.obj_le {X Y : C.Ob} {f g : C.Arr} (p : Expands X f g)
    (hf : f :ₒ X ⟶ Y) (hg : g :ₒ X ⟶ Y) :
    ℓ.Local X.full → ℓ.Local Y.full → ℓ.obj X ≤ ℓ.obj Y :=
  fun hx hy => (p ℓ hx le_rfl).trans (ℓ.mono hy (sup_le
    (hf.tgt ▸ f.map_le_full _)
    (hg.tgt ▸ g.map_le_full _)))

/-- If postcomposing expands, the pair already expands. -/
public theorem Expands.of_postcomp {X : C.Ob} {f g h : C.Arr}
    (p : Expands X (h ⊚ f) (h ⊚ g)) :
    Expands X f g := by
  intro ℓ U hl hu
  have hv := (hl.map f).sup (hl.map g)
  have hi := p ℓ hl hu
  rw [Arr.map_comp, Arr.map_comp, ← Arr.map_sup] at hi
  exact hi.trans (ℓ.map_le h hv)


section Endo

open Arr

variable {X : C.Ob} {f g : C.Arr}
variable (hf : f :ₒ X ⟶ X) (hg : g :ₒ X ⟶ X)
variable (hc : f ⊚ g = g ⊚ f)
variable [ℓ.Strict] (hl : ℓ.Local X.full)

include hf hg hc hl

private lemma chainStep (he : f.map X.full ⊔ g.map X.full = X.full)
    {K : C.Cut} (hk : K ≤ X.full) (hs : g.map K ≤ K) (hj : K ⊔ g.map X.full = X.full) :
    g.map (f.map K) ≤ f.map K ∧
    f.map K ⊔ g.map X.full = X.full ∧
    ℓ (f.map K) + ℓ (f.ker ⊓ g.ker) ≤ ℓ K := by
  have ft : ∀ U, f.map U ≤ X.full := fun U => hf.tgt ▸ f.map_le_full U
  refine ⟨?_, le_antisymm (sup_le (ft _) (hg.tgt ▸ g.map_le_full _)) ?_, ?_⟩
  · rw [← map_comp, ← hc, map_comp]; exact f.map_mono hs
  · refine he.ge.trans (sup_le ?_ le_sup_right)
    calc
      f.map X.full = f.map (K ⊔ g.map X.full) := congrArg f.map hj.symm
      _ = f.map K ⊔ g.map (f.map X.full) := by rw [Arr.map_sup, ← map_comp, hc, map_comp]
      _ ≤ _ := sup_le_sup le_rfl (g.map_mono (ft _))

  · have hK : ℓ.Local K := hl.of_le hk
    have fixed : K = g.comap K := by
      have hk' : K ≤ g.comap K := (map_le_iff_le_comap (by rwa [hg.src])).mp hs
      have hcx : g.comap K ≤ X.full := hg.src ▸ comap_le_full _ _
      have h := ℓ.gap_map g hl (hg.src ▸ le_rfl) K
      rw [ℓ.gap_eq_sup (hl.map g) hK, sup_comm, hj, ℓ.gap_eq,
        inf_eq_right.mpr hcx] at h
      exact ℓ.eq_of_le (hl.of_le hcx) hk' (sub_right_inj.mp h).symm.le
    have hker : g.ker ≤ K := by rw [fixed]; exact ker_le_comap _ _
    have hsmall : ℓ (f.ker ⊓ g.ker) ≤ ℓ (K ⊓ f.ker) :=
      ℓ.mono hK.inf_left (le_inf (inf_le_right.trans hker) inf_le_left)
    exact (add_le_add le_rfl hsmall).trans (ℓ.map f hK (by rwa [hf.src])).le

/-- For commuting endomorphisms, joint surjectivity implies joint
injectivity on objects of strict local length. Indeed consider the
descending cut chain of power images for f. The other map induces an
automorphism modulo each term, so the kernel of g lies in every term.
Thus along the chain f always loses, in length, at least the length
of the putative joint kernel. -/
public theorem ker_inf_eq_bot_of_im_sup (h : f.im ⊔ g.im = X.full) :
    f.ker ⊓ g.ker = ⊥ := by
  unfold im at h
  rw [hf.src, hg.src] at h
  set k := ℓ (f.ker ⊓ g.ker)
  have claim (n : ℕ) : ∃ K : C.Cut, K ≤ X.full ∧ g.map K ≤ K ∧
      K ⊔ g.map X.full = X.full ∧ ℓ K + n * k ≤ ℓ X.full := by
    induction n with
    | zero =>
      have hx := (hg.tgt ▸ g.map_le_full X.full : g.map X.full ≤ X.full)
      exact ⟨_, le_rfl, hx, sup_eq_left.mpr hx, by simp⟩
    | succ n ih =>
      obtain ⟨K, hk, hs, hj, hb⟩ := ih
      obtain ⟨h₁, h₂, h₃⟩ := chainStep hf hg hc hl h hk hs hj
      refine ⟨f.map K, hf.tgt ▸ f.map_le_full _, h₁, h₂, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ k, ← add_assoc]
      exact (add_le_add h₃ le_rfl).trans hb
  have hh : ℓ.Local f.ker := hl.of_le (hf.src ▸ f.ker_le_full)
  symm
  apply ℓ.eq_of_le hh.inf_left bot_le
  rw [LocLen.zero]
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (ℓ X.full / k)
  obtain ⟨K, hk, -, -, hb⟩ := claim n
  exact ((div_lt_iff₀ hp).mp hn).not_ge ((le_add_of_nonneg_left (ℓ.nonneg (hl.of_le hk))).trans hb)

end Endo

end OAI.NumberTheory.BSD.RADCOM.Sheet
