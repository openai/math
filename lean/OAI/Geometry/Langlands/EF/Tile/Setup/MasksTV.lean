module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Masks
public import OAI.Geometry.Langlands.EF.Tile.Setup.Grade
public import OAI.Geometry.Langlands.EF.DSLOps

/-!
# Trivalent realization: layer masks and compaction
-/


@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

variable {α : Type}

def pull (x : c.Mask) (y : c.Addr → α) : c.Addr → α :=
  fun r => y (c.place x r)

def push (x : c.Mask) (y : c.Addr → α) : c.Addr → α :=
  fun r => y ((c.place x).symm r)

variable [Bits α]

private lemma recenter (v : ℕ)
    (g : ((Fin c.m → Bool) × (Fin c.m → α)) → Fin c.m → α)
    (h : TC v g) :
    TC v (fun p : c.Mask × (c.Addr → α) =>
      let y := g (fun i => p.1 (c.index.symm i), fun i => p.2 (c.index.symm i))
      fun r => y (c.index r)) := by
  tvolume [h]
  simp

@[tv_rule] lemma tc_pull :
    TC (c.compactor.c * c.m * (width α + c.u + 1))
      (fun p : c.Mask × (c.Addr → α) => c.pull p.1 p.2) := by
  have h := c.compactor.tc_pull c.m α
  rw [show Nat.clog 2 c.m = c.u from Nat.clog_pow _ _ (by decide)] at h
  exact c.recenter _ _ h

@[tv_rule] lemma tc_push :
    TC (c.compactor.c * c.m * (width α + c.u + 1))
      (fun p : c.Mask × (c.Addr → α) => c.push p.1 p.2) := by
  have h := c.compactor.tc_push c.m α
  rw [show Nat.clog 2 c.m = c.u from Nat.clog_pow _ _ (by decide)] at h
  exact c.recenter _ _ h


/-- Probe if a prefix reaches position n (one-based index). -/
def probe (n : ℕ) (y : c.Mask) : Bool :=
  if h : n-1 < c.m then y (c.index.symm ⟨_,h⟩) else false

@[tv_rule] lemma tc_probe (n) : TC 0 (c.probe n) := by
  unfold probe
  by_cases h : n-1 < c.m
  · simp only [dite_eq_left h]; tvolume; simp
  · simp only [dite_eq_right h]; tvolume; simp

lemma probe_pull (n) (hn : 0 < n) (x) :
    c.probe n (c.pull x x) = true ↔ n ≤ c.size x := by
  unfold probe pull
  split
  · rw [placed, Equiv.apply_symm_apply]
    dsimp; omega
  · have := c.size_le x
    simp; omega

lemma via_probe (b : Bool) (i) (x) :
    (let y := c.pull x x
     c.push x (fun r => y r &&
       (same (c.probe (((c.index r).val / c.p.H + 1) * c.p.H) y) b &&
        decide (b = true → (c.index r).val % c.p.H = i)))) =
      c.stripe x b i := by
  funext a
  have h (n : ℕ) :
      c.probe ((n/c.p.H+1)*c.p.H) (c.pull x x) = c.full x n := by
    apply Bool.eq_iff_iff.mpr
    rw [probe_pull _ _ (Nat.mul_pos (Nat.succ_pos _) c.Hpos), ← Nat.le_div_iff_mul_le c.Hpos]
    exact decide_eq_true_iff.symm
  apply Bool.eq_iff_iff.mpr
  simp only [push, Bool.and_eq_true, same_eq_true, h, decide_eq_true_eq, stripe_iff]
  rw [pull, Equiv.apply_symm_apply]
  rfl


@[tv_rule] lemma tc_stripe (b : Bool) (i) : TC (c.total 20) (fun x => c.stripe x b i) := by
  refine TC.congr ?_ (c.via_probe b i)
  tvolume
  tile_grade

@[tv_rule] lemma tc_bin (b) : TC (c.total 10) (fun τ => c.bin τ b) := by
  change TC _ (fun τ : c.Tokens => fun a => decide ((τ a).2.2 = b))
  refine TC.congr (f := fun τ : c.Tokens => fun a => same (τ a).2.2 b) ?_ ?_
  · tvolume
    tile_grade
  · intro τ
    funext a
    apply Bool.eq_iff_iff.mpr
    simp

@[tv_rule] lemma tc_src : TC (c.total 30) c.src := by
  unfold src
  tvolume
  tile_grade

def alive (τ : c.Tokens) (f : c.Fam) : c.Mask := fun r => c.live τ (f,r)

@[tv_rule] lemma tc_alive : TC (c.total 40) c.alive := by
  change TC _ (fun τ =>
    let X := c.src τ
    fun f => c.pull (X f 0) (X f 0))
  tvolume
  tile_grade

end OAI.Geometry.Langlands.EF.Tile.Setup
