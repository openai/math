module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Compare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Rank
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-! Error against a single patch. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac

variable {B : Cloud}
variable {X Y Z : B.N}
local notation "R" => B.R.active.wr
local notation "Pu" => B.R.stored.Supports ⊥

local notation "K" => B.W.coeff
local notation "rk" => B.W.crk
local notation "ρ" => B.W.rank

local notation "L" => B.R.active.wl
variable {A C : B.N} (p : B.W.Mat A C) (d : ℝ)
    (f : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y)) (u : B.W.Mat X Y)

lemma zero_leak {p : B.W.Mat A C} (hp : Pu p) :
    leak p (L A u) u = 0 := gap_outside hp _

lemma leak_add (g : B.W.Mat (A ⊗ₒ X) (A ⊗ₒ Y)) (v : B.W.Mat X Y) :
    rk d (leak p (f+g) (u+v)) ≤ rk d (leak p f u) + rk d (leak p g v) := by
  rw [leak, Active.wl_add, gap_add]
  exact crk_add ..

lemma leak_seq (g : B.W.Mat (A ⊗ₒ Y) (A ⊗ₒ Z)) (v : B.W.Mat Y Z) :
    rk d (leak p (f ≫ₐ g) (u ≫ₐ v)) ≤ rk d (leak p f u) + rk d (leak p g v) := by
  rw [leak, Active.wl_seq, gap_seq, add_comm (B.W.crk ..)]
  exact (crk_add ..).trans (add_le_add (crk_pre ..) (crk_post ..))

lemma leak_bind (Z : B.N) :
    rk d (leak p (bind f Z) (R u Z)) ≤ rk d (leak p f u) * ρ Z := by
  rw [leak, outside_bind, gap_bind, bind, ← B.R.crk_wr]
  exact (crk_pre ..).trans (crk_post ..)

lemma leak_once (hp : Pu p) (hm : (K p d).Epic) (size : ρ A = ρ C) :
    rk d (f - L A u) = rk d (leak p f u) := by
  have h : (K p d).Monic := by
    rw [(len_faithful _).monic_iff, (len _).rk_epic hm, B.W.len_eval, B.W.len_eval, size]
  rw [leak, gap, (hp.commute_all u).eq, ← Mor.sub_seq, Wires.crk, Wires.crk,
    B.W.coeff_seq, (len _).rk_seq_monic _ (mono_shift h Y)]

variable [B.Central]

lemma leak_raise {G : Gauge A} {z}
    (r : Raised (G.extBy X) (G.extBy Y) 0 f z) :
    rk d (leak (G.h ≫ₐ p) z u) ≤ rk d (leak p f u) := by
  have e : z ≫ₐ R G.h Y = R G.h X ≫ₐ f := r.unraise rfl
  rw [leak, gap, Active.wr_seq, Active.wr_seq, ← Mor.seq_assoc, e,
    Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_sub]
  exact crk_pre ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
