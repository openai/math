module
public import OAI.NumberTheory.EllipticRank.Oscillator.Buckle
public import OAI.NumberTheory.EllipticRank.Oscillator.Dice

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open NSA Growth HX HX.Obj HX.Swatch Dice
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {X : C.Obj} {n : ℕˢ}

/-- Masks and word action. -/
structure Rig (n : ℕˢ) (X : C.Obj) where
  short : G.Mod n
  mask : ℕˢ → X.End
  xorLane : Dice n → X.Aut
  legal_mask : Legal mask
  legal_lane : Legal xorLane
  proj k : (mask k).Projector
  comm k l : (mask k).comp (mask l) = (mask l).comp (mask k)
  xor_mul x y : xorLane (turn x y) = xorLane x * xorLane y
  bright x k : plain x k →
    (xorLane x).hom.comp (mask k) = (mask k).comp (xorLane x)
  dark x k : ¬ plain x k →
    (xorLane x).hom.comp (mask k) = (Hom.id X - mask k).comp (xorLane x)

namespace Rig
variable (r : Rig n X)
local notation "Row" => Swatch (Dice n) X

attribute [legal] Rig.legal_mask Rig.legal_lane

/-- Legal butterfly trajectory. -/
structure Walks (a : ℕˢ → Row) : Prop where
  nice : Legal a
  step (k) : k < n → a (k+1) = (a k).flap (r.mask k) (switch k)

def fixup (A : Row) : Row := A.map ⟨fun x => (r.xorLane x).hom,by legal⟩

@[legal] theorem legal_fixup : Legal r.fixup := by unfold fixup; legal

@[simp] theorem fixup_val (A : Row) (x) :
    (r.fixup A).val x = (r.xorLane x).image (A.val x) := rfl

@[simp] theorem fixup_loss (A B : Row) : (r.fixup A).loss (r.fixup B) = A.loss B := by
  simp [loss]

@[simp] theorem fixup_vol (A : Row) : (r.fixup A).vol = A.vol := by simp [vol]

@[simp] theorem xor_blank : r.xorLane blank = 1 := by
  have e := (r.xor_mul blank blank).symm
  rw [turn_self] at e
  exact mul_right_cancel (e.trans (one_mul _).symm)

/-- Soft for all masks. -/
def Shaded (A : Row) := ∀ j, A.Soft (r.mask j)

variable {r}
variable {a b : ℕˢ → Swatch (Dice n) X}

theorem flap_turn (A : Row) (x : Dice n) (p : X.End) (k : ℕˢ) :
    (A.flap p (switch k)).roll (turn x) = (A.roll (turn x)).flap p (switch k) := by
  refine Swatch.ext fun i => ?_
  simp only [roll_val,flap_val,switch]
  rw [← turn_assoc,← turn_assoc,turn_comm x (single k)]

theorem Walks.roll (h : r.Walks a) (x : Dice n) : r.Walks (fun k => (a k).roll (turn x)) where
  nice := by
    have j : Legal a := h.nice
    legal
  step k l := by rw [h.step k l,flap_turn]

private theorem telescope {f : ℕˢ → G.R} (g : G.Mod n) (l : Legal f)
    (e : ∀ i < n, f (i+1) = f i) : f n = f 0 :=
  le_antisymm (l.descend g (fun i h => (e i h).le)) (l.ascend g (fun i h => (e i h).ge))

variable [Testable (Dice n)]

theorem Walks.volume (h : r.Walks a) : (a n).vol = (a 0).vol := by
  have j : Legal a := h.nice
  exact telescope (f:=fun i => (a i).vol) r.short (by legal)
    fun i l => by rw [h.step i l,flap_vol _ (r.proj _) (turn_inv _).bijective]

theorem Walks.shaded (h : r.Walks a) (s : r.Shaded (a 0)) {k} (hk : k ≤ n) :
    r.Shaded (a k) := by
  intro p
  have j : Legal a := h.nice
  unfold Soft
  refine le_antisymm (le_trans ?_ (s p).le) (loss_nonneg ..)
  refine Legal.descend (f:=fun i => ((a i).act (r.mask p)).loss (a i))
    (by legal) (n:=k) (by
      have l : (k : ℝˢ) ≤ n := by standardize with hk; exact_mod_cast hk
      trop [r.short]) fun i l => ?_
  rw [h.step i (l.trans_le hk)]
  exact act_flap _ _ (r.proj _) (turn_inv _).bijective (r.comm ..)

theorem Walks.loss_eq (h : r.Walks a) (g : r.Walks b)
    (s : r.Shaded (a 0)) (t : r.Shaded (b 0)) :
    (a n).loss (b n) = (a 0).loss (b 0) := by
  have j : Legal a := h.nice
  have k : Legal b := g.nice
  refine telescope (f:=fun i => (a i).loss (b i)) r.short (by legal) fun i l => ?_
  rw [h.step i l,g.step i l]
  exact flap_loss (h.shaded s l.le _) (g.shaded t l.le _) (r.proj _) (turn_inv _)

theorem Shaded.roll {A} (h : r.Shaded A) (x) : r.Shaded (A.roll (turn x)) := by
  intro j
  change ((A.act _).roll _).loss _ = _
  rw [roll_loss _ _ (turn_inv _).bijective]
  exact h j

/-- Zero final loss after a matched action/shift, tracking offset bit by bit. -/
theorem Walks.offset (h : r.Walks a) (s : r.Shaded (a 0)) (x)
    (lit : (a 0).Soft (r.xorLane x)) :
    ((a n).act (r.xorLane x)).loss ((a n).roll (turn x)) = 0 := by
  let p := r.xorLane x
  have j : Legal a := h.nice
  have e := Legal.descend
    (f:=fun k => ((a k).act p).loss ((a k).roll (turn (fore x k))))
    (by legal) r.short fun k l => by
      rw [h.step k l]
      by_cases g : plain x k
      · rw [fore_plain _ _ g,flap_turn]
        exact act_flap _ _ (r.proj _) (turn_inv _).bijective (r.bright _ _ g)
      · have w (Z : Row) : Z.roll (turn (fore x (k+1))) =
            (Z.roll (turn (fore x k))).roll (switch k) := by
          refine Swatch.ext fun i => ?_
          simp only [roll_val,fore_busy _ _ g,switch]
          rw [turn_comm (single k) (fore x k),turn_assoc]
        rw [w,flap_turn]
        exact act_flap_flip _ ((h.shaded s l.le).roll _ _) (r.proj _) (r.proj _) (turn_inv _)
          (r.dark _ _ g)
  rw [fore_zero,fore_end,
    show (a 0).roll (turn blank) = a 0 from Swatch.ext fun _ => by simp] at e
  exact le_antisymm (e.trans_eq lit) (loss_nonneg ..)

omit [Testable (Dice n)] in
theorem fixup_roll (A : Row) (x) :
    r.fixup (A.roll (turn x)) = ((r.fixup A).act (r.xorLane x)).roll (turn x) := by
  refine Swatch.ext fun i => ?_
  simp only [roll_val,act_val,fixup_val]
  rw [← Iso.image_mul,← r.xor_mul,turn_twice]

theorem Walks.coherent (h : r.Walks a) (s : r.Shaded (a 0)) (x)
    (lit : (a 0).Soft (r.xorLane x)) :
    (r.fixup (a n)).loss ((r.fixup (a n)).roll (turn x)) = 0 := by
  convert h.offset s x lit using 1
  simp only [loss,fixup_val,roll_val,act_val]
  congr 1
  funext i
  rw [← Iso.leak_image (r.xorLane (turn x i)) ((r.xorLane x).image _) _,
    ← Iso.image_mul, ← r.xor_mul,turn_comm _ x,turn_twice]

end Rig
end OAI.NumberTheory.RankCircuits.Butterfly
