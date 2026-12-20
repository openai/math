module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Spectator
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Clash
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Sheet
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic

/-!
# Counting independent gaze tests
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open Sheet

variable {J : Type}

namespace Gaze.Valid

variable {C : Sheet} {G : Gaze C J} {A : C.Ob} {w : ℝ}

lemma rect_le (g : G.Valid A w) (j) : G.rect j ≤ A.full :=
  sup_le (g.fans.left.le_hi ..) (g.fans.right.le_hi ..)

private lemma rank_pair [Infinite J] {F H : J → ℝ → C.Cut} {s : ℝ} {U : C.Cut}
    {ℓ : C.LocLen} (loc : ℓ.Local A.full)
    (h : CompatibleFans ⊥ A.full (s*w) (s*w) F H)
    (ps : 0 < s) (pw : 1 ≤ w)
    (u : FanStable ⊥ A.full (s*w) F U)
    (u' : FanStable ⊥ A.full (s*w) H U) (i j) :
    ℓ.gap A.full (U ⊔ (F i (s/4) ⊔ H j (s/4))) =
      ℓ.gap A.full U * (1/(4*w))^2 := by
  have r := loc.isValOn bot_le
  have next := u'.sup (h.stable_left i (s/4))
  have ratio : s/4 / (s*w) = 1/(4*w) := by field_simp
  rw [← sup_assoc, ℓ.gap_of_ge (sup_le next.mem.2 (h.right.le_hi ..)), ℓ.gap_of_ge u.mem.2,
    h.right.rank_sup r next, h.left.rank_sup r u, max_eq_left (by positivity),
    min_eq_left (by nlinarith), ratio, mul_assoc, sq]

variable [Infinite J] {ℓ : C.LocLen}

lemma rect_val (g : G.Valid A w)
    (loc : ℓ.Local A.full) (pw : 1 ≤ w) (j) :
    ℓ.gap A.full (G.rect j) = ℓ A.full * (1/(4*w))^2 := by
  simpa [rect] using rank_pair loc g.fans g.pos pw g.fans.left.stable_lo
    g.fans.right.stable_lo j (G.mate j)

lemma cross_val [C.Tensor] [C.Rectangle] (g : G.Valid A w)
    {X : C.Ob} {U : C.Cut} (loc : ℓ.Local (X*A).full)
    (lat : LatMapOn ⊥ A.full ⊥ (X*A).full (X.full * ·)) (pw : 1 ≤ w)
    (u : U ≤ X.full) (j) :
    ℓ.gap (X*A).full (X.cross A U (G.rect j)) =
      ℓ.gap (X*A).full (U*A.full) * (1/(4*w))^2 := by
  rw [Ob.cross, rect, Cut.mul_sup_cut]
  exact rank_pair (F := fun i t => X.full * G.x i t) (H := fun i t => X.full * G.y i t) loc
    (g.fans.map lat (fun _ _ => rfl) (fun _ _ => rfl)) g.pos pw
    (g.fans.left.stable_cylinder_left lat (fun _ _ => rfl) u)
    (g.fans.right.stable_cylinder_left lat (fun _ _ => rfl) u) _ _

private lemma add_codim {V X Y Z : C.Cut} (loc : ℓ.Local V)
    (eq : X ⊔ Y = V) (le : Z ≤ X ⊓ Y) :
    ℓ.gap V X + ℓ.gap V Y ≤ ℓ.gap V Z := by
  have x : X ≤ V := le_sup_left.trans_eq eq
  have y : Y ≤ V := le_sup_right.trans_eq eq
  apply le_trans _ (ℓ.gap_anti_right loc le)
  rw [ℓ.gap_of_ge x, ℓ.gap_of_ge y, ℓ.gap_of_ge (inf_le_left.trans x)]
  have h := ℓ.val (loc.of_le x) (loc.of_le y)
  rw [eq] at h
  linarith only [h]

/-- If K is sensed by tests through distinct first sites, the
individual codim budget can be multiplied by N up to packet width. -/
lemma count (g : G.Valid A w) {V K : C.Cut} {f : C.Cut → C.Cut}
    (loc : ℓ.Local V) (k : K ≤ V)
    (lat : LatMapOn ⊥ A.full ⊥ V f)
    {a : ℝ}
    (each : ∀ j, a ≤ ℓ.gap V (K ⊔ f (G.rect j)))
    (N : ℕ) (n : (N : ℝ) ≤ 4 * w) :
    N * a ≤ ℓ.gap V K := by
  have fan := g.fans.left.map lat (P' := fun j d => f (G.x j d)) (fun _ _ => rfl)
  let P := fun j d => f (G.x j d)
  let d := G.scale / 4
  have nd : 0 ≤ d := div_nonneg g.pos.le (by norm_num)
  have one (j) : a ≤ ℓ.gap V (K ⊔ P j d) := by
    exact (each j).trans (ℓ.gap_anti_right loc (sup_le_sup le_rfl
      (lat.mono (g.fans.left.mem ..) ⟨bot_le,g.rect_le _⟩ le_sup_left)))
  classical
  have h (s : Finset J) (le : (s.card : ℝ) ≤ 4 * w) :
      s.card * a ≤ ℓ.gap V (K ⊔ packetMeet V P s (fun _ => d)) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.card_empty,Nat.cast_zero,zero_mul] using ℓ.gap_nonneg loc _
    | @insert j s ne ih =>
      rw [Finset.card_insert_of_notMem ne, Nat.cast_add, Nat.cast_one] at *
      have tot : d + ∑ _ ∈ s, d ≤ G.scale * w := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp [d]
        nlinarith only [mul_le_mul_of_nonneg_left le g.pos.le]
      rw [add_mul, one_mul, add_comm, packetMeet_insert]
      refine (add_le_add (one j) (ih (by linarith only [le]))).trans (add_codim loc ?_ ?_)
      · rw [sup_sup_sup_comm, sup_idem, fan.sup_packetMeet ne nd (fun _ _ => nd) tot,
          sup_eq_right.mpr k]
      · exact le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)
  obtain ⟨s,rfl⟩ := Infinite.exists_subset_card_eq J N
  exact (h s n).trans (ℓ.gap_anti_right loc le_sup_left)

end Gaze.Valid

open Coh Ob

private lemma thru {C : Sheet} {V K S R : C.Cut}
    {ℓ : C.LocLen} (loc : ℓ.Local V) (k : K ≤ V) (r : R ≤ V)
    (hit : ℓ.gap K R ≤ 0) (le : S ≤ R) :
    ℓ.gap V R ≤ ℓ.gap V (K ⊔ S) := by
  apply le_trans _ (ℓ.gap_anti_right loc (sup_le_sup le_rfl le))
  rw [ℓ.gap_eq_sup (loc.of_le k) (loc.of_le r)] at hit
  rw [ℓ.gap_of_ge r, ℓ.gap_of_ge (sup_le k r)]
  exact sub_le_sub_left (sub_nonpos.mp hit) _

variable {W : Coh} [W.Strict] [EvalTheory] {v : W.Place} (ω : v.Ev)
  {A B C : W.C.Ob} {d : ℝ}

local notation "X" => v.red d A
local notation "Y" => v.red d B
local notation "Z" => v.red d C

lemma triple [Infinite J]
    {F G H : Gaze W.C J} {K : W.C.Cut}
    (hd : 0 ≤ d) (a : W.Bundle A) (b : W.Bundle B) (c : W.Bundle C)
    (x : F.Valid X wide) (y : G.Valid Y 100) (z : H.Valid Z 100)
    (k : K ≤ (X*Y*Z).full)
    (hit : ∀ j, ∃ i, ω.len.gap K
      ((X*Y).cross Z ((X).cross Y (F.rect j) (G.rect j)) (H.rect i)) ≤ 0) :
    copies * (d * W.r A * (1/(4*(wide : ℝ)))^2 *
      W.r B * (1/(4*100))^2 * W.r C * (1/(4*100))^2) ≤
      ω.len.gap (X*Y*Z).full K := by
  have kx := v.killed_red hd A
  have ky := v.killed_red hd B
  have kz := v.killed_red hd C
  have xy := kx.mul_right Y
  have loc := (xy.mul_right Z).loc ω
  have lat := kz.lat_left (a.mul b)
  rw [← v.red_mul_red] at lat
  refine x.count loc k ((xy.lat_right c).comp (kx.lat_right b)) ?_ copies
    (by norm_num [copies, wide])
  intro j
  obtain ⟨i,h⟩ := hit j
  have le := cross_le_full (x.rect_le j) (y.rect_le j)
  have le' := cross_le_full le (z.rect_le i)
  refine le_trans ?_ (thru loc k le' h ?_)
  · rw [z.cross_val loc lat (by norm_num) le, xy.gap_cylinder ω le c,
      y.cross_val (xy.loc ω) (ky.lat_left a) (by norm_num) (x.rect_le _),
      kx.gap_cylinder ω (x.rect_le _) b, x.rect_val (kx.loc ω) (by norm_num [wide,copies]),
      ω.red_full_len hd a]
  · exact (mul_le_mul' le_sup_left le_rfl).trans le_sup_left

end OAI.NumberTheory.BSD.RADCOM.Paired
