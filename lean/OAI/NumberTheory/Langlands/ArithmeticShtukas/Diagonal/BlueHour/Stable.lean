module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour.Sun
import OAI.NumberTheory.Langlands.Stored.Active
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# The sun respects inclusion, extension and moves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K} {s : Stage σ S}
  {G H : Stock K S} {O : Orchestra σ G H} {t d : ℝ} {X Y Z : K}
variable {b : s.Floor H.F} {p : s.Score O.motif} {j : s.Day t} {u : Filter (Key H)}

local notation "A" => s.D
local notation "W" => s.D.W
local notation "act" => s.D.R.active
local notation "r" => s.root
local notation "cf" f:max => s.D.W.coeff f t

variable {N : s.D.N}

private theorem extend_wr (Z : K) (f : s.Ray X Y) (N : s.D.N) :
    s.extendRay Z ((act).wr f N) = (act).wr ((act).wl (r Z) f) N := by
  rw [Stage.extendRay, ← Mor.seq_assoc, ← Active.w_assoc,
    Mor.seq_assoc, ← (W).wire.map_seq, IsoA.hom_inv, (W).wire.map_aid, Mor.seq_aid]

private theorem extend_add (Z : K) (g h : s.SunRay N X Y) :
    s.extendRay Z (g+h) = s.extendRay Z g + s.extendRay Z h := by
  unfold Stage.extendRay
  rw [Active.wl_add, Mor.add_seq, Mor.seq_add]

private theorem extend_seq (V : K) (g : s.SunRay N X Y) (h : s.SunRay N Y Z) :
    s.extendRay V (g ≫ₐ h) = s.extendRay V g ≫ₐ s.extendRay V h := by
  unfold Stage.extendRay
  simp only [Active.wl_seq, Mor.seq_assoc]
  rw [raₐ% (W).wire.map_seq (tAssoc (r V) (r Y) N).inv (tAssoc (r V) (r Y) N).hom |>.symm]
  rw [IsoA.inv_hom, (W).wire.map_aid, Mor.aid_seq]

variable {f : s.Ray X Y} {g : s.SunRay j.big X Y} {h : s.SunRay j.small X Y}
variable (c : Clock b p j d u)
include c

theorem square (hs : Sun b j f g h) : j.incX X ≫ₐ g = h ≫ₐ j.incX Y := by
  induction hs with
  | pale a => exact c.dawn.square a
  | fixed => exact ((c.dawn.supports_inc.commute_all _).symm.eq).symm
  | add _ _ i j => rw [Mor.seq_add, Mor.add_seq, i, j]
  | seq _ _ i j => rw [← Mor.seq_assoc, i, Mor.seq_assoc, j, ← Mor.seq_assoc]

theorem left (V : K) (hs : Sun b j f g h) :
    Sun b j ((act).wl (r V) f) (s.extendRay V g) (s.extendRay V h) := by
  induction hs with
  | pale a => exact .pale (c.dawn.left _ a)
  | fixed => rw [extend_wr, extend_wr, ← fixed_wl c]; exact .fixed _
  | add _ _ i j => rw [Active.wl_add, extend_add, extend_add]; exact i.add j
  | seq _ _ i j => rw [Active.wl_seq, extend_seq, extend_seq]; exact i.seq j

theorem move (m : S.Move) (hs : Sun b j f g h) :
    Sun b j (s.D.R.stored.move (s.U.cls fun _ => m) f) (s.D.R.stored.move (s.U.cls fun _ => m) g)
      (s.D.R.stored.move (s.U.cls fun _ => m) h) := by
  induction hs with
  | pale a =>
    obtain ⟨m,n,l⟩ := c.dawn.supports a
    rw [m.fix, n.fix, l.fix]
    · exact .pale a
    all_goals intro _ hl; rw [le_bot_iff.mp hl, Store.act_bot, Store.act_bot]
  | fixed => rw [Stored.move_wr, Stored.move_wr, ← fixed_move c]; exact .fixed _
  | add _ _ i j => simp only [Stored.move_add]; exact i.add j
  | seq _ _ i j => simp only [Stored.move_seq]; exact i.seq j

private theorem hori_wr (N : s.D.N) (f : H.arr X Y) :
    ∃ x, b.hmat _ _ x = (act).wr (b.fixed f) N :=
  ⟨_, c.floor.whisker (r X) (r Y) (fun _ => f) N⟩

theorem hori (hs : Sun b j f g h) :
    (∃ x, b.hmat _ _ x = g) ∧ ∃ x, b.hmat _ _ x = h := by
  induction hs with
  | pale a => exact ⟨c.dawn.big a, c.dawn.small a⟩
  | fixed => exact ⟨hori_wr c _ _, hori_wr c _ _⟩
  | add _ _ i j =>
    obtain ⟨⟨_,rfl⟩,_,rfl⟩ := i
    obtain ⟨⟨_,rfl⟩,_,rfl⟩ := j
    exact ⟨⟨_, c.floor.add ..⟩, _, c.floor.add ..⟩
  | seq _ _ i j =>
    obtain ⟨⟨_,rfl⟩,_,rfl⟩ := i
    obtain ⟨⟨_,rfl⟩,_,rfl⟩ := j
    exact ⟨⟨_, c.floor.seq ..⟩, _, c.floor.seq ..⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.BlueHour
