module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Bond
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Voucher for a small credit

At large **total** width evaluate the full beta arrow with a shifted
seed and a paid-then-relieved packet. Movement in seeds charges an
arbitrary amount of the width (also negative widths possible).
A joint-width bond gives joint epimorphicity with the relief map,
in the original heart of the bourse.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day

open _root_.CategoryTheory LatticeModifications Peak PIT Wall Rees Supply Cache Emission
open scoped Ac

variable {r : Roster} {S : Wall.Shape r} {I : Type}
    {H : Heart} {K : Type}

section
variable {M : Machine I} {x y : Pod S M}

def Collects (b : Bourse x y H K) (j : ℚ) (full : K) (a a' : Bracket x y) (f : Lots a a') :=
  ∀ (g : check b j a ⟶ check b j a'), g.src = b.base.map f →
    ∀ {Z} (q : Mor (check b j a').tgt Z),
      (check b j a').cash full ≫ₐ q = 0 → g.tgt ≫ₐ q = 0 → q = 0

private lemma collects {b : Bourse x y H K} {j : ℚ} {full : K} {a z}
    (h : Shared b j full a z) :
    Collects b j full (surcharge a z) a (refund a z) := by
  intro g e Z q p k
  refine h q p fun i => ?_
  rw [← e]
  change g.src ≫ₐ (check b j a).cash i ≫ₐ q = 0
  have u : g.src ≫ₐ (check b j a).cash i = (check b j _).cash i ≫ₐ g.tgt := (g.comm i).symm
  rw [← Mor.seq_assoc,u,Mor.seq_assoc,k,Mor.seq_zero]

private lemma also {b : Bourse x y H K} {j full} {a z}
    (h : Shared b j full a z) {p} {f : Lots p a}
    (e : p = surcharge a z) (t : HEq f (refund a z)) :
    Collects b j full p a f := by
  subst p
  cases t
  exact collects h
end

variable {A : Ac.{0}} [Tensor A] {T : Theme I} {x : Years A T}
  {d : Day S x} {p : Pass x}

abbrev boost (d : Day S x) := d.F.extend d.H

lemma Ready.nonneg (u : d.Ready p) : 0 ≤ d.boost :=
  Face.extend_nonneg (fun i => (u.1 i).le)

lemma boost_supports (s : ℚ) : d.F.supports (s • d.boost) := by
  intro i hi
  rw [boost,Pi.smul_apply,d.F.supports_extend _ _ hi, smul_zero]

lemma Ready.live_large (u : d.Ready p)
    {r : ℚ} (r0 : 0 ≤ r) {a} (ha : d.Q.ledger.live (r • d.boost) a)
    {c : ℚ} {x} (s : d.F.supports x) (l : (c+r+1) • d.boost ≤ x)
    {t : ℚ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    d.Q.ledger.live (x - c • d.boost) (t • a) := by
  have j : d.boost ≤ x - c • d.boost - t • r • d.boost := by
    rw [le_sub_iff_add_le,le_sub_iff_add_le]
    refine le_trans ?_ l
    rw [add_smul,add_smul,one_smul,add_comm _ d.boost,
      add_assoc d.boost, add_comm (c • d.boost)]
    gcongr
    exact smul_le_of_le_one_left (smul_nonneg r0 u.nonneg) t1
  have hh := u.window.toPosted.healthy
  have b := hh.live_hor
    ((s.sub (boost_supports c)).sub (by rw [smul_smul]; apply boost_supports))
    (u.nonneg.trans j) (by
      intro e
      obtain ⟨i⟩ := hh.nonempty
      rw [e] at j
      exact (u.1 i).not_ge (by simpa [boost,Face.extend_apply] using j i))
  rcases t0.eq_or_lt with e|e
  · subst t
    simpa using b
  · have g := u.window.toPosted.ledger
    simpa using g.live_add b (g.live_smul e ha)

variable [Serre.Available.{0}]

abbrev breadth (y : d.Seed p) (X : d.Pack p) :=
  (wx y X).tag.width

lemma breadth_eq (y : d.Seed p) (X : d.Pack p) :
    breadth y X = y.grain.width + X.val.tag.width :=
  congrArg (· + _) (zero_add _)

lemma breadth_supports (y : d.Seed p) (X : d.Pack p) :
    d.F.supports (breadth y X) := by
  rw [breadth_eq]
  exact y.grown.width.supports.add ((d.ed p).packet_parcel X).approaches.supports


lemma yaw_eq (y : d.Seed p) (X : d.Pack p) :
    (wx y X).tag.yaw = X.val.tag.yaw :=
  (congrArg (· + _) (zero_add _)).trans (zero_add _)

abbrev easier (X : d.Pack p) (z : d.Q.Yaw) := (d.ed p).lean X (-z)

abbrev slip (y : d.Seed p) (X : d.Pack p) (z : d.Q.Yaw) :
    Lots (d.lot p y X) (d.lot p y (easier X z)) :=
  Tape.id _ _

variable {b : Bourse (d.active p) d.y H K} {full : K}
    {v : Arena S d.M} {w : Duo (d.active p) d.y v} {h : ℚ} {m : Window h}

theorem voucher (u : d.Ready p) (e : d.Q.E)
    {r : ℚ} (r0 : 0 ≤ r) (ha : d.Q.ledger.live (r • d.boost) e.val)
    (n : Bond w b h m d.satellite.width full e)
    (sat : d.satellite.yaw = 0)
    (c : ℚ) (wide : ∀ y X, d.positive p c y X → Bracket.Open w h (d.lot p y X)) :
    ∃ R δ : ℚ, 0 < δ ∧ ∀ y X,
      R • d.boost ≤ breadth y X → ∀ t : ℚ, 0 ≤ t → t ≤ δ →
      ∀ z : d.Q.Yaw, X.val.tag.yaw = z → z = t • e.val →
        d.positive p c y X ∧ d.positive p c y (easier X z) ∧
          Collects b m full _ _ (slip y X z) := by
  obtain ⟨R,δ,hδ,v⟩ := n
  refine ⟨max (c+r+1) R, min 1 δ, lt_min one_pos hδ, ?_⟩
  intro y X l t ht ht' z x hz
  let Y := easier X z
  have eq : breadth y Y = breadth y X := congrArg (_ + ·) (add_zero _)
  have yaw : (wx y Y).tag.yaw = 0 := by
    rw [yaw_eq]
    change X.val.tag.yaw + -z = 0
    rw [x,add_neg_cancel]
  have g : (c+r+1) • d.boost ≤ breadth y X :=
    (smul_le_smul_of_nonneg_right (le_max_left ..) u.nonneg).trans l
  have xo : d.positive p c y X := by
    change d.Q.ledger.live _ (wx y X).tag.yaw
    rw [yaw_eq,x,hz]
    exact u.live_large r0 ha (breadth_supports y X) g ht (le_min_iff.mp ht').1
  have yo : d.positive p c y Y := by
    change d.Q.ledger.live (breadth y Y - _) (wx y Y).tag.yaw
    rw [eq,yaw,← zero_smul ℚ e.val]
    exact u.live_large r0 ha (breadth_supports y X) g le_rfl zero_le_one
  have sq : d.lot p y X = surcharge (d.lot p y Y) (t • e.val) := by
    exact congrArg (fun l => { d.lot p y X with left := l }) <|
      Entry.ext (y := (surcharge (d.lot p y Y) (t • e.val)).left) eq.symm
        (congrArg (_ + ·) (add_zero _).symm) ((yaw_eq ..).trans (x.trans hz))
  have w' : R • d.boost ≤ breadth y Y :=
    eq.symm ▸ (smul_le_smul_of_nonneg_right (le_max_right ..) u.nonneg).trans l
  exact ⟨xo,yo, also (v _ (wide _ _ yo) yaw sat w' rfl t ht (le_min_iff.mp ht').2
    (sq ▸ wide _ _ xo)) sq HEq.rfl⟩


/-- All positive loci in use are tails; no uniformity in the seed needed.
Argument as for `LatticeModifications.Rees.Kiosk.Daylight` (packet test). -/
lemma Ready.tail (u : d.Ready p) (c : ℚ) (y : d.Seed p) :
    (d.tester p).Tail (d.positive p c y) := by
  use -Lab.qr (d.Q.ledger.label (y.grain.width - c • d.boost) 0)
  intro X hx
  change d.Q.ledger.live (breadth y X - c • d.boost) (wx y X).tag.yaw
  rw [yaw_eq]
  apply u.window.toPosted.ledger.live_of_pos ((breadth_supports y X).sub (boost_supports c))
  rw [breadth_eq,add_comm,add_sub_assoc,← add_zero X.val.tag.yaw,
    d.Q.ledger.label_add,map_add]
  rw [sub_neg_eq_add] at hx
  exact hx

/-- Tape for relief. -/
lemma rebate (k : (d.ed p).Leans)
    (y : d.Seed p) (X : d.Pack p) (z : d.Q.Yaw) (hz : (d.ed p).head.eff z) :
    Turn (𝟙 y) ((k.fly hz).app X) (Tape.id _ _) := by
  refine ⟨_,MX.id _ _,still _,⟨k.slide hz,rfl⟩,?_⟩
  rw [show (calm y).shoot.tape = Tape.id _ _ from Shoot.tape_id _]
  change pair _ (Tape.id _ _) (Tape.id d.M X.val.box) = _
  rw [pair,Tape.wl_id,Tape.wr_id,Tape.wl_id,Tape.id_seq]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Day
