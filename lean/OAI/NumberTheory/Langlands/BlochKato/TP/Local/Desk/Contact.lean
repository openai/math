module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Bridge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Shadow
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Debited
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.PairSplit

/-! # Contact tariffs -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable {D : Desk}

theorem Can.int {S : Type} [AddCommGroup S] [Module ℝ S] {F : Shape D.B S}
    {s : S} {i f c} (h : Can F i f c s) : Integral f := by
  obtain ⟨_,_,h⟩ := h.get; exact h.int

namespace Can

variable {F G : RShape D} {s : ℝ} {i : ℕ} {f : Film} {c : D.U}

theorem left (hf : F.Regular) (hg : G.Regular)
    (hs : 0 ≤ s) (hd : D.dress i f ≤ c) (h : Can F i f c s) :
    Can (F.triangle G) i f c s := by
  rw [← add_zero s]
  exact triangle hf hg hs le_rfl h ((base hg i h.int).mono hg hd)

theorem right (hf : F.Regular) (hg : G.Regular)
    (hs : 0 ≤ s) (hd : D.dress i f ≤ c) (h : Can G i f c s) :
    Can (F.triangle G) i f c s := by
  rw [← zero_add s]
  exact triangle hf hg le_rfl hs ((base hf i h.int).mono hf hd) h

end Can

variable (D)

theorem can_div (p : Needle) :
    Can (D.div p) p.i p.f ((p.n:ℝ) • D.top p.x + D.dress p.i p.z) p.n := by
  apply Tariff.can_of (D.div_regular p) (k := p.k)
  rw [add_assoc,← D.n_dust,← smul_add (p.n:ℝ) (D.top p.x) (D.dust p)]
  exact D.tariff_div p

theorem can_jet (x b) :
    Can (D.jet x b) x.1 (stamp x b).f (D.top x) 1 := by
  simpa [D.dress_C] using D.can_div (stamp x b)

theorem dress_stamp (x b) : D.dress x.1 (stamp x b).f ≤ D.top x := by
  rw [stamp_f]; exact D.dress_shift ..

theorem can_latch (g : Latch) :
    Can (D.div g.needle) g.i g.needle.f (D.full g) g.n :=
  (D.can_div g.needle).mono (D.div_regular _) (add_le_add le_rfl (D.dress_tail g))

theorem can_line (i) {x y} (hne : x ≠ y) (a) :
    Can (D.div (Latch.line i hne a).needle) i (stroke x y a)
      (D.top (i,x) + D.top (i,y)) 1 := by
  rw [← line_eq i hne]
  simpa [full,Latch.line] using D.can_latch (Latch.line i hne a)

theorem dress_line (i) {x y} (hne : x ≠ y) (a) :
    D.dress i (stroke x y a) ≤ D.top (i,x) + D.top (i,y) := by
  rw [← line_eq i hne]
  simpa [full,Latch.line] using D.full_dress (Latch.line i hne a)

variable {D}

/-- Fee-debited triangle used to compare two jets. -/
abbrev slope (D : Desk) (x : Q) (b : Intpt) (P : Pin) :=
  (D.jet x b).triangle (.unary D.B (D.fare x.1 P))

theorem slope_jet (x : Q) (b : Intpt) {P : Pin} (hp : 0 ≤ P) :
    Can (D.slope x b P) x.1 (stamp x b).f (D.top x) 1 :=
  (D.can_jet x b).left (D.jet_regular ..)
    (Shape.unary_regular D.closed (D.fare_nonneg _ hp)) zero_le_one (D.dress_stamp ..)

theorem slope_const (x : Q) (b : Intpt) {P : Pin} (hp : 0 ≤ P)
    {a : K} (ha : IsIntegral ℤ a) (h : a ≠ 0 → P ≤ debt a) :
    Can (D.slope x b P) x.1 (C a) 0 1 :=
  (Can.unary_debit x.1 ha hp h).right (D.jet_regular ..)
    (Shape.unary_regular D.closed (D.fare_nonneg _ hp)) zero_le_one (D.dress_C ..).le

theorem slope_touch {x : Q} {a b : Intpt} {P : Pin} (hp : 0 ≤ P)
    (hf : (D.slope x b P).Regular)
    (h : (b:K)-a ≠ 0 → P ≤ debt ((b:K)-a)) :
    Can (D.slope x b P) x.1 (stamp x a).f (D.top x) 1 := by
  rw [show (stamp x a).f = (stamp x b).f + C ((b:K)-a) by simp]
  exact (slope_jet x b hp).add hf ((slope_const x b hp
    (IsIntegral.sub b.prop a.prop) h).mono hf (D.top_nonneg x))

/-- Graph contact triangle (parameter = 1 per y-degree). -/
abbrev pitch (D : Desk) (g : Latch) (b : Intpt) (P : Pin) :=
  ((D.div g.needle).change (fun s : ℝ => s • (g.n:ℝ))).triangle (D.slope g.y b P)

theorem pitch_touch {g : Latch} {a b : Intpt} {P : Pin} (hP : 0 ≤ P)
    (hs : (D.slope g.y b P).Regular) (hf : (D.pitch g b P).Regular)
    {p : ℕ} (hp : p.Prime) (hn : ∃ k : ℕ, g.n = p^k)
    (h : (g.error a b : K) ≠ 0 → P ≤ debt (g.error a b : K)) (hq : P ≤ debt (p:K)) :
    Can (D.pitch g b P) g.i (stamp g.x a).f (D.roll g) (g.n:ℝ)⁻¹ := by
  have hr := Shape.rate_smul g.np.le
  have hl := (D.div_regular g.needle).change hr
  have hc (c : K) (ic : IsIntegral ℤ c) (de : c ≠ 0 → P ≤ debt c) :
      Can (D.pitch g b P) g.i (C c) 0 1 :=
    (slope_const g.y b hP ic de).right hl hs zero_le_one (D.dress_C ..).le
  apply Can.root hf g.needle.pos (stamp g.x a).int
  rw [Latch.needle_n,D.roll_full,smul_eq_mul,mul_inv_cancel₀ g.np.ne']
  apply Can.graph hf hp hn (b := b)
  · apply Can.left hl hs zero_le_one (D.full_dress _)
    apply Can.change (D.div_regular _) hr zero_le_one
    simpa using D.can_latch g
  · exact ((slope_jet g.y b hP).right hl hs zero_le_one (D.dress_stamp ..)).mono hf
      (D.full_y g)
  · simpa using hc (p:K) (isIntegral_natCast p) (fun _ => hq)
  · exact hc _ (g.error a b).prop h

theorem chord_eq (i x y : ℕ) (a b : Intpt) :
    stroke x y (a-b) = (stamp (i,x) a).f - (stamp (i,y) b).f := by
  simp [stroke]
  ring

theorem chord_touch {i x y : ℕ} {a b : Intpt}
    (hf : ((D.jet (i,x) a).triangle (D.jet (i,y) b)).Regular) :
    Can ((D.jet (i,x) a).triangle (D.jet (i,y) b)) i
      (stroke x y (a-b)) (D.top (i,x) + D.top (i,y)) 1 := by
  have hx := D.jet_regular (i,x) a
  have hy := D.jet_regular (i,y) b
  rw [chord_eq i]
  exact (((D.can_jet (i,x) a).left hx hy zero_le_one (D.dress_stamp ..)).mono hf
    (le_add_of_nonneg_right (D.top_nonneg _))).sub hf
      (((D.can_jet (i,y) b).right hx hy zero_le_one (D.dress_stamp ..)).mono hf
        (le_add_of_nonneg_left (D.top_nonneg _)))

theorem chord_back {i x y : ℕ} {hne : x ≠ y} {a b : Intpt}
    (hf : ((D.div (Latch.line i hne (a-b)).needle).triangle (D.jet (i,y) b)).Regular) :
    Can ((D.div (Latch.line i hne (a-b)).needle).triangle (D.jet (i,y) b)) i
      (stamp (i,x) a).f (D.top (i,x) + D.top (i,y)) 1 := by
  have hx := D.div_regular (Latch.line i hne (a-b)).needle
  have hy := D.jet_regular (i,y) b
  rw [← sub_add_cancel (stamp (i,x) a).f (stamp (i,y) b).f,← chord_eq]
  exact ((D.can_line i hne (a-b)).left hx hy zero_le_one (D.dress_line i hne _)).add hf
    (((D.can_jet (i,y) b).right hx hy zero_le_one (D.dress_stamp ..)).mono hf
      (le_add_of_nonneg_left (D.top_nonneg _)))

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
