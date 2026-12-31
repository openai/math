module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot.Pass.Place
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Reel.Activation
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Passing on a whole stage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot

open scoped Ac

open ArithmeticIntersections Arith Tower.Level
open scoped NNReal

variable [Projector] {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : T.Level}
    (m : Shoot L)


open _root_.MeasureTheory

lemma Pass.mean {e : Sector m.μ} {t : ℝ}
    {X} (pos : 0 < L.unary.mass X) {a : L.unary.pred (X ⊗ₒ (m.hl e.tag).wire (e.width t))} {p}
    (h : m.Pass e t a p) (ht : 0 < t)
    (f : L.CompactPt → ℝ) (eq : ∀ x ∈ e.area, f x = rk (rev (p x t))) :
    IntegrableOn f e.area m.μ ∧ ∫ x in e.area, f x ∂m.μ = e.σ * rk (rev a) := by
  obtain ⟨ig,r⟩ := h.rank ht
  have rel : e.area.indicator f = fun x => (e.span t x -
      rk (p x (e.span t x)) / L.unary.mass X) / t := by
    funext x
    by_cases b : x ∈ e.area
    · rw [Set.indicator_of_mem b,eq x b,show e.span t x = t from Set.indicator_of_mem b _,
        rk_rev,tint_read_size (m.runs.good ..) ht]
      field_simp
    · have z (u : (x.read 0).pred X) : rk u = 0 :=
        le_antisymm (by simpa using (m.runs.good x 0).rk_le u)
          ((x.read 0).rk_bot.ge.trans (rk_mono bot_le))
      rw [Set.indicator_of_notMem b,show e.span t x = 0 from Set.indicator_of_notMem b _,z]
      simp
  have i := (e.date ht.le).integrable
  have k := ig.div_const (L.unary.mass X)
  rw [← integrable_indicator_iff e.meas,← integral_indicator e.meas,rel]
  refine ⟨(i.sub k).div_const _,?_⟩
  rw [integral_div,integral_sub i k,integral_div, e.full ht.le,rk_rev,
    r,m.arc_mult,L.unary.rk_top,L.unary.mass_tensor,m.mass,e.width_eq ht.le]
  have := m.mult_pos e.tag
  have : 0 < e.σ := e.pos
  field_simp

variable {I C : Type} [Finite I] [Finite C]


abbrev takes (n) := m.drum.reel (fun k => (m.hl k).arc n) (L.compactLaw n)

abbrev stands (l : Line (Sector.rate (μ := m.μ)) I C) := m.reel.raw l

abbrev standsAt {n} (l : Line (Sector.rate (μ := L.compactLaw n)) I C) (j : I)
    (x : L.CompactPt) :=
  (m.takes n).play j (l.erase j) (x.read (l.w j))

def Pan (l : Line (Sector.rate (μ := m.μ)) I C) (j : I) (a : (m.stands l).L)
    (f : ∀ x, (m.standsAt l j x).L) : Prop :=
  ∃ c p, m.Pass (l.shade j) (l.w j) (X := m.reel.room (l.erase j)) c p ∧
    a = rev (put m.reel.W L.unary.ten (l.finish j) c) ∧
    ∀ x ∈ (l.shade j).area, f x = rev (p x (l.w j))

namespace Pan
variable {m} {l : Line (Sector.rate (μ := m.μ)) I C} {j : I}
    {a f} (h : m.Pan l j a f) {b g} (k : m.Pan l j b g)
include h

lemma mean :
    IntegrableOn (fun x => rk (f x)) (l.shade j).area m.μ ∧
    ∫ x in (l.shade j).area, rk (f x) ∂m.μ = (l.shade j).σ * rk a := by
  obtain ⟨_,_,p,rfl,r⟩ := h
  erw [tint_wire _ _ (m.valid.room l)]
  exact Pass.mean m (m.valid.room _) p (l.w.pos j) _ fun x b => congrArg rk (r x b)

include k

omit [T.Valid] in
lemma sup : m.Pan l j (a ⊔ b) (fun x => f x ⊔ g x) := by
  obtain ⟨_,_,p,rfl,r⟩ := h
  obtain ⟨_,_,q,rfl,s⟩ := k
  exact ⟨_,_,p.inf q,
    congrArg rev ((put m.reel.W L.unary.ten (l.finish j)).map_inf' _ _).symm,
    fun x hx => congrArg₂ (· ⊔ ·) (r x hx) (s x hx)⟩

omit [T.Valid] in
lemma inf : m.Pan l j (a ⊓ b) (fun x => f x ⊓ g x) := by
  obtain ⟨_,_,p,rfl,r⟩ := h
  obtain ⟨_,_,q,rfl,s⟩ := k
  exact ⟨_,_,p.sup q,
    congrArg rev ((put m.reel.W L.unary.ten (l.finish j)).map_sup' _ _).symm,
    fun x hx => congrArg₂ (· ⊓ ·) (r x hx) (s x hx)⟩

lemma le (u : ∀ x ∈ (l.shade j).area, f x ≤ g x) : a ≤ b := by
  obtain ⟨_,_,p,rfl,r⟩ := h
  obtain ⟨_,_,q,rfl,s⟩ := k
  apply rev_le.mpr
  refine OrderHomClass.mono _ (q.le (l.w.pos j) p fun x hx => rev_le.mp ?_)
  rw [← r x hx,← s x hx]
  exact u x hx

lemma free (u : ∃ c, ∀ x, rk (g x) = c)
    (p : ∀ x ∈ (l.shade j).area, rk (f x ⊓ g x) = rk (f x) * rk (g x)) :
    rk (a ⊓ b) = rk a * rk b := by
  obtain ⟨c,v⟩ := u
  have z : c = rk b := by
    have r := k.mean.2
    simp_rw [v,setIntegral_const,smul_eq_mul] at r
    exact mul_left_cancel₀ (l.shade j).pos.ne' r
  apply mul_left_cancel₀ (show (l.shade j).σ ≠ 0 from (l.shade j).pos.ne')
  rw [← (h.inf k).mean.2,← mul_assoc,← h.mean.2,← integral_mul_const]
  apply setIntegral_congr_fun (l.shade j).meas
  intro x hx
  dsimp only
  rw [p x hx,v,z]

end Pan

variable (l : Line (Sector.rate (μ := m.μ)) I C) (j k : I) (c : C) (A : Light L.K)

omit [Projector] [T.Valid] in
lemma packet_signal :
    ∃ a, m.reel.signal j (l.erase j) (.packet k c A) = .inl a := by
  erw [Reel.signal]; split <;> exact ⟨_,rfl⟩

lemma packet_pan :
    m.Pan l j ((m.stands l).packet k c A)
      (fun x => (m.standsAt l j x).packet k c A) := by
  obtain ⟨a,h⟩ := m.packet_signal l j k c A
  refine ⟨_,_,Pass.wind a,?_,fun x _ => ?_⟩
  · have := m.valid.raw_signal l j (.packet k c A)
    erw [h] at this
    exact congrArg rev this.symm
  · change rev (Reel.watch _ (m.reel.signal ..)) = _
    rw [h]; rfl

lemma packet_constant : ∃ a, ∀ x, rk ((m.standsAt l j x).packet k c A) = a := by
  obtain ⟨p,h⟩ := m.packet_signal l j k c A
  refine ⟨rk (rev p),fun x => ?_⟩
  change rk (rev (Reel.watch _ (m.reel.signal ..))) = _
  rw [h]
  exact tint_sp (m.runs.good ..) (l.w.pos _) _

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Shoot
