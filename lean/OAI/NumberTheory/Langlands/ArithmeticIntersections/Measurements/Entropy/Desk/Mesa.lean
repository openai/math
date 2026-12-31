module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Machine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Tag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Grid.Frame

/-!
# Mesa

Setting the parameters for side operations; specifying the local test required of a view.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter NumberField Thin Film
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

namespace Venue
variable [VerticalSystem] (V : Venue)

lemma spare_exists : ∃ n, V.ap.neg ≠ n ∧ V.ap.pos ≠ n := by
  obtain ⟨f⟩ := V.tripod
  have h₁ : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h₂ : f 1 ≠ f 2 := f.injective.ne (by decide)
  have h₃ : f 2 ≠ f 0 := f.injective.ne (by decide)
  by_contra! h
  have a := h (f 0)
  have b := h (f 1)
  have c := h (f 2)
  by_cases V.ap.neg = f 0 <;> by_cases V.ap.neg = f 1 <;> grind

def aisle : Chart → Apt V.N
  | .ab => V.ap
  | .ac => ⟨_,_,V.spare_exists.choose_spec.1⟩
  | .bc => ⟨_,_,V.spare_exists.choose_spec.2⟩

end Venue

structure Mesa where
  P : Palette
  o : Pole
  M : ℝ
  hm : 1 ≤ M
  q : Nat.Primes
  qc : q.val = 2 ∨ q.val = 3
  e : ℕ
  he : 0 < e
  u : 𝓞 P.F

namespace Mesa
variable (m : Mesa)

abbrev O := 𝓞 m.P.F
def C := Cone.broad m.hm
def params : Params m.O := ⟨m.P.frame,m.q,m.qc,m.e,m.he,m.u⟩

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L] {Ω : Type}


/-- A local spectral test. -/
structure Shows (w : View V) (s : Raster V L) (x : L → Ω)
    (t : Test m.params Ω) : Prop where
  facet (c : Plan.Cut) (y) : t.ev y ∈ c.facet ↔
    w.Face s (V.aisle c.chart) ((c.edge m.M).vec m.o) (info (y ∘ x))
  quiet (y) : t.Quiet y ↔ (w.p = m.q → w.Quiet s m.o (info (y ∘ x)))
  tag (a b n y) : t.Tagged a b n y ↔ w.Tag s m.P m.o a b n (y ∘ x)

/-- Availability at this venue. -/
def Look (V : Venue) :=
  ∀ {Ω L : Type} [Finite L] [Nonempty L] {w : View V} {s : Raster V L} {x : L → Ω},
    w.Face s V.ap (-m.o.axis) (info x) → ∃ t, m.Shows w s x t

variable {m} {w : View V} {s : Raster V L} {x : L → Ω} {t : Test m.params Ω}

lemma Shows.good (h : m.Shows w s x t) (y) :
    t.Good y ↔ w.Typed s m.o m.C (info (y ∘ x)) := by
  rw [Test.Good, mem_sector]
  change (t.ev y ∈ (Plan.Cut.mk .ab .minus 1).facet ∧
    t.ev y ∈ (Plan.Cut.mk .ab .plus 2).facet) ↔ _
  rw [h.facet,h.facet]
  simp only [Plan.Cut.edge,mul_one, mul_comm m.M 2]
  exact ⟨by rintro ⟨a,b⟩ (_|_) <;> assumption,fun k => ⟨k .minus,k .plus⟩⟩

end Mesa

namespace View

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]
  {w : View V} {s : Raster V L} {a : Apt V.N} {u v : Plane} {x : Code L} {c : ℝ}

lemma Face.plus (h : w.Face s a u x) (k : w.Face s a v x) :
    w.Face s a (u+v) x :=
  fun r hr => (h (2*r) (by positivity)).arc (k (2*r) (by positivity)) (d := 1/2)
    (by norm_num) (by simp only [smul_add,smul_smul]; ring_nf)

lemma Face.mul (h : w.Face s a u x) (hc : 0 ≤ c) : w.Face s a (c • u) x := by
  intro r hr; rw [smul_smul]; exact h _ (mul_nonneg hr hc)

lemma face_mul (hc : 0 < c) : w.Face s a (c • u) x ↔ w.Face s a u x :=
  ⟨fun h => by simpa [smul_smul,hc.ne'] using h.mul (inv_nonneg.mpr hc.le),
   fun h => h.mul hc.le⟩

end View

namespace Mesa
variable (m : Mesa)

lemma pos : 0 < m.M := zero_lt_one.trans_le m.hm

def horiz : Plane := ⟨m.M⁻¹,0⟩
def slant (r : ℝ) : Plane := m.horiz - r • m.o.axis

@[simp] lemma slant_re (r) : (m.slant r).re = m.M⁻¹ := by simp [slant,horiz]
@[simp] lemma slant_im (r) : (m.slant r).im = -(r * m.o.sign) := by simp [slant,horiz]


lemma slant_ne (r) : m.slant r ≠ 0 :=
  fun h => (inv_pos.mpr m.pos).ne' (by rw [← m.slant_re r,h]; rfl)

lemma slant_plus (i r) :
    ((Plan.Cut.mk i .plus r).edge m.M).vec m.o = m.M • m.slant r := by
  apply Complex.ext <;> simp [Plan.Cut.edge,m.pos.ne',mul_assoc]

lemma slant_minus (i r) :
    ((Plan.Cut.mk i .minus r).edge m.M).vec m.o = m.M • (-m.slant r) := by
  apply Complex.ext <;> simp [Plan.Cut.edge,m.pos.ne',mul_assoc]

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]
  {w : View V} {s : Raster V L} {x : Code L}

lemma also_high (r) : w.Face s (V.aisle .ab) (-m.slant r) x ↔
    w.Face s (V.aisle .ac) (-m.slant r) x := by
  refine forall₂_congr fun t ht => ?_
  rcases ht.eq_or_lt with e | ht
  · simp [← e]
  · simp [Apt.site,Apt.star, mul_pos ht (inv_pos.mpr m.pos),Venue.aisle]

lemma bc_right (r) : w.Face s (V.aisle .bc) (m.slant r) x ↔
    w.Face s (V.aisle .ac) (m.slant r) x :=
  forall₂_congr fun t ht => by
    simp [Apt.site,Apt.star,(mul_nonneg ht (inv_pos.mpr m.pos).le).not_gt,Venue.aisle]

lemma bc_left (back : w.Face s V.ap (-m.o.axis) x) {r} (hr : 0 ≤ r)
    (h : w.Face s (V.aisle .bc) (-m.slant r) x) :
    w.Face s (V.aisle .ab) (m.slant r) x := by
  have k : w.Face s V.ap (m.slant (-r)) x := by
    intro t ht
    convert! h t ht using 1
    rcases ht.eq_or_lt with e | ht
    · simp [← e]
    · have p := mul_pos ht (inv_pos.mpr m.pos)
      simp [Apt.site,Apt.star,p,p.not_gt,Venue.aisle]
  have e : m.slant r = m.slant (-r) + (r+r) • (-m.o.axis) := by
    rw [add_smul,slant,slant,neg_smul,smul_neg]; abel
  rw [e]
  exact k.plus (back.mul (add_nonneg hr hr))

end Mesa

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
