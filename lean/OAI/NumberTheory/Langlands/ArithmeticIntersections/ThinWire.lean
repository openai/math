module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sandwich
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Fine wire proxies

Cheap outer approximation of small strips uniformly in translation.
Even when the age-uniform price in the separation axiom requires very
small bandwidth depending on the label data, one can assemble the
approximants from shorter intervals, adding the costs.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

open scoped Topology
open Filter _root_.MeasureTheory Profile TimeGroup Multiplicative Set

/-! ## A geometric convenience on cells -/

namespace Packet.Cell

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

@[expose] public section

/-- Presentation of cell as an open band and label. -/
structure Band (c : Cell G) (L : ℝ) where
  I : FBand L
  S : Set G
  isOpen : IsOpen S
  jordan : JordanSet (haarProb G) S
  eq : c.set = (toAdd ⁻¹' I.interior) ×ˢ S

end

variable {c : Cell G} {L a : ℝ}

lemma in_closure {S : Set G} {v w : ℝ}
    (e : c.set = (toAdd ⁻¹' Ioo v w) ×ˢ S)
    {x} (hx : x ∈ Icc v w) : ∃ s : G, (ofAdd x,s) ∈ closure c.set := by
  obtain ⟨z,hz⟩ := c.nonempty
  rw [e] at hz
  have vw := hz.1.1.trans hz.1.2
  have mp : MapsTo (fun y => (ofAdd y,z.2)) (Ioo v w) c.set := by
    intro y hy
    rw [e]
    exact ⟨hy,hz.2⟩
  exact ⟨_,mp.closure (by fun_prop) (by rwa [closure_Ioo vw.ne])⟩

public lemma pitchBand (L : ℝ) {δ : ℝ} (d : 0 < δ) (dl : δ ≤ L) :
    FinePitch (fun c : Cell G => ∃ b : c.Band L, b.I.len ≤ δ) := by
  intro x
  refine ⟨Icc (x - δ/2) (x + δ/2), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  intro c sub
  obtain ⟨v,w,S,o,j,e⟩ := c.rect
  obtain ⟨z,hz⟩ := c.nonempty
  rw [e] at hz
  have vw := hz.1.1.trans hz.1.2
  have le : w - v ≤ δ := by
    obtain ⟨_,a⟩ := in_closure e ⟨le_rfl,vw.le⟩
    obtain ⟨_,b⟩ := in_closure e ⟨vw.le,le_rfl⟩
    have a' : x - δ/2 ≤ v := (sub _ a).1
    have b' : w ≤ x + δ/2 := (sub _ b).2
    linarith
  exact ⟨⟨⟨v,w,vw,le.trans dl⟩,S,o,j,e⟩, le⟩

namespace Band

variable (b : c.Band L)

public lemma in_closure {x} (hx : x ∈ Icc b.I.lo b.I.hi) :
    ∃ s : G, (ofAdd x,s) ∈ closure c.set := Cell.in_closure b.eq hx

public lemma shifted_le (ha : 0 < a) (r : ℝ) :
    (c.strip a).right (ofAdd r,1) ≤
      (Box.mk (b.I.shift r) a ha).bar b.isOpen.measurableSet := by
  intro z
  let y := z * (ofAdd r,1)⁻¹
  rw [right_apply, strip, coe_strip]
  by_cases hy : y ∈ c.set
  · rw [indicator_of_mem hy, Real.coe_toNNReal _ ha.le]
    rw [b.eq] at hy
    have lo : b.I.lo < z.1.toAdd + -r := hy.1.1
    have hi : z.1.toAdd + -r < b.I.hi := hy.1.2
    have mem : z ∈ TimeGroup.rect (b.I.lo+r) (b.I.hi+r) b.S := by
      have lab : z.2 * 1⁻¹ ∈ b.S := hy.2
      exact ⟨⟨by linarith, by linarith⟩, by simpa using lab⟩
    rw [Box.bar_mem (Box.mk (b.I.shift r) a ha) b.isOpen.measurableSet (z := z) mem]
  · rw [indicator_of_notMem hy]
    exact nonneg_apply ..

lemma strip_ae (ha : 0 < a) :
    (c.strip a).toFun =ᵐ[kappa G] ((Box.mk b.I a ha).bar b.isOpen.measurableSet).toFun := by
  refine EventuallyEq.trans ?_ (Box.openBar_ae_eq ..)
  apply Eventually.of_forall
  intro z
  rw [Box.coe_openBar,strip,coe_strip,b.eq,Real.coe_toNNReal _ ha.le]
  rfl

public lemma mass_strip (ha : 0 < a) :
    (c.strip a).mass = a * b.I.len * (haarProb G).real b.S :=
  (integral_congr_ae (b.strip_ae ha)).trans (Box.mass_bar ..)

public lemma moment_strip (ha : 0 < a) :
    (c.strip a).moment = a * b.I.moment * (haarProb G).real b.S := by
  refine Eq.trans ?_ (Box.moment_bar (Box.mk b.I a ha) b.isOpen.measurableSet)
  apply integral_congr_ae
  filter_upwards [b.strip_ae ha] with z hz
  simp only [hz]

end Band
end Packet.Cell

namespace Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : PrimeMotion P G}

variable [LengthComplete R.G] {w : ℝ} {K U : Set G}

/-- One bid for a box: covers a bar (a.e.), with tariff beating
the price of the full aperture times moment. -/
def Bid (l : t.Label G) (w : ℝ) (k : MeasurableSet K)
    (M η : ℝ) (B : Box L) : Prop :=
  ∃ f : Profile G, (B.bar k).toFun ≤ᵐ[kappa G] f.toFun ∧
    f.mass ≤ B.mass * M ∧ l.Tariff w f ((η + w * M) * B.moment)

omit [LengthComplete R.G] in
lemma Bid.join {k : MeasurableSet K} {M η : ℝ}
    (I J J' : FBand L) (lo : I.lo = J.lo) (mid : J.hi = J'.lo)
    (hi : I.hi = J'.hi) {a} {ha : 0 < a}
    (q : Bid l w k M η (Box.mk J a ha))
    (q' : Bid l w k M η (Box.mk J' a ha)) :
    Bid l w k M η (Box.mk I a ha) := by
  obtain ⟨f,hf,fm,ft⟩ := q
  obtain ⟨g,hg,gm,gt⟩ := q'
  refine ⟨f ⊔ g,?_,?_,?_⟩
  · filter_upwards [hf,hg] with z hz hz'
    simp only [Box.bar_apply] at hz hz' ⊢
    split
    · rename_i h
      obtain ⟨⟨x,y⟩,s⟩ := h
      rw [lo] at x
      rw [hi] at y
      rcases le_or_gt z.1.toAdd J.hi with h|h
      · rw [ite_eq_left ⟨⟨x,h⟩,s⟩] at hz
        exact hz.trans (le_max_left ..)
      · rw [mid] at h
        rw [ite_eq_left ⟨⟨h,y⟩,s⟩] at hz'
        exact hz'.trans (le_max_right ..)
    · exact nonneg_apply ..
  · refine (le_of_add_le_add_right (a := (f ⊓ g).mass)) ?_
    rw [mass_sup_add_mass_inf]
    refine (add_le_add fm gm).trans (le_add_of_le_of_nonneg ?_ (mass_nonneg _))
    apply le_of_eq
    simp only [Box.mass,FBand.len,lo,hi,mid]
    ring
  · convert ft.sup gt using 1
    simp only [Box.moment,FBand.moment,FBand.lower,FBand.upper,lo,hi,mid]
    ring

variable [T2Space G] (hl : l.Valid) (ht : t.Valid) (sep : l.Separation)

include hl ht sep

lemma bidable {η} (hw : 0 < w) (k : IsCompact K) (u : IsOpen U) (sub : K ⊆ U)
    (he : 0 < η) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ (ha : 0 < a) (I : FBand L), I.len = x →
      Bid l w k.measurableSet ((haarProb G).real U) η (Box.mk I a ha) := by
  obtain ⟨δ,pos,sep⟩ := sep K U k u sub
  obtain ⟨n,d⟩ : ∃ n : ℕ, (1/2)^n * x ≤ δ := by
    obtain ⟨n,q⟩ := exists_pow_lt_of_lt_one (div_pos pos hx)
      (by norm_num : (1:ℝ)/2 < 1)
    exact ⟨n,((lt_div_iff₀ hx).mp q).le⟩
  induction n generalizing x with
  | succ n ih =>
    have d' : (1/2)^n * (x/2) ≤ δ := by
      rw [pow_succ] at d
      linarith only [d]
    filter_upwards [ih (x/2) (half_pos hx) d'] with a H ha I hi
    have lx : x ≤ L := hi ▸ I.len_le
    let j := I.lo + x/2
    have e : j - I.lo = x/2 := by dsimp [j]; ring
    have e' : I.hi - j = x/2 := by
      rw [FBand.len] at hi
      dsimp [j]
      linarith only [hi]
    let J : FBand L := ⟨I.lo,j,by linarith,by linarith⟩
    let J' : FBand L := ⟨j,I.hi,by linarith,by linarith⟩
    exact Bid.join I J J' rfl rfl rfl (H ha J e) (H ha J' e')
  | zero =>
    obtain ⟨c,lim,get⟩ := sep x hx (by simpa using d)
    have pos' : 0 < η * (Real.exp x - 1) :=
      mul_pos he (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))
    filter_upwards [lim.eventually (ge_mem_nhds pos'),
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos hw hx))]
      with a bd small ha I len
    let B := Box.mk I a ha
    obtain ⟨f,q⟩ := get B len
    have le : f ≤ B.bar u.measurableSet := by
      intro z
      by_cases h : f z = 0
      · exact h.trans_le (nonneg_apply ..)
      obtain ⟨hz,zU,p⟩ := q.bound_interior z h
      rw [B.bar_mem _ ⟨⟨hz.1,hz.2.le⟩,zU⟩]
      exact p
    refine ⟨f,?_,(mass_le_mass le).trans_eq (B.mass_bar _),
      .single q.regular B ?_ q.fit ((q.qdeg_le hl ht w).trans ?_)⟩
    · filter_upwards [B.openBar_ae_eq k.measurableSet] with z hz
      exact hz.symm.trans_le (q.le z)
    · change a * I.len ≤ w
      rw [len]
      exact (le_div_iff₀ hx).mp small
    · rw [add_mul]
      apply add_le_add
      · change I.lower * a * c a ≤ η * (a * (I.upper - I.lower))
        have eq : I.upper = I.lower * Real.exp x := by
          rw [← len,FBand.lower,FBand.len,FBand.upper,← Real.exp_add]
          congr 1
          ring
        rw [eq]
        refine (mul_le_mul_of_nonneg_left bd (mul_pos I.lower_pos ha).le).trans_eq ?_
        ring
      · refine (mul_le_mul_of_nonneg_left (moment_le_moment le) hw.le).trans_eq ?_
        rw [Box.moment_bar]
        change w * (B.moment * _) = _ * B.moment
        ring

public lemma wireTiny (hw : 0 < w) :
    Packet.Cell.FinePitch fun c : Packet.Cell G =>
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
      ∃ f : Profile G, ∃ p : ℝ, l.Tariff w f p ∧
        ((c.strip a).right (ofAdd t,1)).toFun ≤ᵐ[kappa G] f.toFun ∧
        f.mass ≤ (c.strip a).mass + a * ε ∧
        p ≤ w * Real.exp t * ((c.strip a).moment + a * ε) := by
  intro x
  obtain ⟨V,xv,fine⟩ := Packet.Cell.pitchBand (G := G) L ht.pos le_rfl x
  refine ⟨V,xv, ?_⟩
  intro c hc ε pos
  obtain ⟨b,_⟩ := fine c hc
  let K := closure b.S
  let μ := haarProb G
  obtain ⟨δ,d,dl,dm⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * b.I.len ≤ ε ∧ δ * (2*b.I.moment) ≤ ε := by
    have mn : 0 < 2*b.I.moment := mul_pos (by norm_num) b.I.moment_pos
    exact ⟨_, lt_min (div_pos pos b.I.len_pos) (div_pos pos mn),
      (le_div_iff₀ b.I.len_pos).mp (min_le_left ..),
      (le_div_iff₀ mn).mp (min_le_right ..)⟩
  obtain ⟨U,sub,u,vol⟩ := K.exists_isOpen_le_add μ (ENNReal.ofReal_pos.mpr d).ne'
  have v : μ.real U ≤ μ.real b.S + δ := by
    rw [show μ K = μ b.S from b.jordan.measure_closure] at vol
    have add := ENNReal.toReal_mono (by finiteness) vol
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal d.le] at add
    exact add
  have k : IsCompact K := isClosed_closure.isCompact
  filter_upwards [bidable hl ht sep hw k u sub (mul_pos hw d) _ b.I.len_pos,
    self_mem_nhdsWithin] with a get ha t
  change 0 < a at ha
  let B := Box.mk b.I a ha
  obtain ⟨f,cover,mass,tar⟩ := get ha (b.I.shift t) (b.I.shift_len t)
  refine ⟨f,_,tar, ?_,?_,?_⟩
  · filter_upwards [cover] with z hz
    exact (b.shifted_le ha t z).trans
      ((Box.bar_mono _ _ le_rfl subset_closure z).trans hz)
  · rw [b.mass_strip ha]
    refine mass.trans ?_
    change a * (b.I.shift t).len * _ ≤ _
    rw [b.I.shift_len]
    refine (mul_le_mul_of_nonneg_left v (mul_pos ha b.I.len_pos).le).trans ?_
    rw [mul_add,mul_assoc a _ δ,mul_comm _ δ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left dl ha.le)
  · rw [b.moment_strip ha]
    change _ * (B.shift t).moment ≤ _
    refine (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left v hw.le)) (B.shift t).moment_pos.le).trans ?_
    rw [B.shift_moment]
    have bd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left dm ha.le)
      (mul_pos hw (Real.exp_pos t)).le
    change _ * (a * b.I.moment * _) ≤ w * Real.exp t * (a * b.I.moment * μ.real b.S + _)
    linarith only [bd]

end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
