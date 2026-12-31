module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.PbValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Skein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportContracts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor

/-!
# Applying the short-chord tests

Clearance of rays and moves, given small numeric overheads paid by
the widths at each depth price, and coverage of relevant legs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud

set_option autoImplicit false

public section
noncomputable section

section

open ZoomCalc Geo Geo.Echo DSL Silo Silo.Tabs Stave Wing T.Glide

variable [Zoom]

/-- Numeric envelope margins when probing chords of fee `ℓ`.
`v` is an annular regularity budget. -/
@[expose] def Margin (c : Cloud) (v ℓ ζ : ℝ) : Prop :=
  ∀ p d, c.sees p d → 2 * ℓ ≤ d →
    ζ + 2*v ≤ c.t d ∧ d + ζ ≤ c.rx d ∧ d/2 + ζ ≤ c.ry d

variable {c : Cloud} {p : K4} {d v ℓ k ζ ω : ℝ}

theorem Margin.plausible (m : c.Margin v ℓ ζ) (hp : c.sees p d) (hd : 2*ℓ ≤ d) :
    Plausible ℓ k ζ (c.stool p d) := by
  obtain ⟨_, x, y⟩ := m _ _ hp hd
  exact ⟨(add_le_add_left hd ζ).trans x, (add_le_add_left (by linarith only [hd]) ζ).trans y,
    .inr (hp.2.2.low.mono (le_sub_iff_add_le.mpr x))⟩

namespace Valid

variable (h : c.Valid v)

include h

theorem fee_le (hp : c.sees p d) {r} (cost : Price r (c.b.level (c.b.pocketChart p))) :
    r ≤ d := by
  rw [Door.level_chart h.reg hp.1] at cost
  exact cost.le hp.2.2.low

/-- All ray visits are in the zone. -/
theorem visit {q} (hq : q ∈ c.rays) {i} (hi : i ∈ q.scale.dom) :
    (q.visit i).2 ∈ c.Z := by
  obtain ⟨_, _, _, _, hp, box, rfl⟩ := hq
  exact (h.row hp (booth_row (box hi))).2.1

/-- To pose a ray for probing these fees, suffice that one visit incurs
the depth price. -/
theorem probe (m : c.Margin v ℓ ζ) (ho : ω ≤ ζ) {q} (hq : q ∈ c.rays)
    {i} (hi : i ∈ q.scale.dom) (cost : Price (2*ℓ) (c.b.level (q.visit i).2)) :
    ∃ a, q = Tabs.ray a ∧ Sees c.b ℓ k ζ ω (fun t => (a t).2) := by
  obtain ⟨_, u, d, hu, hp, box, rfl⟩ := hq
  have rows := box.mono_right booth_row
  have hd := h.fee_le (h.row hp (rows hi)) cost
  refine ⟨_, rfl, Pose.sees ⟨hu, fun _ hj => (h.row hp (rows hj)).1,
    ⟨_, m.plausible hp hd, rows⟩, fun t ht => ?_⟩⟩
  exact high_az h.reg (box ht 1) ((add_le_add_left ho _).trans (m _ _ hp hd).1)

variable {s : Skein} {w : Sky → Wing K}

/-- Clearance version for a single wing. -/
theorem fair (same : s.b = c.b)
    (m : c.Margin v s.fee s.ζ)
    (cost : ∀ a x, x ∈ c.Z → Bright ((w a).chart.pad x) →
      Price (2*s.fee) (c.b.level x))
    (ho : ω ≤ s.ζ) (b) :
    s.Fair w (Tabs.iso (1000*b) ∪ c.rays) ω b := by
  rintro q ⟨hq, dif⟩ ⟨i, hi, bright⟩
  have hr : q ∈ c.rays := Or.resolve_left hq dif
  unfold Skein.Sees
  rw [same]
  exact h.probe m ho hr hi (cost _ _ (h.visit hr hi) bright)

omit h in
theorem dark (m : DSL.Move) (r : Ruling) {x}
    (faint : ¬ Bright (r.chart.pad x)) (f) :
    m.op r f x = 0 := by
  have small : r.chart.pad x < K.real (1 / 2^(m.root+1)) :=
    lt_of_not_ge fun g => faint ⟨_, by positivity, g⟩
  rw [map_div₀, map_one, map_pow, map_ofNat, lt_div_iff₀' (by positivity)] at small
  rw [Move.op, Chart.push, flare, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr small.le),
    KC.ofK_zero, zero_mul]

theorem wish_dark {r : Sky → Ruling} (m : DSL.Move)
    (faint : ∀ a x, x ∈ c.Z → ¬ Bright ((r a).chart.pad x)) (R) :
    c.Wish (rideOp r m) R := by
  intro p d hp
  exact .inl ⟨_, 0, le_rfl, Long.of_zero fun a f _ q hq =>
    dark _ _ (faint _ _ (h.row hp hq).2.1) f⟩

/-- Move clearance version. When a positive test can see a chord,
the depth price covers its diameter, and we need coverage on its legs. -/
theorem wish_short [Echo] (sp : s.Spun) (same : s.b = c.b)
    (holds : ∀ a, s.Holds (w a))
    (made : ∀ a, Made (ruling (w a)))
    (margin : c.Margin v s.fee s.ζ)
    (cost : ∀ a x, x ∈ c.Z → Bright ((w a).chart.pad x) →
      Price (2*s.fee) (c.b.level x))
    {band} (lo : 0 ≤ band) (hi : band ≤ s.ζ / 10)
    {m : DSL.Move} (legal : m.Legal band)
    {R} (cover : ∀ p q, s.Leg p q → c.b.pocketChart p ∈ c.Z → c.b.pocketChart q ∈ R) :
    c.Wish (rideOp (fun a => ruling (w a)) m) R := by
  intro p d hp
  by_cases hd : 2 * s.fee ≤ d
  · have plaus : s.Plausible (c.stool p d) := margin.plausible hp hd
    have rows : (c.stool p d).rows ⊆ s.b.pocketBand := by
      rw [same]; exact fun _ hq => (h.row hp hq).1
    have ping := Echo.short sp holds made plaus rows legal lo hi
    rw [same] at ping
    have rates := plaus.rates (by linarith only [lo, hi])
      (by linarith only [sp.ζ_hi, sp.pattern.pitch_pos, sp.pattern.fee_ge])
    refine .inr ⟨_, _, _, _, rates, hd, sp.pattern.diam_pos, sp.pattern.diam,
      ping.weaken ?_ (fun _ _ _ => trivial)⟩
    intro q hq b leg
    exact ⟨same ▸ leg.inner, cover q b leg (h.row hp hq).2.1⟩
  · refine .inl ⟨_, 0, le_rfl, Long.of_zero ?_⟩
    intro a f _ q hq
    exact dark _ _ (fun bright =>
      hd (h.fee_le (h.row hp hq) (cost a _ (h.row hp hq).2.1 bright))) f

end Valid
end

/-!
## Angular guards

For plain (untiled) chords whose angular threshold band is unchanged
over skies, we have a useful shortcut. The probes already show
constancy of wing speeds wherever needed; this gives exact constancy
of the angular guards, with no additional probe criterion.
-/

namespace Valid

open Ultra ZoomCalc Stave Silo Silo.Passport Pen Pen.Glass

variable [Zoom] [ArcTheory]

private theorem peak {a b : Sky} {z : K → Sky} (za : z 0 = a) (zb : ∀ i, i ≠ 0 → z i = b)
    (f : Sky → K) (arc : Arc (fun i => f (z i))) :
    f a = f b := by
  obtain ⟨t, ht, e⟩ := arc_exists_test (fun _ : Unit => arc.sub (Arc.const (f b))) zero_lt_one
  refine za ▸ eq_of_price fun p => ?_
  exact e () p (by rw [zb t ht.ne_zero, sub_self]; exact Price.zero) 0 Price.zero

variable {c : Cloud} {v : ℝ} {x : K4}
variable {k : Gear} {W : ℝ} {g : Sky → K4 → Wing.M4} {s : Sky → Stave K} {m : Sky → Mast}

private theorem peak_wing (h : c.Valid v) (hx : x ∈ c.Z)
    (solo : Tabs.Solo c.rays k W g s m)
    (leg : ∀ a, Legal k (g a) (s a))
    (τ : K) (a b : Sky) (e) (lit : Bright (Gate (s a) (some e) x)) :
    Gate (s a) (some e) x = Gate (s b) (some e) x ∧
      Pen.Glass.V τ (g a) (s a) (some e) x = Pen.Glass.V τ (g b) (s b) (some e) x := by
  classical
  let z (i : K) := if i = 0 then a else b
  have za : z 0 = a := ite_eq_left rfl
  have zb : ∀ i, i ≠ 0 → z i = b := fun _ hi => ite_eq_right hi
  have probe : Tabs.ray (fun i => (z i, x)) ∈ c.rays := by
    obtain ⟨p,_,hp,rfl⟩ := h.pose hx
    exact ⟨z, _, _, .const p, hp, fun _ _ => mem_box_self, rfl⟩
  have seen : Tabs.Seen Tabs.arc k W (fun _ => x) (g ∘ z) (s ∘ z) (m ∘ z) :=
    solo _ probe
  have lit0 : Bright (Gate (s (z 0)) (some e) x) := za ▸ lit
  obtain ⟨u, hu, snap⟩ := seen.see e lit0
  constructor
  · rcases seen.pad e with d|q
    · exact (d _ zero_mem_delta lit0).elim
    exact peak za zb (fun a => Gate (s a) (some e) x) q.1
  funext j
  apply peak za zb (fun a => Pen.Glass.V τ (g a) (s a) (some e) x j)
  refine (Arc.neg (snap.palette.pos (0,1) j)).congr ?_
  intro i hi
  obtain ⟨⟨_,lr,lo⟩,pos⟩ := hu i hi
  dsimp only [Function.comp_apply] at pos lo ⊢
  have l := (K.real_strictMono lr).trans_le lo
  rw [map_zero] at l
  rw [← pos, V_pos ((leg _).wing e).chart l]
  rfl

private theorem compat_wings (h : c.Valid v) (hx : x ∈ c.Z)
    (solo : Tabs.Solo c.rays k W g s m)
    (leg : ∀ a, Legal k (g a) (s a))
    (tile : k.tiled = false) (a b : Sky) (τ : K) (band ξ) :
    Compat (Equiv.refl Bool) (fun _ => 1) τ
      (g b) (s b) band x ξ (g a) (s a) band x ξ where
  norm := rfl
  sign _ := one_pow _
  cell i := by
    cases i with
    | none =>
      have low z : Gate (s z) none x ≤ 1/8 := by
        rw [Gate, ((leg z).sail.untiled tile).1, Pi.zero_apply]; norm_num
      exact .inl ⟨low b, low a⟩
    | some e =>
      have peak z y (hgt : 1/8 < Gate (s z) (some e) x) :
          Gate (s z) (some e) x = Gate (s y) (some e) x ∧
          Glass.speed τ (g z) (s z) (some e) x ξ = Glass.speed τ (g y) (s y) (some e) x ξ := by
        obtain ⟨p,v⟩ := h.peak_wing hx solo leg τ z y e
          ⟨1/8, by norm_num, by rw [map_div₀, map_one, map_ofNat]; exact hgt.le⟩
        exact ⟨p, by unfold Glass.speed; rw [v]⟩
      rw [one_mul]
      rcases lt_or_ge (1/8) (Gate (s a) (some e) x) with lit|dark
      · exact .inr ⟨(peak a b lit).1, rfl, (peak a b lit).2⟩
      · exact .inl ⟨le_of_not_gt fun gt => gt.not_ge ((peak b a gt).1.trans_le dark), dark⟩

variable [Request] [Design] [Forecast]

theorem unvarying [Glass.Theory] {t l} {p : Portfolio (Fin 3)} (h : c.Valid v)
    (valid : p.Valid (plus t c.rays) t l)
    {a} (ha : a ∈ l) (plain : (p.stave a 0).tiled = false)
    (band : ∀ α β, p.band a α = p.band a β)
    (α β : Sky) (hx : x ∈ c.Z) (ξ i) :
    let y z := (p.lobby z).glass a
    (y α).χ i (x,ξ) = (y β).χ i (x,ξ) ∧ (y α).I i (x,ξ) = (y β).I i (x,ξ) := by
  have k := h.compat_wings hx ((valid.sub Set.subset_union_right).solo ha)
    (valid.each ha).quality.legal plain α β (p.leaflet.tau a) (p.band a β) ξ
  have r := Glass.Theory.rotate k i
  rw [one_mul, show i.map (Equiv.refl Bool) = i by cases i <;> rfl] at r
  dsimp only [Portfolio.lobby]
  rw [band α β]; exact r

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Cloud
