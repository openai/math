module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetBank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsTide

/-!
# Along the relay pencils

At a single cell in a year (`Take`), connect the sleeve geometry
and its walkers with movement for the solving (`Swoop`, which is
also used for the annular short-chord actuators).

Also derive the local comparison of different crops on one region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo DSL Zinc
open D.Geo (Swoop Lamp)

/-! ## Walking and transmission -/

variable [Zoom]

namespace Zinc.marching

variable (day : Bool) (v : K) (g : Coord K → KV 4) (l : Launch K) (s t : K)

theorem length_pos (h : s ≠ t) : 0 < (marching day v g l s t).length :=
  abs_pos.mpr (sub_ne_zero.mpr h.symm)

theorem run_zero : (marching day v g l s t).run 0 = g (l,s) := by
  simp [marching]

theorem run_length :
    (marching day v g l s t).run (marching day v g l s t).length = g (l,t) := by
  simp only [marching]
  congr 2
  split
  next h =>
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    abel
  next h =>
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h))]
    abel

variable {day v g l s t} {u : K}

theorem run_inc (hst : s < t) (hu : u ∈ (marching day v g l s t).span) :
    ∃ r ∈ Set.Icc s t, (marching day v g l s t).run u = g (l,r) := by
  have h : u ≤ t - s := hu.2.trans_eq (abs_of_nonneg (sub_nonneg.mpr hst.le))
  exact ⟨s+u, ⟨le_add_of_nonneg_right hu.1, by linarith⟩, by simp [marching, hst]⟩

theorem run_dec (hst : t ≤ s) (hu : u ∈ (marching day v g l s t).span) :
    ∃ r ∈ Set.Icc t s, (marching day v g l s t).run u = g (l,r) := by
  have h : u ≤ -(t-s) := hu.2.trans_eq (abs_of_nonpos (sub_nonpos.mpr hst))
  exact ⟨s-u, ⟨by linarith, sub_le_self _ hu.1⟩, by simp [marching, hst.not_gt]⟩

theorem run_between (hu : u ∈ (marching day v g l s t).span) :
    ∃ r ∈ Set.uIcc s t, (marching day v g l s t).run u = g (l,r) := by
  rcases lt_or_ge s t with h|h
  · rw [Set.uIcc_of_le h.le]
    exact run_inc h hu
  · rw [Set.uIcc_of_ge h]
    exact run_dec h hu

end Zinc.marching

/-- A direction enabled for transmission at the unwarped level. -/
def Half.Gate (f : Half K) (l : Launch K) (s t : K) : Prop :=
  (s ≤ t ∧ 0 < f.minus (l,s)) ∨ (t ≤ s ∧ 0 < f.plus (l,s))

variable [Request] [Design] [Forecast]

theorem Take.pitch_width (a : Take) : a.b.slip.year.B0 ≤ a.pitch / 2 := by
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  have hc : 1 < c 110 := lt_of_le_of_lt (Nat.succ_le_of_lt Request.pos) <|
    (Slot.lt_step _).trans_le (c_start (by decide))
  have h2 : (2:ℝ) ≤ c 110 := by exact_mod_cast (Nat.succ_le_of_lt hc)
  exact le_trans (mul_le_mul (a.b.slip.year.width_bounds (Year.penPage a.cell) 0).1 h2
    (by norm_num) (Year.width_pos ..).le) (a.b.slip.year.width_gap _ 0 20000)

variable [PiecerAll]

namespace Take.Clean
variable {a : Take} {v : K} {e : Bool} {l : Launch K} {s t r : K}

private theorem aperture (h : a.Clean) (v e) :
    (a.half e v).shot.Aperture (ask (a.gear (Toll.base a.b.slip.year))) :=
  ((h.solo.fit.broad e).groom v).aperture

theorem light_mid (h : a.Clean)
    (hs : 0 < (a.half e v).light (l,s)) (ht : 0 < (a.half e v).light (l,t))
    (hr : r ∈ Set.uIcc s t) :
    0 < (a.half e v).light (l,r) := by
  rcases Set.mem_uIcc.mp hr with ⟨hsr,hrt⟩ | ⟨htr,hrs⟩
  · exact (lt_min hs ht).trans_le (h.between _ _ _ hsr hrt)
  · exact (lt_min ht hs).trans_le (h.between _ _ _ htr hrs)

theorem gate_mid (h : a.Clean) (hg : (a.half e v).Gate l s t)
    (hr : r ∈ Set.uIcc s t) :
    (a.half e v).Gate l r t := by
  rcases hg with ⟨hst, hs⟩ | ⟨hts, hs⟩
  · rw [Set.uIcc_of_le hst] at hr
    exact Or.inl ⟨hr.2, hs.trans_le ((h.aperture v e).monotone _ hr.1)⟩
  · rw [Set.uIcc_of_ge hts] at hr
    exact Or.inr ⟨hr.1, hs.trans_le ((h.aperture v e).antitone _ hr.2)⟩

theorem swoop_at (h : a.Clean)
    (hs : 0 < (a.half e v).light (l,s)) (ht : 0 < (a.half e v).light (l,t))
    (hg : (a.half e v).Gate l s t) :
    Swoop ((a.stave v).wing e) ((a.half e v).win.pos (l,s)) ((a.half e v).win.pos (l,t)) := by
  refine ⟨l,s,t,hs,ht,rfl,rfl,?_⟩
  rw [h.minus hs, h.plus hs]
  exact hg

theorem swoop_iff (h : a.Clean) {x y} :
    Swoop ((a.stave v).wing e) x y ↔ ∃ l s t,
      0 < (a.half e v).light (l,s) ∧ 0 < (a.half e v).light (l,t) ∧
      (a.half e v).win.pos (l,s) = x ∧ (a.half e v).win.pos (l,t) = y ∧
      (a.half e v).Gate l s t := by
  constructor
  · rintro ⟨l,s,t,hs,ht,rfl,rfl,hg⟩
    change 0 < (a.half e v).light _ at hs
    rw [h.minus hs, h.plus hs] at hg
    exact ⟨l,s,t,hs,ht,rfl,rfl,hg⟩
  · rintro ⟨l,s,t,hs,ht,rfl,rfl,hg⟩
    exact h.swoop_at hs ht hg

/-- From precursor to observation when testing that a
region is escorted. -/
theorem swoop_hinge (h : a.Clean)
    (hl : 0 < (a.half e v).shine l)
    (hs : 0 < (a.half e v).canvas (l,s))
    (ht : (s ≤ t ∧ (a.half e v).hinge (l,t) < 1) ∨
      (t ≤ s ∧ 0 < (a.half e v).hinge (l,t))) :
    Swoop ((a.stave v).wing e) ((a.half e v).win.pos (l,t)) ((a.half e v).win.pos (l,s)) := by
  have A := h.aperture v e
  obtain ⟨i,j,hic,hjc,hi,hj⟩ := A.switch hl
  have cs : 0 < (a.half e v).light (l,s) := zero_lt_one.trans_eq (A.light hs).symm
  have ct : 0 < (a.half e v).canvas (l,t) := by
    rcases ht with ⟨hst,ht⟩|⟨hts,ht⟩
    · have htj : t ≤ j := ((A.mono hl).reflect_lt (ht.trans_eq hj.symm)).le
      exact lt_of_lt_of_le (lt_min hs (zero_lt_one.trans_eq hjc.symm)) (A.between l hst htj)
    · have hit : i ≤ t := ((A.mono hl).reflect_lt (hi.trans_lt ht)).le
      exact lt_of_lt_of_le (lt_min (zero_lt_one.trans_eq hic.symm) hs) (A.between l hit hts)
  have et : (a.half e v).light (l,t) = 1 := A.light ct
  apply h.swoop_at (zero_lt_one.trans_eq et.symm) cs
  have bt : Stave.Bright ((a.half e v).light (l,t)) := by
    rw [et]
    exact ⟨1,zero_lt_one, by simp⟩
  rcases ht with ⟨hst,ht⟩|⟨hts,ht⟩
  · exact Or.inr ⟨hst, zero_lt_one.trans_eq (A.guard_plus bt hl ht.ne).symm⟩
  · exact Or.inl ⟨hts, zero_lt_one.trans_eq (A.guard_minus bt hl ht.ne').symm⟩

end Take.Clean

/-- Region secure for a stave: contains inputs for any observation
there. -/
def SwoopSecure (U : Set (KV 4)) (f : Stave K) : Prop :=
  ∀ e, ∀ ⦃x y⦄, Swoop (f.wing e) x y → y ∈ U → x ∈ U

theorem Take.Clean.escorts_of {a : Take} {v : K} {U} (h : a.Clean)
    (hs : SwoopSecure U (a.stave v)) : a.Escorts v U :=
  fun e _ _ _ hl hc ht =>
    hs e (h.swoop_hinge ((by norm_num : (0 : K) < 1/2).trans_le hl)
      ((by norm_num : (0 : K) < 1/10).trans_le hc) ht)

/-! ## Scope for a take -/

variable [Block]

def Take.tag (a : Take) (e : Bool) : Token :=
  token a.role a.color e

section
variable [Grain] [Peaks] [Iron]

namespace Take

/-- Working assumptions for movement on this take. -/
structure Scope (a : Take) (c : Coupon) (d : Bool) : Prop where
  rich : Rich c
  clean : a.Clean
  eq : a.b = c.day d
  plays : a.plays

namespace Scope

variable {a : Take} {c : Coupon} {d : Bool} (h : a.Scope c d)
include h

theorem hop (e v) : Hop c (a.tag e) d v (a.half e v) := by
  rw [Take.half, h.eq]
  exact h.rich.hops _ _ h.plays ..

theorem valid_tag (e) : (a.tag e).Valid :=
  (h.hop e 0).valid

variable {e : Bool} {v : K}

theorem flag_lamp {x} (hl : Lamp ((a.stave v).wing e) x) :
    (Iron.get c (a.tag e)).flag d (v,x) := by
  obtain ⟨b,hb,rfl⟩ := hl
  exact (h.hop e v).flag (Or.inl hb)

theorem flag_shows {b} (hb : (a.half e v).Shows b) :
    (Iron.get c (a.tag e)).flag d (v,(a.half e v).win.pos b) :=
  (h.hop e v).flag (hb.imp id Or.inl)

theorem snag {b} :
    let w := (a.stave v).wing e
    0 < w.chart.light b → 0 < w.shine b.1 →
    0 < w.canvas b → w.canvas b ≤ 0.94 → far c.y.hall (w.chart.pos b) →
    ∀ wide, ∃ Y : Token, Y.Valid ∧ Y.rank < (a.tag e).rank ∧
      19 ≤ value c Y false wide (v, w.chart.pos b) :=
  (h.hop e v).snag

theorem march {l s t}
    (hs : 0 < (a.half e v).light (l,s)) (ht : 0 < (a.half e v).light (l,t))
    (hg : (a.half e v).Gate l s t)
    (hne : s ≠ t) :
    Step c (a.tag e) (marching d v (a.half e v).win.pos l s t) :=
  ⟨h.valid_tag _, marching.length_pos _ _ _ _ _ _ hne,
    (h.hop e v).walk hs ht (hg.imp (And.imp_left (·.lt_of_ne hne))
      (And.imp_left (·.lt_of_ne hne.symm)))⟩

/-- Transmission occurs on a walk, which can be followed from
any intermediate point. -/
theorem swoop {x y} (hxy : Swoop ((a.stave v).wing e) x y) :
    x = y ∨ ∃ w, Step c (a.tag e) w ∧ w.swing ∧ w.day = d ∧ w.v = v ∧
      w.run 0 = x ∧ w.run w.length = y ∧
      ∀ u ∈ w.span, Swoop ((a.stave v).wing e) (w.run u) y := by
  obtain ⟨l,s,t,hs,ht,rfl,rfl,hg⟩ := h.clean.swoop_iff.mp hxy
  by_cases he : s = t
  · left
    rw [he]
  right
  refine ⟨_, h.march hs ht hg he, rfl,rfl,rfl,
    marching.run_zero .., marching.run_length .., fun u hu => ?_⟩
  obtain ⟨r,hr,hu⟩ := marching.run_between hu
  rw [hu]
  exact h.clean.swoop_at (h.clean.light_mid hs ht hr) ht (h.clean.gate_mid hg hr)

/-- Checking security along walks. -/
theorem secure {U}
    (test : ∀ e, ∀ ⦃w⦄, Step c (a.tag e) w → w.swing → w.day = d → w.v = v →
      w.run w.length ∈ U → w.run 0 ∈ U) :
    SwoopSecure U (a.stave v) := by
  intro e x y hs
  rcases h.swoop hs with rfl|⟨w,hw,hg,hd,hv,rfl,rfl,-⟩
  · exact id
  exact test e hw hg hd hv

end Scope
end Take
end

variable [Aperture] [Vista] [Bell]
variable [AlmanacTables] [Desk] [Calendar]

theorem Take.valid_of {a : Take} {p} {s : Stagebill} (hs : s.OK p)
    (ha : a.plays) (heq : a.b = s.b) :
    a.Valid p :=
  ⟨ha, s.i, s.w, heq.symm ▸ hs⟩

theorem Take.valid_day {a : Take} {p} {f : Ensemble} {d} (hf : f.OK p)
    (ha : a.plays) (heq : a.b = f.coupon.day d) :
    a.Valid p :=
  valid_of (hf.day d) ha (by cases d <;> exact heq)

variable [Rider] [Film]

theorem Take.scope [Grain] [Peaks] [Iron] [Treasury]
    {a : Take} {p : Province} {f : Ensemble} {d} (hp : p.OK) (hf : f.OK p)
    (ha : a.plays) (heq : a.b = f.coupon.day d) :
    a.Scope f.coupon d :=
  ⟨Treasury.rich hp hf, Film.clean hp (valid_day hf ha heq), heq, ha⟩

/-! ## Comparing cells -/

variable [Press] [Head] [Harmony]

variable {p : Province} {U : Set (KV 4)}
variable {b f : Brochure} {v w : K} {k k' : Crop} {cell : Year.Cell}

/-- Criterion to use the symmetry principle for comparing two
cells on a common region. -/
theorem localFace {i t j u}
    (hp : p.OK) (hb : Event p i b t) (hf : Event p j f u)
    (ticket : b.toTicket = f.toTicket) (hc : cell ∈ Press.cells k)
    (wide : ∀ x ∈ U, disc b.slip.year.B0 x ⊆ U)
    (test : ∀ A B : Take, A.Valid p → B.Valid p → A.Same B →
      A.b = b → B.b = f → A.crop = k → B.crop = k' → A.cell = cell → B.cell = cell →
      SwoopSecure U (A.stave v) ∧ SwoopSecure U (B.stave w) ∧
      (∀ x ∈ U, A.Tip B v w x) ∧ ∀ x ∈ U, B.Tip A w v x) :
    Passport.Facing (b.slip.year.pen cell 20000) (b.slip.leaflet.ratio cell)
      U .ident false false
      (Press.staveK b.print (b.ledger v) k cell)
      (Press.staveK f.print (f.ledger w) k' cell)
      (Press.bandK b.print (b.ledger v) k cell)
      (Press.bandK f.print (f.ledger w) k' cell) := by
  obtain ⟨A,hA,rfl,rfl,-,rfl⟩ := take_exists b k false hc
  let B := { A with b := f, crop := k' }
  have ha : A.Valid p := ⟨hA,i,t,hb⟩
  have hb' : B.Valid p := ⟨hA,j,u,hf⟩
  have he : A.Same B := ⟨rfl,rfl,ticket⟩
  obtain ⟨hl,hr,hL,hR⟩ := test A B ha hb' he rfl rfl rfl rfl rfl rfl
  have hov : A.Overlap B v w U := {
    same := he
    wide := fun x hx => (disc_anti A.pitch_width).trans (wide x hx)
    left := hL
    right := hR
    escortsLeft := (Film.clean hp ha).escorts_of hl
    escortsRight := (Film.clean hp hb').escorts_of hr }
  have fac := Film.facing hp ha hb' hov
  rw [← A.press_stave, ← A.press_band, ← B.press_stave, ← B.press_band] at fac
  exact fac

/-- Comparing two crops on a far region. -/
theorem localCrop {i t}
    (hp : p.OK) (hb : Event p i b t) (hc : cell ∈ Press.cells k)
    (wide : ∀ x ∈ U, disc b.slip.year.B0 x ⊆ U)
    (far : ∀ x ∈ U, far b.hall x)
    (left : SwoopSecure U (Press.staveK b.print (b.ledger v) k cell))
    (right : SwoopSecure U (Press.staveK b.print (b.ledger v) k' cell)) :
    Passport.Facing (b.slip.year.pen cell 20000) (b.slip.leaflet.ratio cell)
      U .ident false false
      (Press.staveK b.print (b.ledger v) k cell)
      (Press.staveK b.print (b.ledger v) k' cell)
      (Press.bandK b.print (b.ledger v) k cell)
      (Press.bandK b.print (b.ledger v) k' cell) := by
  apply localFace hp hb hb rfl hc wide
  rintro A B ha hb' he rfl h rfl rfl rfl hcell
  rw [A.press_stave] at left
  rw [← hcell, ← h, B.press_stave] at right
  have he' : B.Same A := ⟨he.role.symm, he.color.symm, he.ticket.symm⟩
  exact ⟨left, right,
    fun x hx => (Film.refresh _ hp rfl he ha hb').crop h.symm x (far _ hx) v,
    fun x hx => (Film.refresh _ hp rfl he' hb' ha).crop h x (by rw [h]; exact far _ hx) v⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
