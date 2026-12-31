module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Lot
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Mirror
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Track.Venue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-! Idle presets and seating along moves. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book

open scoped Ac
open ArithmeticIntersections Arith Spindle Var

variable {I : Type} {U : UFrame I} {R T L : Arith} {m : Map T L}
variable [Serre.Available.{0}] [U.CI]
variable {l : ALim U (fun _ => R) m} [R.NeutralTensor]
variable {H : Type} [Group H] [TopologicalSpace H] {D : R.wires.SubRightAct (TimeGroup H)}
variable {v : Place R} {p : House l D v}
variable {M : ModeAlg} {w : Tree} {X : Clear U R}
variable {G : Ac.{0}} [Abel G] [Measured G]
variable {S : Atelier G (Ticket M w)} {g : AF G (Clear U R)}
variable (b : Book p X S g)
variable {t : Preset D X M w}

variable {Y B : Clear U R} {a a' : Port D Y} {c c' : Port D B}

private structure Quiet (_b : Book p X S g) (a : Port D Y) : Prop where
  valid : a.Valid
  fee : a.c = (Port.idle D Y).c
  form : p.form a = p.form (.idle D Y)

private theorem quiet_idle (Y) : b.Quiet (Port.idle D Y) :=
  ⟨b.law.idle _,rfl,rfl⟩

variable {b}

private theorem Quiet.plus (ha : b.Quiet a) (hc : b.Quiet c) : b.Quiet (a.plus c) := by
  have e : a.c = c.c := ha.fee.trans hc.fee.symm
  refine ⟨b.law.plus ha.valid hc.valid e,ha.fee,?_⟩
  have same := (b.hp.alike_iff b.law (b.law.plus (b.law.idle Y) (b.law.idle B) rfl)
    (b.law.idle _) rfl).mp (b.idle.plus Y B)
  rw [← same, b.hp.plus _ _ ha.valid hc.valid e, b.hp.plus _ _ (b.law.idle Y) (b.law.idle B) rfl,
      ha.form, hc.form]

private theorem Quiet.tensor (ha : b.Quiet a) (hc : b.Quiet c) : b.Quiet (a.tensor c) := by
  have e : ((Port.idle D Y).tensor (Port.idle D B)).c = (Port.idle D (Y ⊗ₒ B)).c :=
    funext fun _ => zero_add _
  refine ⟨b.law.tensor ha.valid hc.valid, ?_, ?_⟩
  · funext i
    change a.c i + c.c i = 0
    rw [ha.fee,hc.fee]; exact zero_add _
  · have same := (b.hp.alike_iff b.law (b.law.tensor (b.law.idle _) (b.law.idle _))
      (b.law.idle _) e).mp (b.idle.tensor Y B)
    rw [← same, b.hp.tensor _ _ ha.valid hc.valid, b.hp.tensor _ _ (b.law.idle _) (b.law.idle _),
        ha.form, hc.form]

private theorem Quiet.col (ha : b.Quiet a) (d) : b.Quiet (a.col d) := by
  induction d with
  | zero =>
    rw [Port.col,ha.fee]
    exact b.quiet_idle _
  | one => exact ha
  | plus _ _ ih ig => exact ih.plus ig

private theorem Quiet.zero (ha : b.Quiet a) (K) :
    a.d ((amber U R).sub K) = 0 := by
  rw [b.hp.degree_eq ha.valid (b.law.idle _) ha.form]
  exact b.idle.degree ..

private theorem Quiet.sat (ha : b.Quiet a) (hc : b.Quiet c) (q) : a.Sat c q := by
  dsimp only [Port.Sat]
  rw [(ha.plus hc).zero, ha.zero, ha.zero, ← (amber U R).toAF.sub_top, hc.zero, zero_add]
  exact ⟨rfl,rfl,by simp⟩

private theorem quiet_word (u : Tree) (a : u.pos → Port D Y)
    (ha : ∀ i, b.Quiet (a i)) : b.Quiet (wordPort u a) := by
  induction u with
  | leaf => exact ha _
  | pair _ _ ih ig => exact (ih _ (fun i => ha _)).tensor (ig _ (fun i => ha _))

public theorem owns_idle (b : Book p X S g) (ht : t.Idle)
    {A : G} (y : S.M A) (i : Lens g A B) : b.Owned t y i (.idle D B) := by
  have h : b.Quiet (roll t) := quiet_word _ _ fun j => ht j ▸ b.quiet_idle _
  obtain ⟨d,q,pres⟩ := b.ill.generate y
  apply Lot.own _ pres
  exact ⟨b.law.idle _, h.fee.symm, (h.col d).sat (b.quiet_idle B) _⟩

variable {z : I → TimeGroup H} {s : ℝ}

private structure Across (_b : Book p X S g) (_hz : Pace U z s) (a a' : Port D Y) : Prop where
  left : a.Valid
  right : a'.Valid
  fee : (a.move z).c = a'.c
  form : p.form (a.move z) = p.form a'

private theorem across (b : Book p X S g) (hz : Pace U z s) (ha : a.Valid) :
    b.Across hz a (a.move z) :=
  ⟨ha,b.law.move ha hz,rfl,rfl⟩

variable {hz : Pace U z s}

private theorem Across.plus (ha : b.Across hz a a') (hc : b.Across hz c c')
    (e : a.c = c.c) : b.Across hz (a.plus c) (a'.plus c') := by
  have em : (a.move z).c = (c.move z).c :=
    funext fun _ => congrArg _ (congrFun e _)
  have e' := ha.fee.symm.trans (em.trans hc.fee)
  have f := b.law.plus ha.left hc.left e
  refine ⟨f,b.law.plus ha.right hc.right e', ha.fee, ?_⟩
  have va := b.law.move ha.left hz
  have vc := b.law.move hc.left hz
  have hp := (b.hp.alike_iff b.law (b.law.move f hz) (b.law.plus va vc em) rfl).mp
    (b.law.move_plus ha.left hc.left e hz)
  rw [hp, b.hp.plus _ _ va vc em, b.hp.plus _ _ ha.right hc.right e', ha.form, hc.form]

private theorem Across.tensor (ha : b.Across hz a a') (hc : b.Across hz c c') :
    b.Across hz (a.tensor c) (a'.tensor c') := by
  have f := b.law.tensor ha.left hc.left
  have e : ((a.tensor c).move z).c = ((a.move z).tensor (c.move z)).c :=
    funext fun _ => mul_add _ _ _
  refine ⟨f,b.law.tensor ha.right hc.right, e.trans ?_, ?_⟩
  · exact funext fun i => congrArg₂ (·+·) (congrFun ha.fee i) (congrFun hc.fee i)
  · have va := b.law.move ha.left hz
    have vc := b.law.move hc.left hz
    have hp := (b.hp.alike_iff b.law (b.law.move f hz) (b.law.tensor va vc) e).mp
      (b.law.move_tensor ha.left hc.left hz)
    rw [hp, b.hp.tensor _ _ va vc, b.hp.tensor _ _ ha.right hc.right, ha.form, hc.form]

private theorem Across.col (ha : b.Across hz a a') (d) :
    b.Across hz (a.col d) (a'.col d) := by
  induction d with
  | zero =>
    refine ⟨b.law.col ha.left _,b.law.col ha.right _,ha.fee,?_⟩
    have e : aid (l.under (amber U R 0)) = 0 := by
      rw [← l.under.map_aid, ← (amber U R).map_aid, Mor.aid_zero,
          AF.map_zero, AF.map_zero]
    apply le_antisymm <;> erw [Form.le_iff, e] <;> exact Bundle.integral_zero _ _
  | one => exact ha
  | plus _ _ ih ig => exact ih.plus ig ((a.col_c _).trans (a.col_c _).symm)

private theorem Across.degree (ha : b.Across hz a a') (K) (ck : ClearCut K) :
    a'.d K = s * a.d K := by
  rw [← b.hp.degree_eq (b.law.move ha.left hz) ha.right ha.form]
  exact b.law.move_d ha.left hz K K (b.law.fixed z ck)

private theorem Across.sat (ha : b.Across hz a a') (hc : b.Across hz c c')
    (e : a.c = c.c) {q} (h : a.Sat c q) : a'.Sat c' q := by
  obtain ⟨h1,h2,h3⟩ := h
  dsimp only [Port.Sat]
  rw [(ha.plus hc e).degree _ ⟨_,rfl⟩, ha.degree _ ⟨_,rfl⟩, ha.degree _ ⟨_,rfl⟩,
      hc.degree ⊤ ⟨⊤, AF.sub_top _⟩]
  have pos : 0 < (s : EReal) := EReal.coe_pos.mpr hz.pos
  refine ⟨by rw [h1], ?_, ?_⟩
  · rw [h2, EReal.left_distrib_of_nonneg_of_ne_top pos.le (EReal.coe_ne_top _)]
  · rw [Ne, EReal.mul_eq_bot]
    simp [h3,pos.not_gt]

private theorem across_word (u : Tree) (a a' : u.pos → Port D Y)
    (ha : ∀ i, b.Across hz (a i) (a' i)) :
    b.Across hz (wordPort u a) (wordPort u a') := by
  induction u with
  | leaf => exact ha _
  | pair _ _ ih ig => exact (ih _ _ (fun i => ha _)).tensor (ig _ _ (fun i => ha _))

variable {A : G} {y : S.M A} {i : Lens g A Y}

private theorem Owned.run (ht : b.Active t) (h : b.Owned t y i a)
    {ζ} (hz : Paced U ζ) {t'} (slide : t.Slide t' ζ) :
    b.Owned t' y i (a.run ζ) := by
  obtain ⟨d,q,pres,la⟩ := h.present
  apply Lot.own _ pres
  cases ζ with
  | none =>
    have eq : t'.a = t.a := funext slide
    refine ⟨la.ha, la.fee.trans ?_, ?_⟩
    · simp [Preset.fee,eq]
    · simpa only [printCol,roll,Port.run,eq] using la.sat
  | some z =>
    obtain ⟨s,k⟩ := hz
    have hw : b.Across k (roll t) (roll t') :=
      across_word _ _ _ fun j => slide j ▸ b.across k (rows_valid ht j)
    refine ⟨b.law.move la.ha k, Eq.trans ?_ hw.fee, ?_⟩
    · exact funext fun n => congrArg _ (congrFun la.fee n)
    · exact (hw.col d).sat (b.across _ la.ha)
        (((roll t).col_c d).trans la.fee.symm) la.sat

public theorem seat (r : Track l) (ht : b.Active t) (y : S.M A) (i : Lens g A Y) :
    ∃ a : Track.Seat D t.fee Y, ∀ (ζ) (_ : Paced U ζ) t',
      t.Slide t' ζ → ∃ x, r.Fit p (a.a.run ζ) x ∧ (b.display r).reads t' y i x := by
  obtain ⟨d,q,pres⟩ := b.ill.generate y
  obtain ⟨a,la⟩ := lot ht i q
  refine ⟨⟨a,la.ha,la.fee⟩,fun ζ hz t' slide => ?_⟩
  have h := (la.own pres).run ht hz slide
  obtain ⟨x,hx⟩ := (Track.venue (r := r) b.hp b.law).has _ h.ha
  exact ⟨x,hx,_,h,hx⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down.Show.Book
