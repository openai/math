module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Token
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.KitDefault
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane.Absorb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Endpoint

/-!
Starting supplies: either live and bounded at default weights, or the
oscillator coordinate at either endpoint (absorbing its token into that
endpoint before using the default estimate).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}
variable [Finite L] {c : LocalScene p N} {K : Kit c.s p N L}
  {T : Stamp c.s p N L}

variable [Process] [Helpers] [Nontrivial N]
  {P : Probe c.D.data L} {Z : Signal p L} {t d : ℝ}

private theorem paid_step (h : K.Good) (q : ℚ≥0) (hz : K.Open Z)
    (D : Pane) (hs : D.bank ⊆ K.osc.dom) (ha : D.At K.osc t)
    (here : ∀ l, Uses (K.osc.chart t l (Z l)) (K.osc.active t ∪ D.bank))
    (ctl : ∀ l l', K.RelV t l l' → K.osc.chart t l (Z l) = K.osc.chart t l' (Z l'))
    {w} (hw : D.Budget K.osc noPenalty w)
    (gauss : ∀ l, Gauss w (K.osc.chart t l (Z l)) d) :
    Paid c P K (Offer.step c.frame (0,t) Z d q).token := by
  let G := cell t (q * d) (power c.frame q Z)
  have tru (l i y x) :
      chartVal K.osc G l true i y x = K.osc.chart t l (Z l) ^ c.frame.len q i :=
    map_pow _ _ _
  have fls (l i y x) : chartVal K.osc G l false i y x = 1 :=
    map_one (K.osc.chart t l)
  have u : UsesSet K.osc G (K.osc.active t ∪ D.bank) := by
    refine Eventually.of_forall ?_
    rintro i l (_|_) y x
    · rw [fls]; exact uses_one
    · rw [tru]; exact (here l).pow _
  have b : Controlled K.osc G (K.RelV t) := by
    refine Eventually.of_forall ?_
    rintro i l l' hr (_|_) y x
    · rw [fls,fls]
    · rw [tru,tru,ctl l l' hr]
  have f : FitsChart K.osc G c.frame w 0 := by
    intro ε he
    filter_upwards [c.frame.cast_len q] with i hi l
    rintro (_|_) y x
    · rw [fls]
      refine gauss_one.mono (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr ?_) (by positivity))
      simpa [Gate.total,G,cell] using he.le
    · rw [tru]
      apply ((gauss l).pow _).mono
      rw [hi,mul_right_comm (q : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Gate.total,G,cell] using he.le) (by positivity)
  have hp := hz.power c.frame q
  refine paid_cell (b := q * d) h hp (fun T ht ↦ mul_le_mul_right (iSup_le fun caps ↦ ?_) _)
  obtain ⟨_,H,e,hf,le⟩ := Pane.absorb (G := G) noPenalty caps c.readerLaw h.toValid ht hs ha
    (fun i ↦ Empty.elim i) (fun i ↦ Empty.elim i) rfl u
    (tame_cell _ _ (fun l ↦ (hp l).tame)) hw f b
  have fit : Fit K.osc H c.frame (K.RelV H.time) 0 := by rw [e]; exact hf
  refine le.trans ?_
  simpa only [EReal.coe_zero,Probe.shift_zero] using kit_default h ht fit

public theorem supply_base (h : K.Good) (live : K.Live t Z)
    (gauss : ∀ l, Gauss K.osc.base (Z l) d) :
    Supply c P K (0,t) Z d := by
  refine .of_step fun q ↦ .of_paid h ?_
  intro M _ g H hg hs
  have hz := (live.pull g).extend hs (h.pull g) hg
  let D : Pane := ⟨true,∅,0⟩
  have he : D.bank ⊆ H.osc.dom := Finset.empty_subset _
  refine paid_step (d := d) hg q hz.isOpen D he
    (fun _ hn ↦ (Finset.notMem_empty _ hn).elim)
    (fun l ↦ Uses.mono (hz.here l) Set.subset_union_left)
    (fun _ _ ↦ hz.control) (.base D _ _ hg.toValid he) ?_
  exact fun l ↦ hg.toValid.gauss_chart_iff.mpr
    (hs.osc.gauss (live.dom h.toValid (g l)) (gauss (g l)))

variable {o : Var}

private theorem endpoint (h : K.Good) (ho : o ∈ K.osc.dom)
    (low : Bool) (ht : (K.osc.port o).time low = t)
    (hd : (if (K.osc.port o).rowFirst = low then (K.osc.port o).bRow
      else (K.osc.port o).bPower) = d)
    (hz : K.Open Z) (eq : K.osc.coord t false o = Z) :
    Supply c P K (0,t) Z d := by
  refine .of_step fun q ↦ .of_paid h ?_
  intro M _ g H hg hs
  have cZ : H.osc.coord t false o = Z ∘ g := by
    rw [hs.osc.coord ho, ← eq]
    rfl
  have cv (l) : H.osc.chart t l ((Z ∘ g) l) = MvPolynomial.X o := by
    rw [← cZ, hg.toValid.lower.chart_coord]
  simp only [Function.comp_apply] at cv
  let D : Pane := ⟨low,{o},0⟩
  have mo {x} : x ∈ D.bank ↔ x = o := Finset.mem_singleton
  let w x := if x = o then d else H.osc.base x
  have pp : H.osc.port o = K.osc.port o := hs.osc.port o ho
  have hw : D.Budget H.osc noPenalty w := by
    constructor
    · intro x hx
      exact ite_eq_right (mt mo.mpr hx)
    · intro x hx
      obtain rfl := mo.mp hx
      rw [pp]
      intro e
      exact le_of_eq (by simp only [w,ite_eq_left,← hd, ite_eq_left (show _ = low from e)])
    · intro x hx
      obtain rfl := mo.mp hx
      rw [pp]
      intro e
      exact ⟨le_of_eq (by simp only [w,ite_eq_left,← hd,ite_eq_right (show _ ≠ low from e)]),
        fun h ↦ (h rfl).elim⟩
  refine paid_step (d := d) hg q ((hz.pull g).extend hs (h.pull g) hg)
    D (Finset.singleton_subset_iff.mpr (hs.osc.dom ho)) ?_ ?_ ?_ hw ?_
  · intro x hx
    rw [mo.mp hx, pp]
    exact ht
  · intro l
    rw [cv,uses_X]
    exact .inr (mo.mpr rfl)
  · exact fun _ _ _ ↦ by rw [cv,cv]
  · intro l
    rw [cv]
    simpa [w] using (gauss_X (b := w) (p := p) o)

omit [Process] [Helpers] in
public theorem row_time (r : Port) : r.time r.rowFirst = r.row := by
  rw [Port.time, Port.lo_eq, Port.hi_eq]
  cases r.rowFirst <;> rfl

omit [Process] [Helpers] in
public theorem power_time (r : Port) : r.time (!r.rowFirst) = r.power := by
  rw [Port.time, Port.lo_eq, Port.hi_eq]
  cases r.rowFirst <;> rfl

public theorem supply_row (h : K.Good) (ho : o ∈ K.osc.dom) :
    Supply c P K (0,(K.osc.port o).row) (K.osc.row o) (K.osc.port o).bRow := by
  refine endpoint h ho _ (row_time _) (ite_eq_left rfl)
    (Kit.Live.isOpen (h.toGood.live_cut ho).1) ?_
  funext l
  simp [Osc.coord,(h.good o ho).shifted_row]

public theorem supply_power (h : K.Good) (ho : o ∈ K.osc.dom) :
    Supply c P K (0,(K.osc.port o).power) (K.osc.power o) (K.osc.port o).bPower := by
  refine endpoint h ho _ (power_time _) (ite_eq_right (by simp))
    (Kit.Live.isOpen (h.toGood.live_cut ho).2) ?_
  funext l
  simp [Osc.coord,(h.good o ho).shifted_power]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
