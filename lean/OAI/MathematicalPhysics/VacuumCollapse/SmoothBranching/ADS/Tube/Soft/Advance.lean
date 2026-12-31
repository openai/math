module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft.Aligned
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Panel

/-!
# Advancing the soft parametrix

In the panel formulation (see `Ward.Reduction` and `Soft.Linear`)
we can solve up to a positive gain in the singular profile,
keeping an estimate on the smooth remainder too. This uses
a transverse primitive for the Maxwell row and the triangular
depth structure for all other unknowns. We also single out
the first response to an aligned source.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix FilterAll
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open Panel Rules

section Fields

lemma potLin : IsLinearMap ℝ pot := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable [Setup] [UIdx] [Load] {y z : Fld State} {f g : Fld Res} {d d' : Fld Error}

def box (p : State) (r : MaxA) : Error := (getFirst p, getNext p, r)

omit [Setup] [UIdx] [Load] in
private lemma blocks_sub {p q : State} {r s t : MaxA} (h : t = r-s) :
    box (p-q) t = box p r - box q s := h ▸ rfl

lemma lhs_sub (L : Sound) (hy : Quiet y) (hz : Quiet z) {x : V 4} (hx : x ∈ slab) :
    lhs (y-z) x = lhs y x - lhs z x := by
  have py : Fine (pot ∘ y) := hy.toFine.map (L := pot) potLin
  have pz : Fine (pot ∘ z) := hz.toFine.map (L := pot) potLin
  unfold lhs
  apply blocks_sub
  rw [show pot ∘ (y-z) = pot ∘ y - pot ∘ z from rfl]
  simp only [edge₁_eq, extD_sub _ py pz, Pi.sub_apply, ← checkCurl_eq (L.mem hx), map_sub]

variable [ReductionAPI]

omit [Load] [ReductionAPI] in
private lemma sub_first (hf : Fine f) (hg : Fine g) :
    raiseFirst (f-g) = raiseFirst f - raiseFirst g :=
  funext fun x => Prod.ext
    (congrFun (H₁.send_sub (hf.map linear.Res.E) (hg.map linear.Res.E)) x)
    (congrFun (H₂.send_sub (hf.map linear.Res.F) (hg.map linear.Res.F)) x)

lemma rhs_sub (hu : Fine refSol)
    (hf : Quiet f) (hg : Quiet g) (hy : Quiet y) (hz : Quiet z) :
    rhs (f-g) (y-z) = rhs f y - rhs g z := by
  have a := (ReductionAPI.wired.quiet 0 hu hf hy).toFine
  have b := (ReductionAPI.wired.quiet 0 hu hg hz).toFine
  have c := (ReductionAPI.wiredAux.quiet 0 hu hf hy).toFine
  have d := (ReductionAPI.wiredAux.quiet 0 hu hg hz).toFine
  unfold rhs
  rw [ReductionAPI.wired.sub hu hf hg hy hz,
      ReductionAPI.wiredAux.sub hu hf hg hy hz, ReductionAPI.wiredA.sub hu hf hg hy hz]
  funext x
  exact Prod.ext (congrFun (sub_first a b) x)
    (Prod.ext (Prod.ext
      (congrFun (H₃.send_sub (a.map linear.Res.G) (b.map linear.Res.G)) x)
      (congrFun (grout.send_sub c d) x)) rfl)

lemma Fault.pay (L : Sound) (hy : Fault y d) (hz : Fault z (d-d')) :
    Fault (y-z) d' where
  quiet := hy.quiet.sub hz.quiet
  gauge := by
    have py : Fine (pot ∘ y) := hy.quiet.toFine.map (L := pot) potLin
    have pz : Fine (pot ∘ z) := hz.quiet.toFine.map (L := pot) potLin
    intro x hx
    rw [show pot ∘ (y-z) = pot ∘ y - pot ∘ z from rfl, H₁.send_sub py pz, edge₀_eq,
      extD_sub _ (H₁.fine_send py) (H₁.fine_send pz), ← edge₀_eq,
      Pi.sub_apply, hy.gauge hx, hz.gauge hx, Pi.zero_apply, sub_zero]
  eqn := by
    intro x hx
    have h := rhs_sub L.refFine .zero .zero hy.quiet hz.quiet
    rw [sub_self] at h
    rw [lhs_sub L hy.quiet hz.quiet hx, hy.eqn hx, hz.eqn hx, h]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [add_sub_add_comm, sub_sub_cancel]

lemma fixed_fault (L : Sound) (hf : Quiet f) (hy : Quiet y) (h : Fixed 0 refSol f y) :
    Fault y (rhs f 0) := by
  refine ⟨hy,h.gauge,?_⟩
  have k := rhs_sub L.refFine hf hf hy .zero
  rw [sub_self, sub_zero] at k
  rw [k, sub_add_cancel]
  intro x hx
  have m := h.maxwell hx
  rw [coframe_ref] at m
  exact Prod.ext (Prod.ext (h.I hx) (h.U hx))
    (Prod.ext (Prod.ext (h.b hx) (h.aux hx)) m)

end Fields

/-! ## Correction formulas -/

def err (i : First) (j : Next) (m : MaxA) : Error := (i,j,m)

def pack (p : First × Next × Pot) : State :=
  (((p.1.1, p.1.2, p.2.1.1, p.2.2) : Split), p.2.1.2)

lemma packLin : IsLinearMap ℝ pack := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def extra (i : First) : State := pack (i,0,0)

lemma extraLin : IsLinearMap ℝ extra where
  map_add x y := by
    unfold extra
    rw [← packLin.map_add]
    simp only [Prod.mk_add_mk, add_zero]
  map_smul c x := by
    unfold extra
    rw [← packLin.map_smul]
    simp only [Prod.smul_mk,smul_zero]

lemma err_eqn (d k r : Error) (m : MaxA) :
    err (d.1+k.1) d.2.1 m =
      r + (d - err (r.1-k.1) r.2.1 (r.2.2 - (m - d.2.2))) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change _ + _ = r.1 + (d.1 - (r.1-k.1))
    abel
  · exact (add_sub_cancel _ _).symm
  · change m = r.2.2 + (d.2.2 - (r.2.2 - (m - d.2.2)))
    abel

section
variable [Setup] [UIdx] [Load] (d : Fld Error) (a : Fld Pot)

/-- First approximation: use the data in lower rows and a
transverse primitive (in correct gauge) in the Maxwell row. -/
def start : Fld State :=
  fun x => pack ((d x).1, (d x).2.1, gaugePot a x)

/-- Correction: add the first pair of rows of panel RHS. -/
def pay : Fld State :=
  fun x => pack ((d x).1 + (rhs 0 (start d a) x).1, (d x).2.1, gaugePot a x)

/-- Resulting error. -/
def owed : Fld Error :=
  let r := rhs 0 (pay d a)
  fun x => err
    ((r x).1 - (rhs 0 (start d a) x).1)
    (r x).2.1
    ((r x).2.2 - (zap a x - (d x).2.2))

lemma pay_diff : pay d a - start d a =
    fun x => extra (rhs 0 (start d a) x).1 := by
  funext x
  rw [Pi.sub_apply, pay, extra]
  rw [sub_eq_iff_eq_add, add_comm (pack _) (start d a x)]
  conv_rhs => lhs; rw [start]
  rw [← packLin.map_add]
  simp only [Prod.mk_add_mk, add_zero]

lemma pay_fault (L : Sound) (ha : Quiet a) (hz : Quiet (pay d a)) :
    Fault (pay d a) (d - owed d a) where
  quiet := hz
  gauge := by
    have h := extD_sub (E := LorAlg) FormCalc.alt₀ (f := 0) (g := 0) .zero .zero
    rw [sub_self, sub_self] at h
    rw [show pot ∘ pay d a = gaugePot a from rfl, gaugePot, twice₁ ha.edge₁, edge₀_eq, h]
    exact fun _ _ => rfl
  eqn := by
    intro x hx
    have h := cartan₂ L.toSpan ha.edge₁ hx
    rw [dd₁ ha.toFine, H₃.send_zero, Pi.zero_apply, add_zero] at h
    rw [lhs, show pot ∘ pay d a = gaugePot a from rfl, gaugePot, h, ← checkCurl_eq (L.mem hx)]
    exact err_eqn (d x) (rhs 0 (start d a) x) (rhs 0 (pay d a) x) (zap a x)

end

/-! ## Panel estimates -/

variable [Setup] [Ready] [Pick] {α v : ℝ} {e s : Bool} {y : HF State} {d : HF Error}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma gate_mist {j : ℕ} (ha : Short α) (B : ℝ × Prim × E → F)
    (cd : ContDiff ℝ ∞ B) (lin : ∀ p, IsLinearMap ℝ (fun x => B (0,p,x)))
    {u : HF E} (h : Mist α e s j v u) :
    Mist α e s j v (fun x => B (0, primer refSol x, u x)) := by
  let g : Prim → E →L[ℝ] F := fun p => (lin p).mk' _ |>.toContinuousLinearMap
  have cg : ContDiff ℝ ∞ g :=
    contDiff_clm_apply_iff.mpr (fun _ =>
      cd.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)))
  have p : Firm 19 (primer refSol) := (firm_ref.mono (by decide)).pair firm_ref.parts
  exact h.bi ha bi_app ((p.post cg).spot.rate qstep)

lemma panel_mist [KernelRodAPI]
    {j : ℕ} (ha : Short α) (hv : 1.98 ≤ v) (hj : j ≤ 1)
    {c : Action E} (h : Wired (@c))
    {f : HF Res} (hf : Mist α e s (j+1) v f) (hy : Mist α e s (j+1) v y) :
    Mist α e s (j+1) v (c 0 refSol f y) := by
  induction h with
  | input => exact hf.pair hy
  | pair _ _ a b => exact a.pair b
  | gate B cd _ lin _ a => exact gate_mist ha B cd lin a
  | wave W _ a => exact a.parts_send W ha hv hj
  | groutDiv _ a =>
    beta_reduce at *
    let W (i : Fin 4) := grout.pre (G := Tri HP) (ContinuousLinearMap.proj i)
    refine (Mist.sum (t := Finset.univ) fun i _ => a.pd_send (W i) ha hv hj i).congr ?_
    filter_upwards [a.quiet] with _ h
    simpa only [Wavelet.act_send] using (grout.act_edge₃ (.range reach) h).symm

end

/-- State profiles: depth one, with first pair also at depth zero. -/
structure Well (α : ℝ) (e s : Bool) (v : ℝ) (y : HF State) : Prop where
  all : Mist α e s 1 v y
  low : Mist α e s 0 v (getFirst ∘ y)

/-- Error profiles: depths 0,1,2 respectively. -/
structure Target (α : ℝ) (e s : Bool) (v : ℝ) (d : HF Error) : Prop where
  low : Mist α e s 0 v (fun x => (d x).1)
  next : Mist α e s 1 v (fun x => (d x).2.1)
  high : Mist α e s 2 v (fun x => (d x).2.2)

lemma Well.mono {w : ℝ} (h : Well α e s v y) (hl : w ≤ v) : Well α e s w y :=
  ⟨h.all.mono hl,h.low.mono hl⟩

omit [Ready] in
lemma Target.err {i : HF First} {j : HF Next} {m : HF MaxA}
    (hi : Mist α e s 0 v i) (hj : Mist α e s 1 v j) (hm : Mist α e s 2 v m) :
    Target α e s v (fun x => err (i x) (j x) (m x)) :=
  ⟨hi,hj,hm⟩

lemma Target.all (h : Target α e s v d) (ha : Short α) : Mist α e s 2 v d :=
  ((h.low.deeper ha).deeper ha).pair ((h.next.deeper ha).pair h.high)

section
variable [KernelRodAPI] (ha : Short α) (hv : 1.98 ≤ v) {f : HF Res}
include ha hv

lemma estimate_first
    (h : Mist α e s 1 v (Res.E ∘ f)) (k : Mist α e s 1 v (Res.F ∘ f)) :
    Mist α e s 0 v (raiseFirst f) :=
  (h.send H₁ ha hv (by decide)).pair (k.send H₂ ha hv (by decide))

variable [ReductionAPI]

lemma estimate_low (h : Mist α e s 1 v y) :
    Mist α e s 0 v (fun x => (rhs 0 y x).1) := by
  have p := panel_mist ha hv (j := 0) (by decide) ReductionAPI.wired .zero h
  exact estimate_first ha hv (p.map linear.Res.E) (p.map linear.Res.F)

lemma estimate_next (hf : Mist α e s 2 v f) (hy : Mist α e s 2 v y) :
    Mist α e s 1 v (fun x => (rhs f y x).2.1) := by
  have p := panel_mist ha hv (j := 1) le_rfl ReductionAPI.wired hf hy
  have q := panel_mist ha hv (j := 1) le_rfl ReductionAPI.wiredAux hf hy
  exact ((p.map linear.Res.G).send H₃ ha hv le_rfl).pair (q.send grout ha hv le_rfl)

lemma estimate_high (hf : Mist α e s 2 v f) (hy : Mist α e s 2 v y) :
    Mist α e s 2 v (fun x => (rhs f y x).2.2) :=
  panel_mist ha hv le_rfl ReductionAPI.wiredA hf hy

lemma Input.target (hf : Input α e s v f) : Target α e s v (rhs f 0) where
  low := by
    change Mist α e s 0 v (raiseFirst (drive 0 refSol f 0))
    simp only [drive_src]
    exact estimate_first ha hv hf.first hf.second
  next := estimate_next ha hv hf.whole .zero
  high := estimate_high ha hv hf.whole .zero

end

section
open scoped RealArith

variable [KernelRodAPI] (ha : Short α) (hv : 1.98 ≤ v)
variable (hd : Target α e s v d) {a : HF Pot} (hp : Puff α e s 1 v a)
include ha hv hp

lemma gauge_estimate : Mist α e s 1 v (gaugePot a) :=
  (Mist.ofPuff (hp.parts.map linear.d₁)).send H₂ ha hv le_rfl

include hd

lemma start_all : Mist α e s 1 v (start d a) :=
  ((hd.low.deeper ha).pair (hd.next.pair (gauge_estimate ha hv hp))).map packLin

variable [ReductionAPI]

lemma pay_well : Well α e s v (pay d a) := by
  have hl := hd.low.add (estimate_low ha hv (start_all ha hv hd hp))
  exact ⟨((hl.deeper ha).pair (hd.next.pair (gauge_estimate ha hv hp))).map packLin,hl⟩

lemma owed_target (h : Mist α e s 2 (v+(α-q)) (fun x => zap a x - (d x).2.2)) :
    Target α e s (v+(α-q)) (owed d a) := by
  have hv' : 1.98 ≤ v+(α-q) := by rarith [hv, ha.lo]
  have hl : v+(α-q) ≤ v+α := by unfold q; linarith only
  have s := start_all ha hv hd hp
  have p := (pay_well ha hv hd hp).all
  have u := (p.raise ha).mono hl
  unfold owed
  refine Target.err ?_ (estimate_next ha hv' .zero u) ((estimate_high ha hv' .zero u).sub h)
  have i := (((estimate_low ha hv s).map extraLin).raise ha).mono hl
  refine (estimate_low ha hv' i).congr ?_
  filter_upwards [sound,p.quiet,s.quiet] with _ L p s
  have k := rhs_sub L.refFine .zero .zero p s
  rw [sub_self, pay_diff] at k
  rw [k]
  rfl

lemma paid :
    Ev (Fault (pay d a) (d - owed d a)) :=
  filter_all _ => pay_fault _ _ ¡sound ¡hp.quiet ¡(pay_well ha hv hd hp).all.quiet

end

variable [KernelRodAPI] [ReductionAPI] [Plates]

/-- Solve up to positive gain (α-q) on the singular part. -/
lemma advance (ha : Short α) (hv : 2 ≤ v) (hd : Target α e s v d) :
    ∃ (z : HF State) (d' : HF Error), Well α e s v z ∧
      Target α e s (v+(α-q)) d' ∧ Ev (Fault z (d-d')) := by
  obtain ⟨_,hp,h⟩ := lift ha hv hd.high
  have k : 1.98 ≤ v := by linarith only [hv]
  exact ⟨_,_,pay_well ha k hd hp, owed_target ha k hd hp h, paid ha k hd hp⟩

omit [Ready] [ReductionAPI] [KernelRodAPI] [Plates] in
lemma Head.null {f : HF Res} (hf : Head α s f) : Ev (∀ x, (rhs f 0 x).1 = 0) := by
  filter_upwards [hf.slots] with _ h x
  change raiseFirst (drive 0 refSol f 0) x = 0
  rw [drive_src, raiseFirst, show Res.E ∘ f = 0 from funext fun x => (h x).1,
    show Res.F ∘ f = 0 from funext fun x => (h x).2, H₁.send_zero, H₂.send_zero]
  rfl

variable [SymAPI]

omit [Plates] in
lemma pay_flash (ha : Short α) (hd : Target α e s 2 d) {a : HF Pot}
    (hp : Puff α e s 1 2 a)
    (h0 : Ev (∀ x, (d x).1 = 0))
    (h : Mist α e s 1 (2+(α-q)) (fun x => onOne hit (Lines.inside s x) (gaugePot a x))) :
    Mist α e s 0 (2+(α-q))
      (fun x => onOne flash (Lines.inside s x) (pay d a x).V.U) := by
  have k : (1.98:ℝ) ≤ 2 := by norm_num
  have p := panel_mist ha k (j := 0) (by decide) ReductionAPI.wired .zero
    (start_all ha k hd hp)
  refine (frame_gain ha (y := start d a) ?_ h (p.map linear.Res.F)).congr ?_
  · filter_upwards [h0] with _ h x
    rw [start,h x]
    exact ⟨rfl,rfl⟩
  · filter_upwards [h0] with _ h
    funext x
    rw [pay,h x,zero_add]
    rfl

/-- For aligned current, the first step can also arrange a speed
gain (here we give the relevant frame contraction). -/
lemma Head.advance [Sym.API] (ha : Short α) {f : HF Res} (hf : Head α s f) :
    ∃ (z : HF State) (d : HF Error), Target α false s (2+(α-q)) d ∧
      Ev (Fault z (rhs f 0 - d)) ∧
      Mist α false s 0 (2+(α-q)) (fun x => onOne flash (Lines.inside s x) (z x).V.U) := by
  have k : (1.98:ℝ) ≤ 2 := by norm_num
  have hd := hf.input.target ha k
  obtain ⟨_,hp,hm,h⟩ := aligned_error ha hf.whole
    (filter_all _ => fun x => ((¡hf.slots) x).2) hf.aligned hd.high.quiet
  exact ⟨_,_, owed_target ha k hd hp hm, paid ha k hd hp, pay_flash ha hd hp hf.null h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft
