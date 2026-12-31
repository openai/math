module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Cauchy.ShortZone

/-!
# Integrating in short zones

See `Zone` for the pitch widths and boosted acceleration bound.

Here we use these to solve, with given tangential source and given
affine initial field. The iterate variable is the acceleration. The
response operator integrates on normal lines, then cuts off in pitch.
Thus we solve wherever the cutoff is one locally. In retarded uses
we'll also exploit support, solving where the cutoff is one-smooth or
where everything has yet to start.

* `solve` is the output field.
* `prevail` is the final acceleration, `iterate` the iterates.
* `Launch`: zone and cutoff hypotheses. The differentiated cutoff
  costs an extra `e` per normal derivative, less than half the gain.
* `Launch.contract`, `Launch.fixed`: contraction in the
  acceleration with boosted matrix weights; exact fixed point.
* Estimates, family liftability and covariance under conjugation
  and reversal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Cauchy.Dial
open Filter ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]
variable (D : Dial) (u : K → K)

structure Snug (l : Label) (f : MF) : Prop where
  reg : Reg f
  flo : Flo l f
  sym : SymF f
  wide (t) : D.Wide t f

/-- Source, compact in pitch. -/
structure Pack (l : Label) (f : MF) : Prop extends D.Snug l f where
  support : Function.support f ⊆ D.zone

/-- Also normal. -/
structure Load (l : Label) (f : MF) : Prop extends D.Pack l f where
  normal : NormalF f

/-- Affine base data. -/
structure Seed (l : Label) (f : MF) : Prop extends D.Snug l f where
  normal : NormalF f
  dd : Dx (Dx f) = 0

abbrev χ (X : K4) := u (D.pitch X)

def crop : MF →ₗ[KC] MF where
  toFun f := fun X => D.χ u X • f X
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' c _ := funext fun X => smul_comm (D.χ u X) c _

def response (g q : MF) : MF :=
  D.crop u (g + D.double q)

def step (G : Rest) (f g q : MF) : MF :=
  accelerate G f (D.response u g q)

def iterate (G : Rest) (f g : MF) (n : ℕ) : MF :=
  (D.step u G f g)^[n] 0

theorem iter_zero (G f g) : D.iterate u G f g 0 = 0 := rfl

theorem iter_succ (G f g n) :
    D.iterate u G f g (n+1) = D.step u G f g (D.iterate u G f g n) :=
  Function.iterate_succ_apply' ..

def prevail (G : Rest) (f g : MF) : MF :=
  Classical.epsilon (Convs (D.iterate u G f g))

def solve (G : Rest) (f g : MF) : MF :=
  D.response u g (D.prevail u G f g)

structure Launch (e : ℝ) (G : Rest) (l : Label) : Prop extends D.Chamber G l where
  e0 : 0 ≤ e
  margin : 2*e < D.g
  z : D.len+e ≤ D.z
  price_u : Price 0 u
  width : UniformZ (D.len+e) u
  support : Function.support u ⊆ D.span
  stable {t} : t ∈ D.span → disc D.z t ⊆ D.span
  run {t} : t ∈ D.span → RunsTube G D.σ D.w D.w t D.z

theorem crop_apply (f X) : D.crop u f X = D.χ u X • f X := rfl

theorem response_zero : D.response u 0 0 = 0 := by
  rw [response, map_zero, add_zero, map_zero]

theorem response_add (g g' q q') :
    D.response u (g+g') (q+q') = D.response u g q + D.response u g' q' := by
  unfold response
  rw [map_add D.double, add_add_add_comm, map_add]

theorem response_sub (g g' q q') :
    D.response u (g-g') (q-q') = D.response u g q - D.response u g' q' := by
  unfold response
  rw [map_sub, sub_add_sub_comm, map_sub]

abbrev bill := max D.w D.z + D.k

variable {D u} {l : Label} {G : Rest}
theorem crop_bar (D : Dial) (u f) : D.crop u (bar f) = bar (D.crop u f) :=
  funext fun _ => (map_smul barMat _ _).symm

theorem Valid.crop_rev (v : D.Valid) (u f) : D.crop u (revF f) = revF (D.crop u f) := by
  funext X
  have e : D.χ u (rev X) = D.χ u X := congrArg u (v.grid.slope_rev X)
  rw [crop_apply, revF_eq, revF_eq, crop_apply,e,map_smul]

variable {f g h q : MF} {p e : ℝ}

theorem Snug.zero : D.Snug l 0 :=
  ⟨.zero, .zero, .zero, fun _ => Tube.zero⟩

theorem Snug.add (hf : D.Snug l f) (hg : D.Snug l g) : D.Snug l (f+g) :=
  ⟨hf.reg.add hg.reg, hf.flo.add hg.flo, hf.sym.add hg.sym,
    fun t => (hf.wide t).add (hg.wide t)⟩

theorem Snug.sub (hf : D.Snug l f) (hg : D.Snug l g) : D.Snug l (f-g) :=
  ⟨hf.reg.sub hg.reg, hf.flo.sub hg.flo, hf.sym.sub hg.sym,
    fun t => (hf.wide t).sub (hg.wide t)⟩

namespace Pack

theorem zero : D.Pack l 0 := ⟨.zero, by simp⟩

theorem off (hf : D.Pack l f) {X} (hx : X ∉ D.zone) : f X = 0 :=
  not_ne_iff.mp (fun h => hx (hf.support h))

theorem sub (hf : D.Pack l f) (hg : D.Pack l g) : D.Pack l (f-g) :=
  ⟨hf.toSnug.sub hg.toSnug, fun X hx => by
    by_contra h
    exact hx (by rw [Pi.sub_apply, hf.off h, hg.off h, sub_self])⟩

theorem profile (hf : D.Pack l f) (v : D.Valid) : Profile l f :=
  ⟨hf.reg, ⟨_, fun _ hx => v.size_x (hf.support hx)⟩, hf.flo⟩

theorem price (hf : D.Pack l f) (v : D.Valid) (b : D.Bounds p f) : Price (p-2*D.k) f := by
  intro X
  by_cases hx : X ∈ D.zone
  · exact b.price v hx
  · rw [hf.off hx]
    exact .zero

theorem uniform (hf : D.Pack l f) (v : D.Valid) : UniformZ D.bill f := by
  have le : max D.w D.z ≤ D.bill := le_add_of_nonneg_right v.k
  have w := (max_le_iff.mp le).1
  refine uniform_of_tubes v.grid hf.reg.lifts w w (max_le_iff.mp le).2
    fun X hx => ⟨(v.size_x (hf.support hx)).mono ?_, hf.wide _⟩
  unfold bill
  linarith only [le_max_right D.w D.z, v.g]

end Pack

theorem Seed.zero : D.Seed l 0 := ⟨.zero, .zero, by simp only [Dx,D_zero]⟩

theorem Load.zero : D.Load l 0 := ⟨.zero, .zero⟩

theorem Load.member (hf : D.Load l f) : D.Member l f :=
  ⟨hf.reg, hf.flo, hf.normal, fun _ => hf.wide _⟩

theorem Load.sub (hf : D.Load l f) (hg : D.Load l g) : D.Load l (f-g) :=
  ⟨hf.toPack.sub hg.toPack, hf.normal.sub hg.normal⟩

theorem Load.limit [ArcTheory] (v : D.Valid) {f : ℕ → MF} (hf : ∀ n, D.Load l (f n))
    (h : Convs f g) : D.Load l g := by
  have s : Function.support g ⊆ D.zone := by
    intro X hx
    by_contra hz
    exact hx ((h.limZ.apply X).uniq ((LimZ.const _).congr (Eventually.of_forall
      fun n => ((hf n).off hz).symm)))
  have w (t) : D.Wide t g :=
    Tube.limit (fun n => (hf n).wide t) fun X _ => h.limZ.apply X
  have r : Reg g := reg_of_tubes v.grid (LiftsOn.limit fun p =>
    let ⟨n,b⟩ := (h p).exists
    ⟨_,(hf n).reg.lifts,fun X _ => b.apply X⟩)
    ⟨_,fun _ hx => v.size_x (s hx)⟩ w
  have y : SymF g := SymF.iff.mpr fun X i j =>
    (((h.limZ.apply X).apply _).apply _).uniq
      ((((h.limZ.apply X).apply _).apply _).congr
        (Eventually.of_forall fun n => ((hf n).sym.apply X i j).symm))
  refine ⟨⟨⟨r, ?_, y, w⟩, s⟩, ⟨y, fun X j => ?_⟩⟩
  · intro X y u k hk
    exact (h.limZ.apply _).uniq (((h.limZ.apply _).const_smul _).congr
      (Eventually.of_forall fun n => ((hf n).flo X y u k hk).symm))
  · exact (((h.limZ.apply X).apply _).apply _).uniq
      ((LimZ.const _).congr (Eventually.of_forall fun n => ((hf n).normal.row X j).symm))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Grid.eventually_pitch
    {σ : K → K} {w} (g : Grid σ w) (X) (z) :
    ∀ᶠ Y in nhdsZ X, slope σ Y ∈ disc z (slope σ X) := by
  have e : ∀ᶠ Y in nhdsZ X, Y ∈ shadowBox σ w w (slope σ X) z X :=
    mem_nhdsZ.mpr ((g.wide _).near (mem_shadowBox mem_disc_self))
  exact e.mono fun _ hy => hy.2.2.1

namespace Launch
variable (b : D.Launch u e G l)
include b

theorem gain_pos : 0 < D.g - 2*e := sub_pos.mpr b.margin

theorem price_χ : Price 0 (D.χ u) := fun _ => b.price_u _

theorem still_χ : Still (D.χ u) := by
  intro X y u k hk
  unfold χ pitch slope
  rw [show (X + shift4 y u k) 2 = X 2 from add_zero _,
    show D.σ ((X + shift4 y u k) 3) = _ from b.valid.grid.periodic _ _ hk]

variable [ArcTheory]

theorem tube_χ (t) : Tube D.σ D.w D.w t (D.len+e) (D.χ u) :=
  Tube.pitch b.valid.grid (b.width.hol t)

theorem reg_χ : Reg (D.χ u) :=
  reg_of_tubes b.valid.grid
    (((LiftsOn.id.apply 2).div ((LiftsOn.id.apply 3).post b.valid.grid.uniform.lifts)
      (fun _ _ => b.valid.grid.ne _)).post b.width.lifts)
    ⟨_, fun _ hx => b.valid.size_x (b.support hx)⟩ b.tube_χ

theorem crop_pack (hf : D.Snug l f) : D.Pack l (D.crop u f) := by
  refine ⟨⟨b.reg_χ.smul hf.reg, ?_, hf.sym.smul _, fun t =>
    ((b.tube_χ t).mono le_rfl le_rfl b.z).smul (hf.wide t)⟩, ?_⟩
  · intro X y w k hk
    rw [crop_apply,crop_apply,b.still_χ _ _ _ _ hk, hf.flo _ _ _ _ hk, smul_comm]
  · exact fun X hx => b.support (fun e => hx (by
      rw [crop_apply, show D.χ u X = 0 from e, zero_smul]))

theorem response_load [IntegrationTheory] (hg : D.Seed l g) (hq : D.Load l q) :
    D.Load l (D.response u g q) := by
  have n := D.normal_double hq.normal
  have s : D.Snug l (D.double q) := ⟨b.valid.reg_double hq.reg, b.valid.flo_double hq.flo,
    n.sym, b.valid.wide_double hq.reg.lifts hq.wide⟩
  exact ⟨b.crop_pack (hg.toSnug.add s), (hg.normal.add n).smul (D.χ u)⟩

omit [ArcTheory] in
theorem off_zone {t} (ht : t ∉ D.span) {X} (hx : D.pitch X ∈ disc D.z t) : X ∉ D.zone :=
  fun e => ht (b.stable e (mem_disc.mp hx).sub_symm)

section
variable [Surface] [ProfileTheory] [TransferTheory] [FilterTheory]

theorem accel_load (hf : D.Pack l f) (hh : D.Load l h) :
    D.Load l (accelerate G f h) := by
  have n := b.good.normal_accel hf.sym hh.normal hh.reg
  have off X (hx : X ∉ D.zone) : accelerate G f h X = 0 := by
    have e : h =ᶠ[nhdsZ X] 0 :=
      (b.valid.grid.eventually_pitch X D.z).mono fun _ hy => hh.off (b.off_zone hx hy)
    exact (accel_congr G (g := 0) (hf.off hx) e).trans (congrFun b.good.accel_zero _)
  refine ⟨⟨⟨reg_accelerate b.good.valid hf.reg hh.reg,
    flo_accelerate b.good.valid hf.flo hh.flo hh.reg, n.sym, fun t => ?_⟩,
    fun X hx => Classical.byContradiction fun hz => hx (off X hz)⟩, n⟩
  by_cases ht : t ∈ D.span
  · exact tube_accelerate (b.run ht) b.good.valid (hf.wide t) (hh.wide t) hh.reg
  · exact Tube.zero.congr fun X hx => (off X (b.off_zone ht hx)).symm

variable [IntegrationTheory]

theorem step_load (hf : D.Pack l f) (hg : D.Seed l g) (hq : D.Load l q) :
    D.Load l (D.step u G f g q) :=
  b.accel_load hf (b.response_load hg hq)

theorem iter_load (hf : D.Pack l f) (hg : D.Seed l g) (n) :
    D.Load l (D.iterate u G f g n) := by
  induction n with
  | zero => rw [iter_zero]; exact .zero
  | succ n ih => rw [iter_succ]; exact b.step_load hf hg ih

end

end Launch

/-! ## Contraction -/

theorem Init.zero : D.Init p 0 := by
  intro X _
  rw [Dx,D_zero]
  exact ⟨Price.zero, Price.zero⟩

theorem Jet.zero : D.Jet p 0 := by
  refine ⟨.zero, ?_, ?_⟩ <;> simp only [Dx, D_zero] <;> exact .zero

theorem Jet.mono (j : D.Jet p h) {p'} (le : p' ≤ p) : D.Jet p' h :=
  ⟨j.val.mono (by linarith only [le]), j.dx.mono (by linarith only [le]), j.dd.mono le⟩

theorem dx_mul [ArcTheory] {w : K4 → K} (rw' : Reg w) (rf : Reg f) :
    Dx (fun X => w X • f X) =
      (fun X => Cal.D 2 w X • f X) + (fun X => w X • Dx f X) :=
  funext fun X => (rw'.holAt X).difZ_smul (rf.holAt X) _

variable [ArcTheory] [TransferTheory] [FilterTheory]

theorem Jet.add (j : D.Jet p f) (k : D.Jet p h) (rf : Reg f) (rh : Reg h) :
    D.Jet p (f+h) where
  val := j.val.add k.val
  dx := by rw [Dx, D_add rf rh]; exact j.dx.add k.dx
  dd := by rw [Dx,Dx,D_add rf rh,D_add (rf.D _) (rh.D _)]; exact j.dd.add k.dd

namespace Launch
variable (b : D.Launch u e G l)
include b

theorem jet_crop (rf : Reg f) (j : D.Jet p f) : D.Jet (p-2*e) (D.crop u f) := by
  have v := b.price_χ
  have dχ : Price (0-(D.len+e)) (Cal.D 2 (D.χ u)) :=
    fun _ => (b.tube_χ _).price_radial b.valid.grid mem_disc_self (fun _ _ => v.apply _)
  have ddχ : Price (0-(D.len+e)-(D.len+e)) (Cal.D 2 (Cal.D 2 (D.χ u))) :=
    fun _ => ((b.tube_χ _).D b.valid.grid 2).price_radial b.valid.grid mem_disc_self
      (fun _ _ => dχ.apply _)
  have r := b.reg_χ
  have e0 := b.e0
  change D.Jet _ (fun X => D.χ u X • f X)
  refine ⟨(j.val.smul v).mono (by linarith only [e0]), ?_, ?_⟩
  · rw [dx_mul r rf]
    exact ((j.val.smul dχ).mono (by linarith only [e0])).add
      ((j.dx.smul v).mono (by linarith only [e0]))
  · rw [dx_mul r rf, show ∀ f g : MF, Reg f → Reg g → Dx (f+g) = Dx f + Dx g from
      fun _ _ rf rg => D_add rf rg _, dx_mul (r.D _) rf, dx_mul r (rf.D _)]
    · have mix := (j.dx.smul dχ).mono (show p-2*e ≤ _ by linarith only [e0])
      exact (((j.val.smul ddχ).mono (by linarith only)).add mix).add
        (mix.add ((j.dd.smul v).mono (by linarith only [e0])))
    · exact (r.D 2).smul rf
    · exact r.smul (rf.D 2)

variable [IntegrationTheory] [GenericTheory]

omit [TransferTheory] [FilterTheory] in
theorem price_response (hg : D.Seed l g) (hq : D.Load l q)
    (jg : D.Jet p g) (bq : D.Bounds p q) :
    Price (p + 2*D.len - 2*D.k) (D.response u g q) := by
  apply (b.response_load hg hq).price b.valid
  exact ((jg.val.add (b.valid.jet_double hq.reg.lifts bq).val).smul b.price_χ).mono
    (zero_add _).ge

variable [Surface] [ProfileTheory] [ElemTheory]

theorem bound_step (hf : D.Pack l f) (hg : D.Seed l g) (hq : D.Load l q)
    (pf : Price (p+(D.g - 2*e)+2*D.k) f) (jg : D.Jet p g) (bq : D.Bounds p q) :
    D.Bounds (p+(D.g - 2*e)) (D.step u G f g q) := by
  have r := b.valid.reg_double hq.reg
  have j := b.jet_crop (hg.reg.add r) (jg.add (b.valid.jet_double hq.reg.lifts bq) hg.reg r)
  rw [show p+(D.g - 2*e) = p-2*e+D.g by abel] at pf ⊢
  exact b.toChamber.bound_accel (b.response_load hg hq).member hf.sym
    (fun X _ => price_flat (pf.apply X)) j

theorem contract (hg : D.Seed l g) (f)
    {r} (hq : D.Load l q) (hr : D.Load l r) (bd : D.Bounds p (q-r)) :
    D.Bounds (p+(D.g - 2*e)) (D.step u G f g q - D.step u G f g r) := by
  rw [step, step, ← b.good.accel_sub _ _ (b.response_load hg hq).reg (b.response_load hg hr).reg,
    ← D.response_sub, sub_self, sub_self]
  exact b.bound_step .zero .zero (hq.sub hr) Price.zero .zero bd

end Launch

/-! ## Fixed point -/

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem prevail_eq (D : Dial) (u G f g) (h : Convs (D.iterate u G f g) q) :
    D.prevail u G f g = q :=
  (Classical.epsilon_spec (p := Convs (D.iterate u G f g)) ⟨_,h⟩).uniq h

section
variable [IntegrationTheory] [GenericTheory] [Surface] [ProfileTheory] [ElemTheory]

namespace Launch

variable (b : D.Launch u e G l) (hf : D.Pack l f) (hg : D.Seed l g)
include b hf hg

theorem tail (b₀ : D.Bounds p (D.step u G f g 0)) (n m : ℕ) (le : n ≤ m) :
    Price (p+n*(D.g-2*e)-2*D.k) (D.iterate u G f g m - D.iterate u G f g n) := by
  have inc (i : ℕ) : D.Bounds (p+i*(D.g-2*e))
      (D.iterate u G f g (i+1) - D.iterate u G f g i) := by
    induction i with
    | zero => simpa only [iter_succ,iter_zero,sub_zero,Nat.cast_zero,zero_mul,add_zero]
    | succ i ih =>
      rw [iter_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      have h := b.contract hg f (b.iter_load hf hg (i+1)) (b.iter_load hf hg i) ih
      rwa [← D.iter_succ u G f g i] at h
  induction m, le using Nat.le_induction with
  | base => rw [sub_self]; exact .zero
  | succ m le ih =>
    exact ((((b.iter_load hf hg _).sub (b.iter_load hf hg _)).price b.valid
      (inc m)).mono (by
        linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) b.gain_pos.le])).sub_trans ih

theorem convs : Convs (D.iterate u G f g) (D.prevail u G f g) := by
  apply Classical.epsilon_spec (p := Convs (D.iterate u G f g))
  apply PriceCauchy.complete
  intro p
  have m := b.step_load hf hg .zero
  obtain ⟨c,bc⟩ := Bounds.some b.valid m.reg.lifts m.flo
  obtain ⟨n,hn⟩ := exists_nat_gt ((p-c+2*D.k)/(D.g-2*e))
  have le : p ≤ c+n*(D.g-2*e)-2*D.k := by
    linarith only [(div_lt_iff₀ b.gain_pos).mp hn]
  exact ⟨n, fun _ hi _ hj => ((b.tail hf hg bc n _ hi).sub_trans
    (b.tail hf hg bc n _ hj).sub_symm).mono le⟩

theorem prevail_load : D.Load l (D.prevail u G f g) :=
  Load.limit b.valid (b.iter_load hf hg) (b.convs hf hg)

theorem fixed : D.prevail u G f g = D.step u G f g (D.prevail u G f g) := by
  apply eq_of_price
  intro p
  obtain ⟨n,hn⟩ := eventually_atTop.mp (b.convs hf hg (p+4*D.k))
  refine ((hn (n+1) (Nat.le_succ n)).mono (by linarith only [b.valid.k])).sub_symm.sub_trans ?_
  rw [iter_succ]
  have q := b.iter_load hf hg n
  have r := b.prevail_load hf hg
  exact (((b.step_load hf hg q).sub (b.step_load hf hg r)).price b.valid
    (b.contract hg f q r (Bounds.of_price b.valid
      (fun X _ => (hn n le_rfl).apply X)))).mono (by linarith only [b.gain_pos])

theorem solve_load : D.Load l (D.solve u G f g) :=
  b.response_load hg (b.prevail_load hf hg)

variable {X : K4}

/-- On a local plateau we have exact agreement of the Cauchy data
(if on the initial slice) and solve the tangential equation. -/
theorem plateau (hx : ∀ᶠ Y in nhdsZ X, D.χ u Y = 1) :
    keepOff 2 (G.L (D.solve u G f g)) X = keepOff 2 f X ∧
    (D.pitch X = D.r →
      D.solve u G f g X = g X ∧ Dx (D.solve u G f g) X = Dx g X) := by
  let k := D.solve u G f g
  let a := D.prevail u G f g
  let t := D.double a
  have loc : k =ᶠ[nhdsZ X] (g+t) :=
    hx.mono fun Y hy => by
      change D.χ u Y • (g+t) Y = _
      rw [hy,one_smul]
  have ra := (b.prevail_load hf hg).reg
  have rt := b.valid.reg_double ra
  have m := b.solve_load hf hg
  have d : Dx k =ᶠ[nhdsZ X] (Dx g + Dx t) := by
    rw [Dx, Dx, Dx, ← D_add hg.reg rt]
    exact dx_congr loc
  constructor
  · apply (b.good.accel_eq_iff hf.sym m.sym m.reg _).mp
    have acc : a = accelerate G f k := b.fixed hf hg
    have dd : Dx (Dx k) =ᶠ[nhdsZ X] a := by
      have e : Dx (Dx g + Dx t) = Dx (Dx g) + Dx (Dx t) :=
        D_add (hg.reg.D _) (rt.D _) _
      have e' : Dx (Dx t) = a := b.valid.dd_double ra.lifts
      simpa only [e,e',hg.dd,zero_add] using dx_congr d
    exact (congrFun acc X).symm.trans (eq_of_eventuallyEq_nhdsZ dd).symm
  · intro h
    obtain ⟨e,e'⟩ : t X = 0 ∧ Dx t X = 0 := b.valid.base_double ra.lifts h
    change k X = _ ∧ Dx k X = _
    rw [eq_of_eventuallyEq_nhdsZ loc, eq_of_eventuallyEq_nhdsZ d, Pi.add_apply,
      Pi.add_apply, e,e', add_zero, add_zero]
    exact ⟨rfl,rfl⟩

theorem residual (hq : D.Load l q)
    (bd : D.Bounds p (D.step u G f g q - q)) :
    D.Bounds p (D.prevail u G f g - q) := by
  have m := b.prevail_load hf hg
  have n := m.sub hq
  refine Bounds.bootstrap (Bounds.some b.valid n.reg.lifts n.flo) b.gain_pos ?_
  intro r h h'
  rw [b.fixed hf hg]
  exact (b.contract hg f m hq h').sub_trans (bd.mono h)

theorem price (pf : Price p f) (hi : D.Init p g) :
    Price (p-6*D.k) (D.solve u G f g) := by
  have j : D.Jet (D.level p) g :=
    hi.jet b.valid hg.reg le_rfl (by rw [hg.dd]; exact .zero)
  have x : D.Bounds (D.level p) (D.prevail u G f g) := by
    rw [← sub_zero (D.prevail u G f g)]
    refine b.residual hf hg .zero ?_
    rw [sub_zero]
    have le : D.level p + (D.g-2*e) + 2*D.k ≤ p := by
      unfold level
      linarith only [b.valid.gd,b.valid.d,b.e0]
    exact (b.bound_step hf hg .zero (pf.mono le) j .zero).mono
      (le_add_of_nonneg_right b.gain_pos.le)
  exact (b.price_response hg (b.prevail_load hf hg) j x).mono (by unfold len level; linarith only)

theorem lip (pf : Price p f) (hi : D.Init p g)
    {H} {w δ} (b' : D.Launch u e H l) (width : D.bill ≤ w)
    (near : ∀ X ∈ D.zone, NearPair G H w δ X) :
    Price (p+δ-230*w-12*D.k) (D.solve u G f g - D.solve u H f g) := by
  have m := b'.solve_load hf hg
  have dd : D.Bounds ((p-6*D.k)+δ-230*w-2*D.k)
      (D.step u G f g (D.prevail u H f g) - D.prevail u H f g) := by
    have p' := b'.price hf hg pf hi
    nth_rw 2 [b'.fixed hf hg]
    apply Bounds.of_price b.valid
    intro X hx
    exact b.good.lip_accel b'.good (near X hx) hf.sym m.sym m.reg
      (((m.uniform b.valid).mono' width).hol X)
      ((pf.apply X).mono (by linarith only [b.valid.k]))
      (fun Y _ => p'.apply Y)
  rw [solve,solve, ← response_sub, sub_self]
  have m' := b'.prevail_load hf hg
  exact (b.price_response .zero ((b.prevail_load hf hg).sub m') .zero
    (b.residual hf hg m' dd)).mono (by unfold len; linarith only [b.valid.d])

/-- Closed properties of the acceleration and solution. -/
theorem transfer (P : MF → Prop) (zero : P 0)
    (limit : ∀ r : ℕ → MF, (∀ n, D.Load l (r n)) → (∀ n, P (r n)) →
      ∀ q, D.Load l q → Convs r q → P q)
    (acc : ∀ h, D.Load l h → P h → P (accelerate G f h))
    (resp : ∀ q, D.Load l q → P q → P (D.response u g q)) :
    P (D.solve u G f g) := by
  have each (n) : P (D.iterate u G f g n) := by
    induction n with
    | zero => exact zero
    | succ n ih =>
      rw [iter_succ]
      exact acc _ (b.response_load hg (b.iter_load hf hg n))
        (resp _ (b.iter_load hf hg n) ih)
  exact resp _ (b.prevail_load hf hg) (limit _ (b.iter_load hf hg) each
    _ (b.prevail_load hf hg) (b.convs hf hg))

/-! ## Linearity and symmetry -/

theorem add {f' g'} (hf' : D.Pack l f') (hg' : D.Seed l g') :
    D.solve u G (f+f') (g+g') = D.solve u G f g + D.solve u G f' g' := by
  have each (n) : D.iterate u G (f+f') (g+g') n =
      D.iterate u G f g n + D.iterate u G f' g' n := by
    induction n with
    | zero => simp only [iter_zero, add_zero]
    | succ n ih =>
      simp only [iter_succ, ih, step, response_add]
      exact b.good.accel_add _ _ (b.response_load hg (b.iter_load hf hg n)).reg
        (b.response_load hg' (b.iter_load hf' hg' n)).reg
  have e : D.prevail u G (f+f') (g+g') = D.prevail u G f g + D.prevail u G f' g' :=
    D.prevail_eq _ _ _ _ (((b.convs hf hg).limZ.add (b.convs hf' hg').limZ).congr
      (Eventually.of_forall fun n => (each n).symm))
  rw [solve, e, response_add]
  rfl

private theorem covariance (T : MF → MF) (z : T 0 = 0)
    (conv : ∀ {r : ℕ → MF} {q}, Convs r q → Convs (fun n => T (r n)) (T q))
    (resp : ∀ q, D.response u (T g) (T q) = T (D.response u g q))
    (acc : ∀ h, D.Load l h → accelerate G (T f) (T h) = T (accelerate G f h)) :
    D.solve u G (T f) (T g) = T (D.solve u G f g) := by
  have each (n) : D.iterate u G (T f) (T g) n = T (D.iterate u G f g n) := by
    induction n with
    | zero => exact z.symm
    | succ n ih =>
      simp only [iter_succ, ih, step, resp]
      exact acc _ (b.response_load hg (b.iter_load hf hg n))
  have e : D.prevail u G (T f) (T g) = T (D.prevail u G f g) :=
    D.prevail_eq _ _ _ _ ((conv (b.convs hf hg)).limZ.congr
      (Eventually.of_forall fun n => (each n).symm))
  rw [solve,e,resp]
  rfl

theorem smul (c : KC) :
    D.solve u G (c • f) (c • g) = c • D.solve u G f g := by
  refine b.covariance hf hg (c • ·) (smul_zero _) (fun h => h.limZ.const_smul c)
    (fun q => ?_) (fun _ h => b.good.accel_smul _ h.reg _)
  rw [response,response,map_smul, ← smul_add,map_smul]

theorem conjugate :
    D.solve u G (bar f) (bar g) = bar (D.solve u G f g) := by
  refine b.covariance hf hg bar bar_zero ?_ (fun q => ?_)
    (fun _ h => b.good.accel_bar hf.sym h.sym h.reg)
  · intro _ _ h p
    exact (h p).mono fun n hn => by rw [← bar_sub, price_bar_iff]; exact hn
  · rw [response,response,double_bar, ← bar_add,crop_bar]

theorem rev (r : G.Reversible) :
    D.solve u G (revF f) (revF g) = revF (D.solve u G f g) := by
  refine b.covariance hf hg revF revF_zero ?_ (fun q => ?_)
    (fun _ h => b.good.accel_rev r hf.sym h.sym h.reg)
  · intro _ _ h p
    exact (h p).mono fun n hn => by rw [← revF_sub]; exact price_revF _ hn
  · rw [response,response,b.valid.double_rev, ← revF_add,b.valid.crop_rev]

end Launch
end

omit [ArcTheory] [TransferTheory] [FilterTheory] in
theorem solve_zero [Surface] [ProfileTheory] (hg : Good G)
    (D : Dial) (u) : D.solve u G 0 0 = 0 := by
  have zero (n) : D.iterate u G 0 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iter_succ, ih, step, response_zero, hg.accel_zero]
  have e : D.prevail u G 0 0 = 0 :=
    D.prevail_eq _ _ _ _ ((LimZ.const _).congr (Eventually.of_forall fun n => (zero n).symm))
  rw [solve,e,response_zero]

/-! ## Parametric lifting -/

section
variable {A R : Type} [Reps A R] {U : Set A} {f g : A → MF}

omit [TransferTheory] [FilterTheory] in
theorem Launch.rows_crop (b : D.Launch u e G l) (hf : Rows f U) :
    Rows (fun a => D.crop u (f a)) U :=
  (LiftsOn.id.snd.post b.reg_χ.lifts).smul hf

variable [IntegrationTheory]

omit [TransferTheory] [FilterTheory] in
theorem Launch.rows_response (b : D.Launch u e G l) (hf : Rows f U) (hg : Rows g U) :
    Rows (fun a => D.response u (f a) (g a)) U :=
  b.rows_crop (f := fun a => f a + D.double (g a)) (hf.add (b.valid.rows_double hg))

omit [ArcTheory] [TransferTheory] [FilterTheory] in
private theorem cover [GenericTheory] (b : D.Valid) {q : A → MF} (rq : Rows q U)
    (ok : ∀ a ∈ U, ∃ l, D.Load l (q a)) :
    ∃ P : ℕ → A → Prop, (∀ n, DetectOn U (P n)) ∧ (∀ a ∈ U, ∃ n, P n a) ∧
      ∀ n, ∀ a ∈ U, P n a → D.Bounds (-(n:ℝ)-2*D.k) (q a) := by
  obtain ⟨t,ht⟩ := exists_lt (D.g-D.k)
  let V := (boxZ (-mon t) (mon t)).set ×ˢ (boxZ 0 (2*K.pi)).set
  have v : CompactZ V := (MeasureZ.compact_set _).prod (MeasureZ.compact_set _)
  let y (a : A) (x : K × K) := q a (section4 x.1 x.2)
  let P (n : ℕ) (a : A) := ∀ x ∈ V, High (-(n:ℝ)) (y a x)
  have d (n) : DetectOn U (P n) := by
    have m : LiftsOn (fun p => y p.1 p.2) (U ×ˢ V) :=
      rq.comp (LiftsOn.id.fst.pair (liftsOn_section LiftsOn.id.snd.fst LiftsOn.id.snd.snd))
        (fun _ hp => ⟨hp.1,trivial⟩)
    obtain ⟨w,hw⟩ := v
    exact (DetectOn.high m _).forall_compact w (fun _ => hw.sound) fun _ hx =>
      let ⟨y,e,h⟩ := hw.complete hx
      ⟨y,h,e⟩
  have c (a) (ha : a ∈ U) : ∃ n, P n a := by
    obtain ⟨_,ba⟩ := ok a ha
    obtain ⟨p,hp⟩ := (ba.profile b).exists_price
    obtain ⟨n,hn⟩ := exists_nat_gt (-p)
    exact ⟨n, fun _ _ => (hp.apply _).high (show -(n:ℝ)<p by linarith only [hn])⟩
  refine ⟨P,d,c,fun n a ha hs => ?_⟩
  obtain ⟨_,ba⟩ := ok a ha
  apply Bounds.of_price b
  intro Y hy
  refine ba.flo.price_of_section Y fun s hs' =>
    (hs (Y 2,s) ⟨?_,?_⟩).price
  · rw [boxZ_set_k]
    exact Set.Icc_subset_uIcc (abs_le.mp (price_mon_all_iff.mp (b.size_x hy) t ht).le)
  · rw [boxZ_set_k]
    exact Set.Icc_subset_uIcc hs'

variable [GenericTheory] [Surface] [ProfileTheory] [ElemTheory]

/-- Liftable whenever the launch assumptions hold throughout the family.
We localize liftability by a countable cover on which the **first**
iterate of the acceleration has a uniform price; not even liftability
of the label family is needed. -/
theorem rows_solve (rf : Rows f U) (rg : Rows g U)
    (ok : ∀ a ∈ U, ∃ l, D.Launch u e G l ∧ D.Pack l (f a) ∧ D.Seed l (g a)) :
    Rows (fun a => D.solve u G (f a) (g a)) U := by
  by_cases h : U.Nonempty
  swap
  · exact rf.congr fun _ ha => (h ⟨_,ha.1⟩).elim
  obtain ⟨l,b,-⟩ := ok _ h.choose_spec
  let q (n : ℕ) (a : A) := D.iterate u G (f a) (g a) n
  have rq (n) : Rows (q n) U := by
    induction n with
    | zero => exact LiftsOn.const 0
    | succ n ih =>
      simp only [q, iter_succ]
      refine rows_accelerate b.good.valid rf (b.rows_response rg ih)
        (r := D.bill) (fun a ha => ?_)
      obtain ⟨_,c,hf,hg⟩ := ok a ha
      exact (c.response_load hg (c.iter_load hf hg n)).uniform b.valid
  obtain ⟨P,d,c,bq⟩ := cover b.valid (rq 1) (fun a ha =>
    let ⟨_,ba,hf,hg⟩ := ok a ha
    ⟨_,ba.iter_load hf hg 1⟩)
  refine b.rows_response rg (g := fun a => D.prevail u G (f a) (g a)) ?_
  apply LiftsOn.glue (fun n a => P n a.1)
    (fun n => (d n).comp (f := Prod.fst) LiftsOn.id.fst (fun _ ha => ha.1)) (fun _ ha => c _ ha.1)
  intro n
  apply LiftsOn.limit
  intro p
  obtain ⟨m,hm⟩ := exists_nat_gt ((p+n+4*D.k)/(D.g-2*e))
  refine ⟨_, (rq m).mono (fun _ h => h.1), ?_⟩
  rintro ⟨a,X⟩ ⟨⟨ha,-⟩,hs⟩
  obtain ⟨_,ba,hf,hg⟩ := ok a ha
  have hq : D.Bounds (-(n:ℝ)-2*D.k) (D.step u G (f a) (g a) 0) := by
    rw [← iter_zero D u G (f a) (g a), ← iter_succ]
    exact bq n a ha hs
  have he := (ba.convs hf hg).sub_price
    ((eventually_ge_atTop m).mono fun _ h => ba.tail hf hg hq m _ h)
  exact (he.sub_symm.apply X).mono (by linarith only [(div_lt_iff₀ b.gain_pos).mp hm])

end

end Cauchy.Dial
end

/-! ## Integration from a tail -/

namespace Cauchy
open Filter ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

/-- Further in the outward direction than a price zone. -/
def Far (o : K) (p : ℝ) (x : K) :=
  ∀ ⦃y : K⦄, Price p y → y < o*x

/-- Vanishing outward. -/
def Late {A : Type} [Zero A] (o : K) (p : ℝ) (f : K4 → A) :=
  ∀ ⦃X⦄, Far o p (X 2) → f X = 0

variable {o : K} {p : ℝ}

namespace Far

variable {x y z : K}

theorem not_price (ho : Sign o) (h : Far o p x) (hx : Price p x) : False := by
  refine lt_irrefl _ (h (y := o*x) ?_)
  rcases ho with rfl|rfl
  · rwa [one_mul]
  · rw [neg_one_mul]; exact hx.neg

theorem or_price (ho : Sign o) (hy : Price p y) (le : y ≤ o*x) :
    Far o p x ∨ Price p x := by
  by_cases h : Far o p x
  · exact Or.inl h
  unfold Far at h
  push Not at h
  obtain ⟨z,hz,h⟩ := h
  have v : Price p (o*x) := by
    simpa only [sub_add_cancel] using
      (((hz.sub hy).of_le (sub_nonneg.mpr le) (sub_le_sub_right h _)).add hy)
  rcases ho with rfl|rfl
  · rw [one_mul] at v; exact Or.inr v
  · right
    simpa only [neg_one_mul,neg_neg] using v.neg

theorem mon {q} (ho : Sign o) (hq : q < p) : Far o p (o*mon q) := by
  intro y hy
  have hx := lt_of_le_of_lt (le_abs_self _) (price_mon_all_iff.mp hy q hq)
  rcases ho with rfl|rfl <;> simpa only [one_mul,neg_one_mul,neg_neg]

theorem scale_iff (hy : ExactPrice 0 y) (pos : 0 < y) :
    Far o p (x*y) ↔ Far o p x := by
  constructor
  · intro h t ht
    have a : Price p (t*y) := by simpa only [add_zero] using ht.mul hy.price
    have v := h a
    rw [← mul_assoc] at v
    exact lt_of_mul_lt_mul_right v pos.le
  · intro h t ht
    have a : Price p (t/y) := by simpa only [sub_zero] using ht.div hy.low
    rw [← mul_assoc]
    exact (div_lt_iff₀ pos).mp (h a)

theorem slope_iff {σ w} (g : Grid σ w) {X} :
    Far o p (slope σ X) ↔ Far o p (X 2) := by
  rw [← scale_iff (g.exact (X 3)) (g.pos _), g.slope_mul]

theorem uIcc (hx : Far o p x) (hy : Far o p y) (hz : z ∈ Set.uIcc x y) : Far o p z := by
  intro t ht
  rcases le_total 0 o with h|h
  · rcases Set.mem_uIcc.mp hz with g|g
    · exact (hx ht).trans_le (mul_le_mul_of_nonneg_left g.1 h)
    · exact (hy ht).trans_le (mul_le_mul_of_nonneg_left g.1 h)
  · rcases Set.mem_uIcc.mp hz with g|g
    · exact (hy ht).trans_le (mul_le_mul_of_nonpos_left g.2 h)
    · exact (hx ht).trans_le (mul_le_mul_of_nonpos_left g.2 h)

theorem eventually_x (ho : Sign o) {X : K4} (hx : Far o p (X 2)) :
    ∀ᶠ Y in nhdsZ X, Far o p (Y 2) := by
  refine eventually_nhdsZ_iff.mpr ⟨p, fun Y hy t ht => ?_⟩
  have d : Price p (Y 2 - X 2) := hy.apply 2
  have c : Price p (o*(Y 2 - X 2)) := by
    rcases ho with rfl|rfl
    · rwa [one_mul]
    · rw [neg_one_mul]; exact d.neg
  have v := hx (ht.sub c)
  rwa [sub_lt_iff_lt_add, ← mul_add, add_sub_cancel] at v

end Far

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f : K4 → A} {σ w} {r : K}

theorem Late.stitch_late (hf : Late o p f) (g : Grid σ w) (hr : Far o p r) :
    Late o p (stitch σ r f) := by
  intro X hx
  unfold stitch
  rw [← integralZ_zero (μ := boxZ (r * σ (X 3)) (X 2))]
  refine integralZ_congr fun x h => hf ?_
  rw [boxZ_set_k] at h
  exact ((Far.scale_iff (g.exact (X 3)) (g.pos _)).mpr hr).uIcc hx h

variable [IntegrationTheory] [ArcTheory] [TransferTheory] [FilterTheory]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

theorem Late.rebase (hf : Late o p f) (rf : Reg f)
    (g : Grid σ w) (hr : Far o p r) (X : K4) {a} (ha : Far o p a) :
    (∫ᶻ x, f (Function.update X 2 x) ∂(boxZ a (X 2))) = stitch σ r f X := by
  have e := stitch_D 1 a (reg_stitch rf g r) X
  have h : stitch σ r f (Function.update X 2 a) = 0 := hf.stitch_late g hr ha
  rw [D_stitch _ _ rf.lifts, stitch, Pi.one_apply, mul_one, h, sub_zero] at e
  exact e

theorem stitch_twice (rf : Reg f) (g : Grid σ w) (r : K) (X) :
    stitch σ r (stitch σ r f) X =
      X 2 • stitch σ r f X - stitch σ r (fun X => X 2 • f X) X := by
  have k := reg_stitch rf g r
  have d : Cal.D 2 (fun X => X 2 • stitch σ r f X) =
      stitch σ r f + (fun X => X 2 • f X) := by
    funext Y
    rw [Cal.D_zoom, (HolAt.id.apply 2).difZ_smul (k.holAt _), HolAt.id.difZ_apply,
      difZ_id, Pi.single_eq_same, one_smul]
    change _ + Y 2 • (Cal.D 2 (stitch σ r f) Y) = _
    rw [D_stitch _ _ rf.lifts]; rfl
  have e := stitch_D σ r ((Reg.id.apply 2).smul k) X
  have h : stitch σ r f (Function.update X 2 (r * σ (X 3))) = 0 := stitch_eq_zero rfl
  rw [d,stitch_add,h,smul_zero,sub_zero] at e
  exact eq_sub_of_add_eq e

end

namespace Dial
variable {D : Dial} {u : K → K} {G : Rest} {l : Label} {e : ℝ} {f : MF}

theorem late_resp (v : D.Valid) (r : Far o p D.r) (u)
    (hf : Late o p f) : Late o p (D.response u 0 f) := by
  intro X hx
  rw [response, zero_add, crop_apply, double_eq,
    (hf.stitch_late v.grid r).stitch_late v.grid r hx, smul_zero]

variable [Surface] [ProfileTheory]

theorem late_accel (hg : Good G) (ho : Sign o) (hf : Late o p f) {h} (hh : Late o p h) :
    Late o p (accelerate G f h) :=
  fun _ hx => (accel_congr G (g := 0) (k := 0) (hf hx)
    ((hx.eventually_x ho).mono fun _ hy => hh hy)).trans (congrFun hg.accel_zero _)

namespace Launch
variable [ArcTheory] [TransferTheory] [FilterTheory]
variable [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem late (b : D.Launch u e G l) (hf : D.Pack l f)
    (ho : Sign o) (r : Far o p D.r) (d : Late o p f) :
    Late o p (D.solve u G f 0) :=
  b.transfer hf Seed.zero (Late o p) (fun _ _ => rfl)
    (fun _ _ ih _ _ c X hx => (c.limZ.apply X).uniq ((LimZ.const _).congr
      (Eventually.of_forall fun n => (ih n hx).symm)))
    (fun _ _ => late_accel b.good ho d)
    (fun _ _ => late_resp b.valid r u)

theorem far (b : D.Launch u e G l) (hf : D.Pack l f)
    (ho : Sign o) (r : Far o p D.r) (d : Late o p f)
    {X : K4} (hx : Far o p (X 2)) :
    keepOff 2 (G.L (D.solve u G f 0)) X = keepOff 2 f X := by
  have h : (D.solve u G f 0) =ᶠ[nhdsZ X] 0 :=
    (hx.eventually_x ho).mono fun _ hy => b.late hf ho r d hy
  have y := L_congr G h
  rw [b.good.valid.field.L_zero] at y
  exact congrArg flat (y.trans (d hx).symm)

/-- Preserve any additional radial width available to the input (joint
with angular width, possibly reduced). -/
theorem wider (b : D.Launch u e G l) (hf : D.Pack l f) {g} (hg : D.Seed l g)
    {w z t} (hw : D.w ≤ w)
    (run : RunsTube G D.σ w w t z)
    (cut : Hol u (disc z t))
    (tf : Tube D.σ w w t z f) (tg : Tube D.σ w w t z g) :
    Tube D.σ w w t z (D.solve u G f g) :=
  b.transfer hf hg _ Tube.zero
    (fun _ _ ih _ _ c => Tube.limit ih fun X _ => c.limZ.apply X)
    (fun _ h ih => tube_accelerate run b.good.valid tf ih h.reg)
    (fun _ h ih =>
      let grid := b.valid.grid.mono hw
      (Tube.pitch grid cut).smul (tg.add (tube_double grid h.reg.lifts
        (fun t => (h.wide t).mono hw hw le_rfl) ih)))

end Launch
end Dial
end Cauchy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
