module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Estimates and footprints of the Ward terms

Part of the `WardTool` proof; see `Ward.Core` for context.
Results `Valid.wide`, `tape_act`, `Valid.tape`, `Valid.collar`,
`Valid.price`, `Valid.lip`.

First part: grammar envelope.

Expand the boundary current into jet prefactors times varied jets.
For each of these separately (before taking the variation), propagate
metric grammars. This will do double duty, for joint width and for the
collar. To prove vanishing on that collar, depending on the
transaction count split we can either zero out the variation
of the jet directly by the WKB footprint, or commute the
variation outside the whole product and use the tape footprint
of the mean.

Second part: fees. Bounds on differences and premiums simultaneously.

Last: a waveless version of the tape theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc D

section

open Logic D.Studio
open scoped Classical

/-! ## Basis expansion -/

/-- Jet entry (zeroth or first spacetime derivative). -/
abbrev Leg := Option (Fin 4) × Fin 4 × Fin 4

section

variable {R : Type} [CommRing R] [Algebra ℚ R]

private def unit (a : Leg) (k : Option (Fin 4)) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => if (k,i,j) = a then 1 else 0

private theorem expand (μ : R) (u : Matrix (Fin 4) (Fin 4) R)
    (dg : Fin 4 → Matrix (Fin 4) (Fin 4) R)
    (h : Option (Fin 4) → Matrix (Fin 4) (Fin 4) R) (m : Fin 4) :
    EE.boundary μ u dg (h none) (fun k => h (some k)) m =
      ∑ a : Leg, EE.boundary μ u dg (unit a none) (fun k => unit a (some k)) m *
        h a.1 a.2.1 a.2.2 := by
  let c (a : Leg) := h a.1 a.2.1 a.2.2
  have e (k) : (∑ a, c a • unit a k) = h k := by
    ext i j
    simp [Matrix.sum_apply, unit, c]
  have e' : (∑ a, c a • (fun k => unit a (some k))) = (fun k => h (some k)) := by
    funext k
    rw [Finset.sum_apply]
    exact e (some k)
  have lin := EE.boundary_linear μ u dg
  rw [← e none, ← e', lin.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lin.smul, Pi.smul_apply, smul_eq_mul, mul_comm]

end

section

variable [Zoom] {α : Type} {ι : α → Type} {σ : Type}

def field (g : Meter σ ι) : Option (Fin 4) → Meter σ ι
  | none => g
  | some k => dxMeter k g

/-- Jet entry. -/
def jet (g : Meter σ ι) (a : Leg) : Series σ (Scalar ι) :=
  entry (field g a.1) a.2.1 a.2.2

variable [Finite σ]

/-- Prefactor of a varied jet entry. -/
@[no_expose]
def fac (g : Meter σ ι) (m : Fin 4) (a : Leg) : Series σ (Scalar ι) :=
  ⟨fun d z =>
    EE.boundary (point (volume g) z) (pack (upper g) z)
      (fun k => pack (dxMeter k g) z)
      (unit a none) (fun k => unit a (some k)) m d⟩

private theorem fac_point (g : Meter σ ι) (m : Fin 4) (a : Leg) (z) :
    point (fac g m a) z =
      EE.boundary (point (volume g) z) (pack (upper g) z)
        (fun k => pack (dxMeter k g) z)
        (unit a none) (fun k => unit a (some k)) m := rfl

theorem theta_expand (p : K → Meter σ ι) (m : Fin 4) (d : MI σ) (z) :
    theta p m d z =
      ∑ a, ∑ k ∈ d.split, fac (p 0) m a k.1 z *
        difZ (fun t => jet (p t) a k.2 z) 0 1 := by
  let h i := pack (dMeter (fun t => field (p t) i)) z
  rw [← point_apply, theta_point]
  erw [expand (h := h), Series.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Series.mul_apply]; rfl

/-! ## Grammar envelope -/

variable {β : Type}

/-- Stores a coefficientwise grammar, or merely joint width.
`P` is to hold over the whole domain. We keep some additional
fields (upper metric, volume) here for the joint width result. -/
structure Cover (D : Set (MI σ)) (P : Logic.Grammar σ β ι)
    (Λ : KC) (g : β → Meter σ ι) : Prop where
  upper {d} : d ∈ D → OK P d (fun i => upper (g i) d)
  volume {d} : d ∈ D → P d (fun i => volume (g i) d)
  jet {d} : d ∈ D → ∀ a, P d (fun i => jet (g i) a d)
  fac {d} : d ∈ D → ∀ m a, P d (fun i => fac (g i) m a d)
  lagr {d} : d ∈ D → P d (fun i => lagr Λ (g i) d)

namespace Cover

variable {D : Set (MI σ)} {G P : Logic.Grammar σ β ι} {Λ : KC} {g : β → Meter σ ι}

theorem mono (h : Cover D G Λ g) (imp : ∀ {d f}, d ∈ D → G d f → P d f) :
    Cover D P Λ g where
  upper hd i j := imp hd (h.upper hd i j)
  volume hd := imp hd (h.volume hd)
  jet hd a := imp hd (h.jet hd a)
  fac hd k a := imp hd (h.fac hd k a)
  lagr hd := imp hd (h.lagr hd)

end Cover

variable {D : Set (MI σ)} {G : Logic.Grammar σ β ι} {Λ : KC} {g : β → Meter σ ι}

private abbrev Sample (β : Type) (ι : α → Type) := β × Clocks ι × K4

variable [Finite α] [∀ i, Finite (ι i)] [LinearOrder α] {w : ℝ}
  (M : Master D G w)
include M

private theorem base {c : KC} (hc : G 0 (fun _ _ => c)) {d} (hd : d ∈ D) :
    G d (fun _ _ => Series.C c d) := by
  simp only [Series.C_apply]
  split
  · subst d; exact hc
  · exact M.zero hd

/- Logical relation; unary, left side is dummy. -/

private def rel : EE.Rel KC (Sample β ι → Series σ KC) where
  r _ _ v := ∀ ⦃d⦄, d ∈ D → G d (fun b z => v (b,z) d)
  mono h _ := h
  add h h' _ hd := M.add hd (h hd) (h' hd)
  neg h _ hd := M.neg hd (h hd)
  zero _ hd := M.zero hd
  one d hd := by
    change G d (fun _ _ => (1 : Series σ KC) d)
    rw [← map_one Series.C]
    exact base M M.one hd
  half d hd := by
    have e : (EE.half : Sample β ι → Series σ KC) =
        fun _ => Series.C EE.half := by
      funext x
      rw [EE.map_half]
      exact EE.map_half (Pi.evalRingHom (fun _ => Series σ KC) x)
    rw [e]
    exact base M M.half hd
  mul {p q a b u v} h h' d hd := by
    have e : (fun b z => (u * v) (b,z) d) =
        ∑ k ∈ d.split, fun b z => u (b,z) k.1 * v (b,z) k.2 := by
      funext b z
      rw [Pi.mul_apply, Series.mul_apply, Finset.sum_apply, Finset.sum_apply]
    rw [e]
    refine M.sum hd fun k hk => ?_
    have h₁ := h (M.down.mem hd (MI.fst_le hk))
    have h₂ := h' (M.down.mem hd (MI.snd_le hk))
    rw [← MI.mem_split.mp hk] at hd ⊢
    exact M.mul hd h₁ h₂

private theorem receive {d p a} {u : Sample β ι → Series σ KC}
    {f : β → Series σ (Scalar ι)}
    (hd : d ∈ D) (hu : (rel M).r p a u)
    (e : ∀ i z, point (f i) z = u (i,z)) : G d (fun i => f i d) := by
  have e' : (fun i => f i d) = (fun i z => u (i,z) d) := by
    funext i z; rw [← e]; rfl
  rw [e']
  exact hu hd

theorem cover (hg : Fits D G g) (hΛ : G 0 (fun _ _ => Λ)) : Cover D G Λ g := by
  let R := rel M
  have hl : R.r 0 0 (fun _ => Series.C Λ) := fun _ hd => base M hΛ hd
  have hv : R.r 0 0 (fun x => point (volume (g x.1)) x.2) :=
    fun _ hd => M.volume_rule hg hd
  have hu : R.mat_pi 0 0 (fun x => pack (upper (g x.1)) x.2) :=
    fun i j _ hd => M.ok_upper hg hd i j
  let dg (x : Sample β ι) k := pack (dxMeter k (g x.1)) x.2
  let ddg (x : Sample β ι) k l := pack (dxMeter k (dxMeter l (g x.1))) x.2
  have hdg (k) : R.mat_pi 0 0 (fun x => dg x k) :=
    fun i j _ hd => M.dx hd (hg.ok hd i j) k
  have hddg (k l) : R.mat_pi 0 0 (fun x => ddg x k l) :=
    fun i j _ hd => M.dx hd (hdg l i j hd) k
  refine ⟨fun hd => M.ok_upper hg hd, fun hd => M.volume_rule hg hd, ?_, ?_, ?_⟩
  · rintro d hd ⟨_|k,i,j⟩
    · exact hg.ok hd i j
    · exact hdg k i j hd
  · intro d hd m a
    have he (i) : R.mat_pi 0 0 (fun _ => unit a i) := by
      intro j k
      simp only [unit, Matrix.of_apply, Matrix.zero_apply]
      split
      · exact R.one
      · exact R.zero
    refine receive M (f := fun i => fac (g i) m a) hd
      (R.boundary_pi hv hu (dg := fun _ => 0) (dg' := dg)
        (dh := fun _ => 0) (dh' := fun _ k => unit a (some k)) hdg (he none)
        (fun k => he (some k)) m) ?_
    intro i z
    exact fac_point ..
  · intro d hd
    refine receive M (f := fun i => lagr Λ (g i)) hd
      (R.lagr_pi hl hv hu
        (dg := fun _ => 0) (dg' := dg) (ddg := fun _ _ => 0) (ddg' := ddg)
        hdg hddg) ?_
    intro i z
    exact lagr_point ..

end

/-! ## Studio instances -/

variable [Zoom] {β ρ : Type}

/-- Joint width for families of scalar clock fields. The `β` parameter
is discrete and `ρ` indexes the spectators. -/
def Span {α : Type} {ι : α → Type}
    (w : ℝ) (f : Seat β ρ → Scalar ι) : Prop :=
  ∀ b, UniformZ w (DSL.Sheet.gather f b)

variable {s : Studio} {σ : Type} [Finite σ]

/-- Either the bare (`false`) or the restored (`true`) metric. -/
def cloth : Bool → s.Take σ → Meter (s.Tag σ) s.tune.key
  | false => Take.meter
  | true => fun t => t.h

@[simp] theorem cloth_zero (o : Bool) (t : s.Take σ) :
    cloth o t 0 = t.meter 0 := by
  cases o
  · rfl
  · exact t.h_zero

variable [Finite ρ] {r : s.Scene σ β ρ} (o : Bool)

omit [Finite ρ] in
theorem record_cover {π P D} {G : s.Grammar σ β ρ}
    (R : s.Record π P D G) (hr : r.Script π P) :
    Cover D G.sliced s.Λ (fun i => cloth o (r i)) := by
  refine cover R.master ?_ (R.const _)
  cases o
  · exact R.meter hr
  · exact R.h hr

theorem Valid.span [Logic.Theory] (V : Valid r) :
    Cover (s.domain σ) (fun _ => Span s.w) s.Λ (fun i => cloth o (r i)) := by
  obtain ⟨F,H⟩ := V.works.session σ V.mild
  have A := H.ready _ V.fine (fun _ => rfl)
  rw [← H.degrees]
  refine (cover A.works.master ?_ ?_).mono (fun hd hf => H.joint hd hf)
  · cases o
    · exact A.ground.fits
    · exact A.ground.fits.extend (fun i => (r i).h_zero) (fun _ hd => A.correct.fabric_ok hd)
  · simpa only [Take.loom, V.works.loom_Λ] using A.works.lambda

omit [Finite ρ]
variable (r)

/-- Metric under variation. -/
def path (i : ρ) (j : Seat β ρ) (u : K) : Meter (s.Tag σ) s.tune.key :=
  cloth o (r (shift i j u))

@[simp] theorem path_zero (i : ρ) (j : Seat β ρ) :
    path r o i j 0 = cloth o (r j) := by simp [path]

/-- Passive derivative of a clock family. -/
def δ {α : Type} {ι : α → Type} (i : ρ) (f : Seat β ρ → Scalar ι)
    (j : Seat β ρ) : Scalar ι :=
  fun z => dot i j (fun k => f k z)

theorem theta_sum (i : ρ) (m : Fin 4) (d) :
    (fun j => theta (path r o i j) m d) =
      ∑ a, ∑ k ∈ d.split, (fun j => fac (cloth o (r j)) m a k.1) *
        δ i (fun j => jet (cloth o (r j)) a k.2) := by
  funext j z
  simp only [theta_expand, path_zero, Finset.sum_apply]
  rfl

end

open Logic D.Studio
open scoped Classical

/-! ## Joint width calculations -/

variable [Zoom] {α : Type} {ι : α → Type} {β ρ : Type}

open DSL (Site Sheet)
open DSL.Sheet (gather)

private def dir (i : ρ) : Site ι ρ := (0,Pi.single i 1,0)

private theorem shift_dir (i : ρ) (f : Seat β ρ → Scalar ι)
    (t b) (z : Site ι ρ) :
    gather (fun j => f (shift i j t)) b z = gather f b (z + t • dir i) := by
  have e : t • (Pi.single i 1 : ρ → K) = Pi.single i t := by
    funext k
    simp only [Pi.smul_apply, Pi.single_apply]
    split <;> simp
  simp [gather, shift, dir, e]

private theorem gather_delta (i : ρ) (f : Seat β ρ → Scalar ι) :
    gather (δ i f) = fun b z => difZ (gather f b) z (dir i) := by
  funext b z
  rw [← difZ_line]
  simp_rw [← shift_dir]
  rfl

namespace Span

variable {w : ℝ}
  {f g : Seat β ρ → Scalar ι} (hf : Span w f)

theorem mul (hf : Span w f) (hg : Span w g) : Span w (f * g) :=
  fun b => (hf b).mul' (hg b)

theorem sum {I : Type*} {s : Finset I} {f : I → Seat β ρ → Scalar ι}
    (hf : ∀ i ∈ s, Span w (f i)) : Span w (∑ i ∈ s, f i) := by
  intro b
  unfold gather
  simp only [Finset.sum_apply]
  exact UniformZ.sum' (fun i hi => hf i hi b)

include hf

theorem delta [ArcTheory] [TransferTheory] [FilterTheory]
    [Finite α] [∀ i, Finite (ι i)] [Finite ρ]
    (i : ρ) : Span w (δ i f) := by
  unfold Span
  rw [gather_delta]
  exact fun b => (hf b).difZ_dir _

theorem seat (j) : UniformZ w (f j) := by
  let e (z : Clocks ι × K4) : Site ι ρ := (z.1,j.2,z.2)
  have he : UniformZ w e := .pair UniformZ.id.fst (.pair (.const _) UniformZ.id.snd)
  refine (hf j.1).comp he (fun z y hy => ?_)
  rw [disc_prod] at hy
  rw [disc_prod, disc_prod]
  exact ⟨hy.1, mem_disc_self, hy.2⟩

variable [Finite ρ]

theorem track (i : ρ) (j : Seat β ρ) :
    UniformZ w (fun z : Clocks ι × K × K4 =>
      f (shift i j z.2.1) (z.1,z.2.2)) := by
  let e (z : Clocks ι × K × K4) : Site ι ρ :=
    (z.1,j.2 + Pi.single i z.2.1,z.2.2)
  have he : UniformZ w e := by
    refine .pair UniformZ.id.fst (.pair (.add' (.const _) (.pi ?_)) UniformZ.id.snd.snd)
    intro k
    simp only [Pi.single_apply]
    split
    · exact UniformZ.id.snd.fst
    · exact .const _
  refine (hf j.1).comp he fun z y hy => ?_
  rw [disc_prod, disc_prod] at hy ⊢
  refine ⟨hy.1, ?_, hy.2.2⟩
  obtain ⟨q,hq,hp⟩ := mem_disc.mp hy.2.1
  refine ⟨q,hq,fun k => ?_⟩
  simp only [e, add_sub_add_left_eq_sub, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  split
  · exact hp
  · rw [sub_self]; exact Price.zero

theorem line (i : ρ) (j : Seat β ρ) (z) :
    UniformZ w (fun t => f (shift i j t) z) :=
  ((hf.track i j).fix_fst z.1).fix_snd z.2

variable [Finite α] [∀ i, Finite (ι i)] [LinearOrder α] [RawTheory]

theorem wide (b) : UniformZ w (fun z : Perch ρ => mean (f (b,z.1)) z.2) := by
  have e : (fun z : Perch ρ => mean (f (b,z.1)) z.2) =
      freeze (Clocks.before Set.univ (gather f b)) 0 := by
    funext z
    exact Clocks.before_congr (fun _ _ => rfl)
  rw [e]
  exact ((hf b).before _).freeze _

theorem commute (i : ρ) (j : Seat β ρ) (x : K4) :
    dot i j (fun k => mean (f k) x) = mean (δ i f j) x := by
  let F (z : Clocks ι × K4) := f (shift i j (z.2 0)) (z.1,x)
  let e (z : Clocks ι × K4) := (z.1,z.2 0,x)
  have he : UniformZ w e :=
    .pair UniformZ.id.fst (.pair (UniformZ.id.snd.apply _) (.const _))
  have hF : UniformZ w F := by
    refine (hf.track i j).comp he fun z y hy => ?_
    rw [disc_prod] at hy
    rw [disc_prod, disc_prod]
    exact ⟨hy.1, (mem_disc.mp hy.2).apply _, mem_disc_self⟩
  have h (g : Scalar ι) θ :
      dx 0 g (θ,0) = difZ (fun t : K => g (θ,t • Pi.single 0 1)) 0 1 := by
    unfold dx
    rw [← difZ_line]
    simp only [zero_add]
    rfl
  calc
    _ = dx 0 (Clocks.before Set.univ F) (0,0) := by
      rw [h]
      refine congrArg (fun f => difZ f 0 1) (funext fun t => ?_)
      refine Clocks.before_congr fun θ _ => ?_
      simp [F]
    _ = _ := by
      rw [hF.dx_before]
      refine Clocks.before_congr fun θ _ => ?_
      rw [h]
      simp [F, δ, dot]

end Span

/-! ## Width of the means -/

variable {s : Studio} {σ : Type} [Finite σ] [Finite ρ]
  {r : s.Scene σ β ρ} {d : MI (s.Tag σ)}

section

variable [Logic.Theory] [ArcTheory] [TransferTheory] [FilterTheory]

theorem Valid.theta_span (V : Valid r) (hd : d.size ≤ s.cap)
    (o : Bool) (i : ρ) (m : Fin 4) :
    Span s.w (fun j => theta (path r o i j) m d) := by
  have C := V.span o
  rw [theta_sum]
  exact Span.sum fun a _ => Span.sum fun k hk =>
    Span.mul (C.fac (s.down_domain.mem hd (MI.fst_le hk)) m a)
      ((C.jet (s.down_domain.mem hd (MI.snd_le hk)) a).delta i)

theorem Valid.wide [RawTheory] (V : Valid r) (hd : d.size ≤ s.cap) :
    Wide r d := by
  have h o i b : UniformZ s.w
      (fun z : Perch ρ => current (path r o i (b,z.1)) d z.2) :=
    .pi fun m => (V.theta_span hd o i m).wide b
  exact ⟨((V.span true).lagr hd).wide, h true, h false,
    fun i b => (h true i b).sub (h false i b)⟩

end

/-! ## Tape transfers

For the current transfer we assume the tape accepts all translated
scenes. This lets us vary a jet within the record grammar at a
fixed degree. Use Cauchy convergence of difference quotients;
for uniformity over the family recall that we work with bounded
coefficients through the cap.
-/

section

variable [Logic.Theory] (V : Valid r) (hd : d.size ≤ s.cap)
include V hd

private theorem cloth_bounded (o : Bool) :
    ∃ p, ∀ j, Price p (cloth o (r j) d) := by
  obtain ⟨F,H⟩ := V.works.session σ V.mild
  have h := H.ready _ V.fine (fun _ => rfl)
  have hD := H.mem_iff.mpr hd
  cases o
  · exact h.ground.bounded hD
  obtain ⟨p,hp⟩ := h.ground.bounded hD
  have hk : ∃ q, ∀ j a, Price q ((r j).y a d) := h.correct.solve_ok.bounded hD
  obtain ⟨q,hq⟩ := hk
  refine ⟨min p q, fun j => ?_⟩
  simp only [cloth, Take.h_stitch, stitch_apply]
  exact ((hp j).mono (min_le_left ..)).add
    (Price.sum fun a _ => (hq j a).mono (min_le_right ..))

private theorem jet_bounded [RawTheory] (o : Bool) (a : Leg) :
    ∃ p, Price p (fun j => jet (cloth o (r j)) a d) := by
  obtain ⟨p,hp⟩ := cloth_bounded V hd o
  rcases a with ⟨_|k,b,c⟩
  · exact ⟨p, fun j z => hp j z b c⟩
  · refine ⟨p-s.w, fun j => ?_⟩
    have h := ((V.span o).jet hd (none,b,c)).seat j
    exact h.dx_price (fun z => hp j z b c) k

end

private theorem slope_price [ArcTheory] {g : K → KC} {p w r : ℝ}
    (hg : UniformZ w g) (hp : Price p g) (hr : w < r) :
    Price (-r + (p+2*(r-w)))
      (KC.ofK ((mon r)⁻¹) * (g (mon r) - g 0) - difZ g 0 1) := by
  have e := ExactPrice.mon r
  have hd : Price r (mon r - 0) := by rw [sub_zero]; exact e.price
  have h := (hg.hol 0).price_sub_difZ_disc (fun y _ => hp y) (hd.high hr) hd
  have hdif := (hg.holAt 0).difZ_dir_smul (mon r) 1
  rw [smul_eq_mul, mul_one] at hdif
  rw [sub_zero, hdif] at h
  have h' := e.inv.price.smul h
  rwa [smul_sub, inv_smul_smul₀ e.ne_zero, KC.smul_def] at h'

variable {π : Seat β ρ → Sky} {P : Tape (s.Tag σ) β ρ}

theorem tape_act (recall : s.Recordable) (deck : s.Deck π P) (hr : r.Script π P)
    (hd : d ∈ s.thin σ) :
    P d (fun b z => act (r (b,z.1)) d z.2) := by
  obtain ⟨_,R⟩ := recall.thin deck
  exact R.lower hd ((record_cover true R hr).lagr hd)

section

variable [ArcTheory] {i : ρ} {G : s.Grammar σ β ρ}

open Filter in
private theorem delta_record {D} (R : s.Record π P D G)
    {f : Seat β ρ → Scalar s.tune.key} (hu : Span s.w f) (hb : ∃ p, Price p f)
    (hd : d ∈ D) (hf : ∀ t, G.sliced d (fun j => f (shift i j t))) :
    G.sliced d (δ i f) := by
  let up t := fun j => f (shift i j t)
  let c (t : K) (_ : Seat β ρ) (_ : Clocks s.tune.key × K4) := KC.ofK (t⁻¹)
  refine R.master.lim (v := fun n => c (mon n) * (up (mon n) - up 0)) hd ?_ ?_
  · intro n
    have h : G.sliced 0 (c (mon n)) := R.const _
    simpa only [zero_add] using R.master.mul (by rwa [zero_add]) h
      (R.master.sub hd (hf (mon n)) (hf 0))
  · obtain ⟨p,hp⟩ := hb
    intro q
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop s.w),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (q-p+2*s.w))] with n h0 h1
    exact fun j z =>
      (slope_price (hu.line i j z) (fun _ => hp _ _) h0).mono (by linarith only [h1])

variable [Logic.Theory] [RawTheory]

private theorem theta_record (R : s.Record π P (s.thin σ) G)
    (V : Valid r) (hr : ∀ t, (shifted r i t).Script π P)
    (hd : d ∈ s.thin σ) (o m) :
    G.sliced d (fun j => theta (path r o i j) m d) := by
  have hr0 : r.Script π P := by
    simpa only [shifted, shift_zero] using hr 0
  rw [theta_sum]
  refine R.master.sum hd (fun a _ => R.master.sum hd fun k hk => ?_)
  have h1 := s.down_thin.mem hd (MI.fst_le hk)
  have h2 := s.down_thin.mem hd (MI.snd_le hk)
  rw [← MI.mem_split.mp hk] at hd ⊢
  exact R.master.mul hd ((record_cover o R hr0).fac h1 m a)
    (delta_record R ((V.span o).jet h2.1 a) (jet_bounded V h2.1 o a) h2
      (fun t => (record_cover o R (hr t)).jet h2 a))

theorem Valid.tape (V : Valid r) (recall : s.Recordable) (deck : s.Deck π P)
    (hr : ∀ t, (shifted r i t).Script π P) (hd : d ∈ s.thin σ) :
    OnTape r i d P := by
  obtain ⟨_,R⟩ := recall.thin deck
  have h o m := R.lower hd (theta_record R V hr hd o m)
  exact ⟨h true, h false, fun m => (deck.sound.stable hd.1).sub (h true m) (h false m)⟩

end

/-! ## The collar argument -/

section

variable [Finite α] [∀ i, Finite (ι i)] [LinearOrder α]
  {i : ρ} {j : Seat β ρ} {x : K4}
  {f g : Seat β ρ → Scalar ι}

omit [Finite α] [∀ i, Finite (ι i)] [LinearOrder α] [Finite ρ] in
private theorem frozen_delta
    (hg : ∀ t θ, g j (θ,x) = g (shift i j t) (θ,x)) (θ) :
    δ i g j (θ,x) = 0 := by
  unfold δ dot
  simp_rw [← hg]
  exact difZ_const ..

omit [Finite ρ] in
private theorem frozen_field
    (hg : ∀ t θ, g j (θ,x) = g (shift i j t) (θ,x)) :
    mean ((f * δ i g) j) x = 0 := by
  have e : mean ((f * δ i g) j) x = mean (0 : Scalar ι) x := by
    refine Clocks.before_congr fun θ _ => ?_
    rw [Pi.mul_apply, Pi.mul_apply, frozen_delta hg, mul_zero]
    rfl
  rw [e, mean, Clocks.before_zero]
  rfl

variable [ArcTheory] [RawTheory]

private theorem frozen_factor {w : ℝ}
    (hf : ∀ t θ, f j (θ,x) = f (shift i j t) (θ,x))
    (hm : ∀ t, mean ((f*g) j) x = mean ((f*g) (shift i j t)) x)
    (uf : Span w f) (ug : Span w g) :
    mean ((f * δ i g) j) x = 0 := by
  have e (θ) :
      δ i (f*g) j (θ,x) =
      δ i f j (θ,x) * g (shift i j 0) (θ,x) + f (shift i j 0) (θ,x) * δ i g j (θ,x) :=
    ((((uf.line i j (θ,x)).holAt 0).hasDifZ 1).mul
      (((ug.line i j (θ,x)).holAt 0).hasDifZ 1)).difZ
  have e' : mean ((f * δ i g) j) x = mean (δ i (f*g) j) x := by
    refine Clocks.before_congr fun θ _ => ?_
    rw [e, frozen_delta hf, zero_mul, zero_add, shift_zero]; rfl
  rw [e', ← (uf.mul ug).commute]
  unfold dot
  simp_rw [← hm]
  exact difZ_const ..

end

omit [Finite ρ] in
private theorem vanish {x : K4} {i : ρ} {j : Seat β ρ}
    (h : ∀ o m, mean (theta (path r o i j) m d) x = 0) :
    Vanish r i j d x := by
  have hB : B r i j d x = 0 := funext (h true)
  have hb : bare r i j d x = 0 := funext (h false)
  refine ⟨hB, hb, ?_⟩
  rw [bonus_apply, Pi.sub_apply, hB, hb, sub_self]

variable {i : ρ} {j : Seat β ρ}

omit [Finite ρ] in
private theorem vanish_split {x : K4}
    (h : ∀ o m a e l, e+l = d →
      mean (((fun j => fac (cloth o (r j)) m a e) *
        δ i (fun j => jet (cloth o (r j)) a l)) j) x = 0) :
    Vanish r i j d x := by
  refine vanish fun o m => ?_
  rw [congrFun (theta_sum r o i m d) j]
  simp only [mean, Finset.sum_apply, Clocks.before_sum]
  exact Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun k hk => h o m a _ _ (MI.mem_split.mp hk)

omit [Finite ρ] in
theorem constant (hr : ∀ t, r (shift i j t) = r j) (d x) :
    Vanish r i j d x := by
  refine vanish_split fun _ _ _ _ _ _ => frozen_field fun t _ => ?_
  rw [hr]

omit [Finite ρ] in
private theorem cold_mean {D} {G : s.Grammar σ β ρ} {x}
    (R : s.Record π P D G) (cold : Cold i j P d x) (hd : d ∈ D)
    {f} (hf : G.sliced d f) (t) :
    mean (f j) x = mean (f (shift i j t)) x :=
  cold le_rfl t (R.lower hd hf)

/-- Through transaction degree 45, an unvaried footprint
plus the lock through degree 22 guarantees vanishing of the
current. Unlike the tape transfer of the current itself, this
does *not* require having all translated inputs on the tape. -/
theorem Valid.collar [ArcTheory] [RawTheory] [Logic.Theory]
    (V : Valid r) (recall : s.Recordable) (deck : s.Deck π P) (hr : r.Script π P)
    {x : K4} (hd : d ∈ s.thin σ) (hs : s.count s.txn d ≤ 45)
    (cold : Cold i j P d x) (lock : Lock i j π P d x) :
    Vanish r i j d x := by
  apply vanish_split
  rintro o m a e l rfl
  by_cases h : s.count s.txn l ≤ 22
  · -- Low-count jet coefficient is unvaried in the WKB grammar.
    refine frozen_field fun t => ?_
    obtain ⟨_,R,fix⟩ := lock le_add_self h t
    exact fix ((record_cover o R hr).jet (le_refl l) a)
  · -- Now it's the prefactor coefficient that is unvaried.
    have he := s.down_thin.mem hd le_self_add
    have hl := s.down_thin.mem hd le_add_self
    refine frozen_factor ?_ ?_ ((V.span o).fac he.1 m a) ((V.span o).jet hl.1 a)
    · have he' : s.count s.txn e ≤ 22 := by
        rw [s.count_add] at hs
        omega
      intro t
      obtain ⟨_,R,fix⟩ := lock le_self_add he' t
      exact fix ((record_cover o R hr).fac (le_refl e) m a)
    · -- After taking the variation outside, only need
      -- insensitivity of the product's mean. It's on tape.
      obtain ⟨_,R⟩ := recall.thin deck
      have C := record_cover o R hr
      exact cold_mean R cold hd (R.master.mul hd (C.fac he m a) (C.jet hl a))

end

/-!
## Fees

We prove all fee estimates at once, by working with a square:

* horizontally compare two calls with an increment gain;
* vertically compare the bare and restored metrics with a wave
  premium;
* keep both gains in a mixed difference.

The vertical and horizontal gains are on top of a common tariff
throughout. The propagation is elementary, including through
spacetime and passive derivatives (Cauchy). For the formal inverse
and square root we use the same one-time reserve expenditure as
in `Logic.AtPair.inverse`; we don't take a separate loss on
each iteration.
-/

section

open ZoomCalc Logic D D.Studio
open scoped Classical

abbrev Square := Bool × Bool

/-- Horizontal (false vs true) prices, plus improved horizontal
prices in the vertical (true minus false) subtraction. -/
structure Funded {A : Type} [Prices A] [Sub A]
    (v e p : ℝ) (f : Square → A) : Prop where
  row (i) : PairPay e p (f (i,false)) (f (i,true))
  gain : PairPay e (p+v) (f (true,false) - f (false,false)) (f (true,true) - f (false,true))

namespace Funded

variable {A : Type} [Prices A] {v e p q : ℝ} {f g : Square → A}

theorem mono [Sub A] (hf : Funded v e p f) (hle : q ≤ p) : Funded v e q f where
  row i := (hf.row i).mono hle
  gain := hf.gain.mono (by gcongr)

section

variable [AddCommGroup A] [PriceGroup A]

theorem const {a : A} (h : Price p a) : Funded v e p (fun _ => a) where
  row _ := .refl h
  gain := by rw [sub_self]; exact .zero

theorem zero : Funded v e p (0 : Square → A) := const Price.zero

theorem add (hf : Funded v e p f) (hg : Funded v e p g) : Funded v e p (f + g) where
  row i := (hf.row i).add (hg.row i)
  gain := by
    simp only [Pi.add_apply, add_sub_add_comm]
    exact hf.gain.add hg.gain

theorem neg (hf : Funded v e p f) : Funded v e p (-f) where
  row i := (hf.row i).neg
  gain := by
    simpa only [neg_sub, Pi.neg_apply, neg_sub_neg] using hf.gain.neg

theorem sum {I : Type*} {s : Finset I} {f : I → Square → A}
    (h : ∀ i ∈ s, Funded v e p (f i)) : Funded v e p (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero h

end

theorem mul [Ring A] [PriceGroup A] [PriceMul A]
    (hf : Funded v e p f) (hg : Funded v e q g) : Funded v e (p+q) (f * g) where
  row i := (hf.row i).mul (hg.row i)
  gain := by
    have eq i : (f*g) (true,i) - (f*g) (false,i) =
        f (true,i) * (g (true,i) - g (false,i)) +
          (f (true,i) - f (false,i)) * g (false,i) := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
      rfl
    rw [eq, eq]
    apply PairPay.add
    · rw [add_assoc]
      exact (hf.row _).mul hg.gain
    · rw [add_right_comm]
      exact hf.gain.mul (hg.row _)

/-! Linear operations (for means and derivatives) -/

section

variable [Zoom] {X : Type} {S : (X → KC) → Prop} {d : ℝ}
  (L : (X → KC) → KC)
  (closed : ∀ {a b}, S a → S b → S (a-b))
  (sub : ∀ {a b}, S a → S b → L (a-b) = L a - L b)
  (bound : ∀ {p a}, S a → Price p a → Price (p-d) (L a))
include closed sub bound

private theorem linear_row {a b} (ha : S a) (hb : S b)
    (h : ∀ x, PairPay e p (a x) (b x)) : PairPay e (p-d) (L a) (L b) where
  left := bound ha (fun x => (h x).left)
  right := bound hb (fun x => (h x).right)
  diff := by
    rw [← sub ha hb, sub_add_eq_add_sub]
    exact bound (closed ha hb) (fun x => (h x).diff)

theorem linear {f : Square → X → KC} (hf : ∀ a, S (f a))
    (h : ∀ x, Funded v e p (fun a => f a x)) :
    Funded v e (p-d) (fun a => L (f a)) where
  row i := linear_row L closed sub bound (hf _) (hf _) (fun x => (h x).row i)
  gain := by
    rw [← sub (hf _) (hf _), ← sub (hf _) (hf _), sub_add_eq_add_sub]
    exact linear_row L closed sub bound
      (closed (hf _) (hf _)) (closed (hf _) (hf _)) (fun x => (h x).gain)

end

variable [Zoom] {w : ℝ}

theorem deriv [ArcTheory] {X T : Type}
    [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] [Reps X T]
    {f : Square → X → KC} (hu : ∀ a, UniformZ w (f a))
    (h : ∀ x, Funded v e p (fun a => f a x))
    (x : X) {u : X} (hu0 : Price 0 u) :
    Funded v e (p-w) (fun a => difZ (f a) x u) := by
  refine linear (fun a => difZ a x u) (fun ha hb => UniformZ.sub' ha hb) ?_ ?_ hu h
  · intro a b ha hb
    exact (((ha.holAt x).hasDifZ u).sub ((hb.holAt x).hasDifZ u)).difZ
  · intro q a ha hp
    simpa only [add_zero] using ha.price_difZ hp hu0 x

theorem avg [RawTheory] {α : Type} {ι : α → Type} [LinearOrder α] [Finite α]
    [∀ i, Finite (ι i)]
    {f : Square → Scalar ι} (hu : ∀ a, UniformZ w (f a))
    (h : ∀ z, Funded v e p (fun a => f a z))
    (x : K4) :
    Funded v e p (fun a => mean (f a) x) := by
  rw [← sub_zero p]
  refine linear (fun a => mean a x) (fun ha hb => UniformZ.sub ha hb) ?_ ?_ hu h
  · intro a b _ _
    rw [mean, Clocks.before_sub]
    rfl
  · intro q a ha hp
    rw [sub_zero]
    exact ha.before_price hp _ _

end Funded

/-! ### Graded arithmetic with square prices -/

variable [Zoom] {σ : Type} [Finite σ] {w v e : ℝ}

def Costed (t : Tariff σ) (w v e : ℝ) (k : ℕ) (f : Square → Series σ KC) : Prop :=
  ∀ ⦃d⦄, d ∈ t.D → Funded v e (t.base d - k*w) (fun a => f a d)

namespace Costed

variable {t : Tariff σ} {k : ℕ} {f : Square → Series σ KC}

theorem scalar {c : KC} (hc : Price (-(k*w)) c) :
    Costed t w v e k (fun _ => Series.C c) := by
  intro d _
  refine .const ?_
  rw [Series.C_apply]
  split
  · subst d
    rwa [Tariff.base_zero, zero_sub]
  · exact Price.zero

/-- Polynomial relation with fee in multiples of `w`. Left side dummy. -/
def arith (ht : t.Balanced) (hr : 0 ≤ t.reserve) (hw : 0 ≤ w)
    (v e : ℝ) : EE.Rel KC (Square → Series σ KC) where
  r k _ := Costed t w v e k
  mono h hl _ hd := (h hd).mono (by gcongr)
  add h h' _ hd := (h hd).add (h' hd)
  neg h _ hd := (h hd).neg
  zero _ _ := Funded.zero
  one := by
    change Costed _ _ _ _ _ (fun _ => 1)
    rw [← map_one Series.C]
    exact scalar (by rw [Nat.cast_zero, zero_mul, neg_zero]; exact Price.one)
  half := by
    have eq : (EE.half : Square → Series σ KC) = fun _ => Series.C EE.half := by
      funext a
      rw [EE.map_half]
      exact EE.map_half (Pi.evalRingHom (fun _ => Series σ KC) a)
    rw [eq]
    exact scalar (by rw [Nat.cast_zero, zero_mul, neg_zero]; exact price_half)
  mul {p q a b f g} h h' d hd := by
    have eq : (fun x => (f*g) x d) = ∑ k ∈ d.split, fun x => f x k.1 * g x k.2 := by
      funext x
      rw [Pi.mul_apply, Series.mul_apply, Finset.sum_apply]
    rw [eq]
    refine .sum fun k hk => ?_
    refine ((h (ht.down.mem hd (MI.fst_le hk))).mul
      (h' (ht.down.mem hd (MI.snd_le hk)))).mono ?_
    rw [← MI.mem_split.mp hk] at hd ⊢
    rw [Nat.cast_add, add_mul, sub_add_sub_comm]
    gcongr
    exact ht.subadd hr hd

section

omit [Finite σ]

theorem discount (hf : Costed t w v e k f) (hw : 0 ≤ w) :
    Costed (t.shift (-(5*w))) w v e k f := by
  intro d hd
  refine (hf hd).mono ?_
  by_cases hz : d = 0
  · simp [hz]
  rw [Tariff.base_of_ne _ hz, Tariff.base_of_ne _ hz]
  change t.p d + -(5*w) - _ ≤ _
  linarith only [hw]

theorem cancel (hf : Costed t w v e 5 f) (hz : ∀ a, f a 0 = 0) :
    Costed (t.shift (-(5*w))) w v e 0 f := by
  intro d hd
  by_cases h : d = 0
  · subst d
    simp_rw [hz]
    exact Funded.zero
  refine (hf hd).mono ?_
  rw [Tariff.base_of_ne _ h, Tariff.base_of_ne _ h]
  change t.p d + -(5*w) - _ ≤ _
  push_cast
  linarith only

theorem charge (hf : Costed (t.shift (-(5*w))) w v e 5 f) (hw : 0 ≤ w) :
    Costed t w v e 10 f := by
  intro d hd
  refine (hf hd).mono ?_
  push_cast
  by_cases h : d = 0
  · rw [h, Tariff.base_zero, Tariff.base_zero]
    linarith only [hw]
  rw [Tariff.base_of_ne _ h, Tariff.base_of_ne _ h]
  change _ ≤ t.p d + -(5*w) - _
  linarith only

end

variable {α : Type} {ι : α → Type}

abbrev mat (t : Tariff σ) (w v e : ℝ) (k : ℕ) (z : Clocks ι × K4)
    (g : Square → Meter σ ι) : Prop :=
  ∀ i j, Costed t w v e k (fun a => pack (g a) z i j)

/-- Through the formal inverse and volume iterations. Spend
`5*w` of reserve to make the determinant ratio cost-free. -/
theorem inverse (ht : t.Modest w) {g : Square → Meter σ ι} {z}
    (hg : mat t w v e 1 z g)
    {b : KM} (hb : Background w b) (hz : ∀ a, g a 0 z = b) :
    mat t w v e 10 z (fun a => upper (g a)) ∧
    Costed t w v e 10 (fun a => point (volume (g a)) z) := by
  let R := arith ht.toBalanced ht.nonneg ht.width v e
  let u := t.shift (-(5*w))
  have hu : 0 ≤ u.reserve := by
    change 0 ≤ t.reserve + -(5*w)
    linarith only [ht.bound, ht.width]
  let S := arith (ht.toBalanced.shift _) hu ht.width v e

  let B := Matrix.of (fun i j a => pack (g a) z i j)
  let I (_ : Square) : Series σ KC := Series.C b.det⁻¹
  let V (_ : Square) : Series σ KC := Series.C (KC.sqrt (-b.det))
  have rb : R.mat 1 0 B := hg
  have ri : R.r 1 0 I :=
    scalar (by rw [Nat.cast_one, one_mul]; exact hb.price_inv_det)
  have sb : S.mat 1 0 B := fun i j => discount (rb i j) ht.width
  have si : S.r 1 0 I := discount ri ht.width
  have sv : S.r 5 0 V :=
    scalar ((hb.price_root ht.width).mono (by push_cast; linarith only [ht.width]))
  have sd : Costed u w v e 0 (I * B.det - 1) := by
    have rd := R.det rb
    rw [Fintype.card_fin] at rd
    refine cancel (R.sub (R.mul ri rd) (R.mono R.one (by decide))) fun a => ?_
    have eq : B.det a = (pack (g a) z).det :=
      (EE.Rel.eval a).det (p := 0)
        (g := B) (g' := pack (g a) z) (fun _ _ => rfl)
    rw [Pi.sub_apply, Pi.mul_apply, Pi.one_apply, eq]
    rw [Series.sub_apply, Series.mul_apply_zero, Series.one_apply_zero, Series.det_zero]
    change Series.C (σ := σ) _ 0 * (g a 0 z).det - 1 = 0
    rw [Series.C_zero, hz, inv_mul_cancel₀ hb.det_ne, sub_self]

  constructor
  · have hi k := S.invMIt_fee k si sb sd
    intro i j d hd
    simp only [pack_apply, upper_apply]
    simp_rw [hz]
    suffices h : Costed u w v e 5
        (fun a => Series.invMIt d.size (I a) (pack (g a) z) i j) from
      by exact charge h ht.width hd
    have hk := hi d.size
    rw [Fintype.card_fin] at hk
    refine S.family (hk i j) fun a => ?_
    apply (EE.Rel.eval a).invMIt <;> (repeat' intro) <;> rfl

  · let H (_ : Square) : Series σ KC := Series.C EE.half
    have sh : S.r 0 0 H :=
      scalar (by rw [Nat.cast_zero, zero_mul, neg_zero]; exact price_half)
    intro d hd
    simp only [point_apply, volume_apply]
    simp_rw [hz]
    suffices h : Costed u w v e 5
        (fun a => Series.volMIt d.size (H a) (I a) (V a) (pack (g a) z)) from
      by exact charge h ht.width hd
    refine S.family (S.volMIt_fee (di := 0) (di' := I) (g := 0) (g' := B) d.size sh sv sd)
      (fun a => ?_)
    apply (EE.Rel.eval a).volMIt <;> (repeat' intro) <;> rfl

/-! ### Squares of paths -/

def Clear (t : Tariff σ) (w v e : ℝ) (k : ℕ) (g : Square → K → Meter σ ι) : Prop :=
  ∀ u z, mat t w v e k z (fun a => g a u)

def Line (t : Tariff σ) (w : ℝ) (g : Square → K → Meter σ ι) : Prop :=
  ∀ a i j θ, ∀ d ∈ t.D,
    (∀ x, UniformZ w (fun u => g a u d (θ,x) i j)) ∧
    ∀ u, UniformZ w (fun x => g a u d (θ,x) i j)

variable {g : Square → K → Meter σ ι}

omit [Finite σ] in
theorem mat_mono {z} {g : Square → Meter σ ι} {k'}
    (hw : 0 ≤ w) (h : mat t w v e k z g) (hl : k ≤ k') :
    mat t w v e k' z g :=
  fun i j _ hd => (h i j hd).mono (by gcongr)

variable [ArcTheory]

omit [Finite σ] in
theorem Clear.delta (h : Clear t w v e k g) (hl : Line t w g) (z) :
    mat t w v e (k+1) z (fun a => dMeter (g a)) := by
  intro i j d hd
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub]
  exact Funded.deriv (fun a => (hl a i j z.1 d hd).1 z.2)
    (fun u => h u z i j hd) 0 Price.one

omit [Finite σ] in
theorem Clear.dx (h : Clear t w v e k g) (hl : Line t w g) (m) :
    Clear t w v e (k+1) (fun a u => dxMeter m (g a u)) := by
  intro u z i j d hd
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub]
  have hv : Price 0 (Pi.single m 1 : K4) := by
    intro k
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  exact Funded.deriv (fun a => (hl a i j z.1 d hd).2 u)
    (fun x => h u (z.1,x) i j hd) z.2 hv

theorem Clear.forward (ht : t.Modest w) {Λ : KC} (hΛ : Price (-w) Λ)
    (h : Clear t w v e 1 g) (hl : Line t w g)
    (hd : ∀ k, Line t w (fun a u => dxMeter k (g a u)))
    {z} {b : KM} (hb : Background w b) (hz : ∀ a, g a 0 0 z = b) :
    Costed t w v e 60 (fun a => point (lagr Λ (g a 0)) z) ∧
    ∀ m, Costed t w v e 60 (fun a => point (theta (g a) m) z) := by
  let R := arith ht.toBalanced ht.nonneg ht.width v e
  have done {dummy G F} (hG : R.r 60 dummy G) (eq : ∀ a, F a = G a) : Costed t w v e 60 F :=
    (funext eq).symm ▸ (show Costed t w v e 60 G from hG)
  have inv := inverse ht (h 0 z) hb hz
  have rh : R.r 10 0 (fun a => point (volume (g a 0)) z) := inv.2
  have ru : R.mat_pi 10 0 (fun a => pack (upper (g a 0)) z) := inv.1
  let dg a i := pack (dxMeter i (g a 0)) z
  have rd i : R.mat_pi 10 0 (fun a => dg a i) :=
    mat_mono ht.width (h.dx hl i 0 z) (by decide)
  constructor
  · have rl : R.r 10 0 (fun _ => Series.C Λ) :=
      scalar (hΛ.mono (by push_cast; linarith only [ht.width]))
    let ddg a i j := pack (dxMeter i (dxMeter j (g a 0))) z
    have rdd i j : R.mat_pi 10 0 (fun a => ddg a i j) :=
      mat_mono ht.width ((h.dx hl j).dx (hd j) i 0 z) (by decide)
    refine done (R.lagr_pi rl rh ru (dg := fun _ => 0) (dg' := dg)
      (ddg := fun _ _ => 0) (ddg' := ddg) rd rdd) (fun _ => ?_)
    exact lagr_point ..
  · intro m
    let dh a i := pack (dMeter (fun u => dxMeter i (g a u))) z
    have ra : R.mat_pi 10 0 (fun a => pack (dMeter (g a)) z) :=
      mat_mono ht.width (h.delta hl z) (by decide)
    have rda i : R.mat_pi 10 0 (fun a => dh a i) :=
      mat_mono ht.width ((h.dx hl i).delta (hd i) z) (by decide)
    refine done (R.boundary_pi rh ru (dg := fun _ => 0) (dg' := dg)
      (dh := fun _ => 0) (dh' := dh) rd ra rda m) (fun _ => ?_)
    exact theta_point ..

end Costed

/-! ### Feeding the prices -/

variable {s : Studio} {p : MI (s.Tag σ) → ℝ} {d : MI (s.Tag σ)}

theorem premium_zero (h : s.Budget p) : s.Premium p 0 := by
  intro i hi
  rw [add_zero]
  exact h.wave hi

private theorem refl_shift (t : s.Take σ) (p e) : t.Shift t p e where
  sky := rfl
  g := by rw [sub_self]; exact fun _ _ _ => Price.zero
  f _ := by rw [sub_self]; exact Price.zero

private theorem ysum (t : s.Take σ) (d) :
    t.h d - t.meter d = ∑ a, t.y a d := by
  rw [Take.h_stitch, stitch_apply, add_sub_cancel_left]

variable [Logic.Theory]

section

variable [BonusTheory]

private theorem feed (ws : s.Works) {t t' : s.Take σ} (ft : t.Fine) (ft' : t'.Fine)
    (pay : t.Paid p) (pay' : t'.Paid p) (hv : s.Premium p v)
    (sh : t.Shift t' p e) (z i j) (hd : d.size ≤ s.cap) :
    Funded v e ((s.tariff p).base d - s.w)
      (fun a => cloth a.1 (cond a.2 t' t) d z i j) := by
  by_cases h : d = 0
  · subst d
    rw [Tariff.base_zero, zero_sub]
    have eq (a : Square) :
        cloth a.1 (cond a.2 t' t) 0 z = s.venue t.sky z.2 := by
      rw [cloth_zero, Take.meter_apply]
      rcases a with ⟨_,_|_⟩
      · exact congrFun ft.head _
      · rw [sh.sky]
        exact congrFun ft'.head _
    simp_rw [eq]
    exact .const ((ws.venue_background _ _).price i j)

  rw [Tariff.base_of_ne _ h]
  let q := p d + s.fee
  have hq : q - s.w ≤ q := sub_le_self _ ws.w_pos.le
  refine ⟨?_,?_⟩
  · intro b
    refine PairPay.mono ?_ hq
    cases b
    · exact ⟨pay.g hd h z.2 i j, pay'.g hd h z.2 i j, sh.g hd h z.2 i j⟩
    · refine ⟨?_, ?_, (ws.lip ft ft' pay pay' sh).h hd h z i j⟩
      · rw [← add_zero q]; exact (ws.payoff ft pay).h hd h z i j
      · rw [← add_zero q]; exact (ws.payoff ft' pay').h hd h z i j
  · have k : PairPay e (q-s.w+v) (t.h d - t.meter d) (t'.h d - t'.meter d) := by
      rw [ysum, ysum]
      refine .sum fun a _ => ?_
      have l : q-s.w+v ≤ q+v := by gcongr
      refine ⟨((ws.bonus ft pay hv).1 a hd h).mono l,
        ((ws.bonus ft' pay' hv).1 a hd h).mono l, ?_⟩
      have eq : q-s.w+v+e = q + (v+e-s.w) := by ring
      rw [eq]
      exact (ws.bonus_lip ft ft' pay pay' sh hv).1 a hd h
    exact ⟨k.left z i j, k.right z i j, k.diff z i j⟩

end

variable {β ρ : Type} [Finite ρ] {r : s.Scene σ β ρ}
  {i : ρ} {j : Seat β ρ}

private def slide (r : s.Scene σ β ρ) (i : ρ) (j : Seat β ρ) (u : K) :=
  r (shift i j u)

private def square (t t' : K → s.Take σ) (a : Square) (u : K) :=
  cloth a.1 (cond a.2 (t' u) (t u))

section

variable {β' ρ' : Type} [Finite ρ'] {r' : s.Scene σ β' ρ'}
  {i' : ρ'} {j' : Seat β' ρ'}

local notation "G" => square (slide r i j) (slide r' i' j')

variable (V : Valid r) (V' : Valid r')
include V V'

private theorem pair_line (p : MI (s.Tag σ) → ℝ) (k : Option (Fin 4)) :
    Costed.Line (s.tariff p) s.w (fun a u => field (G a u) k) := by
  rintro ⟨o,_|_⟩ b c θ d hd
  · have h := (V.span o).jet hd (k,b,c)
    exact ⟨fun x => h.line i j (θ,x), fun u => (h.seat (shift i j u)).fix_fst θ⟩
  · have h := (V'.span o).jet hd (k,b,c)
    exact ⟨fun x => h.line i' j' (θ,x), fun u => (h.seat (shift i' j' u)).fix_fst θ⟩

variable [BonusTheory]
  (pay : ShiftPaid r i j p) (pay' : ShiftPaid r' i' j' p)
  (sh : ∀ u, (r (shift i j u)).Shift (r' (shift i' j' u)) p e)
include pay pay' sh

private theorem pair_clear (hv : s.Premium p v) :
    Costed.Clear (s.tariff p) s.w v e 1 G := by
  intro u z a b d hd
  rw [Nat.cast_one, one_mul]
  exact feed V.works (V.fine.at_seat _) (V'.fine.at_seat _)
    (pay u) (pay' u) hv (sh u) z a b hd

variable [ArcTheory] [TransferTheory] [FilterTheory] [RawTheory]

private theorem mean_fee (hd : d.size ≤ s.cap) (hv : s.Premium p v) (x m) :
    PairPay e (quote s p d) (act (r j) d x) (act (r' j') d x) ∧
    PairPay e (quote s p d) (B r i j d x m) (B r' i' j' d x m) ∧
    PairPay e (quote s p d) (bare r i j d x m) (bare r' i' j' d x m) ∧
    PairPay e (quote s p d + v) (bonus r i j d x m) (bonus r' i' j' d x m) := by
  have h := pair_clear V V' pay pay' sh hv
  have ht := ((pay 0).budget.valid V.works.toSpecs).modest
  have hz z (a : Square) : G a 0 0 z = s.venue (r (shift i j 0)).sky z.2 := by
    unfold square
    rw [cloth_zero, Take.meter_apply]
    rcases a with ⟨_,_|_⟩
    · exact congrFun (V.fine.head _) _
    · rw [(sh 0).sky]
      exact congrFun (V'.fine.head _) _
  have fees z := h.forward ht V.works.price_Λ
    (pair_line V V' p none) (fun k => pair_line V V' p (some k))
    (V.works.venue_background _ _) (hz z)
  have l : quote s p d ≤ (s.tariff p).base d - (60:ℕ)*s.w := by
    change (s.tariff p).base d - 1000*s.w ≤ _
    push_cast
    linarith only [V.works.w_pos]
  have A : Funded v e (quote s p d) (fun a => mean (lagr s.Λ (G a 0) d) x) := by
    refine Funded.avg (w := s.w) ?_ (fun z => ((fees z).1 hd).mono l) x
    rintro ⟨o,_|_⟩
    · exact ((V.span o).lagr hd).seat (shift i j 0)
    · exact ((V'.span o).lagr hd).seat (shift i' j' 0)
  have T : Funded v e (quote s p d) (fun a => mean (theta (G a) m d) x) := by
    refine Funded.avg (w := s.w) ?_ (fun z => ((fees z).2 m hd).mono l) x
    rintro ⟨o,_|_⟩
    · exact (V.theta_span hd o i m).seat j
    · exact (V'.theta_span hd o i' m).seat j'
  refine ⟨?_, T.row true, T.row false, T.gain⟩
  rw [← shift_zero i j, ← shift_zero i' j']
  exact A.row true

theorem Valid.lip (hd : d.size ≤ s.cap) :
    Diff r i j d r' i' j' p e := by
  have fees {v} := mean_fee (v := v) V V' pay pay' sh hd
  have free := fees (premium_zero (pay 0).budget)
  exact ⟨fun x => (free x 0).1.diff,
    fun x m => (free x m).2.1.diff, fun x m => (free x m).2.2.1.diff,
    fun hv x m => (fees hv x m).2.2.2.diff⟩

end

variable [BonusTheory] [ArcTheory] (V : Valid r) (pay : ShiftPaid r i j p)
include V pay

theorem Valid.price [TransferTheory] [FilterTheory] [RawTheory]
    (hd : d.size ≤ s.cap) : Receipt r i j d p := by
  have fees {v} := mean_fee (v := v) V V pay pay (fun _ => refl_shift _ _ 0) hd
  have free := fees (premium_zero (pay 0).budget)
  exact ⟨fun x => (free x 0).1.left,
    fun x m => (free x m).2.1.left, fun x m => (free x m).2.2.1.left,
    fun hv x m => (fees hv x m).2.2.2.left⟩

/-- Fees on the passive derivative itself, also used in evaluation. -/
theorem Valid.delta_fee (hd : d.size ≤ s.cap) :
    (∀ o, Price ((s.tariff p).base d - 2*s.w) (dMeter (path r o i j) d)) ∧
    ∀ ⦃v⦄, s.Premium p v →
      Price ((s.tariff p).base d - 2*s.w + v)
        (dMeter (path r true i j) d - dMeter (path r false i j) d) := by
  have fees {v} (hv : s.Premium p v) z :=
    (pair_clear V V pay pay (fun _ => refl_shift _ _ 0) hv).delta (pair_line V V p none) z
  rw [show (2:ℝ) = ↑(1+1:ℕ) by norm_num]
  have free := fees (premium_zero (pay 0).budget)
  exact ⟨fun o z a b => ((free z a b hd).row o).left,
    fun _ hv z a b => (fees hv z a b hd).gain.left⟩

theorem Valid.delta_dx_fee (hd : d.size ≤ s.cap) o k :
    Price ((s.tariff p).base d - 3*s.w)
      (dMeter (fun u => dxMeter k (path r o i j u)) d) := by
  have hc := pair_clear V V pay pay (fun _ => refl_shift _ _ 0)
    (premium_zero (pay 0).budget)
  rw [show (3:ℝ) = ↑(1+1+1:ℕ) by norm_num]
  intro z a b
  exact (((hc.dx (pair_line V V p none) k).delta
    (pair_line V V p (some k)) z a b hd).row o).left

end

/-! ## Tape transfer for the action at waveless degrees

Here no recording hypothesis or even movement closure is needed.
Use an intersection grammar, requiring clock independence and
directly recording tape membership. Also keep qualitative global
boundedness to simplify the proof for spacetime derivatives.
-/

open ZoomCalc Logic D D.Studio
open scoped Classical

variable [Zoom] {s : Studio} {σ β ρ : Type} [Finite σ]
  {r : s.Scene σ β ρ}

variable {F : s.Frame σ β ρ}
  {π : Seat β ρ → Sky} {P : Tape (s.Tag σ) β ρ}
  (sound : Track.Sound {s.air with move := ∅} π (s.domain σ) P)

private abbrev Family (s : Studio) (β ρ : Type) :=
  Seat β ρ → Scalar s.tune.key

private def view (f : Family s β ρ) : Strip β ρ :=
  fun b z => f (b,z.1) (0,z.2)

private structure Meet (F : s.Frame σ β ρ) (P : Tape (s.Tag σ) β ρ)
    (d) (f : Family s β ρ) : Prop where
  good : F.G d f
  free (j) : Clocks.Free Set.univ (f j)
  tape : P d (view f)
  bound : ∃ p, Price p f

include sound

private theorem meet_const {c : KC} (hc : F.G 0 (fun _ _ => c)) :
    Meet F P 0 (fun _ _ => c) := by
  obtain ⟨p,h⟩ := exists_price c
  exact ⟨hc, fun _ _ _ _ _ _ => rfl, sound.coeffs.const c, p, fun _ _ => h⟩

variable [ArcTheory]

open Filter in
private theorem dx_view {w : ℝ} {d} {f : Family s β ρ}
    (hd : d.size ≤ s.cap)
    (ht : P d (view f))
    (hu : ∀ j, UniformZ w (f j))
    (hb : ∃ p, Price p f) (i : Fin 4) :
    P d (view (fun j => dx i (f j))) := by
  obtain ⟨p,hp⟩ := hb
  obtain ⟨a,ha⟩ := sound.translate
  let e : K4 := Pi.single i 1
  have he : Price 0 e := by
    intro k
    unfold e
    rw [Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero

  let t (n : ℕ) := mon (max a n)
  let shift (n : ℕ) := Strip.shift (t n • e) (view f)
  have S := sound.stable hd
  refine S.lim (F := fun n => KC.ofK ((t n)⁻¹) • (shift n - view f)) ?_ ?_
  · intro b q r
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop w),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (q-p+2*w))]
      with n h0 h1 z _
    let g := freeze (f (b,z.1)) 0
    have line : UniformZ w (fun u : K => g (z.2 + u • e)) := by
      have h : UniformZ w (fun u : K => z.2 + u • e) :=
        .add' (.const _) (.ksmul .id (.const _))
      refine ((hu (b,z.1)).fix_fst 0).comp h fun u v hv => ?_
      rw [mem_disc, add_sub_add_left_eq_sub, ← sub_smul]
      obtain ⟨q,hq,hp⟩ := mem_disc.mp hv
      exact ⟨q+0, by rwa [add_zero], hp.smul he⟩
    have hm := le_max_right a (n:ℝ)
    have k := slope_price line (fun _ => hp _ _) (h0.trans_le hm)
    rw [difZ_line, zero_smul, add_zero] at k
    exact k.mono (by linarith only [hm,h1])
  · intro n
    refine S.smul _ (S.sub (ha hd ht _ ?_) ht)
    exact ((ExactPrice.mon _).price.smul he).mono (by rw [add_zero]; exact le_max_left ..)

variable [RawTheory]

private theorem meet_master {D} (down : MI.Down D)
    (sub : D ⊆ s.domain σ) (M : Master (s.domain σ) F.G F.w) :
    Master D (Meet F P) F.w := by
  have zero {d} (hd : d ∈ D) : Meet F P d 0 :=
    ⟨M.zero (sub hd), fun _ => .zero, (sound.stable (sub hd)).zero, 0, Price.zero⟩
  refine {
    down := down
    uniform := fun hd hf => M.uniform (sub hd) hf.good
    zero := zero
    one := meet_const sound M.one
    half := meet_const sound M.half
    neg := ?_, add := ?_, mul := ?_, dx := ?_, mean := ?_, proj := ?_, lim := ?_
  }
  · intro d f hd hf
    obtain ⟨p,hp⟩ := hf.bound
    exact ⟨M.neg (sub hd) hf.good, fun j => (hf.free j).neg,
      (sound.stable (sub hd)).neg hf.tape, p, hp.neg⟩
  · intro d f g hd hf hg
    obtain ⟨p,hp⟩ := hf.bound
    obtain ⟨q,hq⟩ := hg.bound
    exact ⟨M.add (sub hd) hf.good hg.good, fun j => (hf.free j).add (hg.free j),
      (sound.stable (sub hd)).add hf.tape hg.tape, min p q,
      (hp.mono (min_le_left ..)).add (hq.mono (min_le_right ..))⟩
  · intro d e f g hd hf hg
    obtain ⟨p,hp⟩ := hf.bound
    obtain ⟨q,hq⟩ := hg.bound
    exact ⟨M.mul (sub hd) hf.good hg.good, fun j => (hf.free j).mul (hg.free j),
      sound.mul (sub hd) hf.tape hg.tape, p+q, hp.mul hq⟩
  · intro d f hd hf i
    obtain ⟨p,hp⟩ := hf.bound
    have u := M.uniform (sub hd) hf.good
    refine ⟨M.dx (sub hd) hf.good i, ?_,
      dx_view sound (sub hd) hf.tape u hf.bound i, p-F.w,
      fun j => (u j).dx_price (hp j) i⟩
    intro j a ha θ t x
    unfold dx freeze
    simp only [hf.free j a ha θ t]
  · intro d f hd hf
    simp_rw [fun j => (hf.free j).before_eq]
    exact hf
  · intro d f hd hf a
    have eq j s : Clocks.before s (f j) = f j :=
      ((hf.free j).mono (Set.subset_univ s)).before_eq
    simp_rw [Clocks.proj_eq, eq, sub_self]
    exact zero hd
  · intro d v f hd hv h
    refine ⟨M.lim (sub hd) (fun n => (hv n).good) h, ?_, ?_, ?_⟩
    · intro j a ha θ t x
      have c z : Convs (fun n => v n j z) (f j z) :=
        fun p => (h p).mono (fun _ hp => hp j z)
      refine (c _).uniq ?_
      simp_rw [fun n => (hv n).free j a ha θ t x]
      exact c _
    · refine (sound.stable (sub hd)).lim ?_ (fun n => (hv n).tape)
      exact fun _ p _ => (h p).mono (fun _ hp _ _ => hp _ _)
    · obtain ⟨n,hn⟩ := (h 0).exists
      obtain ⟨p,hp⟩ := (hv n).bound
      refine ⟨min p 0, ?_⟩
      have k := (hp.mono (min_le_left ..)).sub (hn.mono (min_le_right ..))
      rwa [sub_sub_cancel] at k

omit sound

/-- At waveless degrees the action goes on tape given even
movement-free soundness (no record required). -/
theorem Valid.tape_act_quiet [Finite ρ] [BonusTheory] (V : Valid r)
    (sound : Track.Sound {s.air with move := ∅} π (s.domain σ) P)
    (hr : r.Script π P) {d} (hd : d.size ≤ s.cap) (h : s.count s.wave d = 0) :
    P d (fun b z => act (r (b,z.1)) d z.2) := by
  obtain ⟨F,H⟩ := V.works.session σ V.mild
  have A := H.ready _ V.fine (fun _ => rfl)
  let D := {e | e ≤ d}
  have down : MI.Down D := ⟨show (0 : MI (s.Tag σ)) ≤ d from zero_le,
    fun {_} {_} h k => k.trans h⟩
  have sub : D ⊆ s.domain σ := fun _ he => s.down_domain.mem hd he
  have master := meet_master (F := F) sound down sub
    (by rw [← H.degrees]; exact A.works.master)
  have hΛ : Meet F P 0 (fun _ _ => s.Λ) := meet_const sound (by
    simpa only [Take.loom, V.works.loom_Λ] using A.works.lambda)
  have cloud (e) (he : e ∈ D) (j) : (r j).h e = (r j).meter e := by
    have cz : s.count s.wave e = 0 :=
      Nat.eq_zero_of_le_zero ((s.count_mono _ he).trans_eq h)
    rw [Take.h_stitch, stitch_apply]
    simp only [(V.works.no_wave (V.fine.at_seat j) (sub he) cz).1, Finset.sum_const_zero, add_zero]
  have head j z : (r j).meter 0 z = s.venue (π j) z.2 := by
    rw [Take.meter_apply, hr.fine.head, hr.sky]
    rfl
  have bg j z : Background s.w ((r j).meter 0 z) := by
    rw [head]
    exact V.works.venue_background _ _
  have fit : Fits D (Meet F P) (fun j => (r j).h) := by
    constructor
    · intro e he
      simp_rw [cloud e he]
      have inF := H.mem_iff.mpr (sub he)
      intro a b
      obtain ⟨p,hp⟩ := A.ground.bounded inF
      exact ⟨A.ground.fits.ok inF a b, fun _ _ _ _ _ _ => rfl, hr.g (sub he) a b,
        p, fun j z => hp j z a b⟩
    · simp_rw [Take.h_zero]
      refine ⟨A.ground.fits.det, fun _ _ _ _ _ _ => rfl, ?_,
        -s.w, fun j z => (bg j z).price_inv_det⟩
      simp_rw [head]
      exact sound.signal V.works.det_cue
    · simp_rw [Take.h_zero]
      refine ⟨A.ground.fits.vol, fun _ _ _ _ _ _ => rfl, ?_,
        -(2*s.w), fun j z => (bg j z).price_root V.works.w_pos.le⟩
      simp_rw [head]
      exact sound.signal V.works.vol_cue
  have hd' : d ∈ D := le_refl d
  exact (master.mean hd' ((cover master fit hΛ).lagr hd')).tape

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ward
