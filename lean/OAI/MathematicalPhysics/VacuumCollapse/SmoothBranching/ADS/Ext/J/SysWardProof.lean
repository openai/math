module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.JSysWardAffine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Eval

/-!
# Proof of the Ward tool

Complements the joint width, price and tape arguments in
`Ward.Envelope`. See `Ward.Core` for context.

* Localization: compare paths through a downward degree set,
  at germs (for each clock), allowing also conjugation. Gives
  `no_restore`, `no_wave` and `mirror`.
* Freeze clocks and reduce to formal EE identities of smooth
  metric sectors: first variation and affine covariance. Do
  this first without truncation (namespace `Full`). Then use
  localization to argue as if all the high coefficients were
  nice (and respecting any symmetry, etc.); see
  `Blade.variation` and `Blade.cov`.
* Evaluation: prove `Actual`, i.e., the estimates for the bare
  boundary term and the actual Ward identity. Use the same
  cutoff matches as in evaluation of the formal densities.
  In the pairing, up to an error costed using restored-density
  smallness, pair just against the bare variation. The density
  there can then be averaged out.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section

section

open ZoomCalc D

namespace Ward

open Logic D.Studio Filter
open scoped Classical ComplexConjugate

variable [Zoom] {α : Type} {ι : α → Type} {σ : Type} [Finite σ]

/-! ## Germ comparison at fixed clocks -/

namespace Hand

structure Map (σ : Type) [Finite σ] where
  L : KC →ₐ[K] KC
  r : MI σ →+ MI σ
  invol : Function.Involutive r
  size (d) : (r d).size = d.size

variable (m : Map σ) {D : Set (MI σ)}

def rel (D : Set (MI σ)) (f g : Series σ KC) : Prop :=
  ∀ ⦃d⦄, d ∈ D → m.L (f d) = g (m.r d)

theorem base {a b : KC} (h : m.L a = b) : rel m D (Series.C a) (Series.C b) := by
  intro d _
  simp [Series.C_apply, map_eq_zero_iff _ m.invol.injective, apply_ite m.L, h]

def relation (down : MI.Down D) : EE.Rel (Series σ KC) (Series σ KC) where
  r _ := rel m D
  mono h _ := h
  zero _ _ := map_zero _
  neg h _ hd := by rw [Series.neg_apply, map_neg, h hd]; rfl
  add h h' _ hd := by rw [Series.add_apply, map_add, h hd, h' hd]; rfl
  one := by
    rw [← map_one Series.C]
    exact base m (map_one _)
  half := by
    rw [← EE.map_half (Series.C : KC →+* Series σ KC)]
    exact base m (EE.map_half _)
  mul h h' d hd := by
    let s (p : MI σ × MI σ) := (m.r p.1, m.r p.2)
    have sub (d : MI σ) (p) (hp : p ∈ d.split) : s p ∈ (m.r d).split :=
      MI.mem_split.mpr (by dsimp [s]; rw [← map_add, MI.mem_split.mp hp])
    have inv (p) : s (s p) = p := Prod.ext (m.invol _) (m.invol _)
    rw [Series.mul_apply, map_sum, Series.mul_apply]
    refine Finset.sum_nbij' s s (sub d) (by simpa [m.invol _] using sub (m.r d))
      (fun _ _ => inv _) (fun _ _ => inv _) (fun p hp => ?_)
    rw [map_mul, h (down.mem hd (MI.fst_le hp)), h' (down.mem hd (MI.snd_le hp))]

end Hand

def Joint (D : Set (MI σ)) (w : ℝ) (p : K → Meter σ ι) : Prop :=
  ∀ θ i j, ∀ ⦃d⦄, d ∈ D →
    UniformZ w (fun z : K × K4 => p z.1 d (θ,z.2) i j)

/-- For each frozen clock, joint regularity in path parameter
and spacetime; control of background and branch. -/
structure Blade (D : Set (MI σ)) (w : ℝ) (p : K → Meter σ ι) : Prop where
  joint : Joint D w p
  dx (k) : Joint D w (fun u => dxMeter k (p u))
  bg (u z) : Background w (p u 0 z)
  root (θ) : UniformZ w
    (fun z : K × K4 => KC.sqrt (-(p z.1 0 (θ,z.2)).det))

namespace Hand

variable (m : Map σ)

def Germ (D : Set (MI σ)) (θ θ' : Clocks ι) (x : K4) (p q : K → Meter σ ι) : Prop :=
  ∀ u i j, ∀ ⦃d⦄, d ∈ D →
    ∀ᶠ y in nhdsZ x, m.L (p u d (θ,y) i j) = q u (m.r d) (θ',y) i j

variable {m} {D : Set (MI σ)} {θ θ'} {x} {p q : K → Meter σ ι}
  (down : MI.Down D) (h : Germ m D θ θ' x p q) {w : ℝ}
include h

namespace Germ

theorem mat (u) : (relation m down).mat 0 (pack (p u) (θ,x)) (pack (q u) (θ',x)) :=
  fun i j _ hd => by have v := of_eventually_nhdsZ (h u i j hd); exact v

variable [ArcTheory]

theorem dx (nice : Joint D w p) (k) :
    Germ m D θ θ' x (fun u => dxMeter k (p u)) (fun u => dxMeter k (q u)) := by
  intro u i j d hd
  filter_upwards [eventually_eventually_nhdsZ (h u i j hd)] with y hy
  exact (((nice θ i j hd).fix_fst u).holAt y |>.difZ_linear m.L.toLinearMap _).symm.trans
    (difZ_congr hy _)

theorem delta (nice : Joint D w p) :
    (relation m down).mat 0 (pack (dMeter p) (θ,x)) (pack (dMeter q) (θ',x)) := by
  intro i j d hd
  exact (((nice θ i j hd).fix_snd x).holAt 0 |>.difZ_linear m.L.toLinearMap _).symm.trans
    (difZ_congr (.of_forall fun u => h.mat down u i j hd) _)

include down

theorem compare (hp : Blade D w p) (root : ∀ a : KC, a.re < 0 →
      m.L (KC.sqrt (-a)) = KC.sqrt (-m.L a))
    {Λ} (hl : m.L Λ = Λ) {d} (hd : d ∈ D) :
    (∀ u, m.L (lagr Λ (p u) d (θ,x)) = lagr Λ (q u) (m.r d) (θ',x)) ∧
    ∀ k, m.L (theta p k d (θ,x)) = theta q k (m.r d) (θ',x) := by
  let R := relation m down
  have det u : m.L (p u 0 (θ,x)).det = (q u 0 (θ',x)).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j : 1
    have hh := of_eventually_nhdsZ (h u i j down.zero)
    rw [map_zero] at hh; exact hh
  have inv u : R.r 0 (Series.C (p u 0 (θ,x)).det⁻¹) (Series.C (q u 0 (θ',x)).det⁻¹) :=
    base m (by rw [map_inv₀, det])
  have up u : R.mat 0 (pack (upper (p u)) (θ,x)) (pack (upper (q u)) (θ',x)) := by
    intro i j e he
    rw [pack_apply, pack_apply, upper_apply, upper_apply, m.size]
    exact R.invMIt _ (inv u) (h.mat down u) i j he
  have vol u : R.r 0 (point (volume (p u)) (θ,x)) (point (volume (q u)) (θ',x)) := by
    intro e he
    rw [point_apply, point_apply, volume_apply, volume_apply, m.size]
    refine R.volMIt _ (base m (EE.map_half _)) (inv u) (base m ?_) (h.mat down u) he
    rw [root _ (hp.bg _ _).negative, det]
  have step := h.dx hp.joint
  constructor
  · intro u
    rw [← point_apply, ← point_apply, lagr_point, lagr_point]
    exact R.lagr (base m hl) (vol u) (up u) (fun k => (step k).mat down u)
      (fun k l => ((step l).dx (hp.dx l) k).mat down u) hd
  · intro k
    rw [← point_apply, ← point_apply, theta_point, theta_point]
    exact R.boundary (vol 0) (up 0) (fun k => (step k).mat down 0) (h.delta down hp.joint)
      (fun k => (step k).delta down (hp.dx k)) k hd

end Germ
end Hand

namespace Blade

variable {D : Set (MI σ)} {w : ℝ} {p : K → Meter σ ι}

omit [Finite σ] in
theorem mono {D'} (h : Blade D w p) (sub : D' ⊆ D) : Blade D' w p where
  joint θ i j _ hd := h.joint θ i j (sub hd)
  dx k θ i j _ hd := h.dx k θ i j (sub hd)
  bg := h.bg
  root := h.root

theorem local_eq [ArcTheory] (h : Blade D w p) (down : MI.Down D)
    {q : K → Meter σ ι} {θ θ' x}
    (eq : ∀ u, ∀ ⦃e⦄, e ∈ D → ∀ᶠ y in nhdsZ x, p u e (θ,y) = q u e (θ',y))
    {d} (hd : d ∈ D) (Λ) :
    (∀ u, lagr Λ (p u) d (θ,x) = lagr Λ (q u) d (θ',x)) ∧
    ∀ k, theta p k d (θ,x) = theta q k d (θ',x) := by
  let m : Hand.Map σ := ⟨AlgHom.id .., AddMonoidHom.id _, fun _ => rfl, fun _ => rfl⟩
  have he : Hand.Germ m D θ θ' x p q := by
    intro u i j e he
    filter_upwards [eq u he] with _ h
    rw [h]
    rfl
  exact he.compare down h (fun _ _ => rfl) (Λ := Λ) rfl hd

end Blade

/-! ## Localization for studio scenes -/

variable {s : Studio} {β ρ : Type} [Finite ρ] {r : s.Scene σ β ρ}
  {i : ρ} {j : Seat β ρ} {d : MI (s.Tag σ)}

namespace Valid

variable [Logic.Theory]

theorem blade (V : Valid r) (o i j) : Blade (s.domain σ) s.w (path r o i j) := by
  have bg u z : Background s.w (path r o i j u 0 z) := by
    rw [path, cloth_zero, Take.meter_apply, V.fine.head]
    exact V.works.venue_background _ _
  exact {
    joint := fun θ a b _ hd => (((V.span o).jet hd (none,a,b)).track i j).fix_fst θ
    dx := fun k θ a b _ hd => (((V.span o).jet hd (some k,a,b)).track i j).fix_fst θ
    bg := bg
    root := fun θ => by
      simp_rw [← fun u z => volume_zero (bg u z).det_ne]
      exact (((V.span o).volume s.down_domain.zero).track i j).fix_fst θ
  }

variable [ArcTheory]

theorem no_restore (V : Valid r) (hd : d.size ≤ s.cap) {x}
    (eq : ∀ t, ∀ ⦃e⦄, e ≤ d → ∀ θ,
      freeze ((r (shift i j t)).h e) θ =ᶠ[Cal.hood x] (r (shift i j t)).g e) :
    bonus r i j d x = 0 := by
  rw [bonus_apply, Pi.sub_apply, sub_eq_zero]
  funext m
  let D := {e | e ≤ d}
  have down : MI.Down D := ⟨show 0 ≤ d from zero_le, fun {_} {_} h k => k.trans h⟩
  have blade := (V.blade true i j).mono
    (show D ⊆ _ from fun _ he => s.down_domain.mem hd he)
  change mean (theta (path r true i j) m d) x = mean (theta (path r false i j) m d) x
  exact Clocks.before_congr fun θ _ =>
    (blade.local_eq down (q := path r false i j) (θ := θ) (θ' := θ) (x := x)
       (fun u _ he => eq u he θ) (show d ∈ D from le_refl d) 0).2 m

theorem no_wave [BonusTheory] (V : Valid r) (hd : d.size ≤ s.cap)
    (cz : s.count s.wave d = 0) (i j) : bonus r i j d = 0 := by
  funext x
  refine V.no_restore hd ?_
  intro t e he θ
  have z : s.count s.wave e = 0 :=
    Nat.eq_zero_of_le_zero ((s.count_mono _ he).trans_eq cz)
  have k := (V.works.no_wave (V.fine.at_seat (shift i j t)) (s.down_domain.mem hd he) z).1
  rw [Take.h_stitch, stitch_apply]
  simp only [k, Finset.sum_const_zero, add_zero]
  exact EventuallyEq.refl _ _

theorem mirror {β' ρ' : Type} [Finite ρ'] {r' : s.Scene σ β' ρ'}
    (V : Valid r) (V' : Valid r') {i' j'}
    (h : ∀ u, (r (shift i j u)).Pair (r' (shift i' j' u)))
    (hd : d.size ≤ s.cap) : Mirror r i j d r' i' j' := by
  let m : Hand.Map (s.Tag σ) := {
    L := { starRingEnd KC with commutes' := KC.conj_ofK }
    r := { toFun := s.flip, map_zero' := s.flip_zero, map_add' := s.flip_add }
    invol := V.works.flip_twice
    size := V.works.size_flip
  }
  have he o θ x : Hand.Germ m (s.domain σ) θ θ x (path r o i j) (path r' o i' j') := by
    intro u a b d hd
    refine .of_forall fun y => ?_
    cases o
    · exact (h u).g hd y a b
    · exact (V.works.pair (V.fine.at_seat _) (V'.fine.at_seat _) (h u)).h hd (θ,y) a b
  have root (a : KC) (ha : a.re < 0) : conj (KC.sqrt (-a)) = KC.sqrt (-conj a) := by
    have hp : 0 < (-a).re := by simpa
    symm
    refine KC.sqrt_eq (by simpa) (by rw [KC.conj_re]; exact KC.sqrt_re_pos hp) ?_
    rw [← map_pow, KC.sq_sqrt hp, map_neg]
  have eq o θ x := (he o θ x).compare s.down_domain (V.blade o i j) root
    (Λ := s.Λ) V.works.conj_Λ hd
  have avg {f g : Scalar s.tune.key} {x} (h : ∀ θ, conj (f (θ,x)) = g (θ,x)) :
      conj (mean f x) = mean g x := by
    change m.L.toLinearMap _ = _
    exact (Clocks.before_map_congr m.L.toLinearMap (fun θ _ => (h θ).symm)).symm
  have cur o x k : conj (current (path r o i j) d x k) =
      current (path r' o i' j') (s.flip d) x k :=
    avg fun θ => (eq o θ x).2 k
  refine ⟨fun x => ?_, cur true, cur false, fun x k => ?_⟩
  · apply avg
    intro θ
    have t := (eq true θ x).1 0
    rw [path_zero, path_zero] at t
    exact t
  · simp only [bonus_apply, Pi.sub_apply, map_sub]
    exact congrArg₂ (· - ·) (cur true x k) (cur false x k)

end Valid
end Ward
end

section
namespace Ward
open ZoomCalc Logic D D.Studio
open scoped Classical Matrix

variable [Zoom] {α : Type} {ι : α → Type} {σ : Type}

def Symmetric (D : Set (MI σ)) (p : K → Meter σ ι) : Prop :=
  ∀ u, ∀ ⦃d⦄, d ∈ D → ∀ z, (p u d z).IsSymm

/-! ## First variation and covariance via formal metric sectors -/

namespace Full

open EE hiding lagr boundary

variable (p : K → Meter σ ι) (θ : Clocks ι)

def g (u : K) : Formal.Tensor σ (Fin 4) K KC :=
  ⟨fun d => freeze (p u d) θ⟩

def head (u : K) (x : K4) : KC :=
  KC.sqrt (-(p u 0 (θ,x)).det)

variable [Finite σ]

def μ (u : K) : Formal.Scalar σ (Fin 4) K KC :=
  Formal.vol (g p θ u) (head p θ u)

omit [Finite σ] in
theorem passive (x : K4) :
    Formal.packM (Formal.timeDM (g p θ) 0) x = pack (dMeter p) (θ,x) := by
  ext i j d : 2
  exact Cal.dot_zoom (fun u => p u d (θ,x) i j) 0

variable {p} {w : ℝ} (hp : Blade Set.univ w p)
include hp

theorem vol (u x) :
    Formal.pack (μ p θ u) x = point (volume (p u)) (θ,x) := by
  rw [μ, Formal.pack_vol, point_volume (hp.bg u _).det_ne, EE.map_half]
  rfl

theorem up (u x) :
    Formal.packM (Formal.upper (g p θ u)) x = pack (upper (p u)) (θ,x) := by
  rw [Formal.packM_upper, pack_upper (hp.bg u _).det_ne]
  rfl

theorem lag (Λ u x) :
    Formal.pack (Formal.lagr (Series.C Λ) (μ p θ u) (g p θ u)) x =
      point (lagr Λ (p u)) (θ,x) := by
  rw [Formal.pack_lagr, vol θ hp, up θ hp, lagr_point]
  rfl

theorem den (Λ u x) :
    Formal.packM (Formal.density (Series.C Λ) (μ p θ u) (g p θ u)) x =
      pack (dens Λ (p u)) (θ,x) := by
  rw [Formal.packM_density, vol θ hp, up θ hp, pack_dens]
  rfl

omit [Finite σ] in
theorem metric (sp : Symmetric Set.univ p) (x) :
    Formal.JointMetric (g p θ) 0 x where
  nice d i j := Cal.niceJoint_zoom.mpr ((hp.joint θ i j (Set.mem_univ d)).holAt _)
  symm d := .of_forall fun _ => sp _ (Set.mem_univ d) _
  det_ne := (hp.bg _ _).det_ne

variable [Cal.ZoomTheory]

theorem jointVolume (sp : Symmetric Set.univ p) (x) :
    Formal.JointVolume (g p θ) (μ p θ) 0 x := by
  refine (metric θ hp sp x).jointVolume
    (b := head p θ) (Cal.niceJoint_zoom.mpr ((hp.root θ).holAt _)) ?_
  exact .of_forall fun z =>
    KC.sq_sqrt (by rw [KC.neg_re]; exact neg_pos.mpr (hp.bg z.1 (θ,z.2)).negative)

theorem bdy (x k) :
    Formal.packV (Formal.boundary (μ p θ 0) (g p θ 0)
      (Formal.timeDM (g p θ) 0)) x k = point (theta p k) (θ,x) := by
  have comm : Formal.packDM (Formal.timeDM (g p θ) 0) x =
      fun l => pack (dMeter (fun u => dxMeter l (p u))) (θ,x) := by
    funext l
    ext i j d : 2
    have h : Cal.niceJoint (fun u y => p u d (θ,y) i j) 0 x :=
      Cal.niceJoint_zoom.mpr ((hp.joint θ i j (Set.mem_univ d)).holAt _)
    exact (Cal.dot_D h l).symm.trans (Cal.dot_zoom _ _)
  rw [Formal.packV_boundary, vol θ hp, up θ hp, comm, passive, theta_point]
  rfl

variable [EE.Theory]

theorem variation (sp : Symmetric Set.univ p) (Λ x d) :
    difZ (fun u => lagr Λ (p u) d (θ,x)) 0 1 =
      pair (pack (dens Λ (p 0)) (θ,x)) (pack (dMeter p) (θ,x)) d +
      Spot.div (fun y k => theta p k d (θ,y)) x := by
  let L u := Formal.lagr (Series.C Λ) (μ p θ u) (g p θ u)
  have hl : (fun u => L u d x) = fun u => lagr Λ (p u) d (θ,x) :=
    funext fun u => congrArg (fun a : Series σ KC => a d) (lag θ hp Λ u x)
  let T := Formal.boundary (μ p θ 0) (g p θ 0) (Formal.timeDM (g p θ) 0)
  have ht : T d = fun y k => theta p k d (θ,y) :=
    funext fun y => funext fun k =>
      congrArg (fun a : Series σ KC => a d) (bdy θ hp y k)
  rw [← ht, ← hl, ← Cal.dot_zoom]
  have met := metric θ hp sp x
  have mv := jointVolume θ hp sp x
  have row := met.dot_lagr (Series.C Λ) mv
  rw [met.space.first_variation _ mv.space met.timeDM_symm, den θ hp, passive] at row
  rw [← Formal.div_apply]
  exact congrArg (fun a : Series σ KC => a d) row

theorem cov {q : K → Meter σ ι} (hq : Blade Set.univ w q) (sq : Symmetric Set.univ q)
    (e : Rotate.Iso)
    (he : ∀ u d x, p u d (θ,x) = e.unmat (q u d (θ,e.pos x))) (Λ x d) :
    lagr Λ (p 0) d (θ,x) = lagr Λ (q 0) d (θ,e.pos x) ∧
    e.mc *ᵥ (fun k => theta p k d (θ,x)) = fun k => theta q k d (θ,e.pos x) := by
  have met := metric θ hq sq (e.pos x)
  have chart := e.affine_chart x
  have pg : g p θ 0 = Formal.pull e.pos (g q θ 0) := by
    ext d : 1
    rw [Formal.pull_apply, e.affine_pull]
    exact funext (he 0 d)
  have v : Formal.pack (μ p θ 0) x = 1 * Formal.pack (μ q θ 0) (e.pos x) := by
    rw [μ, μ, pg, ← map_one Series.C]
    apply Formal.vol_pull _ chart
    rw [one_mul, head, head, he, Rotate.Iso.unmat, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm, ← Matrix.det_mul, e.orth_mc, Matrix.det_one, one_mul]
  constructor
  · have h := Formal.lagr_pull chart met.space (Series.C Λ) _ 1 v
    rw [← pg, one_mul, lag θ hp, lag θ hq] at h
    exact congrArg (fun a : Series σ KC => a d) h
  · have pd : Formal.timeDM (g p θ) 0 = Formal.pull e.pos (Formal.timeDM (g q θ) 0) := by
      ext d : 1
      rw [Formal.pull_apply, e.affine_pull]
      funext y
      rw [Rotate.Iso.pull, Formal.timeDM_apply, Formal.timeDM_apply]
      let b u := q u d (θ,e.pos y)
      have bh : Cal.niceAtM b 0 := fun i j => Cal.niceAt_zoom.mpr
        (((hq.joint θ i j (Set.mem_univ d)).fix_snd _).holAt _)
      have f : (fun s => g p θ s d y) = fun s => e.mcᵀ * b s * e.mc :=
        funext fun s => he s d y
      rw [f, Cal.dotM_mul ((Cal.niceAtM.const _).mul bh) (.const _),
        Cal.dotM_mul (.const _) bh,
        Cal.dotM_const, Cal.dotM_const, mul_zero, zero_mul, zero_add, add_zero]
      rfl
    have h := Formal.boundary_pull chart met.space _ 1 v met.timeDM_symm
    rw [← pg, ← pd, one_smul, Formal.jac, e.affine_jac] at h
    funext k
    have h' := congrFun h k
    simp_rw [Matrix.mulVec, dotProduct, bdy θ hp, bdy θ hq] at h'
    have h'' := congrArg (fun a : Series σ KC => a d) h'
    simp only [Series.sum_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Series.C_mul_apply] at h''
    exact h''

end Full

/-! ## Truncated version

Trim above a downward set to apply the preceding results, then
transfer the coefficients back by localization.
-/

namespace Blade

variable {D : Set (MI σ)} (down : MI.Down D)
  {w : ℝ} {p : K → Meter σ ι}

def cut (D : Set (MI σ)) (p : K → Meter σ ι) (u : K) : Meter σ ι :=
  ⟨fun d => if d ∈ D then p u d else 0⟩

theorem cut_eq {d} (hd : d ∈ D) (u) :
    cut D p u d = p u d := ite_eq_left hd

theorem cut_ne {d} (hd : d ∉ D) (u) :
    cut D p u d = 0 := ite_eq_right hd

theorem cut_symm (sp : Symmetric D p) :
    Symmetric Set.univ (cut D p) := by
  intro u d _ z
  by_cases hd : d ∈ D
  · rw [cut_eq hd]
    exact sp u hd z
  · rw [cut_ne hd, Pi.zero_apply]
    exact Matrix.isSymm_zero

variable (hp : Blade D w p)
include down hp

theorem cut_blade : Blade Set.univ w (cut D p) where
  joint θ i j d _ := by
    by_cases hd : d ∈ D
    · simp_rw [cut_eq hd]
      exact hp.joint θ i j hd
    · simp_rw [cut_ne hd]
      exact UniformZ.const 0
  dx k θ i j d _ := by
    by_cases hd : d ∈ D
    · simp_rw [dxMeter_apply, cut_eq hd]
      exact hp.dx k θ i j hd
    · simp_rw [dxMeter_apply, cut_ne hd, Pi.zero_apply, Matrix.zero_apply, Ext.dx]
      unfold freeze
      simp_rw [difZ_const]
      exact UniformZ.const 0
  bg u z := by rw [cut_eq down.zero]; exact hp.bg u z
  root θ := by simp_rw [cut_eq down.zero]; exact hp.root θ

variable [Finite σ] [ArcTheory]

theorem trim {d} (hd : d ∈ D) (Λ) :
    (∀ u, lagr Λ (cut D p u) d = lagr Λ (p u) d) ∧
    ∀ k, theta (cut D p) k d = theta p k d := by
  have h θ x := hp.local_eq (q := cut D p) (θ := θ) (θ' := θ) (x := x) down
    (fun u _ he => .of_forall fun y => by rw [cut_eq he]) hd Λ
  exact ⟨fun u => funext fun _ => ((h _ _).1 u).symm, fun k => funext fun _ => ((h _ _).2 k).symm⟩

variable [Cal.ZoomTheory] [EE.Theory]

theorem variation (sp : Symmetric D p) (Λ θ x) {d} (hd : d ∈ D) :
    difZ (fun u => lagr Λ (p u) d (θ,x)) 0 1 =
      EE.pair (pack (dens Λ (p 0)) (θ,x)) (pack (dMeter p) (θ,x)) d +
      EE.Spot.div (fun y k => theta p k d (θ,y)) x := by
  have t := Full.variation θ (hp.cut_blade down) (cut_symm sp) Λ x d
  obtain ⟨hl,hb⟩ := hp.trim down hd Λ
  simp_rw [hl, hb] at t
  rw [t]
  congr 1
  simp only [EE.pair, Series.sum_apply, Series.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a ha => ?_
  simp only [pack_apply]
  rw [dens_causal Λ (g' := p 0) (fun _ h => cut_eq (down.mem hd (h.trans (MI.fst_le ha))) _)]
  simp only [dMeter, cut_eq (down.mem hd (MI.snd_le ha))]

theorem cov {q : K → Meter σ ι} (hq : Blade D w q) (sq : Symmetric D q)
    (e : Rotate.Iso) {θ}
    (he : ∀ u, ∀ ⦃d⦄, d ∈ D → ∀ x, p u d (θ,x) = e.unmat (q u d (θ,e.pos x)))
    (Λ x) {d} (hd : d ∈ D) :
    lagr Λ (p 0) d (θ,x) = lagr Λ (q 0) d (θ,e.pos x) ∧
    (fun k => theta p k d (θ,x)) = e.mcᵀ *ᵥ (fun k => theta q k d (θ,e.pos x)) := by
  have pull u d y : cut D p u d (θ,y) = e.unmat (cut D q u d (θ,e.pos y)) := by
    by_cases hd : d ∈ D
    · rw [cut_eq hd, cut_eq hd]; exact he u hd _
    · rw [cut_ne hd, cut_ne hd, Pi.zero_apply, Pi.zero_apply,
        Rotate.Iso.unmat, mul_zero, zero_mul]
  obtain ⟨hl,hb⟩ := Full.cov θ (hp.cut_blade down) (hq.cut_blade down)
    (cut_symm sq) e pull Λ x d
  obtain ⟨pl,pb⟩ := hp.trim down hd Λ
  obtain ⟨ql,qb⟩ := hq.trim down hd Λ
  rw [pl, ql] at hl
  simp_rw [pb, qb] at hb
  refine ⟨hl, ?_⟩
  rw [← hb, Matrix.mulVec_mulVec, e.orth_mc, Matrix.one_mulVec]

end Blade

theorem current_before [Finite α] [LinearOrder α] [∀ a, Finite (ι a)]
    [Finite σ] (p : K → Meter σ ι) (d x) :
    current p d x = Clocks.before Set.univ (fun z k => theta p k d z) (0,x) := by
  funext k
  change Clocks.before Set.univ (theta p k d) (0,x) =
    (LinearMap.proj k : Vec →ₗ[K] KC) _
  exact Clocks.before_map_congr _ (fun _ _ => rfl)

namespace Valid

variable {s : Studio} {β ρ : Type} [Finite ρ] [Finite σ] {r : s.Scene σ β ρ}
  {i : ρ} {j : Seat β ρ}

theorem symmetric (V : Valid r) (h : ∀ u, s.Symm (r (shift i j u)).g) (o) :
    Symmetric (s.domain σ) (path r o i j) := by
  intro u d hd z
  cases o
  · exact h u hd _
  · exact (V.works.symm (V.fine.at_seat _) (h u)).h hd z

variable [Logic.Theory] [Cal.ZoomTheory] [ArcTheory] [EE.Theory]

theorem cov {β' ρ' : Type} [Finite ρ'] {r' : s.Scene σ β' ρ'}
    (V : Valid r) (V' : Valid r') {i' j' e} {d : MI (s.Tag σ)}
    (sync : ∀ u, s.Sync (r (shift i j u)).sky (r' (shift i' j' u)).sky e)
    (c : ∀ u, (r (shift i j u)).Cov (r' (shift i' j' u)) e)
    (sym : ∀ u, s.Symm (r' (shift i' j' u)).g)
    (hd : d.size ≤ s.cap) :
    Cov r i j d r' i' j' e := by
  have g o θ u {a} (ha : a ∈ s.domain σ) x :
      path r o i j u a (θ,x) = e.unmat (path r' o i' j' u a (θ,e.pos x)) := by
    cases o
    · exact congrFun ((c u).g ha) x
    · exact congrFun (((sync u).resp (V.fine.at_seat _) (V'.fine.at_seat _) rfl rfl
        (c u)).h ha θ) x
  have eq o θ x := (V.blade o i j).cov s.down_domain
    (V'.blade _ _ _) (V'.symmetric sym o) e (g o θ) s.Λ x hd
  have cur o : current (path r o i j) d = pull e (current (path r' o i' j') d) := by
    funext x
    rw [pull, current_before, current_before]
    exact Clocks.before_map_congr ((e.mcᵀ).mulVecLin.restrictScalars K)
      fun θ _ => (eq o θ x).2
  have cB : B r i j d = pull e (B r' i' j' d) := cur true
  have cb : bare r i j d = pull e (bare r' i' j' d) := cur false
  refine ⟨fun x => ?_, cB, cb, ?_⟩
  · exact Clocks.before_congr fun θ _ => by
      have v := (eq true θ x).1
      rw [path_zero, path_zero] at v
      exact v
  rw [bonus_apply, bonus_apply, cB, cb]
  funext x
  rw [Pi.sub_apply, pull, pull, pull, Pi.sub_apply, Matrix.mulVec_sub]

end Valid
end Ward
end

/-!
# Evaluated Ward identities

Last part of the `WardTool` proof. We pass from the formal variation
to a Ward identity relating the evaluated means, with high error
controlled both by truncation and by the price of the restored
density.
-/

open ZoomCalc D

namespace Ward
open D.Studio Logic
open scoped Classical

variable [Zoom] {s : Studio} {σ β ρ : Type} [Finite σ] [Finite ρ] {r : s.Scene σ β ρ}
  (i : ρ) (j : Seat β ρ)

namespace Execute

/-! ## Variation of the bare metric -/

variable [Logic.Theory] [ArcTheory]

local notation "g'" => path r false i j

omit [Finite ρ] [Logic.Theory] [ArcTheory] in
theorem freeze_eval (θ) :
    freeze ((r j).meter.eval s.cap) θ = (r j).g0 := by
  funext x
  rw [freeze, Take.g0, Series.eval, Series.eval, Finset.sum_apply, Finset.sum_apply]
  rfl

variable (V : Valid r)
include V

theorem dg (θ x) :
    (dMeter g').eval s.cap (θ,x) = gDot r i j x := by
  simp only [gDot, dot, ← freeze_eval (θ := θ), freeze, Series.eval, Finset.sum_apply]
  have n (d) (hd : d ∈ MI.cap s.cap) : HolAt (fun u => g' u d (θ,x)) 0 :=
    (UniformZ.matrix fun a b =>
      ((V.blade false i j).joint θ a b (MI.mem_cap.mp hd)).fix_snd x).holAt _
  refine Eq.trans ?_ (HolAt.difZ_sum n 1).symm
  refine Finset.sum_congr rfl fun d hd => Matrix.ext fun a b => ?_
  exact (n d hd).difZ_linear (Matrix.entryLinearMap K KC a b) _

theorem dg_dx [Cal.ZoomTheory] [TransferTheory] [FilterTheory] (θ x l) :
    EE.Spot.dm (gDot r i j) x l =
      (dMeter (fun u => dxMeter l (g' u))).eval s.cap (θ,x) := by
  ext a b : 1
  change difZ (fun y => gDot r i j y a b) x (Pi.single l 1) = _
  simp only [← dg i j V θ, Series.eval, Finset.sum_apply, Matrix.sum_apply]
  refine Eq.trans (HolAt.difZ_sum (fun d hd => ?_) _) ?_
  · exact (((((V.span false).jet (MI.mem_cap.mp hd) (none,a,b)).delta i).seat j).fix_fst θ).holAt _
  refine Finset.sum_congr rfl fun d hd => ?_
  have n : Cal.niceJoint (fun u y => g' u d (θ,y) a b) 0 x :=
    Cal.niceJoint_zoom.mpr (((V.blade false i j).joint θ a b (MI.mem_cap.mp hd)).holAt _)
  have h := Cal.dot_D n l
  simp only [Cal.dot_zoom] at h
  exact h.symm

theorem bare_coeff {d : MI (s.Tag σ)} (hd : d.size ≤ s.cap) (x k) :
    bare r i j d x k = theta g' k d (0,x) := by
  have t : theta g' k d = inert (fun y => theta g' k d (0,y)) :=
    funext fun (θ,y) => ((V.blade false i j).local_eq s.down_domain (q := g') (x := y)
      (θ := θ) (θ' := 0) (fun _ _ _ => .of_forall fun _ => rfl) hd 0).2 k
  change mean (theta g' k d) x = _
  conv_lhs => rw [mean, t, Clocks.before_inert]
  rfl

/-! ## Matches -/

variable {c : ℝ} (hc : 0 ≤ c) (pay : ∀ j, (r j).Paid (fun d => c * d.size))
local notation "T" => Tariff.cap (σ := s.Tag σ) s.cap c s.fee

omit [Logic.Theory] [ArcTheory] in
theorem cutoff (hc : 0 ≤ c) : Cutoff c s.fee s.w :=
  ⟨hc,V.works.w_pos.le, by linarith only [V.works.fee_bound, V.works.w_pos]⟩

include pay

omit [ArcTheory] in
theorem board (o z) : Board T s.w z (cloth o (r j)) := by
  refine Lit.board ⟨?_,?_,?_⟩ V.works.w_pos.le z
  · intro d hd
    exact UniformZ.matrix fun a b => ((V.span o).jet hd (none,a,b)).seat j
  · intro z
    rw [cloth_zero, Take.meter_apply, V.fine.head]
    exact V.works.venue_background _ _
  · cases o
    · intro d hd hn z
      rw [add_zero]
      exact (pay j).g hd hn _
    · exact (V.works.payoff (V.fine.at_seat j) (pay j)).h

local notation "M" => AtMatch s.cap c s.fee

omit V pay [Logic.Theory] [ArcTheory] in
theorem match_eval {p : ℝ} {g : Meter (s.Tag σ) s.tune.key}
    (h : ∀ ⦃d⦄, d.size ≤ s.cap → Price ((T).base d - p) (g d)) (z) :
    M p z g (g.eval s.cap z) := by
  intro a b
  constructor
  · have hp := h s.down_domain.zero
    rw [Tariff.base_zero, zero_sub] at hp
    exact hp z a b
  · intro d hn hd
    have hp := h hd
    rw [Tariff.base_of_ne _ hn] at hp
    exact hp z a b
  rw [eval_pack, sub_self]
  exact Price.zero

variable [BonusTheory]

theorem delta_match (o z) :
    M (2*s.w) z (dMeter (path r o i j)) ((dMeter (path r o i j)).eval s.cap z) :=
  match_eval (fun _ hd => (V.delta_fee (i := i) (j := j) (fun _ => pay _) hd).1 o) z

omit V pay [Logic.Theory] [ArcTheory] [BonusTheory] in
theorem rel_mat {p : ℝ} {g : Meter (s.Tag σ) s.tune.key} {z b}
    (h : M p z g b) (k : Cutoff c s.fee s.w) {n : ℕ} (hp : p ≤ n*s.w) :
    (k.rel s.cap).mat n (pack g z) b :=
  h.mono hp

include hc

/-- The evaluated current in the bare case, up to the cutoff
tail, is simply the ordinary boundary term for the bare variation.
We can work at zero clock, and we know that the evaluated formal
variation has the right first jet (`dg`, `dg_dx`). -/
theorem boundary [Cal.ZoomTheory] [TransferTheory] [FilterTheory] :
    Price (tail s c) ((bare r i j).eval s.cap -
      EE.Spot.boundary (Raw.vol (r j).g0) (r j).g0 (gDot r i j)) := by
  intro x a
  let z : Clocks s.tune.key × K4 := (0,x)
  have k := cutoff V hc
  have hw := k.width
  let R := k.rel (σ := s.Tag σ) s.cap
  have b : Board T s.w z (r j).meter := board j V pay false z
  have m : M s.w z (r j).meter ((r j).g0 x) := by
    rw [← freeze_eval (θ := 0)]
    exact b.eval_match
  have v : R.r 10 (point (volume (r j).meter) z) (Raw.vol (r j).g0 x) :=
    (m.volume k b.head).mono (by norm_num; linarith only [hw])
  have e : R.r (6*10) (point (theta g' a) z)
      (EE.Spot.boundary (Raw.vol (r j).g0) (r j).g0 (gDot r i j) x a) := by
    rw [theta_point, EE.Spot.boundary]
    have pg : g' 0 = (r j).meter := path_zero ..
    rw [pg]
    refine R.boundary v (rel_mat (m.upper k b.head) k (by norm_num)) ?_ ?_ ?_ a
    · intro l
      have h := b.dm_eval l
      rw [freeze_eval] at h
      change R.mat 10 _ (EE.Spot.dm (r j).g0 z.2 l)
      rw [h]
      exact rel_mat (AtMatch.of_pair ((b.refl (d := 0)).dxMeter l)) k
        (by norm_num; linarith only [hw])
    · rw [← dg i j V 0]
      exact rel_mat (delta_match i j V pay false z) k (by norm_num; linarith only [hw])
    · intro l
      rw [dg_dx i j V 0]
      exact rel_mat (match_eval (fun _ hd =>
        V.delta_dx_fee (i := i) (j := j) (fun _ => pay _) hd false l) z)
        k (by norm_num; linarith only [hw])
  have xθ : (bare r i j).eval s.cap x a = (point (theta g' a) z).eval s.cap := by
    simp only [Series.eval, Finset.sum_apply]
    exact Finset.sum_congr rfl fun d hd => bare_coeff i j V (MI.mem_cap.mp hd) x a
  rw [Pi.sub_apply, Pi.sub_apply, xθ]
  refine (Series.Matches.err e).mono ?_
  unfold tail
  norm_num
  linarith only [hw, V.works.fee_bound]

/-! ## Error at evaluation in the pairing -/

local notation "H" => dMeter (path r true i j)

theorem pair_tail (z) :
    Price (tail s c)
      ((EE.pair (pack (r j).dens z) (pack H z)).eval s.cap -
        EE.pair ((r j).E z) ((H).eval s.cap z)) := by
  have k := cutoff V hc
  have bd := board j V pay true z
  have d : M (90*s.w) z (r j).dens ((r j).E z) := by
    intro a b
    have h := bd.eval_dens_match k V.works.price_Λ a b
    refine ⟨h.head, h.tail, ?_⟩
    rw [Take.E, eval_pack, sub_self]
    exact Price.zero
  have h := (k.rel s.cap).pair (p := 90) (q := 2) (rel_mat d k (by norm_num))
    (rel_mat (delta_match i j V pay true z) k (by norm_num))
  refine (Series.Matches.err h).mono ?_
  unfold tail
  norm_num
  linarith only [k.width, V.works.fee_bound]

variable {v : ℝ} (hv : s.Premium (fun d : MI (s.Tag σ) => c * d.size) v)
include hv

theorem delta_err (θ x) :
    Price (c+v) ((H).eval s.cap (θ,x) - gDot r i j x) := by
  let f := H - dMeter g'
  have h : Paid T (- (2*s.w)+v) f := by
    intro d hd hn
    have e := (V.delta_fee (i := i) (j := j) (fun _ => pay _) hd).2 hv
    rw [Tariff.base_of_ne _ hn, sub_eq_add_neg, add_assoc] at e
    exact e
  have hz : f 0 = 0 := by
    apply sub_eq_zero.mpr
    simp only [dMeter, path, cloth_zero]
  rw [← dg i j V θ, ← Pi.sub_apply, ← Series.eval_sub]
  exact (h.cap_eval hc hz (θ,x)).mono (by linarith only [V.works.w_pos, V.works.fee_bound])

theorem pair_price {θ x p} (he : Price p ((r j).E (θ,x))) :
    Price (min (tail s c) (p+c+v))
      ((EE.pair (pack (r j).dens (θ,x)) (pack H (θ,x))).eval s.cap -
        EE.pair ((r j).E (θ,x)) (gDot r i j x)) := by
  rw [← sub_add_sub_cancel _ (EE.pair ((r j).E (θ,x)) ((H).eval s.cap (θ,x)))]
  refine ((pair_tail i j V hc pay (θ,x)).mono (min_le_left _ _)).add
    (Price.mono ?_ (min_le_right _ _))
  rw [← EE.pair_sub, add_assoc]
  exact Price.sum fun a _ => Price.sum fun b _ =>
    (he a b).mul (delta_err i j V hc pay hv θ x a b)

end Execute

/-! ## Clock mean of the evaluated identity -/

namespace Execute

variable (r) in
def L : Seat β ρ → Scalar s.tune.key :=
  fun j => (lagr s.Λ (r j).h).eval s.cap

variable (r) in
def currentField (m : Fin 4) : Scalar s.tune.key :=
  (theta (path r true i j) m).eval s.cap

variable (r) in
/-- Variation of restored Lagrangian minus divergence of current,
evaluated through the cap, before the mean. -/
def charge : Scalar s.tune.key :=
  δ i (L r) j - ∑ m, dx m (currentField r i j m)

variable [Logic.Theory] [ArcTheory] [TransferTheory] [FilterTheory]
  (V : Valid r)
include V

variable [RawTheory]
theorem wide (m) :
    UniformZ s.w (currentField r i j m) :=
  UniformZ.sum fun _ hd => (V.theta_span (MI.mem_cap.mp hd) true i m).seat j

omit [ArcTheory] [TransferTheory] [FilterTheory] [RawTheory] in
theorem span : Span s.w (L r) := by
  have eq : L r = ∑ d ∈ MI.cap s.cap, fun j => lagr s.Λ (r j).h d := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [eq]
  exact Span.sum fun d hd => (V.span true).lagr (MI.mem_cap.mp hd)

theorem uniform : UniformZ s.w (charge r i j) :=
  (((span V).delta i).seat j).sub (UniformZ.sum fun m _ => (wide i j V m).dx m)

theorem clock (x) :
    mean (charge r i j) x =
      actDot r i j x - EE.Spot.div ((B r i j).eval s.cap) x := by
  rw [mean, charge, Clocks.before_sub, Pi.sub_apply, Clocks.before_sum, Finset.sum_apply]
  congr 1
  · have t k : (act (r k)).eval s.cap x = mean (L r k) x := by
      simp only [Series.eval, mean, L, Clocks.before_sum, Finset.sum_apply]
      rfl
    simp_rw [actDot, t, (span V).commute]
    rfl
  · rw [EE.Spot.div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← (wide i j V m).dx_before]
    have h : freeze (Clocks.before Set.univ (currentField r i j m)) 0 =
        (fun y => (B r i j).eval s.cap y m) := by
      funext y
      simp only [currentField, freeze, Series.eval, Clocks.before_sum, Finset.sum_apply]
      rfl
    rw [dx]
    change difZ (freeze _ 0) x _ = _
    rw [h]
    rfl

variable [Cal.ZoomTheory] [EE.Theory]

omit [RawTheory] in
theorem charge_eq (sym : ∀ j, s.Symm (r j).g) (θ x) :
    charge r i j (θ,x) =
      (EE.pair (pack (r j).dens (θ,x)) (pack (dMeter (path r true i j)) (θ,x))).eval s.cap := by
  let P := path r true i j
  have Lsum : δ i (L r) j (θ,x) =
      ∑ d ∈ MI.cap s.cap, difZ (fun u => lagr s.Λ (P u) d (θ,x)) 0 1 := by
    simp only [δ, L, dot, Series.eval, Finset.sum_apply]
    exact HolAt.difZ_sum (fun _ hd =>
      (((V.span true).lagr (MI.mem_cap.mp hd)).line i j (θ,x)).holAt _) _
  have Dsum m : dx m (currentField r i j m) (θ,x) =
      ∑ d ∈ MI.cap s.cap, EE.Spot.dv (fun y k => theta P k d (θ,y)) x m m := by
    unfold dx currentField freeze
    simp only [Series.eval, Finset.sum_apply]
    exact HolAt.difZ_sum (fun _ hd =>
      (((V.theta_span (MI.mem_cap.mp hd) true i m).seat j).fix_fst θ).holAt _) _
  simp only [charge, Pi.sub_apply, Finset.sum_apply, Lsum, Dsum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Series.eval]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [(V.blade true i j).variation s.down_domain (V.symmetric (fun _ => sym _) true)
    s.Λ θ x (MI.mem_cap.mp hd), EE.Spot.div, add_sub_cancel_right, path_zero]
  rfl

theorem actual [BonusTheory] {c : ℝ} (hc : 0 ≤ c)
    (sym : ∀ j, s.Symm (r j).g)
    (pay : ∀ j, (r j).Paid (fun d => c * d.size)) :
    Actual r c := by
  refine ⟨fun i j => boundary i j V hc pay, ?_⟩
  intro v hv i j x p he
  let m : KM →ₗ[K] KC := LinearMap.restrictScalars K ({
    toFun := fun a => EE.pair a (gDot r i j x)
    map_add' := fun _ _ => EE.add_pair ..
    map_smul' := fun _ _ => EE.smul_pair ..
  } : KM →ₗ[KC] KC)
  have e : UniformZ s.w (r j).E :=
    UniformZ.sum fun _ hd => (V.works.upright (V.fine.at_seat j)).dens (MI.mem_cap.mp hd)
  have f : mean (fun z => m ((r j).E z)) x = EE.pair ((r j).F x) (gDot r i j x) := by
    rw [Take.F_mean]
    exact Clocks.before_map_congr m (fun _ _ => rfl)
  rw [sub_right_comm, ← clock i j V, ← f, mean, mean, ← Pi.sub_apply, ← Clocks.before_sub]
  have n := ((uniform i j V).sub (e.linear m)).fix_snd x
  refine RawTheory.before_price_at n.lifts (fun θ => ?_) Set.univ 0
  simp only [Pi.sub_apply, charge_eq i j V sym]
  exact pair_price i j V hc pay hv (he θ)

end Execute

end Ward

open D.Studio Ward

public theorem makeWardTool [ArcTheory] [TransferTheory] [FilterTheory]
    [Cal.ZoomTheory] [RawTheory] [EE.Theory] [Logic.Theory] [BonusTheory] :
    WardTool where
  law V := {
    wide := V.wide
    price p _ hd := V.price p hd
    compare := fun V' => {
      mirror := V.mirror V'
      cov := V.cov V'
      lip p q h := V.lip V' p q h
    }
    constant := constant
    no_restore hd := V.no_restore hd
    no_wave := V.no_wave
    tape_act r d h _ hd := tape_act r d h hd
    tape r d h _ hd := V.tape r d h hd
    collar r d h _ _ _ _ hd := V.collar r d h hd
    actual := Execute.actual V
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeWardTool

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
