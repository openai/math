module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.BranchComparison

/-!
Chosen arithmetic lamp over port and ordinary station law.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

open scoped unitInterval
variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {p : Pool} {q : Port m.P} {K : Kit m V}

structure Signal (p : Pool) where
  φ : Move
  place : Adapter.Place
  wet : p.Wet (Port.restrictQ φ) place

abbrev Signal.s (t : Signal p) := t.place true
abbrev Signal.z (t : Signal p) := t.place false

variable [FiniteDimensional ℚ E]

structure PuiseuxLift (K : Kit m V) (q : Port m.P) (p : Pool) where
  f : K.F →+* PuiseuxField
  wick : q.TaylorLift (Port.inclusion E) p.e f
  meter : Port.LocalHeightBound p.w p.e f

def PuiseuxLift.eval (P : PuiseuxLift K q p) (t : Signal p) : Frame K.F :=
  (P.meter.voiced t.wet).hear

variable {d : ℕ+}

structure Calibrated (c : q.Cap d K.F) (x : Port.Home c) (P : PuiseuxLift K q p) : Prop where
  tracks (t : Signal p) (s z : I → ℂ) (sx : Continuous s) (zx : Continuous z)
    (s0 : s 0 = 0) (z0 : z 0 = 0)
    (s1 : s 1 = t.s) (z1 : z 1 = t.z)
    (inlet : ∀ u, u ≠ 0 → ‖s u‖ ≤ ‖t.s‖ ∧ z u ≠ 0 ∧ ‖z u‖ ≤ ‖t.z‖) :
    Port.Wake c (field t.φ) (t.φ.comp x.toRingHom) s z (P.eval t)

lemma calibrated (K : Kit m V) (pay : Pays L p q)
    (dval : d = if q.cusp then p.e else 1) :
    ∃ c : q.Cap d K.F, ∀ x, ∃ P : PuiseuxLift K q p, Calibrated c x P := by
  obtain ⟨div,r,a,s,f,b⟩ := pay
  have he (h : q.cusp) : Nat.card (High L) ∣ d.val := by rwa [dval,ite_eq_left h]
  obtain ⟨low,l⟩ := K.reduces
  obtain ⟨c⟩ := q.capExists d K.F he
  refine ⟨c,fun x => ?_⟩
  obtain ⟨g,v⟩ := Port.voucher c _ _ x (s.lift l he b) f dval
  let P : PuiseuxLift K q p := ⟨g,v.wick,v.meter⟩
  refine ⟨P,⟨?_⟩⟩
  intro t s z sx zx s0 z0 s1 z1 h
  have i (u) (nu : u ≠ 0) : Port.DomainPoint p.w p.e (Port.restrictQ t.φ) (s u) (z u) :=
    ⟨(h u nu).1.trans_lt t.wet.sx,(h u nu).2.1,
      (pow_le_pow_left₀ (norm_nonneg _) (h u nu).2.2 _).trans_lt t.wet.uz⟩
  have w := v.wake t.φ s z sx zx s0 z0 i
  simp only [s1,z1] at w
  exact w

variable {x : O.Mark}

def switch (V : TensorPresentation O L.n) (e : O.Along φ x x) : High L :=
  (spool L (V.tr e.route))⁻¹

def Stable (Φ : Set Move) (m : PlaneChart O E) (w : ℂ) (x : O.Mark) : Prop :=
  ∀ {φ s y}, valid Φ φ → At φ s w y → Match m y x

def Stationed (P : PuiseuxLift K q p) (Φ : Set Move) (w : ℂ) (x : O.Mark) : Prop :=
  ∀ (t : Signal p), t.φ ∈ Φ → ∀ e : O.Along t.φ x x,
    ∃ y, At t.φ t.s w y ∧ ∃ i : Match m y x,
      P.eval t = K.F.push (switch V e) (K.frame i)

/-- Independent of root parameter at advanced sampling: any frame there. -/
lemma Stationed.eq {P : PuiseuxLift K q p} {w} (h : Stationed P Φ w x)
    (t : Signal p) (v : t.φ ∈ Φ) (e : O.Along t.φ x x)
    {y} (a : At t.φ t.s w y) (i : Match m y x) :
    P.eval t = K.F.push (switch V e) (K.frame i) := by
  obtain ⟨z,b,j,r⟩ := h t v e
  obtain rfl := a.eq b
  exact r

omit [FiniteDimensional ℚ E] in
private lemma row {y : I → m.P.A →+* ℂ}
    (K : Kit m V) (i : ∀ u, Match m (y u) x) (r : I → Frame K.F)
    (c : Continuous r) (ok : ∀ u a, r u (algebraMap _ _ a) = y u a)
    (g : High L) (h : r 0 = K.F.push g (K.frame (i 0))) :
    r 1 = K.F.push g (K.frame (i 1)) := by
  have cy : Continuous y := continuous_points.mpr fun a =>
    (continuous_points.mp c _).congr (fun u => ok u a)
  let p : Path (y 0) (y 1) := ⟨⟨y,cy⟩,rfl,rfl⟩
  let v : Sol (y 1) K.F := ⟨r 1,ok 1⟩
  have w := tracks p (K.F.pushSol g (K.β (i 0))) v r h rfl (continuous_points.mp c) ok
  unfold Torsor.pushSol at w
  rw [EtalePathAction.sol_comp, K.sail p (.refl _) _ (i 1) i] at w
  exact congrArg Sol.toRingHom w.symm

def radial (s : ℂ) (u : I) := (u.val : ℂ) * s

lemma radial_size (s : ℂ) (u) : ‖radial s u‖ ≤ ‖s‖ := by
  rw [radial,norm_mul,Complex.norm_real,Real.norm_of_nonneg u.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) u.2.2

lemma stationed (K : Kit m V) (pay : Pays L p q)
    (plain : q.cusp = false) {w : ℂ} (wq : q.c = w) (h : Stable Φ m w x) :
    ∃ P : PuiseuxLift K q p, Stationed P Φ w x := by
  subst w
  obtain ⟨c,g⟩ := calibrated K pay (d:=1) (by rw [plain]; rfl)
  obtain ⟨o,f,a⟩ := hub_hit (d:=1) plain
  have i := h (.inl rfl) a
  let b := live.symm (K.β i)
  let hub : Port.Home c := ⟨(bud c b).toRingHom, fun x => ((bud c b).commutes x).trans
    (RingHom.congr_fun f _)⟩
  obtain ⟨P,v⟩ := g hub
  refine ⟨P, fun t hv e => ?_⟩
  obtain ⟨r,A,B,C,D⟩ := ordinary_wake c plain b t.φ
    (v.tracks t (radial t.s) (radial t.z) (by unfold radial; fun_prop) (by unfold radial; fun_prop)
      (by simp [radial]) (by simp [radial]) (by simp [radial]) (by simp [radial])
      (fun u nu => ⟨radial_size .., mul_ne_zero (by exact_mod_cast (show u.val ≠ 0 from
        fun h => nu (Subtype.ext h))) t.wet.nz, radial_size ..⟩))
  rw [show live b = K.β i from live.apply_symm_apply _] at A
  let y u := (r u).comp (algebraMap m.P.A _)
  have j (u) : Match m (y u) x := h (.inr hv) (D u)
  have v0 : t.φ.comp (shoalBase o) = y 0 := RingHom.ext fun z => by
    change t.φ _ = r 0 _
    rw [A]
    exact congrArg t.φ ((K.β i).commutes z).symm
  refine ⟨_, ?_, j 1, B.symm.trans (row K j r C (fun _ _ => rfl) _ ?_)⟩
  · simpa [radial] using D 1
  · rw [K.via i (j 0) v0 e,switch, ← Torsor.push_mul, inv_mul_cancel,Torsor.push_one]
    exact A

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
