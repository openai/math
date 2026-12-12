module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.DiscCover
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Interpolation

/-!
Single bridge wrapping columns.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane

variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {p : Pool} {N d : ℕ} {rs rw : ℝ}
variable {c : ℕ} {s τ : ℂ}

def wrap (R : FourierArray m V c) (x : Frame R.F) (r : MatrixFamily L) (y : Frame R.F) : MatrixFamily L :=
  R.step x y * r * R.step y x

lemma wrap_self (R : FourierArray m V c) (x : Frame R.F) (r : MatrixFamily L) :
    wrap R x r x = r := by simp [wrap,R.reliable.refl]

lemma wrap_move (R : FourierArray m V c)
    {x y} {v w : ℂ} (hx : Plane.Lit (field φ) s v (x : Frame R.F))
    (hy : Plane.Lit (field φ) s w (y : Frame R.F))
    (u t : High L) (r : MatrixFamily L) :
    wrap R (R.F.push u x) (coat u u r) (R.F.push t y) = coat t t (wrap R x r y) := by
  rw [wrap,R.coat _ _ hx hy,R.coat _ _ hy hx, coat_mul,coat_mul]
  rfl

lemma Bridge.stable (b : Bridge Φ m rs rw) (g : V.CenteredVariation d) :
    Stable Φ m 1 O.cp := by
  intro φ s y v h
  refine (b.match_iff v h _).mpr fun j => (O.G j).coord.trans (funext ?_)
  rintro (_|i)
  · rw [Function.comp_apply,g.center,map_one]; rfl
  simp [splice,sweep]

variable [FiniteDimensional ℚ E] [Current] {o : Extras} {R : FourierArray m V p.tax}

def depth (d : ℕ) := 1 + columns d + 1 + 8
def tours (d : ℕ) := 3 + columns d + 3

/-- A row certificate for a fixed bridge. -/
structure ColumnTransport (R : FourierArray m V p.tax) (M : Matrix L.n L.n ℤ)
    (N d : ℕ) (φ : Move) (s : ℂ) (g : MeshData p o (depth d) L) where
  coastal : ChartBranch m φ s N
  y : m.P.A →+* ℂ
  cp : At φ s 1 y
  i : Match m y O.cp
  r : Bool → MatrixFamily L
  fast (rev) : Rapid (r rev) (pocket L M rev)
  win (rev) (t : Trial V p N) : t.Won (columns d) O.cp O.cp (r rev)
  sound (t : Signal p) : t.φ = φ → t.s = s → p.PuiseuxDomain t.σ t.place →
    ∀ τ, Puiseux.q (τ / p.e.val) = t.z → Safe m.rear φ s τ →
    ∀ {x} (u : Trail φ s τ (Puiseux.q τ) x), ∃ v, At φ s (Puiseux.q τ) v ∧ ∃ j : Match m v x,
      pulse g t =
        twins (fun rev => wrap R (R.frame i) (r rev) (R.F.push (turn V u) (R.frame j)))

structure HodgeEstimate (R : FourierArray m V p.tax) (M : Matrix L.n L.n ℤ)
    (Φ : Set Move) (N d : ℕ) (rs rw : ℝ) (g : MeshData p o (depth d) L) : Prop where
  bridge : Bridge Φ m rs rw
  det : M.det ≠ 0
  size (i j) : (M i j).natAbs ≤ d
  sessions {φ : Move} : φ ∈ Φ → ∀ s, Nonempty (ColumnTransport R M N d φ s g)

lemma joint_construction
    (b : Networks O E L p Φ d N rs rw) (sc : Steps p.tax)
    (v : V.CenteredVariation d) :
    ∃ (m : PlaneChart O E) (R : FourierArray m V p.tax) (M : Matrix L.n L.n ℤ) (o : Extras) (g : MeshData p o (depth d) L),
      HodgeEstimate R M Φ N d rs rw g := by
  obtain ⟨m,l,h⟩ := b.bridge
  obtain ⟨M,det,size,bin⟩ := v.matrix
  choose col liq row using fun rev => (b.columns sc v.rank rev M bin).reel
  obtain ⟨R⟩ := l.lantern sc (h.walkable (.inl rfl)) V
  obtain ⟨X,bx⟩ := h.beacon R.toKit l.rear_paid
  obtain ⟨Y,sy⟩ := l.fore_station R.toKit (h.stable v)
  obtain ⟨o,g,k⟩ := liquid_twin (fun rev =>
    ((leg_liquid R Y X).mul (liq rev)).mul (leg_liquid R X Y))
  refine ⟨m,R,M,o,g,h,det,size,fun {φ} vφ s => ?_⟩
  have w := Or.inr vφ (a:=φ = .id _)
  obtain ⟨y,a⟩ := At.exists (l.anchor (field φ) s)
  have i := h.stable v w a
  have e := b.fixed vφ _ (O.cheap_cp _)
  choose r f using fun rev => row rev φ vφ s
  refine ⟨⟨l.coastal (h.walkable w),y,a,i,r,fun rev => (f rev).fast,
    fun rev => (f rev).win,?_⟩⟩
  intro t p1 p2 lake τ tq safe x u
  subst φ s
  obtain ⟨z,az,j,bj⟩ := bx t vφ τ tq safe u
  refine ⟨z,az,j, (k _ lake).trans (congrArg twins (funext fun rev => ?_))⟩
  change wrap R (Y.eval t) (col rev t) (X.eval t) = _
  rw [bj,sy.eq t vφ e a i,(f rev).lock t rfl rfl e e]
  simpa only [Torsor.push_one,coat_plain] using
    wrap_move R (R.toKit.lit a i) ((R.toKit.lit az j).push (turn V u)) (switch V e) 1 (r rev)

omit [Current] in
lemma rear (b : Bridge Φ m rs rw)
    (v : φ ∈ Φ) (hs : ‖s‖ ≤ rs) (hw : ‖Puiseux.q τ‖ ≤ rw) :
    Safe m.rear φ s τ ∧ ∃ x : O.Mark, Trail φ s τ (Puiseux.q τ) x := by
  have z : Safe m.rear φ s τ := fun i =>
    (b.inside v ((radial_size ..).trans hs) ((radial_size ..).trans hw)).1
  obtain ⟨n⟩ := swell b.rear 1 z
  obtain ⟨x,i⟩ := Walkable.matches (b.walkable (.inr v)) n.arrive
  exact ⟨z,x,b.swell_trail (.inr v) n i⟩

variable {M : Matrix L.n L.n ℤ} {g : MeshData p o (depth d) L}

omit [FiniteDimensional ℚ E] in
lemma ColumnTransport.test (h : ColumnTransport R M N d φ s g)
    (t : Trial V p N) (T : Signal p)
    (v : T.φ = φ) (z : T.s = s) (lake : p.PuiseuxDomain T.σ T.place)
    (q : Puiseux.q (τ / p.e.val) = T.z) (safe : Safe m.rear φ s τ)
    (edges : let U := AnalyticChart m.P φ s
      SurfaceMetric.Edges U (Puiseux.q τ) 1 t.D t.k ∧ SurfaceMetric.Edges U 1 (Puiseux.q τ) t.D t.k)
    {x} (u : Trail φ s τ (Puiseux.q τ) x) :
    Test t.W t.D t.e (tours d) (sonar V t.W u) (pulse g T) := by
  obtain ⟨_,a,j,k⟩ := h.sound T v z lake τ q safe u
  refine ⟨_,k, fun rev => ?_⟩
  have f := R.cruise h.coastal t.good a h.cp j h.i (turn V u) 1 edges.1
  have l := R.cruise h.coastal t.good h.cp a h.i j 1 (turn V u) edges.2
  rw [color_one,Torsor.push_one] at f l
  exact (l.mul (h.win rev t)).mul f

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
