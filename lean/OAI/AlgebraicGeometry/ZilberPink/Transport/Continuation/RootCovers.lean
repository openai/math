module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.CuspRays
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Paths

/-!
Bridge geometry under a root swell.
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
variable {rs rw : ℝ} (b : Bridge Φ m rs rw) {d : ℕ+} {s τ : ℂ}
namespace Bridge

def r (j) := (b.roof j).choose

lemma r_t (j) : b.r j ((O.B j).X none) = m.rear.A.w := (b.roof j).choose_spec.1
lemma r_i (j a) : m.rear.i (b.r j a) = m.map j ((O.B j).loc.ψ a) := (b.roof j).choose_spec.2.1 a

variable {w : ℂ} (v : valid Φ φ)
include v

section
variable {z : m.rear.A.A →+* ℂ}
def loc (a : At φ s w z) (j) : (O.B j).H.Pt :=
  ⟨z.comp (b.r j),((b.roof j).choose_spec.2.2 v a).1⟩

lemma coord (a : At φ s w z) (j) :
    (O.B j).coord (b.loc v a j) = splice (sweep O φ s w j) w := by
  funext i; cases i
  · exact (congrArg z (b.r_t j)).trans a.w_value
  · exact ((b.roof j).choose_spec.2.2 v a).2 _

end

variable {z : m.P.A →+* ℂ}
omit v in
lemma at_roof (a : At φ s w z) : At φ s w (z.comp m.rear.i) :=
  ⟨fun _ => by simp [m.rear.i_k,a.field],by simp [m.rear.i_s,a.s_value],
    by simp [m.rear.i_w,a.w_value]⟩

include b
lemma walkable : Walkable m φ := by
  intro y s w a j k
  rw [← show (O.B j).loc.ψ _ = algebraMap _ _ k from (O.B j).loc.comm k, ← b.r_i]
  exact (b.loc v (at_roof a) j).commutes k

lemma coordinates (a : At φ s w z) (j i) :
    z (m.map j ((O.B j).open.X i)) = splice (sweep O φ s w j) w i := by
  rw [← (O.B j).loc_X, ← b.r_i]
  exact congrFun (b.coord v (at_roof a) j) i

lemma match_iff (a : At φ s w z) (x : O.Mark) :
    Match m z x ↔ ∀ j, (O.B j).z (x j) = splice (sweep O φ s w j) w :=
  ⟨fun h j => funext fun i => (RingHom.congr_fun (h j).symm _).trans (b.coordinates v a j i),
    fun h j => (O.B j).open.ext_ring
      (fun k => (b.walkable v a j k).trans (((O.U j).loc (x j)).commutes k).symm)
      (fun i => (b.coordinates v a j i).trans (congrFun (h j).symm i))⟩

omit v in
lemma center_r (j) : (center b.rear).comp (b.r j) = (base O j).comp (O.B j).base.ψ := by
  have e : b.loc (.inl rfl) (center_at b.rear) j = (O.B j).base.pt (O.a j).base := by
    apply (O.B j).injective_coord
    rw [b.coord,(O.B j).coord_base]
    congr 1
    funext i; simp [sweep]; rfl
  exact congrArg Sol.toRingHom e

lemma fixed (j) (k : (O.t j).E) : φ k = k := by
  have a := center_at b.rear
  have g : At φ 0 0 (φ.comp (center b.rear)) :=
    ⟨fun l => congrArg φ (a.field l), by simp [a.s_value], by simp [a.w_value]⟩
  exact (congrArg φ ((b.loc (.inl rfl) a j).commutes k).symm).trans ((b.loc v g j).commutes k)

variable [FiniteDimensional ℚ E] (n : LiftedRay b.rear d φ s τ) {x : O.Mark}

lemma swell_trail (h : Match m (shoalBase n.o) x) :
    Trail φ s τ (Puiseux.q τ) x where
  clear j i := by
    have e := (O.B j).good_coord (b.loc v (n.at_pt i) j)
    rw [b.coord] at e
    exact e
  fixed := b.fixed v
  tip_eq := (b.match_iff v n.arrive x).mp h

omit v in
abbrev square (d : ℕ+) (j) : (inlet b.rear d).Square (O.B j).edge where
  ambient := (m.rear.b d).comp (b.r j)
  face := base O j
  openMap := (m.rear.α d).comp (m.map j)
  e := d
  pos := d.pos
  power := by
    change m.rear.b d (b.r j ((O.B j).X none)) = _
    rw [b.r_t,m.rear.b_w,m.rear.c_zero b.rear,zero_add]
  onFace := by
    rw [← RingHom.comp_assoc]
    change _ = ((hub _ _).comp _).comp _
    rw [hub_cusp b.rear,b.center_r]
  onOpen := RingHom.ext fun a => (congrArg (m.rear.α d) (b.r_i j a).symm).trans (m.rear.α_i _ _)

lemma sends (t : Trail φ s τ (Puiseux.q τ) x) (j) :
    (b.square d j).Sends n.r (t.ray j) where
  arg i _ := by
    rw [n.z]
    exact (div_mul_cancel₀ _ (by exact_mod_cast d.pos.ne')).symm
  point i := by
    change (b.loc v (n.at_pt i) j).toRingHom =
      ((O.B j).point _ (t.clear j i)).toRingHom
    apply congrArg _ ((O.B j).injective_coord _)
    rw [b.coord,(O.B j).coord_point]; rfl

lemma route [Current] {s' τ' : ℂ} (l : LiftedRay b.rear d (.id _) s' τ') {y : O.Mark}
    (i : Match m (shoalBase l.o) y) (j : Match m (shoalBase n.o) x)
    (t : Trail (.id _) s' τ' (Puiseux.q τ') y) (t' : Trail φ s τ (Puiseux.q τ) x) :
    t'.route = t.route.then (i.route j
      (send (m.rear.α d) rfl rfl ((inlet b.rear d).up l.runs n.runs (via φ rfl)))) := by
  funext k
  have e := (b.square d k).send_up l.runs n.runs (t.runs k) (t'.runs k) rfl rfl (i k) (j k)
    (b.sends (.inl rfl) l t k) (b.sends v n t' k) (via φ rfl)
  rw [send_via] at e
  dsimp only [VariationTuple.Route.then,Trail.route,Match.route]
  rw [send_send]
  refine Eq.trans ?_ (congrArg _ e.symm)
  erw [← Edge.up_trans]
  exact congrArg _ (via_comp φ (.id _) rfl rfl)

end Bridge

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
