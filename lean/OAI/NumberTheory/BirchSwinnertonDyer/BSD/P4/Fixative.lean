module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Develop
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Plaque
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.BandFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!
# Support and projection of the pigment

The Step argument constructing the hue already lets us compute it at the
minimal window, where its support is automatic. Projection of the finite
column to the unit word has the prescribed value by testing at powers
of an away prime; projecting between ribbons uses two vertical unary
arrows, projection from the marking to the unit and the comparison of
the scalar to the unit.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 SharedCat WX

attribute [local irreducible] Γ Γmap
attribute [local instance_reducible] QSlot Matrix.map Matrix.of Equiv.refl

variable {C : Context}

namespace Fax.Msg

variable (m : Msg) {W : WX C} [Subsingleton W.α] [Nonempty W.α]
    {r : W.Pose} {X : Ribbon} (x : r.Lays (fun _ => X))

private abbrev tagged (A) (c : ℝ) :
    r.Lays (fun _ => X.prim A c) :=
  x.prim W.b.light_finite _ (.const ..)

omit [Subsingleton W.α] [Nonempty W.α] in
private lemma shutter_over {X Y : W.α → Ribbon} (u : r.Lays X) (b : r.Lays Y)
    (v k l) (j : W.α) {a} (e : W.support j = C.model.spread a) (f) :
    (C.Q.map (u.shutter b v k l k l j f)).over (C.inBlockQ a) := by
  have h : (u.shutter b v k l k l j f).over (C.inBlock a) := by
    have hh := (u.peek v k l j).send_over (b.peek v k l j) f
    rw [e] at hh
    exact hh
  exact fun i j => h i j

include x in
private lemma hue_support (a : Set ℝ) (j : W.α) (e : W.support j = C.model.spread a) (k l c : ℝ) :
    (m.hue C X c k l).over (C.inBlockQ a) := by
  obtain ⟨d,hd,⟨D⟩⟩ := clears_pos (m.drops W r.root k l c)
  let y := tagged x m.A c
  let v := W.snow m.p
  have hs : (d • m.hue C X c k l).over (C.inBlockQ a) := by
    rw [← m.hue_spec C X c k l x.scalar y D j, ← D.shutter]
    exact shutter_over x.scalar y v _ _ j e _
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hs
  intro i t
  have b := hs i t
  rw [Log.Proj.Hom.matrix_smul, Matrix.smul_apply, Nat.cast_smul_eq_nsmul] at b
  exact (Realization.charZero_nsmul_mem (C.R.aqSupport _) _ hd).mp b

public lemma hue_over (hx : X.Valid C) (k l c : ℝ) :
    (m.hue C X c k l).over (C.inBlockQ (X.axes C)) := by
  let V := basis hx.block
  have : Nonempty V.α := ⟨()⟩
  have : Subsingleton V.α := (covers_basis hx.block).one
  obtain ⟨_,v⟩ := (covers_basis hx.block).lays hx
  exact m.hue_support v _ () (support_basis hx.block) k l c

/-! ## Smoke: unary operations tested and read at the mark -/

variable (k l : ℝ)
private abbrev span (W : WX C) (k l : ℝ) := W.layer l - W.layer k

variable {u b : Wrd Unit}

private abbrev PoseOf (X : Ribbon) (r : W.Pose) (u : Wrd Unit) := r.Lays (fun _ => X.tag u)

variable (t : PoseOf X r u) (z : PoseOf X r b)

private abbrev slot := t.sysR (W.snow m.p) (span W k l)

private abbrev smoke (F : Matrix b.ι u.ι ℤ) :
    Sat (m.slot k l t) (m.slot k l z) 0 :=
  t.frostSat z (W.snow m.p) (span W k l) (r.unary (fun _ => F))

private abbrev mod_Z {m n : Type} (F : Matrix m n ℤ) (s : W.Probe) :=
  (F.castInt ℤ_[s.p]).map (PadicInt.toZModPow s.n)

omit [Nonempty W.α] in
private lemma smoke_shows {F : Matrix b.ι u.ι ℤ} (hf : Wrd.Unary u b F)
    (s : W.Probe) (K : WKey W.I → Prop) (hk : K .glob) :
    W.station.Shows (x := r.word fun _ => X.tag u) (y := r.word fun _ => X.tag b)
      (ps := t.frost (W.snow m.p) (span W k l)) s K (m.smoke k l t z F) (fun _ => mod_Z F s) :=
  ((hf.ctrl W.b.u).works W.b.light_finite r.root).has.qslot
    (t.frost_slot ..) (z.frost_slot ..) |>.shows s (by
      change ∀ a ∈ [WKey.glob], K a
      simpa)

private abbrev Snapshot := Sat (m.slot k l t) (m.slot k l z) 0

private def snap (f : m.Snapshot k l t z) (i : W.α) :=
  let v := W.snow m.p
  let h := v.get_single (- W.layer k)
  t.photo z v (W.layer l) (W.layer l) h h i (f.Γ.app _ _ (t.same_top z _))

omit [Subsingleton W.α] [Nonempty W.α] in
private lemma snap_sq {u' : Wrd Unit} (t' : PoseOf X r u')
    (f : m.Snapshot k l t z) (g : m.Snapshot k l z t') (h : m.Snapshot k l t t')
    (d : ℕ) (sq : (f.comp g).relax (add_zero _).le = d • h)
    (i : W.α) :
    m.snap k l t z f i ≫ m.snap k l z t' g i = d • m.snap k l t t' h i := by
  simp only [snap]
  rw [← Pose.Lays.photo_comp, ← Pose.Lays.photo_nsmul]
  refine congrArg _ ?_
  rw [← Sat.nsmul_app, ← Sat.Γ_nsmul, ← sq, Sat.Γ_relax, Sat.relax_app, Sat.Γ_comp]
  exact (Sat.comp_app _ _ _ _).symm

private lemma snap_smoke (F : Matrix b.ι u.ι ℤ) (hf : Wrd.Unary u b F)
    (e : u.coeff.IsEquivariant b.coeff F) (i : W.α) :
    let v := (Ribbon.arrow C (X.tag u) (X.tag b) F).toQ.localMap (.finite m.p)
    ∃ (a : v.Allows k k) (b : v.Allows l l),
      m.snap k l t z (m.smoke k l t z F) i = v.app a b := by
  let v := W.snow m.p
  let h := v.get_single (- W.layer k)
  obtain ⟨a,b,e⟩ := t.photo_motion z v (W.layer l) (W.layer l) h h i _
    (fun _ => Ribbon.arrow C _ _ F)
    (t.onR_arrow z W.b.light_finite (hf.ctrl _) v (fun _ => e) _ h)
  refine ⟨a,b,?_⟩
  refine Eq.trans ?_ e
  rfl

private abbrev atomW (a : Primary) (c : ℝ) : Wrd Unit :=
  .ins (.plus a) () c

variable (c : ℝ)
variable (tou : m.ToUnit)
private abbrev I := Ribbon.align .one .one

private lemma unary_P : Wrd.Unary (atomW m.A c) (atomW .unit c) tou.πMatrix :=
  .primary tou.projection c

private lemma unary_I : Wrd.Unary 1 (atomW .unit c) I := by
  rw [I,Ribbon.align_self]
  exact Wrd.Unary.hom (x := (.base .one : WW Unit))
    (y := .atom (.plus .unit) ()) (𝟙 _) c

private lemma equiv_P :
    (atomW m.A c).coeff.IsEquivariant (atomW .unit c).coeff tou.πMatrix :=
  tou.projection.isEquivariant

private lemma equiv_I :
    (1 : Wrd Unit).coeff.IsEquivariant (atomW .unit c).coeff I := by
  rw [I,Ribbon.align_self]
  change (Coeff.triv .one).IsEquivariant (.triv .one) 1
  intro p g
  rw [Matrix.castInt_one, Matrix.one_mul, Matrix.mul_one]

omit [Nonempty W.α] [Subsingleton W.α] in
private lemma reading {d : ℕ} (h : m.Paid d) (s : W.Probe) (e : s.p ≠ m.p)
    (j : W.I) (g : W.I → GQ) :
    mod_Z tou.πMatrix s * m.lattice W j (dur k l) c d s g = d • mod_Z I s := by
  change (Matrix.castInt ℤ_[s.p] tou.πMatrix).map _ *
    (m.column s.p d (g j)).map _ = _
  rw [← Matrix.map_mul]
  ext ⟨⟩ ⟨⟩
  rw [Matrix.map_apply, h.column_proj tou e]
  simp [mod_Z,I]

variable (x₀ : PoseOf X r 1) (y : PoseOf X r (atomW m.A c))
    (z₀ : PoseOf X r (atomW .unit c))
    {d : ℕ} (D : m.Drop W r.root k l c d)

private abbrev spot : m.Snapshot k l x₀ y := D.slot x₀ y

omit [Nonempty W.α] in
private lemma spot_smoke :
    ((m.spot k l c x₀ y D).comp (m.smoke k l y z₀ tou.πMatrix)).relax (add_zero _).le =
      d • m.smoke k l x₀ z₀ I := by
  have h := D.plaque x₀ y
  apply Station.ext_shows_hits h.src (z₀.frost_slot ..) (m.hits W)
  intro s e
  let Z := (m.key r.root (dur k l)).zone
  have acc := s.sense.accurate_zone (h.zone_wf s e) (h.zone_restr s)
  have h₀ := h.shows s e Z.Fits (WZone.fits_zone _)
  have h₁ := m.smoke_shows k l y z₀ (m.unary_P c tou) s Z.Fits WZone.fits_glob
  have h₂ := m.smoke_shows k l x₀ z₀ (unary_I c) s Z.Fits WZone.fits_glob
  have h₃ := h₂.zsmul (d : ℤ)
  rw [natCast_zsmul, natCast_zsmul] at h₃
  exact ((h₀.comp h₁).relax (add_zero _).le).compared h₃ acc
    (fun g _ => m.reading k l c tou D.paid s e r.root g)

omit [Nonempty W.α] in
private lemma spot_snap (i : W.α) :
    m.snap k l x₀ y (m.spot k l c x₀ y D) i = d • m.hue C X c k l := by
  refine Eq.trans ?_ (m.hue_spec C X c k l x₀ y D i)
  simp only [snap,Drop.dab]

private lemma cancelSq {A : Type*} [Category* A] [Preadditive A] [Linear ℚ A]
    {X Y Z : A} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {d : ℕ} (hd : 0 < d)
    (e : (d • f) ≫ g = d • h) :
    f ≫ g = h := by
  rw [Preadditive.nsmul_comp, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at e
  exact smul_right_injective _ (by positivity : (d : ℚ) ≠ 0) e

private def ProjectsAt : Prop :=
  let n := (Ribbon.arrow C (X.prim m.A c) (X.prim .unit c) tou.πMatrix).toQ.localMap (.finite m.p)
  let g := Ribbon.goFlake C m.p (X.tag 1) (X.prim .unit c)
  ∃ (a : g.Allows k k) (b : n.Allows k k) (u : g.Allows l l) (v : n.Allows l l),
    m.hue C X c k l ≫ n.app b v = g.app a u

include x₀ y z₀ in
private lemma projects_slot (i : W.α) :
    m.ProjectsAt (C := C) (X := X) k l c tou := by
  obtain ⟨d,hd,⟨D⟩⟩ := clears_pos (m.drops W r.root k l c)
  have e := m.snap_sq k l x₀ y z₀ (m.spot k l c x₀ y D)
    (m.smoke k l y z₀ tou.πMatrix) (m.smoke k l x₀ z₀ I) d (m.spot_smoke k l c tou x₀ y z₀ D) i
  obtain ⟨a,u,ha⟩ := m.snap_smoke k l x₀ z₀ I (unary_I c) (equiv_I c) i
  obtain ⟨b,v,hb⟩ := m.snap_smoke k l y z₀ tou.πMatrix (m.unary_P c tou) (m.equiv_P c tou) i
  rw [ha,hb,spot_snap] at e
  exact ⟨a,b,u,v,cancelSq hd e⟩

private lemma projectsAt (hx : X.Valid C) :
    m.ProjectsAt (C := C) (X := X) k l c tou := by
  let V := basis hx.block
  have : Nonempty V.α := ⟨()⟩
  have : Subsingleton V.α := (covers_basis hx.block).one
  obtain ⟨_,t⟩ := (covers_basis hx.block).lays hx
  exact m.projects_slot k l c tou t.scalar (tagged t _ c) (tagged t _ c) ()

end Fax.Msg
namespace Marking

variable {Y : Primary} (B : Marking Y) (p : Nat.Primes) {X : Ribbon}

public lemma pigment_over (hx : X.Valid C) (q k l : ℝ) :
    (B.pigment C p X q k l).over (C.inBlockQ (X.axes C)) :=
  (B.msg p).hue_over hx k l q

public lemma pigment_projects (hx : X.Valid C) (q) :
    (B.pigment C p X q).Projects (Ribbon.goFlake C p _ _) (B.project C p X q) :=
  fun l => (B.msg p).projectsAt 0 l q ⟨B.π,(B.input p).unitary⟩ hx

end Marking
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
