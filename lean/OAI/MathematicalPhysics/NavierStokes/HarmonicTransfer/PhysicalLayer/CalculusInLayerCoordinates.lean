module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.Geometry
public import OAI.Analysis.AsymptoticField.Material

/-!
# Calculus in layer coordinates

Preparations for layer verification (Sew.API). In particular we set
up an intermediate package `Ready`: it will suffice to construct a
physical solution and verify, and either Direct or Dynamic yields it.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalLayer

open Set Filter
open Analysis.AsymptoticField
open scoped Topology Matrix

variable [Scale]

open Verify
open scoped FastCol Matrix.Norms.Elementwise

variable {T : Trial} {s : Spot}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : Spot → E}

/-- Run through time at a fixed label. -/
def look (s : Spot) (t : 𝓡) : Spot := ((t, s.1.2), s.2)

theorem lookAt (s : Spot) (t : 𝓡) : HasRegularDerivAlongAt t 1 (look s) dt :=
  (HasRegularDerivAlongAt.id.prod (HasRegularDerivAlongAt.const _)).prod
    (HasRegularDerivAlongAt.const _)

variable {F G : Spot → AsymptoticVector3} {v w : AsymptoticVector3}

omit [Model E E₀] in
theorem dir_spatial (f : Spot → E) (s : Spot) (v : AsymptoticVector3) :
    dirDerivWithin univ (0, v) f s = ∑ i, v i • dirDerivWithin univ (ax i) f s := by
  have e : ((0 : 𝓡 × 𝓡), v) = ∑ i, v i • ax i := by
    ext <;> simp [ax, asymptoticUnitVec, Prod.fst_sum,
      Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e]
  simp only [dirDerivWithin_univ, map_sum, map_smul]

theorem alongAt (hf : RegularAt F s) : RegularAt (along F) s :=
  RegularAt.id.fst.prod hf

theorem dir_comp (hf : RegularAt F s) (hg : RegularAt f (along F s)) (d) :
    dirDerivWithin univ d (f ∘ along F) s = dirDerivWithin univ
      (d.1, dirDerivWithin univ d F s) f (along F s) := by
  rw [← dirDerivWithin_along hf]
  exact hg.cdr.dirDerivWithin_after (alongAt hf).cdr d

theorem jac_comp (hf : RegularAt F s) (hg : RegularAt G (along F s)) :
    jac (G ∘ along F) s = jac G (along F s) * jac F s :=
  jacobianWithin_comp (g := fun x => G (s.1, x)) hg.holdLeft.diff hf.holdLeft.diff

theorem jac_onto (hf : RegularAt F s) (hd : (jac F s).det ≠ 0) :
    Function.Surjective (fun v => dirDerivWithin univ (0, v) F s) := by
  simp_rw [← hf.dirDerivWithin_right]
  exact surjective_dirDerivWithin hd

theorem axis_dot {p : Spot → 𝓡} (h : ∀ i, w i ≠ 0 →
    v ⬝ᵥ dirDerivWithin univ (ax i) F s + dirDerivWithin univ (ax i) p s = 0) :
    v ⬝ᵥ dirDerivWithin univ (0, w) F s + dirDerivWithin univ (0, w) p s = 0 := by
  rw [dir_spatial F, dir_spatial p, dotProduct_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [dotProduct_smul, ← smul_add]
  by_cases he : w i = 0
  · rw [he, zero_smul]
  · rw [h i he, smul_zero]

theorem Trial.EquationsAt.dot (h : T.EquationsAt s) (w) :
    (T.D T.V s - T.coeff s.1 • T.tension s) ⬝ᵥ dirDerivWithin univ (0, w) T.Y s +
      dirDerivWithin univ (0, w) T.p s = 0 :=
  axis_dot fun i _ => h.momentum i

theorem Trial.ClosedAt.dot (h : T.ClosedAt s) (v w) :
    dirDerivWithin univ (0, v) T.V s ⬝ᵥ dirDerivWithin univ (0, w) T.Y s =
      dirDerivWithin univ (0, w) T.V s ⬝ᵥ dirDerivWithin univ (0, v) T.Y s := by
  rw [dir_spatial T.V s v, dir_spatial T.Y s v, sum_dotProduct, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, dotProduct_smul, dir_spatial T.Y s w, dir_spatial T.V s w,
    dotProduct_sum, sum_dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, smul_dotProduct, h i j]

theorem closed_iff :
    T.ClosedAt s ↔ ∀ v w, dirDerivWithin univ (0, v) T.V s ⬝ᵥ dirDerivWithin univ (0, w) T.Y s =
      dirDerivWithin univ (0, w) T.V s ⬝ᵥ dirDerivWithin univ (0, v) T.Y s :=
  ⟨fun h => h.dot, fun h _ _ => h _ _⟩

theorem curl_zero_iff (hf : RegularAt F s) :
    curlX F s = 0 ↔ ∀ v w, dirDerivWithin univ (0, v) F s ⬝ᵥ w =
      dirDerivWithin univ (0, w) F s ⬝ᵥ v := by
  change axial (jac F s) = 0 ↔ _
  simp_rw [← jac_mul hf]
  constructor
  · intro h v w
    rw [dotProduct_comm, dotProduct_comm _ v, ← sub_eq_zero,
      ← dot_cross_axial, h, dotProduct_zero]
  · intro h
    funext i
    have := h (asymptoticUnitVec (i + 1)) (asymptoticUnitVec (i + 2))
    rw [axial_apply, Pi.zero_apply, sub_eq_zero]
    simpa [asymptoticUnitVec] using this

theorem curl_add (hf : RegularAt F s) (hg : RegularAt G s) :
    curlX (fun z => F z + G z) s = curlX F s + curlX G s :=
  hf.holdLeft.ccurl_add hg.holdLeft

theorem curl_sub (hf : RegularAt F s) (hg : RegularAt G s) :
    curlX (fun z => F z - G z) s = curlX F s - curlX G s :=
  hf.holdLeft.ccurl_sub hg.holdLeft

theorem div_sub (hf : RegularAt F s) (hg : RegularAt G s) :
    divX (fun z => F z - G z) s = divX F s - divX G s :=
  hf.holdLeft.cdiv_sub hg.holdLeft

/-! ### Regularity and label rates -/

def height (a : 𝓡 → 𝓡) (s : Spot) := a (s.2 2)

theorem dir_height {a : 𝓡 → 𝓡} (ha : RegularAt a (s.2 2)) (d : Spot) :
    dirDerivWithin univ d (height a) s = d.2 2 * dirDerivWithin univ 1 a (s.2 2) := by
  refine (ha.cdr.dirDerivWithin_after (f := fun z : Spot => z.2 2) (x := s)
    (RegularAt.id.snd.apply 2).cdr d).trans ?_
  rw [RegularAt.id.snd.cdr.dirDerivWithin_apply,
    RegularAt.id.cdr.dirDerivWithin_snd, dirDerivWithin_id_univ,
    ← smul_eq_mul, ← dirDerivWithin_smul_dir, smul_eq_mul, mul_one]

theorem angle_height {a : 𝓡 → 𝓡} (ha : RegularAt a (s.2 2)) :
    dirDerivWithin univ (ax 1) (height a) s = 0 := by
  rw [dir_height ha]
  simp [ax, asymptoticUnitVec]

namespace Interior

variable (h : Interior T)
include h

theorem VReg : RegularOn T.V T.full :=
  h.regular.dir ((RegularOn.const _).prod h.vReg) h.fullOpen

theorem strandReg : RegularOn T.strand T.full :=
  h.regular.dir ((RegularOn.const _).prod h.wReg) h.fullOpen

theorem aFull : RegularOn (height T.a) T.full :=
  h.aReg.comp (RegularOn.id.snd.apply 2) (fun _ hs => hs.2)

theorem cutFull : RegularOn (height T.cut) T.full :=
  h.cutReg.comp (RegularOn.id.snd.apply 2) (fun _ hs => hs.2)

theorem vAt (hs : s ∈ T.full) : RegularAt T.v s :=
  h.vReg.regAt (h.fullOpen.mem_nhds hs)

theorem wAt (hs : s ∈ T.full) : RegularAt T.w s :=
  h.wReg.regAt (h.fullOpen.mem_nhds hs)

theorem pAt (hs : s ∈ T.full) : RegularAt T.p s :=
  h.pReg.regAt (h.fullOpen.mem_nhds hs)

theorem VAt (hs : s ∈ T.full) : RegularAt T.V s :=
  h.VReg.regAt (h.fullOpen.mem_nhds hs)

theorem strandAt (hs : s ∈ T.full) : RegularAt T.strand s :=
  h.strandReg.regAt (h.fullOpen.mem_nhds hs)

theorem aAt (hs : s ∈ T.full) : RegularAt (height T.a) s :=
  h.aFull.regAt (h.fullOpen.mem_nhds hs)

theorem cutAt (hs : s ∈ T.full) : RegularAt (height T.cut) s :=
  h.cutFull.regAt (h.fullOpen.mem_nhds hs)

theorem aLevel (hs : s ∈ T.full) : RegularAt T.a (s.2 2) :=
  h.aReg.regAt (h.levels_open.mem_nhds hs.2)

theorem cutLevel (hs : s ∈ T.full) : RegularAt T.cut (s.2 2) :=
  h.cutReg.regAt (h.levels_open.mem_nhds hs.2)

theorem D_a (hs : s ∈ T.film) : T.D (height T.a) s = 0 :=
  (dir_height (h.aLevel (h.filmFull hs)) _).trans (h.equations _ hs).weight

theorem D_cut (hs : s ∈ T.film) : T.D (height T.cut) s = 0 :=
  (dir_height (h.cutLevel (h.filmFull hs)) _).trans (h.equations _ hs).cutoff

theorem cave (hs : s ∈ T.full) (hc : T.cut (s.2 2) ≠ 1) :
    T.a (s.2 2) = 0 ∧ T.tension s = 0 := by
  have ha : T.a (s.2 2) = 0 := not_ne_iff.mp (mt (h.buffer _ hs.2) hc)
  simp [ha, Trial.tension]

theorem edge_zero (hs : s ∈ T.faces) :
    ∀ᶠ z in 𝓝 s, T.cut (z.2 2) = 0 ∧ T.a (z.2 2) = 0 ∧ T.tension z = 0 := by
  filter_upwards [level_continuous.continuousAt.eventually (h.edge _ hs.2),
    h.fullOpen.mem_nhds (h.facesFull hs)] with z he hz
  exact ⟨he, h.cave hz (he ▸ zero_ne_one)⟩

end Interior

namespace Scene
variable (h : Scene T)
include h

theorem worldOpen : IsOpen T.world :=
  h.base_open.prod isOpen_univ

theorem HAt (hs : s ∈ T.world) : RegularAt T.H s :=
  h.incidentReg.regAt (h.worldOpen.mem_nhds hs)

theorem bVacAt (hs : s ∈ T.vacuum) : RegularAt T.bVac s :=
  RegPast.atPt h.vacuumReg hs

theorem VvacAt (hs : s ∈ T.vacuum) : RegularAt T.Vvac s :=
  (h.bVacAt hs).add (h.HAt hs.1)

theorem Vvac_curl (hs : s ∈ T.faces) : curlX T.Vvac (T.place s) = 0 := by
  have hv := h.vac_face hs
  unfold Trial.Vvac
  rw [curl_add (h.bVacAt hv) (h.HAt hv.1),
    (h.vacuum _ hv).2, (h.incident _ (h.facesFilm hs)).2, add_zero]

end Scene

/-! ### Jacobian transport -/

theorem proj_jac (s : Spot) : jac (fun z => z.2) s = 1 :=
  jacobianWithin_id s.2

theorem zero_jac (s : Spot) : jac (fun _ => 0) s = 0 :=
  jacobianWithin_const_univ ..

theorem divX_zero (s : Spot) : divX (fun _ => 0) s = 0 :=
  cdiv_const ..

theorem jacReg {U : Set Spot} (hf : RegularOn F U) (ho : IsOpen U) :
    RegularOn (jac F) U :=
  hf.jacobianWithin_slice ho

theorem Atlas.JReg {M} (h : Atlas M) : RegularOn M.J M.full :=
  (jacReg h.regular h.fullOpen).det

theorem Atlas.JAt {M} (h : Atlas M) (hs : s ∈ M.full) : RegularAt M.J s :=
  h.JReg.regAt (h.fullOpen.mem_nhds hs)

section

variable {u b : Spot → AsymptoticVector3} {d : 𝓡 × 𝓡}
  (hf : RegularAt F s) (hb : RegularAt b s) (hu : RegularAt u (along F s))
  (h : (fun z => dirDerivWithin univ (d, b z) F z) =ᶠ[𝓝 s] u ∘ along F)
include hf hb hu h

theorem jac_transport :
    dirDerivWithin univ (d, b s) (jac F) s = jac u (along F s) * jac F s - jac F s * jac b s :=
  Material.change_jacobianWithin (P := Function.curry F) hf hb.holdLeft hu.holdLeft
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually h)

theorem det_transport :
    dirDerivWithin univ (d, b s) (fun z => (jac F z).det) s =
      (jac F s).det * (divX u (along F s) - divX b s) :=
  Material.change_det (P := Function.curry F) hf hb.holdLeft hu.holdLeft
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually h)

end

theorem Interior.D_strand (h : Interior T) (hs : s ∈ T.film) :
    T.D T.strand s = dirDerivWithin univ (0, T.w s) T.V s := by
  have hi := h.filmFull hs
  unfold Trial.strand Trial.V Trial.D
  rw [Material.commutator (h.reg hi)
      ((RegularAt.const (1, 0)).prod (h.vAt hi)) ((RegularAt.const 0).prod (h.wAt hi)),
    (RegularAt.const _).cdr.dirDerivWithin_prod (h.wAt hi).cdr,
    (RegularAt.const _).cdr.dirDerivWithin_prod (h.vAt hi).cdr,
      dirDerivWithin_const, dirDerivWithin_const,
    ← (h.equations _ hs).transported]
  simp [Trial.D, dirDerivWithin_zero_dir]

/-! ### Periodicity -/

namespace Atlas

variable {M : Slab} (h : Atlas M)
include h

theorem shift_dir {d : Spot}
    (he : ∀ z ∈ M.full, f (z + d) = f z)
    (hs : s ∈ M.full) (v) :
    dirDerivWithin univ v f (s + d) = dirDerivWithin univ v f s := by
  rw [← dirDerivWithin_comp_add_right]
  exact dirDerivWithin_congr_near (Eventually.mono (h.fullOpen.mem_nhds hs) he) v

theorem periodic_dir (hp : M.Periodic f)
    {v : Spot → AsymptoticVector3} (hv : M.Periodic v) (d : 𝓡 × 𝓡) :
    M.Periodic (fun z => dirDerivWithin univ (d, v z) f z) where
  meridian s hs := by
    rw [hv.meridian s hs]
    exact h.shift_dir hp.meridian hs _
  angle s hs := by
    rw [hv.angle s hs]
    exact h.shift_dir hp.angle hs _

end Atlas

theorem Interior.periodic_V (h : Interior T) : T.Periodic T.V :=
  h.periodic_dir h.periodic h.vPeriodic (1, 0)

theorem Interior.periodic_strand (h : Interior T) : T.Periodic T.strand :=
  h.periodic_dir h.periodic h.wPeriodic 0

theorem periodic_height (M : Slab) (a) : M.Periodic (height a) := by
  constructor
  · simp [height, Slab.dx, asymptoticUnitVec]
  · simp [height, Slab.da, asymptoticUnitVec]

/-! ### Differential forms -/

/-- Exterior derivative of `A · dB`, evaluated on two spatial vectors. -/
def wedge (A B : Spot → AsymptoticVector3) (v w : AsymptoticVector3) (s : Spot) :=
  dirDerivWithin univ (0, v) A s ⬝ᵥ dirDerivWithin univ (0, w) B s -
    dirDerivWithin univ (0, w) A s ⬝ᵥ dirDerivWithin univ (0, v) B s

section
variable {A B : Spot → AsymptoticVector3}

/-- Exterior derivative of a momentum equation. -/
theorem wedge_zero {p : Spot → 𝓡} (ha : RegularAt A s) (hb : RegularAt B s) (hp : RegularAt p s)
    (he : ∀ᶠ z in 𝓝 s, ∀ w, A z ⬝ᵥ dirDerivWithin univ
      (0, w) B z + dirDerivWithin univ (0, w) p z = 0)
    (v w) : wedge A B v w s = 0 := by
  have R (i j : AsymptoticVector3) :
      dirDerivWithin univ (0, i) A s ⬝ᵥ dirDerivWithin univ (0, j) B s +
      A s ⬝ᵥ dirDerivWithin univ (0, i) (dirDerivWithin univ (0, j) B) s +
      dirDerivWithin univ (0, i) (dirDerivWithin univ (0, j) p) s = 0 := by
    have h : (fun z => A z ⬝ᵥ dirDerivWithin univ (0, j) B z +
      dirDerivWithin univ (0, j) p z) =ᶠ[𝓝 s] fun _ => 0 :=
      he.mono fun _ hz => hz j
    have := dirDerivWithin_congr_near h (0, i)
    rwa [dirDerivWithin_const, (ha.dot (hb.cd _)).cdr.dirDerivWithin_add (hp.cd _).cdr,
      ha.dirDerivWithin_dotProduct (hb.cd _)] at this
  have e := (R v w).trans (R w v).symm
  rw [hb.dirDerivWithin_comm, hp.dirDerivWithin_comm, add_left_inj, add_left_inj] at e
  exact sub_eq_zero.mpr e

theorem wedge_rate (ha : RegularAt A s) (hb : RegularAt B s)
    (hs : dirDerivWithin univ dt B =ᶠ[𝓝 s] A) (v w) :
    HasRegularDerivAlongAt s dt (wedge A B v w) (wedge (dirDerivWithin univ dt A) B v w s) := by
  refine ((((ha.cd (0, v)).cdat dt).dot ((hb.cd (0, w)).cdat dt)).sub
      (((ha.cd (0, w)).cdat dt).dot ((hb.cd (0, v)).cdat dt))).of_eq ?_
  simp only [ha.dirDerivWithin_comm dt, hb.dirDerivWithin_comm dt, dirDerivWithin_congr_near hs]
  rw [dotProduct_comm (dirDerivWithin univ (0, v) A s), add_sub_add_right_eq_sub]
  rfl

theorem wedgeReg {S : Set Spot} (ha : RegularOn A S) (hb : RegularOn B S) (ho : IsOpen S) (v w) :
    RegularOn (wedge A B v w) S :=
  ((ha.dir (.const _) ho).dot (hb.dir (.const _) ho)).sub
    ((ha.dir (.const _) ho).dot (hb.dir (.const _) ho))

end

/-! ### Recharting within a film -/

variable {M : Slab}

/-- Change of labels. -/
structure Relabel (M : Slab) (F : Spot → AsymptoticVector3) : Prop extends Atlas M where
  regF : RegularOn F M.full
  maps : MapsTo (along F) M.film M.film
  faces : MapsTo (along F) M.faces M.faces
  periods : M.Periodic (fun z => F z - z.2)
  covers : SurjOn (along F) M.film M.film
  det : ∀ ⦃s⦄, s ∈ M.film → (jac F s).det ≠ 0

namespace Relabel
variable (h : Relabel M F)
include h

theorem FAt (hs : s ∈ M.film) : RegularAt F s :=
  h.regF.regAt (h.fullOpen.mem_nhds (h.filmFull hs))

theorem inside : MapsTo (along F) M.inside M.inside := by
  intro s hs
  have hi := Slab.interiorFilm hs
  apply inside_of_nhds
  rw [← along_nhds (h.FAt hi) (h.det hi), mem_map]
  exact mem_of_superset (h.insideOpen.mem_nhds hs)
    (fun _ hz => h.maps (Slab.interiorFilm hz))

theorem cover_faces : SurjOn (along F) M.faces M.faces := by
  intro s hs
  obtain ⟨z, hz, rfl⟩ := h.covers (h.facesFilm hs)
  refine ⟨z, (h.not_inside hz).mp fun hi => ?_, rfl⟩
  exact (h.not_inside (h.maps hz)).mpr hs (h.inside hi)

theorem cover_inside : SurjOn (along F) M.inside M.inside := by
  intro s hs
  obtain ⟨z, hz, rfl⟩ := h.covers (Slab.interiorFilm hs)
  refine ⟨z, not_not.mp (fun hn => ?_), rfl⟩
  exact (h.not_inside (h.maps hz)).mpr (h.faces ((h.not_inside hz).mp hn)) hs

theorem da (hs : s ∈ M.full) : along F (s + Slab.da) = along F s + Slab.da := by
  have := h.periods.angle s hs
  refine Prod.ext rfl ?_
  change F (s + Slab.da) = F s + Slab.da.2
  rwa [Prod.snd_add, sub_eq_iff_eq_add, ← add_assoc, sub_add_cancel] at this

theorem toFull (hs : s ∈ M.film) : along F s ∈ M.full :=
  h.filmFull (h.maps hs)

theorem regAlong : RegularOn (along F) M.full :=
  RegularOn.id.fst.prod h.regF

theorem atImage (hs : s ∈ M.film) : RegularAt M.Y (along F s) :=
  h.reg (h.toFull hs)

theorem coordAt (hs : s ∈ M.film) : RegularAt (M.Y ∘ along F) s :=
  (h.atImage hs).comp (alongAt (h.FAt hs))

theorem J_comp (hs : s ∈ M.film) :
    (jac (M.Y ∘ along F) s).det = M.J (along F s) * (jac F s).det := by
  rw [jac_comp (h.FAt hs) (h.atImage hs), Matrix.det_mul]
  rfl

theorem nonsingular_comp (hs : s ∈ M.film) : (jac (M.Y ∘ along F) s).det ≠ 0 := by
  rw [h.J_comp hs]
  exact mul_ne_zero (h.nonsingular _ (h.toFull hs)) (h.det hs)

end Relabel

/-- Reparametrized placement (material in dynamic verification). -/
def Trial.Z (T : Trial) (F : Spot → AsymptoticVector3) := T.Y ∘ along F

/-! ### Common package to be verified -/

/-- Angular chart: in these labels the transported field is the unit
coordinate vector, and the volume density is independent of angle. -/
structure Angular (T : Trial) (F : Spot → AsymptoticVector3) : Prop extends Relabel T.toSlab F where
  tangent : ∀ ⦃s⦄, s ∈ T.film → T.w (along F s) = dirDerivWithin univ (ax 1) F s
  invariant_a : ∀ ⦃s⦄, s ∈ T.film → height T.a (along F s) = height T.a s
  invariant_cut : ∀ ⦃s⦄, s ∈ T.film → height T.cut (along F s) = height T.cut s
  symmetric : ∀ ⦃s⦄, s ∈ T.inside →
    dirDerivWithin univ (ax 1) (fun z => (jac (T.Y ∘ along F) z).det) s = 0

/-- It suffices to sew velocity values, with open patches of
irrotational motion accumulating on the seam. -/
structure Ready (T : Trial) : Prop extends Scene T where
  agrees : ∀ s ∈ T.faces, T.V s = T.Vvac (T.place s)
  clear : ∀ s ∈ T.faces, ∃ᶠ z in 𝓝 s, z ∈ T.inside ∧ ∀ᶠ y in 𝓝 z, T.ClosedAt y
  coordinate : ∃ F, Angular T F

theorem Angular.push (h : Angular T F) (hs : s ∈ T.film) :
    T.strand (along F s) = dirDerivWithin univ (ax 1) (T.Y ∘ along F) s := by
  rw [Trial.strand, h.tangent hs, dir_comp (h.FAt hs) (h.atImage hs)]
  rfl

theorem Direct.ready (h : Direct T) : Ready T where
  toScene := h.toScene
  agrees := h.agrees
  clear s hs := ((h.inside_frequently (h.facesFilm hs)).and_eventually
      (h.closed _ hs).eventually_nhds).mono fun z hz =>
    ⟨hz.1, Eventually.mp (h.insideOpen.mem_nhds hz.1) hz.2⟩
  coordinate := ⟨Prod.snd, {
    toAtlas := h.toAtlas
    regF := RegularOn.id.snd
    maps := fun _ hs => hs
    faces := fun _ hs => hs
    periods := by constructor <;> simp
    covers := fun s hs => ⟨s, hs, rfl⟩
    det := fun _ _ => by rw [proj_jac, Matrix.det_one]; exact one_ne_zero
    tangent := fun s hs => by
      change T.w s = _
      rw [h.angular _ hs, RegularAt.id.cdr.dirDerivWithin_snd, dirDerivWithin_id_univ]
      rfl
    invariant_a := fun _ _ => rfl
    invariant_cut := fun _ _ => rfl
    symmetric := fun _ hs => h.symmetric _ (Slab.interiorFilm hs)
  }⟩

end HarmonicTransfer.PhysicalLayer

end

end OAI.MathematicalPhysics.NavierStokes
