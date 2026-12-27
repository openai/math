module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.Tag

/-!
# Compatible local étale columns and their global avatars

`Glaze` is an explicit criterion for exact agreement through the
transport, at the finite coefficient precision of a sensor.
It compares **after passing to local étale coordinates**,
i.e., writes the input as an application of the shoot matrix.

We also consider the case of a global representation where the
columns are global shoot applied to two constant vectors. The criterion
then reduces to a relation just on the absolute labels. In particular,
this works elementwise in a monochromatic region of the seam.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P3 P2 Disk Surf _root_.MeasureTheory MeasureTheory
open scoped _root_.Matrix

namespace Surf

abbrev Salt (p : Nat.Primes) (n : ℕ) := ZMod (p.val^n)
abbrev Spume (p : Nat.Primes) (n : ℕ) := SimpleFunc (Phase p) (WInt p n)

end Surf

variable {p : Nat.Primes} {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace MatRep

/-- Pointwise column in insertion frame coordinates from a vector
of local étale components. -/
def spotShoot (X : LocalRep p ι) (i : ℤ) (v : ι → Salt p n) :
    ι → WInt p n :=
  (X.shoot i).map (WInt.map p n) *ᵥ (algebraMap _ _ ∘ v)

end MatRep

namespace Surf.Job

/-- Proposed columns arise from compatible local étale columns
throughout the indicated event. -/
def Glaze (j : Job p ι) (e : Seam) (s : Set (PhasePair p))
    (ux uy : ι → Spume p n) :=
  ∃ vx vy : SimpleFunc (PhasePair p) (ι → Salt p n), ∀ z ∈ s,
    (∀ i, ux i z.1 = j.X.spotShoot (freq p j.cx z.1) (vx z) i) ∧
    (∀ i, uy i z.2 = j.X.spotShoot (freq p j.cy z.2) (vy z) i) ∧
    (∀ w, 0 < e.density z w → (j.X.clip n).act (WeilGroup.gal w) *ᵥ vy z = vx z)

variable {j : Job p ι} {e : Seam} {s : Set (PhasePair p)} {ux uy : ι → Spume p n}

lemma Glaze.restrict (h : j.Glaze e s ux uy) {e'} (le : e' ≤ e)
    {t} (sub : t ⊆ s) : j.Glaze e' t ux uy :=
  let ⟨vx,vy,h⟩ := h
  ⟨vx,vy,fun z m =>
    let ⟨x,y,l⟩ := h z (sub m)
    ⟨x,y,fun w pos => l w (pos.trans_le (Seam.density_mono le ..))⟩⟩

end Surf.Job

namespace MatRep

/-- Frame column from a simple vector of local components. -/
def localShoot (X : LocalRep p ι) (c : ℝ) (v : SimpleFunc (Phase p) (ι → Salt p n)) :
    ι → Spume p n :=
  (X.phaseShoot c).map (Mist.red p n) *ᵥ
    fun i => v.map (fun a => algebraMap _ _ (a i))

lemma localShoot_apply (X : LocalRep p ι) (c : ℝ)
    (v : SimpleFunc (Phase p) (ι → Salt p n)) (i θ) :
    X.localShoot c v i θ = X.spotShoot (freq p c θ) (v θ) i :=
  (SimpleFunc.evalRingHom θ).map_mulVec _ _ _

/-- Job from a global representation. -/
def surfJob (G : MatRep ℤ_[p] GQ ι) (o : Dir) (cx cy : ℝ) : Job p ι :=
  ⟨G.res (ratPlace p).loc,o,cx,cy⟩

variable (G : MatRep ℤ_[p] GQ ι)

/-- Convert a global étale vector to local étale coordinates phase-by-phase. -/
def shear (v : ι → Salt p n) : SimpleFunc (Phase p) (ι → Salt p n) where
  toFun θ := (G.clip n).act θ.rep.g⁻¹ *ᵥ v
  measurableSet_fiber' a := by
    have hg : Measurable (fun θ : Phase p ↦ θ.rep.g) :=
      TimeType.continuous_g.measurable.comp Phase.measurable_rep
    exact hg.inv (((G.clip_act_lc n).comp (· *ᵥ v)).isOpen_fiber a).measurableSet
  finite_range' := Set.toFinite _

lemma localShoot_shear (c : ℝ) (v : ι → Salt p n) :
    (G.res (ratPlace p).loc).localShoot c (G.shear v) =
      G.globalShoot n c *ᵥ (algebraMap _ _ ∘ v) := by
  unfold localShoot globalShoot
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext i θ
  have eq :
      ((G.clip n).act θ.rep.g⁻¹).map (algebraMap _ (WInt p n)) =
        (G.phaseLabel n).inv.map (SimpleFunc.evalRingHom θ) :=
    Matrix.ext fun a b => PadicInt.map_toZModPow
      (algebraMap _ (WInt p n)) (algebraMap (Salt p n) _) (G.act θ.rep.g⁻¹ a b)
  refine Eq.trans ((algebraMap _ (WInt p n)).map_mulVec ((G.clip n).act θ.rep.g⁻¹) v i) ?_
  rw [eq]
  exact ((SimpleFunc.evalRingHom θ).map_mulVec (G.phaseLabel n).inv
    (algebraMap _ _ ∘ v) i).symm

end MatRep

namespace Surf.Job

variable {j : Job p ι} {e : Seam} {s : Set (PhasePair p)}

lemma glaze_localShoot (vx vy : SimpleFunc (Phase p) (ι → Salt p n))
    (h : ∀ z ∈ s, ∀ w, 0 < e.density z w →
      (j.X.clip n).act (WeilGroup.gal w) *ᵥ vy z.2 = vx z.1) :
    j.Glaze e s (j.X.localShoot j.cx vx) (j.X.localShoot j.cy vy) :=
  ⟨vx.comp _ measurable_fst, vy.comp _ measurable_snd, fun z m =>
    ⟨fun _ => j.X.localShoot_apply .., fun _ => j.X.localShoot_apply .., h z m⟩⟩

end Surf.Job

namespace MatRep

variable {G : MatRep ℤ_[p] GQ ι} {e : Seam} {s : Set (PhasePair p)}

lemma shear_label {vx vy : ι → Salt p n} {z : PhasePair p} {w}
    (h : (G.clip n).act (Phase.label z w).g *ᵥ vy = vx) :
    ((G.res (ratPlace p).loc).clip n).act (WeilGroup.gal w) *ᵥ G.shear vy z.2 =
      G.shear vx z.1 := by
  subst vx
  change (G.clip n).act ((ratPlace p).loc (WeilGroup.gal w)) *ᵥ
      (G.clip n).act z.2.rep.g⁻¹ *ᵥ vy =
    (G.clip n).act z.1.rep.g⁻¹ *ᵥ (G.clip n).act (Phase.label z w).g *ᵥ vy
  rw [Phase.label_g,div_eq_mul_inv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← map_mul, ← map_mul, mul_assoc z.1.rep.g, inv_mul_cancel_left]

lemma glaze_globalShoot (o : Dir) (cx cy : ℝ) (vx vy : ι → Salt p n)
    (h : ∀ z ∈ s, ∀ w, 0 < e.density z w →
      (G.clip n).act (Phase.label z w).g *ᵥ vy = vx) :
    (G.surfJob o cx cy).Glaze e s
      (G.globalShoot n cx *ᵥ (algebraMap _ _ ∘ vx))
      (G.globalShoot n cy *ᵥ (algebraMap _ _ ∘ vy)) := by
  rw [← localShoot_shear, ← localShoot_shear]
  refine (G.surfJob o cx cy).glaze_localShoot _ _ (fun z m w pw => ?_)
  exact shear_label (h z m w pw)

/-- Monochrome seam at the indicated finite precision and direction. -/
def Solid (G : MatRep ℤ_[p] GQ ι) (o : Dir) (e : Seam) (A : Matrix ι ι (Salt p n)) :=
  ∀ z, 0 < e z → (G.clip n).act (o.dest z.g z.g⁻¹) = A

variable {A : Matrix ι ι (Salt p n)} {o : Dir}

lemma Solid.square (h : G.Solid o e A) (z) (hz : 0 < e z) :
    (G.clip n).act z.g * o.src A 1 = o.dest A 1 := by
  rw [← h z hz]
  cases o
  · exact Matrix.mul_one _
  · exact (map_mul (G.clip n).act z.g z.g⁻¹).symm.trans (by rw [mul_inv_cancel,map_one]; rfl)

lemma Solid.restrict (h : G.Solid o e A) {e'} (le : e' ≤ e) :
    G.Solid o e' A :=
  fun z hz => h z (hz.trans_le (le z))

lemma Solid.glaze_aux (h : G.Solid o e A) (cx cy : ℝ) (s : Set (PhasePair p)) (k : ι) :
    (G.surfJob o cx cy).Glaze e s
      ((G.globalShoot n cx * (o.dest A 1).map (algebraMap _ _)).col k)
      ((G.globalShoot n cy * (o.src A 1).map (algebraMap _ _)).col k) := by
  refine glaze_globalShoot o cx cy ((o.dest A 1).col k) ((o.src A 1).col k) ?_
  exact fun z _ w pw => congrArg (·.col k) (h.square _ ((e.density_pos z w).mp pw))

lemma Solid.glaze (h : G.Solid o e A) (cx cy : ℝ) (s : Set (PhasePair p)) (k : ι) :
    let u := (G.globalShoot n (o.src cx cy)).col k
    let v := (G.globalShoot n (o.dest cx cy) * A.map (algebraMap _ _)).col k
    (G.surfJob o cx cy).Glaze e s (o.dest v u) (o.src v u) := by
  have g := h.glaze_aux cx cy s k
  have eq :
      (1 : Matrix ι ι (Salt p n)).map (algebraMap _ (Spume p n)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  cases o
  · rw [Dir.src_toX,eq,Matrix.mul_one] at g
    exact g
  · rw [Dir.dest_toY,eq,Matrix.mul_one] at g
    exact g

end MatRep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
