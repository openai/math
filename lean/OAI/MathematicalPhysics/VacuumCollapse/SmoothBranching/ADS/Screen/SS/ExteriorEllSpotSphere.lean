module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.SafeJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI

/-!
# Jets of screen data

`BoundS` bounds a finite jet of the radial extension of a field from
the screen, at unit radius. Here we pass to ambient `SafeJet` bounds,
including on compositions, and at any radius. We also give the trace
from the bulk to the screen.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS

set_option autoImplicit false

public section

open ZoomCalc AxK
open scoped Matrix

variable [Zoom]

variable {E R : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E]
  {k : ℕ} {q s w : ℝ}

namespace SpotSphere

section
variable [KGeom]
variable {n : ℕ} {x : KV (n+1)}

lemma exact (h : ExactPrice q (krad x)) : ExactPrice q x := by
  have j := h.smul (exactPrice_ksph_val (KSph.toSph x))
  rwa [add_zero, KSph.krad_smul_toSph] at j

lemma hol (h : Low q x) :
    Hol (fun y => (KSph.toSph y).1) (disc q x) :=
  fun _ a m => (regularZ_toSph n q).hol _ h a m

variable [ArcTheory]

lemma jet (h : Low (-s) x) :
    SafeJet k s 0 (fun y => (KSph.toSph y).1) x := by
  simpa only [neg_neg] using SafeJet.of_disc (k := k) (hol h) (fun _ _ => KSph.price_zero _)

/-- Width mapping on any shell of cost at most q in depth. -/
lemma maps (h : Low q x) (hw : 0 ≤ w) :
    Set.MapsTo KSph.toSph (disc (q+w) x) (kBall w (KSph.toSph x)) := by
  intro y hy
  have my : y ∈ disc q x := disc_anti (le_add_of_nonneg_right hw) hy
  obtain ⟨r, t, z⟩ := mem_disc.mp hy
  exact ⟨_, by linarith,
    (hol h).price_sub_disc (fun _ _ => KSph.price_zero _) my mem_disc_self z⟩

lemma hol_comp {B : Type} [Arcs B] (h : Low q x) (hw : 0 ≤ w)
    {f : KSph n → B} (hf : Hol f (kBall w (KSph.toSph x))) :
    Hol (fun y => f (KSph.toSph y)) (disc (q+w) x) :=
  hf.comp (((regularZ_toSph n q).hol _ h).mono
    (disc_anti (le_add_of_nonneg_right hw))) (maps h hw)

end
end SpotSphere

variable {f g : KS2 → E}

namespace BoundS

lemma of_jet (h : ∀ n : KS2, SafeJet k 0 q (fun y => f (KSph.toSph y)) n.val) :
    BoundS k q f := by
  intro n m r v hv
  simpa only [mul_zero, add_zero] using (h n).bound m r v hv

variable [Reps E R] [KGeom]

lemma jet (h : BoundS k q f) (r : RegularZ w f Set.univ) (n : KS2) :
    SafeJet k 0 q (fun y => f (KSph.toSph y)) n.val := by
  refine ⟨(r.hol n trivial).pull_ksph_at, fun m u v hv => ?_⟩
  simpa only [mul_zero, add_zero] using h n m u v hv

variable [Cart E] [ArcTheory]

lemma coord : BoundS k 0 (fun n => n.val) :=
  of_jet fun n => SpotSphere.jet (by rw [neg_zero]; exact (exactPrice_ksph_val n).low)

lemma jet_comp {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (h : BoundS k q f) (r : RegularZ w f Set.univ)
    {g : A → KS2} {x} (hg : SafeJet k s 0 (fun y => (g y).val) x) :
    SafeJet k s q (fun y => f (g y)) x := by
  simpa only [KSph.toSph_val_self] using (h.jet r (g x)).comp'
    (f := fun y => (g y).val) hg (by simp)

lemma jet_lo (h : BoundS k q f) (r : RegularZ w f Set.univ)
    {x} (d : Low (-s) x) :
    SafeJet k s q (fun y => f (KSph.toSph y)) x :=
  h.jet_comp r (SpotSphere.jet d)

lemma jet_all (h : BoundS k q f) (r : RegularZ w f Set.univ)
    {x} (d : ExactPrice (-s) (krad x)) :
    SafeJet k s q (fun y => f (KSph.toSph y)) x :=
  h.jet_lo r (SpotSphere.exact d).low

lemma of_tight {f : KS2 → E} (h : TightZ f) (b : ∀ n, Price q (f n)) :
    BoundS k q f := by
  refine of_jet fun n => ?_
  have j := (h.hol_univ.mono (Set.subset_univ (kBall 0 n))).pull_ksph le_rfl
  simpa only [neg_zero] using SafeJet.of_disc (k := k) j (fun _ _ => b _)

lemma pre_tight (h : BoundS k q f) (r : RegularZ w f Set.univ)
    {g : KS2 → KS2} (hg : TightZ g) :
    BoundS k q (fun n => f (g n)) := by
  refine of_jet fun n => h.jet_comp r ?_
  have j := (tightZ_ksph_val _).comp_univ hg
  exact (of_tight j (fun _ => KSph.price_zero _)).jet (j.regularZ le_rfl) n

end BoundS

namespace SpotSphere

section

variable [Cart E]

omit [Cart E] [Arcs E] in
lemma value (h : BoundS k q f) (n : KS2) : Price q (f n) := by
  simpa [KSph.toSph_val_self] using h n 0 (Nat.zero_le _) 0 .zero

omit [Cart E] [Arcs E] in
lemma of_value (h : ∀ n, Price q (f n)) : BoundS 0 q f := by
  intro x n hn v _
  obtain rfl := Nat.eq_zero_of_le_zero hn
  exact h _

variable [Reps E R] [KGeom] [ArcTheory]

lemma add (u : BoundS k q f) (v : BoundS k q g)
    (r : RegularZ w f Set.univ) (s : RegularZ w g Set.univ) :
    BoundS k q (f+g) :=
  .of_jet fun n => (u.jet r n).add (v.jet s n)

lemma sub (u : BoundS k q f) (v : BoundS k q g)
    (r : RegularZ w f Set.univ) (s : RegularZ w g Set.univ) :
    BoundS k q (f-g) :=
  .of_jet fun n => (u.jet r n).sub (v.jet s n)

lemma more (h : BoundS k q f) (r : RegularZ w f Set.univ)
    (hw : 0 ≤ w) (n : ℕ) : BoundS (k+n) (q - n*w) f := by
  refine .of_jet fun x => ?_
  have e := SafeJet.more ((r.hol x trivial).pull_ksph hw)
    (fun y hy => h.jet_lo (s := 0) r (by
      rw [neg_zero]
      have d := (exactPrice_ksph_val x).add ((mem_disc.mp hy).mono hw)
      rw [add_sub_cancel] at d
      exact d.low)) (by simpa using hw) n
  simpa only [zero_add] using e

end

/-! ### Trace -/

lemma tight_face : TightZ (Function.uncurry Kin.face) where
  lifts := ⟨fun x => tx x.1 ((3:ℝ) • x.2.val),
    fun _ _ _ h => h.fst.ktx ((Reads.ofNat _).smul h.snd.ksph_val)⟩
  hol _ h _ := h.fst.ktx ((Arc.const _).smul h.snd.ksph_val)
  mapsTo_thick := by
    rintro r _ ⟨t, n⟩ _ ⟨u, m⟩ ⟨q, h, a, b⟩
    refine ⟨q, h, ?_⟩
    change Price q (Kin.face u m - Kin.face t n)
    rw [Kin.face, Kin.face, ← ktx_sub, ← smul_sub]
    exact Price.ktx a (by simpa using (Price.ofNat (A := K) 3).smul (show Price _ (_-_) from b))

lemma tight_face_const (T : K) : TightZ (Kin.face T) :=
  tight_face.comp_univ ((TightZ.const T).pair TightZ.id)

lemma rad_face (T : K) (n : KS2) : srad (Kin.face T n) = 3 := by
  simp only [Kin.face, srad, ksp_ktx, smul_dotProduct, dotProduct_smul, n.property,
    smul_eq_mul, mul_one, ← sq, K.sqrt_sq (by norm_num : (0:K) ≤ 3)]

lemma face_mem (T : K) (n : KS2) : Kin.face T n ∈ extAF w :=
  Or.inl (rad_face T n).ge

section Trace

variable [AFTheory]

lemma face_price (T : K) (n : KS2) : ExactPrice (-0) (srad (Kin.face T n)) := by
  rw [neg_zero]
  exact ⟨by rw [rad_face]; exact Price.ofNat 3, srad_low le_rfl (face_mem (w := 0) T n)⟩

lemma discAF_face (T : K) (n : KS2) : discAF w (Kin.face T n) = disc w (Kin.face T n) := by
  simpa only [sub_zero] using discAF_eq (face_price T n) w

variable [Reps E R] {F : KV 4 → E}

omit [AddCommGroup E] [Module K E] [Prices E] in
lemma face_reg (r : RegAF w F) (hw : 0 ≤ w) (T : K) :
    RegularZ w (fun n => F (Kin.face T n)) Set.univ where
  lifts := r.lifts.comp ((tight_face_const T).lifts_univ.restrict _) (fun _ _ => face_mem _ _)
  hol n hn := by
    have f := r.hol _ (face_mem T n)
    rw [discAF_face] at f
    have j := tight_face_const T
    exact f.comp ((j.regularZ hw).hol _ hn) (j.mapsTo hw n hn)

lemma jet_bulk {d} (r : RegAF w F) (h : BoundAF w k d q F) (T : K) (n : KS2) :
    SafeJet k 0 q F (Kin.face T n) where
  hol := by
    have f := r.hol _ (face_mem T n)
    rw [discAF_face] at f
    exact ⟨_, f⟩
  bound m z v hv := by
    simpa only [mul_zero, add_zero] using h _ (face_mem T n) 0 (face_price ..) m z v hv

variable [KGeom] [ArcTheory]

omit [AFTheory] in
lemma jet_face_center (T : K) (n : KS2) :
    SafeJet k 0 0 (fun y => Kin.face T (KSph.toSph y) - Kin.face T n) n.val := by
  let J := (tight_face_const T).comp_univ (tightZ_toSph 2)
  have m : ExactPrice 0 n.val := exactPrice_ksph_val n
  have f := (J.regularZ le_rfl).hol _ m
  have g := J.mapsTo le_rfl _ m
  rw [KSph.toSph_val_self] at g
  simpa only [neg_zero] using SafeJet.of_disc (k := k)
    (f.sub (Hol.const (Kin.face T n))) (fun _ h => High.price (g h))

lemma face_bound [Cart E] {d} (r : RegAF w F) (h : BoundAF w k d q F) (T : K) :
    BoundS k q (fun n => F (Kin.face T n)) := by
  refine .of_jet fun n => SafeJet.comp_center ?_ (jet_face_center T n)
  rw [neg_zero, KSph.toSph_val_self]
  exact jet_bulk r h T n

end Trace

/-! ### Rotation -/

variable [AxK.Theory]

lemma lifts_turn : Lifts (Function.uncurry turn) := by
  refine liftsOn_ksph_iff.mpr ?_
  have g : Lifts (fun p : K × KS2 => (p.1, ktx 0 p.2.val)) :=
    ⟨fun p => (p.1, tx 0 p.2.val),
      fun _ _ _ h => ⟨h.fst, Reads.zero.ktx h.snd.ksph_val⟩⟩
  have s : Lifts (ksp (n := 3)) := ⟨sp, fun _ _ _ h => h.ksp⟩
  exact (g.post model_rot.lifts).post s

lemma tight_turn (z : K) : TightZ (turn z) where
  lifts := ((LiftsOn.const _).pair LiftsOn.id).post lifts_turn
  hol _ h _ := (hol_rot_const z ((Arc.const _).ktx h.ksph_val) (fun _ _ => trivial)).ksp
  mapsTo_thick := by
    rintro r _ n _ m ⟨q, t, h⟩
    refine ⟨q, t, ?_⟩
    change Price q (ksp (rot z (ktx 0 m.val)) - ksp (rot z (ktx 0 n.val)))
    rw [← ksp_sub, ← rotM_mulVec, ← rotM_mulVec, ← Matrix.mulVec_sub,
      rotM_mulVec, ← ktx_sub, sub_self]
    exact (price_rot z (Price.ktx .zero h)).ksp

lemma turn_bound [ArcTheory] [KGeom] (z : K) : BoundS k 0 (fun n => (turn z n).val) :=
  .of_tight ((tightZ_ksph_val _).comp_univ (tight_turn z)) (fun _ => KSph.price_zero _)

end SpotSphere

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS
