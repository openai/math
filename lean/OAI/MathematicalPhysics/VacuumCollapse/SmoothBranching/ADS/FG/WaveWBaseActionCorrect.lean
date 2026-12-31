module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionPack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionLocal

/-!
# Correcting the wall jet; dependence on parameters

This file treats smoothness and variation of the wall coefficients
and of the corrections in `Action.FG`. In particular we treat the
local curvature expression `target` and its linearization `dTarget`.
We work here at the level of the jet; actually extending a correction
into spacetime and localizing it will be separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG

set_option autoImplicit false

@[expose] public section
noncomputable section

open Collar Cal Ext Filter WAction
open Ext.EE.Spot
open scoped Matrix

variable {F E ι : Type} {s t : F} {w : V3 F}
  [Field F] [Field E] [Algebra F E]

section

/-! ## Pairing helpers -/

section
variable [Spots F E] [Streets F] [Spots F F] [Laws F E]
variable {α : Type} [Fintype α]

theorem nice_pair [Fintype ι] [DecidableEq ι] {a b : (ι → F) → Matrix α α E} {p}
    (ha : niceM a p) (hb : niceM b p) :
    nice (fun x => EE.pair (a x) (b x)) p :=
  nice_sum fun i => nice_sum fun j => (ha i j).mul (hb i j)

theorem niceAt_pair {a b : F → Matrix α α E}
    (ha : niceAtM a s) (hb : niceAtM b s) :
    niceAt (fun x => EE.pair (a x) (b x)) s :=
  nice_pair ha.toNice hb.toNice

theorem dot_pair {a b : F → Matrix α α E}
    (ha : niceAtM a s) (hb : niceAtM b s) :
    dot (fun x => EE.pair (a x) (b x)) s =
      EE.pair (dotM a s) (b s) + EE.pair (a s) (dotM b s) := by
  unfold EE.pair
  rw [dot_sum (fun i => niceAt_sum fun j => (ha i j).mul (hb i j)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_sum (fun j => (ha i j).mul (hb i j)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => dot_mul (ha i j) (hb i j)

theorem nice_div_const [Fintype ι] [DecidableEq ι] {f : (ι → F) → E} {p}
    (hf : nice f p) (c : E) : nice (fun q => f q / c) p := by
  simp only [div_eq_mul_inv]
  exact hf.mul (nice_const _)

theorem dot_div_const {f : F → E} (hf : niceAt f s) (c : E) :
    dot (fun r => f r / c) s = dot f s / c := by
  simp [div_eq_mul_inv, dot_mul hf (niceAt.const _), dot_const]

end

variable [Spots F E]

private abbrev U := Option (Option (Fin 3))

/-- Joint smoothness of a family of wall fields. -/
def niceWall {α β : Type} (b : F → F → V3 F → Matrix α β E) (s t : F) (w : V3 F) :
    Prop :=
  niceJointM (fun r => joint (b r)) s (stamp t w)

variable [Streets F] [Spots F F] [Laws F E]

section

variable {α β : Type} {b : F → F → V3 F → Matrix α β E}

omit [Field E] [Field F] [Algebra F E] [Streets F] [Spots F F] [Laws F E] in
theorem niceWall.toNice (hb : niceWall b s t w) :
    niceM (joint fun r => joint (b r)) (stamp s (stamp t w)) :=
  hb

theorem niceWall.comp [Fintype ι] [DecidableEq ι]
    {a c : (ι → F) → F} {v : (ι → F) → V3 F} {p}
    (hb : niceWall b (a p) (c p) (v p))
    (ha : nice a p) (hc : nice c p) (hv : niceV v p) :
    niceM (fun q => b (a q) (c q) (v q)) p :=
  niceM.comp (x := p) (g := fun q => stamp (a q) (stamp (c q) (v q)))
    hb.toNice (niceV.stamp ha (niceV.stamp hc hv))

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]

theorem niceWall.space (hb : niceWall b s t w) : niceJointM (b s) t w :=
  niceJointM.space hb

theorem niceWall.slice (hb : niceWall b s t w) :
    niceJointM (fun r v => b r t v) s w :=
  niceWall.comp hb (nice_proj none) (nice_const _) (fun i => nice_proj (some i))

theorem niceWall.time (hb : niceWall b s t w) :
    niceAtM (fun r => b r t w) s :=
  hb.slice.time

omit [Laws F F] in
theorem niceWall.const {c : F → V3 F → Matrix α β E} (hc : niceJointM c t w) :
    niceWall (fun _ => c) s t w :=
  niceM.toJoint hc

theorem niceWall.dm (hb : niceWall b s t w) (i : Fin 3) :
    niceWall (fun r p v => EE.Spot.dm (b r p) v i) s t w := by
  intro j k
  refine ((hb j k).diff (some i)).congr ((hb j k).eventually.mono fun q h => ?_)
  have e : niceJoint (fun p v => b q.1 p v j k) (q.2 none) (rest q.2) :=
    show nice _ (stamp _ _) by rw [stamp_rest]; exact h.space
  have a := D_joint e i
  rw [stamp_rest] at a
  exact a.symm

theorem niceWall.ddm (hb : niceWall b s t w) (i j : Fin 3) :
    niceWall (fun r p v => ddm (b r p) v i j) s t w :=
  (hb.dm j).dm i

end

/-! ## Smoothness of the coefficients and target -/

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]
variable {K H : F → Disk F E} {b c : F → Wall F E}

theorem niceWall_packCoef (hk : niceJointM K s (put t w)) (n : ℕ) :
    niceWall (fun r => packCoef n (K r)) s t w := by
  let L := fun (u : U → F) => u none
  let R := fun (u : U → F) => rest u none
  let V := fun (u : U → F) => rest (rest u)
  suffices he : niceJointM (fun y u => pack (K (L u)) y (R u) (V u))
      0 (stamp s (stamp t w)) from (he.taylor n).space
  have hb := nice_proj (x := stamp 0 (stamp s (stamp t w))) none
  have hs := nice_proj (x := stamp 0 (stamp s (stamp t w))) (some none)
  have ht := nice_proj (x := stamp 0 (stamp s (stamp t w))) (some (some none))
  have hv : niceV (fun q => V (rest q)) (stamp 0 (stamp s (stamp t w))) :=
    fun i => nice_proj (some (some (some i)))
  refine nice_box hb zero_abs hv (fun i j => ?_)
  refine niceJoint.comp_spatial (f := fun r x => K r x i j) ?_ hs (nice_pt hb zero_abs ht hv)
  change niceJoint _ s (pt 0 t w)
  rw [pt_zero]
  exact hk i j

theorem niceWall_coef (hk : niceJointM K s (put t w)) (n : ℕ) :
    niceWall (fun r => coef n (K r)) s t w :=
  fun i j => niceWall_packCoef hk n i.succ j.succ

theorem niceWall_wall (hk : niceJointM K s (put t w)) :
    niceWall (fun r => wall (K r)) s t w := by
  have e : ∀ k : Disk F E, coef 0 k = wall k := fun _ => funext fun _ => funext fun _ => coef_zero
  simpa only [e] using niceWall_coef hk 0

section
variable [Collar.Theory]

theorem niceWall.patch (hb : niceWall b s t w) (hw : w ⬝ᵥ w = 1) :
    niceWall (fun r => FG.patch (b r)) s t w := by
  let v := fun q : U → F => rest (rest q)
  have hv : niceV v (stamp s (stamp t w)) :=
    fun i => nice_proj (some (some i))
  have ht := nice_proj (x := stamp s (stamp t w)) (some none)
  have hne : v (stamp s (stamp t w)) ≠ 0 := wall_ne hw
  have ha := nice_mapM (E := E) ((nice_turn hne).comp hv)
  refine (ha.transpose.mul ?_).mul ha
  refine niceWall.comp (b := b) ?_ (nice_proj none)
    ((ht.add ((nice_radius hne).comp hv)).sub (nice_const 1)) ((nice_unit hne).comp hv)
  change niceWall b s (t + radius w - 1) (unit w)
  rwa [unit_eq hw, radius_unit hw, add_sub_cancel_right]

theorem nice_patch {b : Wall F E} (hw : w ⬝ᵥ w = 1) (hb : niceJointM b t w) :
    niceJointM (patch b) t w :=
  ((niceWall.const (s := 0) hb).patch hw).space

end

section
variable [Algebra ℚ E]

private def flip {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (P : EE.Rel R S) : EE.Rel S R where
  r p a b := P.r p b a
  mono := P.mono
  add := P.add
  mul := P.mul
  neg := P.neg
  zero := P.zero
  one := P.one
  half := P.half

section
variable {α : Type} [Fintype α] [Fintype ι] [DecidableEq ι] {x : ι → F}
  {u h : (ι → F) → Matrix α α E}
  {dg dh : (ι → F) → α → Matrix α α E}
  {ddg ddh : (ι → F) → α → α → Matrix α α E}
  (hu : niceM u x)
  (hdg : ∀ i, niceM (fun q => dg q i) x)
  (hddg : ∀ i j, niceM (fun q => ddg q i j) x)

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]
include hu hdg hddg

theorem nice_raw_ricci :
    niceM (fun q => EE.ricci (u q) (dg q) (ddg q)) x ∧
    nice (fun q => EE.scalar (u q) (dg q) (ddg q)) x := by
  let P := flip (Raw.niceRel (E := E) x)
  exact ⟨P.ricci_pi (p := 0) (u := 0) (dg := 0) (ddg := 0)
    (u' := u) (dg' := dg) (ddg' := ddg) hu hdg hddg,
    P.scalar_pi (p := 0) (u := 0) (dg := 0) (ddg := 0)
    (u' := u) (dg' := dg) (ddg' := ddg) hu hdg hddg⟩

theorem nice_raw_linRicci (hh : niceM h x)
    (hdh : ∀ i, niceM (fun q => dh q i) x)
    (hddh : ∀ i j, niceM (fun q => ddh q i j) x) :
    niceM (fun q => EE.linRicci (u q) (dg q) (ddg q) (h q) (dh q) (ddh q)) x ∧
    nice (fun q => EE.linScalar (u q) (dg q) (ddg q) (h q) (dh q) (ddh q)) x := by
  let P := flip (Raw.niceRel (E := E) x)
  exact ⟨P.linRicci_pi (p := 0) (u := 0) (dg := 0) (ddg := 0)
    (h := 0) (dh := 0) (ddh := 0)
    (u' := u) (dg' := dg) (ddg' := ddg)
    (h' := h) (dh' := dh) (ddh' := ddh) hu hdg hddg hh hdh hddh,
    P.linScalar_pi (p := 0) (u := 0) (dg := 0) (ddg := 0)
    (h := 0) (dh := 0) (ddh := 0)
    (u' := u) (dg' := dg) (ddg' := ddg)
    (h' := h) (dh' := dh) (ddh' := ddh) hu hdg hddg hh hdh hddh⟩

end

private def field {α : Type} (b : F → Wall F E)
    (op : (V3 F → M3 E) → V3 F → α) : (U → F) → α :=
  joint fun r => joint fun p => op (b r p)

private theorem niceWall_ricci (hb : niceWall b s t w) (hd : (b s t w).det ≠ 0) :
    niceM (field b ricci) (stamp s (stamp t w)) ∧
    nice (field b scalar) (stamp s (stamp t w)) :=
  nice_raw_ricci (dg := field b dm) (ddg := field b ddm)
    (hb.toNice.inv hd) (fun i => (hb.dm i).toNice) (fun i j => (hb.ddm i j).toNice)

theorem niceWall_negSch (hb : niceWall b s t w) (hd : (b s t w).det ≠ 0) :
    niceWall (fun r p => negSch (b r p)) s t w :=
  have he := niceWall_ricci hb hd
  he.1.neg.add (hb.toNice.smul (nice_div_const he.2 4))

theorem niceWall_dNegSch (hb : niceWall b s t w) (hd : (b s t w).det ≠ 0)
    (hc : niceWall c s t w) :
    niceWall (fun r p => dNegSch (b r p) (c r p)) s t w :=
  have he := nice_raw_linRicci
    (dg := field b dm) (ddg := field b ddm)
    (dh := field c dm) (ddh := field c ddm)
    (hb.toNice.inv hd) (fun i => (hb.dm i).toNice) (fun i j => (hb.ddm i j).toNice)
    hc.toNice (fun i => (hc.dm i).toNice) (fun i j => (hc.ddm i j).toNice)
  (he.1.neg.add (hb.toNice.smul (nice_div_const he.2 4))).add
    (hc.toNice.smul (nice_div_const (niceWall_ricci hb hd).2 4))

variable [Collar.Theory]

theorem niceWall.target (hb : niceWall b s t w) (hw : w ⬝ᵥ w = 1) (hd : (b s t w).det ≠ 0) :
    niceWall (fun r => FG.target (b r)) s t w :=
  niceWall_negSch (hb.patch hw) (by rwa [patch_center hw])

theorem niceWall.dTarget (hb : niceWall b s t w) (hw : w ⬝ᵥ w = 1) (hd : (b s t w).det ≠ 0)
    (hc : niceWall c s t w) :
    niceWall (fun r => FG.dTarget (b r) (c r)) s t w :=
  niceWall_dNegSch (hb.patch hw) (by rwa [patch_center hw]) (hc.patch hw)

theorem nice_target {b : Wall F E} (hw : w ⬝ᵥ w = 1) (hb : niceJointM b t w)
    (hd : (b t w).det ≠ 0) :
    niceJointM (target b) t w :=
  ((niceWall.const (s := 0) hb).target hw hd).space

theorem nice_dTarget {b c : Wall F E} (hw : w ⬝ᵥ w = 1) (hb : niceJointM b t w)
    (hd : (b t w).det ≠ 0) (hc : niceJointM c t w) :
    niceJointM (dTarget b c) t w :=
  ((niceWall.const (s := 0) hb).dTarget hw hd (niceWall.const hc)).space

end

/-! ## Differentiating along paths -/

section
variable [Algebra ℚ E]

open Ext.EE (duo duoM)

theorem move_ricci [Fintype ι] [DecidableEq ι]
    {g : F → Tensor ι F E} {x : ι → F} (hg : niceJointM g s x) (hd : (g s x).det ≠ 0) :
    niceAtM (fun r => ricci (g r) x) s ∧
    dotM (fun r => ricci (g r) x) s = linRicci (g s) (vel g s) x ∧
    niceAt (fun r => scalar (g r) x) s ∧
    dot (fun r => scalar (g r) x) s = linScalar (g s) (vel g s) x := by
  let P := flip (Raw.dotRel (E := E) s)
  have hj := dotRel_jet hg
  have hu := Raw.dotRel_dotM (hg.time.inv hd)
  rw [dotM_inv hg.time hd] at hu
  have hr : P.mat_pi 0 (duoM (ricci (g s) x) (linRicci (g s) (vel g s) x))
      (fun r => ricci (g r) x) := by
    unfold ricci linRicci
    rw [← EE.ricci_duo]
    exact P.ricci_pi (p := 0) hu hj.2 hj.3
  have hs : P.r 0 (duo (scalar (g s) x) (linScalar (g s) (vel g s) x))
      (fun r => scalar (g r) x) := by
    unfold scalar linScalar
    rw [← EE.scalar_duo]
    exact P.scalar_pi (p := 0) hu hj.2 hj.3
  exact ⟨fun i j => (hr i j).1, Raw.dotRel_mat hr,
    hs.1, congrArg TrivSqZeroExt.snd hs.2⟩

omit [Laws F F] in
theorem dNegSch_congr {a b a' b' : V3 F → M3 E}
    (ha : niceM a w) (hb : niceM b w) (e : a =ᶠ[hood w] a') (f : b =ᶠ[hood w] b') :
    dNegSch a b w = dNegSch a' b' w := by
  unfold dNegSch linRicci linScalar scalar
  rw [hood_self e, hood_self f, dm_congr ha e, ddm_congr ha e, dm_congr hb f, ddm_congr hb f]

omit [Laws F F] in
theorem negSch_congr {a a' : V3 F → M3 E}
    (ha : niceM a w) (e : a =ᶠ[hood w] a') :
    negSch a w = negSch a' w := by
  unfold negSch ricci scalar
  rw [hood_self e, dm_congr ha e, ddm_congr ha e]

theorem dotM_negSch {g : F → Tensor (Fin 3) F E}
    (hg : niceJointM g s w) (hd : (g s w).det ≠ 0) :
    dotM (fun r => negSch (g r) w) s = dNegSch (g s) (vel g s) w := by
  obtain ⟨hr, er, hs, es⟩ := move_ricci hg hd
  have ht : niceAt (fun r => scalar (g r) w / 4) s := nice_div_const hs.toNice 4
  unfold negSch dNegSch
  rw [dotM_add hr.neg (hg.time.smul ht), dotM_neg hr, er, dotM_smul ht hg.time,
    dot_div_const hs, es, ← add_assoc]
  rfl

end

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] in
private theorem dotM_sandwich {α : Type} [Fintype α] {f : F → Matrix α α E}
    (A B : Matrix α α E) (hf : niceAtM f s) :
    dotM (fun r => A * f r * B) s = A * dotM f s * B := by
  rw [dotM_mul ((niceAtM.const A).mul hf) (niceAtM.const B),
    dotM_mul (niceAtM.const A) hf, dotM_const, dotM_const]
  simp

theorem dotM_pack {y : F} (hk : niceJointM K s (pt y t w)) :
    dotM (fun r => pack (K r) y t w) s = pack (vel K s) y t w := by
  simp only [pack]
  rw [dotM_smul_base (niceAt.const _) (((niceAtM.const _).mul hk.time).mul (niceAtM.const _)),
    dotM_sandwich _ _ hk.time, dot_const, zero_smul, zero_add]
  rfl

theorem dotM_packCoef (hk : niceJointM K s (put t w)) (n : ℕ) :
    dotM (fun r => packCoef n (K r) t w) s = packCoef n (vel K s) t w := by
  have g : niceJointM (fun y (q : Unit → F) => pack (K (q ())) y t w) 0 (fun _ => s) := by
    have hv := nice_proj (x := stamp 0 (fun _ : Unit => s)) none
    refine nice_box hv zero_abs (niceV.const w) (fun i j => ?_)
    refine niceJoint.comp_spatial (f := fun r x => K r x i j) ?_ (nice_proj (some ()))
      (nice_pt hv zero_abs (nice_const t) (niceV.const w))
    change niceJoint _ s (pt 0 t w)
    rw [pt_zero]
    exact hk i j
  have e : dotM (fun r => packCoef n (K r) t w) s =
      coeffM n (fun y => dotM (fun r => pack (K r) y t w) s) 0 :=
    Matrix.ext fun i j => (coeff_D (g i j) n ()).symm
  rw [e]
  have h : niceAtM (fun y => pack (vel K s) y t w) 0 :=
    nice_pack_zero hk.diffTime.space
  exact (coeffM_congr (g := fun y => dotM (fun r => pack (K r) y t w) s) h
    ((tendsto_pt.eventually (hoodJoint_space.eventually hk.eventually)).mono
      fun _ he => (dotM_pack he).symm) n).symm

theorem dotM_coef (hk : niceJointM K s (put t w)) (n : ℕ) :
    dotM (fun r => coef n (K r) t w) s = coef n (vel K s) t w :=
  congrArg tg (dotM_packCoef hk n)

theorem dotM_wall (hk : niceJointM K s (put t w)) :
    dotM (fun r => wall (K r) t w) s = wall (vel K s) t w := by
  simpa only [coef_zero] using dotM_coef hk 0

section
variable [Collar.Theory]

theorem Here.patch {P : F → V3 F → Prop} (h : Here t w P) (hw : w ⬝ᵥ w = 1) :
    ∀ᶠ v in hood w, P (t + radius v - 1) (Collar.unit v) := by
  have hne : ∀ᶠ v in hood w, v ≠ 0 := by
    have hn : tail (put t w) ≠ 0 := by simpa using wall_ne hw
    exact ((tendsto_put.comp hoodJoint_space).eventually (near_tail hn)).mono fun _ hv =>
      by simpa using hv
  have ht := tendsto_hoodJoint
    (((nice_const t).add (nice_radius (wall_ne hw))).sub (nice_const 1))
    (nice_unit (wall_ne hw))
  rw [radius_unit hw, add_sub_cancel_right, unit_eq hw] at ht
  exact ((ht.eventually (Here.iff.mp h)).and hne).mono fun _ hv => hv.1 (dot_unit hv.2)

variable [Algebra ℚ E]

theorem dotM_target {c : Wall F E} (hb : niceWall b s t w) (hw : w ⬝ᵥ w = 1)
    (hd : (b s t w).det ≠ 0)
    (he : Here t w (fun p v => niceAtM (fun r => b r p v) s ∧
      dotM (fun r => b r p v) s = c p v)) :
    dotM (fun r => target (b r) t w) s = dTarget (b s) c t w := by
  have hj := (hb.patch hw).slice
  unfold target dTarget
  rw [dotM_negSch hj (by rwa [patch_center hw])]
  refine dNegSch_congr hj.space hj.diffTime.space (EventuallyEq.refl ..)
    ((he.patch hw).mono fun v hv => ?_)
  simp only [vel, patch]
  rw [dotM_sandwich _ _ hv.1, hv.2]

theorem dotM_target_wall (hk : niceJointM K s (put t w)) (hw : w ⬝ᵥ w = 1)
    (hd : (wall (K s) t w).det ≠ 0) :
    dotM (fun r => target (wall (K r)) t w) s =
      dTarget (wall (K s)) (wall (vel K s)) t w :=
  dotM_target (niceWall_wall hk) hw hd (Here.iff.mpr
    ((tendsto_put.eventually (hoodJoint_space.eventually hk.eventually)).mono
      fun _ hv _ => ⟨(niceWall_wall hv).time, dotM_wall hv⟩))

end

/-! ## Variation of corrections -/

variable {k h : Disk F E}

def trace3 (k : Disk F E) (t : F) (w : V3 F) : E :=
  EE.pair (wall k t w)⁻¹ (coef 3 k t w)

def dTrace3 (k h : Disk F E) (t : F) (w : V3 F) : E :=
  EE.pair (wall k t w)⁻¹ (coef 3 h t w) +
    EE.pair (EE.linInv (wall k t w)⁻¹ (wall h t w)) (coef 3 k t w)

section
variable (hk : niceJointM K s (put t w)) (hd : (wall (K s) t w).det ≠ 0)
include hk hd

theorem niceFamily_trace3 :
    niceJoint (fun r => joint (trace3 (K r))) s (stamp t w) :=
  nice_pair ((niceWall_wall hk).toNice.inv hd) (niceWall_coef hk 3).toNice

theorem niceFamily_dTrace3 (hh : niceJointM H s (put t w)) :
    niceJoint (fun r => joint (dTrace3 (K r) (H r))) s (stamp t w) :=
  have u := (niceWall_wall hk).toNice.inv hd
  (nice_pair u (niceWall_coef hh 3).toNice).add
    (nice_pair ((u.mul (niceWall_wall hh).toNice).mul u).neg
      (niceWall_coef hk 3).toNice)

theorem niceWall_fix3 : niceWall (fun r => fix3 (K r)) s t w :=
  (niceWall_wall hk).toNice.smul (nice_div_const (niceFamily_trace3 hk hd).toNice.neg 3)

theorem niceWall_dFix3 (hh : niceJointM H s (put t w)) :
    niceWall (fun r => dFix3 (K r) (H r)) s t w :=
  ((niceWall_wall hk).toNice.smul
    (nice_div_const (niceFamily_dTrace3 hk hd hh).toNice.neg 3)).add
    ((niceWall_wall hh).toNice.smul
      (nice_div_const (niceFamily_trace3 hk hd).toNice.neg 3))

theorem dot_trace3 :
    dot (fun r => trace3 (K r) t w) s = dTrace3 (K s) (vel K s) t w := by
  have b := (niceWall_wall hk).time
  unfold trace3 dTrace3
  rw [dot_pair (b.inv hd) (niceWall_coef hk 3).time, dotM_inv b hd,
    dotM_coef hk, dotM_wall hk]
  exact add_comm ..

theorem dotM_fix3 :
    dotM (fun r => fix3 (K r) t w) s = dFix3 (K s) (vel K s) t w := by
  have hn : niceAt (fun r => trace3 (K r) t w) s := (niceFamily_trace3 hk hd).time
  have hm : niceAt (fun r => -trace3 (K r) t w / 3) s := nice_div_const hn.neg.toNice 3
  change dotM (fun r => (-trace3 (K r) t w / 3) • wall (K r) t w) s = _
  rw [dotM_smul hm (niceWall_wall hk).time, dot_div_const hn.neg, dot_neg hn,
    dot_trace3 hk hd, dotM_wall hk]
  rfl

variable [Algebra ℚ E] [Collar.Theory] (hw : w ⬝ᵥ w = 1)
include hw

theorem niceWall_fix2 : niceWall (fun r => fix2 (K r)) s t w :=
  ((niceWall_wall hk).target hw hd).toNice.sub (niceWall_coef hk 2).toNice

theorem niceWall_dFix2 (hh : niceJointM H s (put t w)) :
    niceWall (fun r => dFix2 (K r) (H r)) s t w :=
  ((niceWall_wall hk).dTarget hw hd (niceWall_wall hh)).toNice.sub (niceWall_coef hh 2).toNice

theorem dotM_fix2 :
    dotM (fun r => fix2 (K r) t w) s = dFix2 (K s) (vel K s) t w := by
  unfold fix2 dFix2
  rw [dotM_sub ((niceWall_wall hk).target hw hd).time (niceWall_coef hk 2).time,
    dotM_target_wall hk hw hd, dotM_coef hk]

theorem cleanVar_vel (hc : ∀ᶠ r in hoodAt s, Clean (K r) t w) :
    CleanVar (K s) (vel K s) t w where
  one := by
    rw [← dotM_coef hk 1, dotM_congr (niceWall_coef hk 1).time
      (g := fun _ => 0) (hc.mono fun _ h => h.one), dotM_const]
  two := by
    rw [← dotM_coef hk 2, ← dotM_target_wall hk hw hd]
    exact dotM_congr (niceWall_coef hk 2).time (hc.mono fun _ h => h.two)
  tf := by
    have hn : niceAt (fun r => trace3 (K r) t w) s := (niceFamily_trace3 hk hd).time
    change dTrace3 (K s) (vel K s) t w = 0
    rw [← dot_trace3 hk hd, dot_congr hn (g := fun _ => 0) (hc.mono fun _ h => h.tf), dot_const]

end

section
variable (hk : niceM k (put t w)) (hd : (wall k t w).det ≠ 0)
include hk hd

theorem nice_fix3 : niceJointM (fix3 k) t w :=
  (niceWall_fix3 (s := 0) hk.toJoint hd).space

theorem nice_dFix3 (hh : niceM h (put t w)) : niceJointM (dFix3 k h) t w :=
  (niceWall_dFix3 (s := 0) hk.toJoint hd hh.toJoint).space

variable [Algebra ℚ E] [Collar.Theory] (hw : w ⬝ᵥ w = 1)
include hw

theorem nice_fix2 : niceJointM (fix2 k) t w :=
  (niceWall_fix2 (s := 0) hk.toJoint hd hw).space

theorem nice_dFix2 (hh : niceM h (put t w)) : niceJointM (dFix2 k h) t w :=
  (niceWall_dFix2 (s := 0) hk.toJoint hd hw hh.toJoint).space

end

end

/-! ## Corrections impose the clean conditions -/

variable [Streets F] [Spots F E] [Algebra ℚ E]
  {k l h j : Disk F E}

/-- The tangential jet of `l` is the corrected jet of `k`.
In particular `wall k = wall l` near the point. -/
structure Corrects (k l : Disk F E) (t : F) (w : V3 F) : Prop where
  wall_eq : Here t w (fun t w => wall k t w = wall l t w)
  one : coef 1 l t w = 0
  two : coef 2 l t w = coef 2 k t w + fix2 k t w
  three : coef 3 l t w = coef 3 k t w + fix3 k t w

structure CorrectsVar (k h j : Disk F E) (t : F) (w : V3 F) : Prop where
  wall_eq : Here t w (fun t w => wall h t w = wall j t w)
  one : coef 1 j t w = 0
  two : coef 2 j t w = coef 2 h t w + dFix2 k h t w
  three : coef 3 j t w = coef 3 h t w + dFix3 k h t w

theorem Clean.fix2_zero (hc : Clean k t w) : fix2 k t w = 0 := by
  rw [fix2, hc.two, sub_self]

theorem Clean.fix3_zero (hc : Clean k t w) : fix3 k t w = 0 := by
  have htf : trace3 k t w = 0 := hc.tf
  change (-trace3 k t w / 3) • wall k t w = 0
  simp [htf]

theorem Clean.corrects (hc : Clean k t w) : Corrects k k t w :=
  ⟨Here.of_forall fun _ _ _ => rfl, hc.one, by simp [hc.fix2_zero], by simp [hc.fix3_zero]⟩

theorem CleanVar.dFix2_zero (hc : CleanVar k h t w) : dFix2 k h t w = 0 := by
  rw [dFix2, hc.two, sub_self]

theorem CleanVar.dFix3_zero (hc : CleanVar k h t w) (hk : Clean k t w) : dFix3 k h t w = 0 := by
  have htf : trace3 k t w = 0 := hk.tf
  have hd : dTrace3 k h t w = 0 := hc.tf
  change (-dTrace3 k h t w / 3) • wall k t w + (-trace3 k t w / 3) • wall h t w = 0
  simp [hd, htf]

theorem CleanVar.corrects (hc : CleanVar k h t w) (hk : Clean k t w) : CorrectsVar k h h t w :=
  ⟨Here.of_forall fun _ _ _ => rfl, hc.one,
    by simp [hc.dFix2_zero], by simp [hc.dFix3_zero hk]⟩

section
omit [Algebra ℚ E]

private theorem pair_self {a : M3 E} (hd : a.det ≠ 0) (hs : a.IsSymm) :
    EE.pair a⁻¹ a = 3 := by
  rw [EE.pair_eq_trace, Matrix.transpose_nonsing_inv, hs.eq,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  simp

private theorem pair_self' {a : M3 E} (hd : a.det ≠ 0) (hs : a.IsSymm) (b : M3 E) :
    EE.pair (EE.linInv a⁻¹ b) a = -EE.pair a⁻¹ b := by
  have eu : (a⁻¹)ᵀ = a⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs.eq]
  rw [EE.linInv, EE.raise, EE.pair_eq_trace, EE.pair_eq_trace, Matrix.transpose_neg,
    Matrix.transpose_mul, Matrix.transpose_mul, eu, Matrix.neg_mul,
    Matrix.trace_neg, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.mul_one,
    ← Matrix.trace_transpose (a⁻¹ * bᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    eu, Matrix.trace_mul_comm]

private theorem pair_add (a b c : M3 E) :
    EE.pair a (b + c) = EE.pair a b + EE.pair a c := by
  simp [EE.pair_eq_trace, mul_add]

private theorem pair_smul (a b : M3 E) (s : E) :
    EE.pair a (s • b) = s * EE.pair a b := by
  simp [EE.pair_eq_trace]

end

variable [Spots F F] [Laws F E] [LinearOrder F] [IsStrictOrderedRing F]
  [City F] [Laws F F] [Collar.Theory]

section

variable {a b a' b' : Wall F E}

omit [Spots F E] [Algebra ℚ E] [Laws F E] in
theorem patch_congr (hw : w ⬝ᵥ w = 1)
    (e : Here t w (fun t w => a t w = a' t w)) :
    patch a t =ᶠ[hood w] patch a' t :=
  (e.patch hw).mono fun _ he => by rw [patch, patch, he]

theorem target_congr (hw : w ⬝ᵥ w = 1) (ha : niceJointM a t w)
    (e : Here t w (fun t w => a t w = a' t w)) :
    target a t w = target a' t w :=
  negSch_congr (nice_patch hw ha).space (patch_congr hw e)

theorem dTarget_congr (hw : w ⬝ᵥ w = 1) (ha : niceJointM a t w) (hb : niceJointM b t w)
    (e : Here t w (fun t w => a t w = a' t w)) (f : Here t w (fun t w => b t w = b' t w)) :
    dTarget a b t w = dTarget a' b' t w :=
  dNegSch_congr (nice_patch hw ha).space (nice_patch hw hb).space
    (patch_congr hw e) (patch_congr hw f)

end

theorem Corrects.clean (hc : Corrects k l t w) (hw : w ⬝ᵥ w = 1)
    (hk : SymSide k (put t w)) (hd : (wall k t w).det ≠ 0) :
    Clean l t w where
  one := hc.one
  two := by
    rw [hc.two, fix2, add_sub_cancel, target_congr hw (nice_wall hk.nice) hc.wall_eq]
  tf := by
    let := Algebra.charZero_of_charZero F E
    rw [CubicTF, ← hc.wall_eq.self hw, hc.three]
    simp only [fix3, pair_add, pair_smul, pair_self hd (hk.wall hw)]
    ring

theorem CorrectsVar.cleanVar (hc : CorrectsVar k h j t w) (hl : Corrects k l t w)
    (hw : w ⬝ᵥ w = 1) (hk : SymSide k (put t w)) (hd : (wall k t w).det ≠ 0)
    (hh : niceM h (put t w)) :
    CleanVar l j t w where
  one := hc.one
  two := by
    rw [hc.two, dFix2, add_sub_cancel,
      dTarget_congr hw (nice_wall hk.nice) (nice_wall hh) hl.wall_eq hc.wall_eq]
  tf := by
    let := Algebra.charZero_of_charZero F E
    rw [← hl.wall_eq.self hw, ← hc.wall_eq.self hw, hc.three, hl.three]
    simp only [fix3, dFix3, pair_add, pair_smul,
      pair_self hd (hk.wall hw), pair_self' hd (hk.wall hw)]
    ring

theorem Clean.jet (hc : Clean k t w) (hw : w ⬝ᵥ w = 1) (hk : niceM k (put t w))
    (e : Here t w (fun t w => wall k t w = wall l t w))
    (f : ∀ n ≤ 3, coef n k t w = coef n l t w) :
    Clean l t w where
  one := (f 1 (by decide)).symm.trans hc.one
  two := by
    rw [← f 2 (by decide), hc.two, target_congr hw (nice_wall hk) e]
  tf := by
    rw [CubicTF, ← f 3 le_rfl, ← e.self hw]
    exact hc.tf

theorem CleanVar.jet (hc : CleanVar k h t w) (hw : w ⬝ᵥ w = 1)
    (hk : niceM k (put t w)) (hh : niceM h (put t w))
    (e : Here t w (fun t w => wall k t w = wall l t w))
    (e' : Here t w (fun t w => wall h t w = wall j t w))
    (f : coef 3 k t w = coef 3 l t w)
    (f' : ∀ n ≤ 3, coef n h t w = coef n j t w) :
    CleanVar l j t w where
  one := (f' 1 (by decide)).symm.trans hc.one
  two := by
    rw [← f' 2 (by decide), hc.two, dTarget_congr hw (nice_wall hk) (nice_wall hh) e e']
  tf := by
    rw [← f, ← f' 3 le_rfl, ← e.self hw, ← e'.self hw]
    exact hc.tf

section
omit [Algebra ℚ E]

theorem wall_side (hk : niceM k (put t w)) (hl : niceM l (put t w))
    (e : k =ᶠ[side (put t w)] l) :
    Here t w (fun t w => wall k t w = wall l t w) := by
  apply Here.iff.mpr
  filter_upwards [tendsto_put.eventually hk.eventually, tendsto_put.eventually hl.eventually,
    tendsto_put.eventually (side_side e)] with p hk hl e hw
  rw [wall, wall, gamma_tg, gamma_tg, pack_box, pack_box, pt_zero,
    side_eqM hk hl (z_put hw).ge e]

theorem coef_side (hw : w ⬝ᵥ w = 1) (hk : niceM k (put t w)) (hl : niceM l (put t w))
    (e : k =ᶠ[side (put t w)] l) (n : ℕ) :
    coef n k t w = coef n l t w :=
  congrArg tg (packCoef_side hw hk hl e n)

end

theorem Clean.congr_side (hc : Clean k t w) (hw : w ⬝ᵥ w = 1)
    (hk : niceM k (put t w)) (hl : niceM l (put t w)) (e : k =ᶠ[side (put t w)] l) :
    Clean l t w :=
  hc.jet hw hk (wall_side hk hl e) fun n _ => coef_side hw hk hl e n

theorem CleanVar.congr_side (hc : CleanVar k h t w) (hw : w ⬝ᵥ w = 1)
    (hk : niceM k (put t w)) (hh : niceM h (put t w))
    (hl : niceM l (put t w)) (hj : niceM j (put t w))
    (e : k =ᶠ[side (put t w)] l) (f : h =ᶠ[side (put t w)] j) :
    CleanVar l j t w :=
  hc.jet hw hk hh (wall_side hk hl e) (wall_side hh hj f)
    (coef_side hw hk hl e 3) fun n _ => coef_side hw hh hj f n

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG
