module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adj.Scales
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilGroup.Hat

/-!
# Common estimate

Affine-grid powered labels under alignment and jumps.
Given pressure on `e`, `Linked.decays` bounds the rank of the difference
of the two scalar readings after restriction to `e` by a decay factor
times the rank of `e`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Adj
open SharedCat P2 Marker
open scoped NNReal
attribute [-simp] End.one_def End.mul_def

open Common.Hodge

variable {p : Nat.Primes} {K : Level}

/-- Global reading at the reference place. -/
def base (p : Nat.Primes) : Qbar →+* Cp p :=
  (algebraMap (PadicAlgCl p) (Cp p)).comp (ratPlace p).prolong.toRingHom

lemma base_action (g : Gp p) (z : Qbar) :
    base p ((ratPlace p).loc g z) = g • base p z := by
  unfold base
  simp only [RingHom.comp_apply, Cp.smul_algebraMap]
  exact congrArg _ ((Place.finite (ratPlace p)).loc_apply g z)

/-- Global integer at level. -/
structure Whole (K : Level) (z : Qbar) : Prop where
  mem : z ∈ K.toIntermediateField
  int : IsIntegral ℤ z

/-- Mod p approximation to sharp. -/
def Near (a : TiltInt p) (z : Qbar) : Prop :=
  dist ((TiltInt.sharp a).val) (base p z) ≤ (p.val : ℝ)⁻¹

/-- Tilt input available via level. -/
def Close (K : Level) (a : TiltInt p) : Prop :=
  ∃ z, Whole K z ∧ Near a z

namespace Whole
variable {z w : Qbar}

lemma add (hz : Whole K z) (hw : Whole K w) : Whole K (z+w) :=
  ⟨K.toIntermediateField.add_mem hz.mem hw.mem,hz.int.add hw.int⟩

lemma mul (hz : Whole K z) (hw : Whole K w) : Whole K (z*w) :=
  ⟨K.toIntermediateField.mul_mem hz.mem hw.mem,hz.int.mul hw.int⟩

lemma mono (hz : Whole K z) {K' : Level} (h : K ≤ K') : Whole K' z :=
  ⟨Level.le_iff.mp h hz.mem,hz.int⟩

lemma action (hz : Whole K z) (g : GQ) : Whole K (g z) := by
  refine ⟨?_,hz.int.map (g.restrictScalars ℤ)⟩
  simpa using (K.res g ⟨z,hz.mem⟩).property

lemma agree (hz : Whole K z) {g g' : GQ} (h : K.res g = K.res g') : g z = g' z := by
  simpa using congrArg (fun u : K.G => (u ⟨z,hz.mem⟩ : Qbar)) h

end Whole

private lemma norm_p : ‖(p : Cp p)‖ = (p.val : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Cp p)), norm_algebraMap', Padic.norm_p]

private lemma small : (p.val : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast p.prop.pos)

namespace Near

variable {a b : TiltInt p} {z w : Qbar}

lemma of_eq (e : (TiltInt.sharp a).val = base p z) : Near a z := by
  rw [Near,e,dist_self]; positivity

lemma int (h : Near a z) : ‖base p z‖ ≤ 1 := by
  rw [← dist_zero_right]
  apply (dist_triangle_max _ (TiltInt.sharp a).val _).trans
  rw [dist_comm (base p z), dist_zero_right]
  exact max_le (h.trans small) (TiltInt.sharp a).property

lemma add (h : Near a z) (k : Near b w) : Near (a+b) (z+w) := by
  rw [Near,map_add (base p)]
  apply (dist_triangle_max _ ((TiltInt.sharp a).val + (TiltInt.sharp b).val) _).trans
  apply max_le
  · have d := LocalInt.dvd_iff.mp (TiltInt.sharp_add_mod a b)
    rw [dist_eq_norm, ← norm_p]
    simpa using! d
  · apply (dist_triangle_max _ (base p z+(TiltInt.sharp b).val) _).trans
    rw [dist_add_right,dist_add_left]
    exact max_le h k

lemma mul (h : Near a z) (k : Near b w) : Near (a*b) (z*w) := by
  rw [Near,map_mul,map_mul,MulMemClass.coe_mul]
  apply (dist_triangle_max _ (base p z*(TiltInt.sharp b).val) _).trans
  apply max_le
  · rw [dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm]
    exact (mul_le_of_le_one_right dist_nonneg (TiltInt.sharp b).property).trans h
  · rw [dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg h.int).trans k

lemma action (h : Near a z) (g : Gp p) : Near (g • a) ((ratPlace p).loc g z) := by
  rw [Near,TiltInt.sharp_smul,base_action]
  exact ((isometry_smul (Cp p) g).dist_eq _ _).trans_le h

lemma exact_sharp (h : Near a z) : ∃ b : TiltInt p, (TiltInt.sharp b).val = base p z ∧
    1 ≤ Tilt.v (a-b).val := by
  obtain ⟨b,hb⟩ := TiltInt.sharp_surjective ⟨_,h.int⟩
  refine ⟨b,congrArg Subtype.val hb,(TiltInt.sharp_v_sub_iff a b).mp ?_⟩
  rw [hb, ← valp_p p (K := Cp p), valp_le_valp_iff,norm_p, ← dist_eq_norm]; exact h

end Near

namespace Close
variable {a b : TiltInt p}

lemma add (h : Close K a) (k : Close K b) : Close K (a+b) :=
  let ⟨_,hz,ha⟩ := h
  let ⟨_,hw,hb⟩ := k
  ⟨_,hz.add hw,ha.add hb⟩

lemma mul (h : Close K a) (k : Close K b) : Close K (a*b) :=
  let ⟨_,hz,ha⟩ := h
  let ⟨_,hw,hb⟩ := k
  ⟨_,hz.mul hw,ha.mul hb⟩

lemma mono (h : Close K a) {K'} (le : K ≤ K') : Close K' a :=
  let ⟨_,hz,ha⟩ := h
  ⟨_,hz.mono le,ha⟩

lemma exists_of_sharp (h : IsIntegral ℤ (TiltInt.sharp a).val) : ∃ L, Close L a := by
  let := (base p).toAlgebra
  let x : integralClosure Qbar (Cp p) := ⟨_,h.tower_top⟩
  obtain ⟨z,hz⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qbar)).2 x
  have e : algebraMap Qbar (Cp p) z = (TiltInt.sharp a).val := congrArg Subtype.val hz
  obtain ⟨L,hL⟩ := Level.exists_mem z
  exact ⟨L,z,⟨hL,.tower_bot (algebraMap Qbar (Cp p)).injective (by rwa [e])⟩,.of_eq e.symm⟩

private lemma periodic_int {x : Cp p} {n : ℕ} (hn : 1 < n) (h : x^n = x) :
    IsIntegral ℤ x := by
  by_cases hx : x = 0
  · simpa [hx] using (isIntegral_zero (R := ℤ) (B := Cp p))
  have e : x^(n-1) = 1 := by
    apply mul_right_cancel₀ hx
    rwa [one_mul, ← pow_succ, Nat.sub_add_cancel hn.le]
  exact .of_pow (Nat.sub_pos_of_lt hn) (by rw [e]; exact isIntegral_one)

lemma exists_residue (r : k0 p) : ∃ L, Close L (algebraMap _ (TiltInt p) r) := by
  obtain ⟨n,hn,h⟩ := k0.periodic r
  refine exists_of_sharp (periodic_int (one_lt_pow₀ p.prop.one_lt hn.ne') ?_)
  rw [← SubmonoidClass.coe_pow, ← map_pow, ← map_pow,h]

lemma exists_flat (r : ℚ≥0) : ∃ L, Close L (pFlatPow p r) := by
  apply exists_of_sharp
  apply IsIntegral.of_pow r.den_pos
  rw [TiltInt.coe_sharp,sharp_pFlatPow, ← map_pow, ← pPower_mul_natCast,
    r.mul_den_eq_num, pPower_natCast,map_pow,map_natCast]
  exact (isIntegral_natCast (R := ℤ) _).pow _

lemma exists_grid {k : ℕ} (r : Fin k → k0 p) :
    ∃ L, ∀ i, Close L (algebraMap _ (TiltInt p) (r i)) := by
  choose f hf using fun i => exists_residue (r i)
  obtain ⟨L,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨L,fun i => (hf i).mono (h (Set.mem_range_self i))⟩

end Close

lemma v_phi_ge (a : TiltInt p) (h : 1 ≤ Tilt.v a.val) (j : ℤ) :
    ↑((p.val : ℝ)^j) ≤ Tilt.v ((TiltInt.phi^j) a).val := by
  by_cases eq : a.val = 0
  · simp [show a = 0 from Subtype.ext eq]
  obtain ⟨x,hx⟩ := WithTop.ne_top_iff_exists.mp ((valp_lt_top p).mpr eq).ne
  rw [WeilGroup.v_phi hx.symm, WithTop.coe_le_coe]
  rw [← hx] at h
  have := p.prop.pos
  exact le_mul_of_one_le_left (by positivity) (WithTop.coe_le_coe.mp h)

lemma phi_smul (g : Gp p) (j : ℤ) (a : TiltInt p) :
    (TiltInt.phi^j) (g • a) = g • ((TiltInt.phi^j) a) :=
  (ringAut_intertwine _ _ (g • ·) (fun _ => smul_pow' ..) j a).symm

variable {R : Type*} [Ring R]

/-- Tilt dial. -/
def knob (t : AInf p →+* R) (j : ℤ) (a : TiltInt p) : R :=
  t (AInf.teich ((TiltInt.phi^j) a))

lemma knob_mul (t : AInf p →+* R) (j : ℤ) (a b : TiltInt p) :
    knob t j (a*b) = knob t j a * knob t j b := by simp [knob]

lemma knob_pow (t : AInf p →+* R) (j : ℤ) (a : TiltInt p) (n : ℕ) :
    knob t (j+n) a = knob t j a ^ (p.val ^ n) := by
  unfold knob
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_mul,← ih,Nat.cast_succ,← add_assoc,ringAut_succ,TiltInt.phi_apply,
      map_pow,map_pow]

/-- After killing p it is a ring hom. -/
def dial (t : AInf p →+* R) (h : (p : R) = 0) (j : ℤ) : TiltInt p →+* R where
  toFun := knob t j
  map_one' := by simp [knob]
  map_zero' := by simp [knob]
  map_mul' := knob_mul t j
  map_add' a b := by
    apply sub_eq_zero.mp
    rw [knob,knob,knob, ← map_add t, ← map_sub]
    generalize e : AInf.teich _ - _ = x
    obtain ⟨y,hy⟩ := (AInf.red_eq_zero x).mp (by simp [← e])
    rw [hy,map_mul,map_natCast,h,zero_mul]

lemma dial_apply (t : AInf p →+* R) (h : (p : R) = 0) (j : ℤ) (a) :
    dial t h j a = knob t j a := rfl

lemma nodes_knob (t : AInf p →+* R) (h : (p : R) = 0) (j : ℤ)
    {k : ℕ} (r : Fin k ↪ k0 p) :
    Nodes (fun i => knob t j (algebraMap _ _ (r i))) := by
  let g := (dial t h j).comp (algebraMap (k0 p) _)
  change Nodes (fun i => g (r i))
  refine ⟨fun _ _ => (Commute.all ..).map g, fun _ _ ne => ?_⟩
  dsimp only
  rw [← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (r.injective.ne ne))).map g

/-- Jump supply at a fixed level place-color, along a fixed event e,
with coefficients t (ordinary or phase-normalized). -/
structure Reads (L : WindowActions p R) (e : R) (D : ℝ) (K : Level) (g : GQ)
    (t : AInf p →+* R) : Prop where
  kill : (p : R) = 0
  depth (a : TiltInt p) (ha : ↑(D*p.val) ≤ Tilt.v a.val) :
    t (AInf.teich a) * e = 0
  fires_sharp {z : Qbar} (hz : Whole K z) (a : TiltInt p)
      (ha : (TiltInt.sharp a).val = base p z) (j : ℤ) :
    Fires L e D j (g z) (knob t j a)

lemma Reads.fires {L : WindowActions p R} {e : R} {D : ℝ} {g : GQ}
    {t : AInf p →+* R}
    (h : Reads L e D K g t) (he : L.Clear e)
    {j : ℤ} {d A : ℝ} {n : ℕ} (run : Runway p D j d A n)
    {z} (hz : Whole K z) {a} (ha : Near a z) :
    Fires L e D j (g z) (knob t j a) := by
  obtain ⟨b,hb,hab⟩ := ha.exact_sharp
  refine (h.fires_sharp hz b hb j).relabel he ?_
  rw [eq_comm, ← sub_eq_zero, ← sub_mul,
    ← dial_apply t h.kill j a, ← dial_apply t h.kill j b, ← map_sub]
  have := p.prop.pos
  exact h.depth _ (le_trans (WithTop.coe_le_coe.mpr
    ((le_div_iff₀ (by positivity)).mp (run.depth.trans run.step)))
    (v_phi_ge (a-b) hab j))

/-- Grid setup common to both normalizations. The e colors match at level
K with place coordinates gx, gy and relative decomposition element g; they
align the chosen residue grid through g, offset i. -/
structure Linked (L H : WindowActions p R) (e : R) (F : Profile)
    (B : ℝ) (i : ℤ) (s : ℝ≥0)
    (K : Level) (gx gy : GQ) (g : Gp p)
    (tx ty : AInf p →+* R) : Prop where
  left : Reads L e (cover B s) K gx tx
  right : Reads H e (cover B s) K gy ty
  clear_x (a) : Inert L H (tx a)
  clear_y (a) : Inert L H (ty a)
  event_x (a) : Commute e (tx a)
  event_y (a) : Commute e (ty a)
  scalar (a b) : Commute (tx a) (ty b)
  seam (t) : 0 < F t → K.res t.g = K.res (gx * (ratPlace p).loc g * gy⁻¹)
  picks :
    ∃ r : Fin (count p B i) ↪ k0 p,
      ∀ t, let a := algebraMap _ (TiltInt p) (r t)
           Close K a ∧ ∀ j, knob tx (j-i) (g • a) * e = knob ty j a * e

/-- Label mismatch at scale j. -/
def diff (tx ty : AInf p →+* R) (g : Gp p) (i : ℤ) (a : TiltInt p) (j : ℤ) : R :=
  knob ty j a - knob tx (j-i) (g • a)

variable {F : Profile} {B : ℝ} {i : ℤ} {s : ℝ≥0} {gx gy : GQ} {g : Gp p}

namespace Linked
variable {L H : WindowActions p R} {e : R} {tx ty : AInf p →+* R}
  (h : Linked L H e F B i s K gx gy g tx ty)
include h

lemma power (a : TiltInt p) (j : ℤ) (n : ℕ) :
    diff tx ty g i a (j+n) = diff tx ty g i a j ^ (p.val^n) := by
  nontriviality R
  have : CharP R p := (CharP.charP_iff_prime_eq_zero p.prop).mpr h.left.kill
  unfold diff
  rw [sub_pow_char_pow_of_commute, show j+n-i = j-i+n by omega, knob_pow, knob_pow]
  exact (h.scalar ..).symm

variable (he : Inert L H e) (pl : JumpPlan p B i s)
local notation "lx" => fun a => knob tx (pl.l-i) (g • a)
local notation "ly" => knob ty pl.l

include he

lemma fires (a : TiltInt p) (ha : Close K a) :
    ∃ u : Pair F,
      Fires L e (cover B s) (pl.l-i) u.a (lx a) ∧
      Fires H e (cover B s) pl.l u.b (ly a) := by
  obtain ⟨z,hz,near⟩ := ha
  refine ⟨⟨_,_,((hz.action _).action _).int,(hz.action _).int,?_⟩,
    h.left.fires he.left pl.runway_x (hz.action _) (near.action _),
    h.right.fires he.right pl.runway_y hz near⟩
  intro t ht
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply]
  exact hz.agree (by rw [map_mul _ t.g,h.seam t ht, ← map_mul]; simp)

private lemma grid (a : TiltInt p) (ha : Close K a) :
    ∃ G : Grid (count p B i) (diff tx ty g i a pl.l),
      (∀ t, Inert L H (G.x t)) ∧ (∀ t, Inert L H (G.y t)) ∧
      (∀ t, ∃ u : Pair F,
        Fires L e (cover B s) (pl.l-i) u.a (G.x t) ∧
        Fires H e (cover B s) pl.l u.b (G.y t)) := by
  obtain ⟨r,hr⟩ := h.picks
  let dy := dial ty h.right.kill pl.l
  let dx := (dial tx h.left.kill (pl.l-i)).comp (MulSemiringAction.toRingHom _ _ g)
  have cross (x y) : Commute (dx x) (dy y) := h.scalar ..
  have same (x y) : Commute (dy x) (dy y) := (Commute.all ..).map dy
  let c t := algebraMap _ (TiltInt p) (r t)
  have eq (t) : dx (c t) * e = dy (c t) * e := (hr t).2 pl.l
  have ex : Commute e (dx a) := h.event_x _
  have nodes : Nodes (fun t => dy (c t)) := nodes_knob _ h.right.kill pl.l r
  refine ⟨⟨fun t => dy (c t.1) + dy (c t.2) * dx a,
    fun t => dy (c t.1) + dy (c t.2) * dy a, _, nodes, fun j =>
      nodes.shift (dy (c j) * dx a) (fun i => (same ..).mul_right (cross ..).symm), ?_,?_,?_⟩,
    fun _ => (h.clear_y _).add ((h.clear_y _).mul (h.clear_x _)),
    fun _ => (h.clear_y _).add ((h.clear_y _).mul (h.clear_y _)),?_⟩
  · intro t; rw [diff,mul_sub,add_sub_add_left_eq_sub]; rfl
  · intro t; rw [← map_mul dy, ← map_add]
    exact (same ..).add_left ((same ..).mul_left (cross ..))
  · exact fun _ => (same ..).sub_right (cross ..).symm
  · intro t
    obtain ⟨u,fx,fy⟩ := h.fires he pl (c t.1 + c t.2 * a)
      ((hr t.1).1.add ((hr t.2).1.mul ha))
    refine ⟨u,fx.relabel he.left ?_,fy.relabel he.right ?_⟩
    · change dx _ * e = (dy (c t.1) + dy (c t.2) * dx a) * e
      rw [map_add,map_mul, add_mul,add_mul,eq, mul_assoc,mul_assoc, ← ex.eq, ← mul_assoc, eq,
        mul_assoc]
    · change dy _ * e = _; rw [map_add,map_mul]

end Linked

variable {C : Type*} [Category* C] [Abelian C] [Length C] {V : C}
variable {L H : WindowActions p (End V)} {e : End V} {tx ty : AInf p →+* End V}

/-- Common affine-grid estimate, regardless of scalar normalization. -/
lemma Linked.decays (h : Linked L H e F B i s K gx gy g tx ty)
    (hb : 1 ≤ B) (P : Pressure L H F B e)
    (a : TiltInt p) (ha : Close K a) (j : ℤ) :
    rk (End.coeHom (diff tx ty g i a j * e)) ≤ decay p B i s j * rk (End.coeHom e) := by
  obtain ⟨pl⟩ := JumpPlan.exists p hb i s
  obtain ⟨_,cx,cy,rows⟩ := h.grid P.inert pl a ha
  exact P.decays pl _ (h.power a _) ((h.clear_y _).sub (h.clear_x _))
    ((h.event_y _).sub_right (h.event_x _)) cx cy rows _

end BSD.P3.Adj

end OAI.NumberTheory.BirchSwinnertonDyer
