module

public import OAI.NumberTheory.BSD.C05.Sep.StageFlag
import OAI.NumberTheory.BSD.Cat.CutPi
import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.MRP

open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {F : X.Flt} {u v w : X.End}

/-- Displacement, for invertible endomorphisms. -/
def move (F : X.Flt) (u : X.End) : ℝ :=
  dist F (u.mapF F)

/-- The ring preserving the flag. -/
def cheap (F : X.Flt) : Subring X.End where
  carrier := {u | ∀ t, u.Stable (cut F t)}
  zero_mem' _ := Hom.Stable.zero
  one_mem' _ := Hom.Stable.one
  add_mem' h g t := (h t).add (g t)
  mul_mem' h g t := (h t).mul (g t)
  neg_mem' h t := (h t).neg

lemma mem_cheap : u ∈ cheap F ↔ ∀ t, u.Stable (cut F t) := .rfl

/-! ## Unit action -/

section

variable (F)

omit [C.Full] in
lemma bij (hu : IsUnit u) : Function.Bijective u := by
  rcases hu with ⟨u, rfl⟩
  exact ⟨Function.LeftInverse.injective (fun x => DFunLike.congr_fun u.inv_val x),
    fun y => ⟨_, DFunLike.congr_fun u.val_inv y⟩⟩

lemma unit_dist (hu : IsUnit u) (G : X.Flt) :
    dist (u.mapF F) (u.mapF G) = dist F G :=
  Iso.dist_mapF ⟨u, bij hu⟩ F G

lemma unit_comp (hu : IsUnit u) (hv : IsUnit v) :
    (u * v).mapF F = u.mapF (v.mapF F) :=
  Hom.comp_mapF (bij hu).2 (bij hv).2 _

lemma one_action :
    (1 : X.End).mapF F = F := Iso.mapF_refl F

lemma move_nonneg (u : X.End) : 0 ≤ move F u := dist_nonneg

lemma move_mul_le (hu : IsUnit u) (hv : IsUnit v) :
    move F (u * v) ≤ move F u + move F v := by
  rw [move, unit_comp F hu hv]
  exact (dist_triangle F (u.mapF F) _).trans_eq (by rw [unit_dist _ hu]; rfl)

@[simp] lemma move_one : move F 1 = 0 := by rw [move, one_action, dist_self]

lemma move_inverse (hu : IsUnit u) (hv : IsUnit v) (h : u * v = 1) :
    move F v = move F u := by
  rw [move, ← unit_dist F hu, ← unit_comp F hu hv, h, one_action, move, dist_comm]

lemma move_inv (u : X.Endˣ) : move F (↑u⁻¹) = move F u :=
  move_inverse F u.isUnit (u⁻¹).isUnit (Units.mul_inv u)

end

lemma action_fix (hu : IsUnit u) (h : u ∈ cheap F) : u.mapF F = F := by
  apply cut_ext
  intro t
  rw [Hom.cut_mapF (bij hu).2]
  exact (mem_cheap.mp h t).map_eq (bij hu).1

lemma move_eq_zero (hu : IsUnit u) (h : u ∈ cheap F) : move F u = 0 := by
  rw [move, action_fix hu h, dist_self]

lemma move_mul_right (hu : IsUnit u) (hv : IsUnit v) (h : v ∈ cheap F) :
    move F (u * v) = move F u := by
  rw [move, unit_comp F hu hv, action_fix hv h, move]

lemma move_mul_left (hu : IsUnit u) (hv : IsUnit v) (h : u ∈ cheap F) :
    move F (u * v) = move F v := by
  rw [move, unit_comp F hu hv, move, ← unit_dist F hu (v.mapF F), action_fix hu h]

lemma move_intertwine (hu : IsUnit u) (hv : IsUnit v) (hw : IsUnit w)
    (h : w ∈ cheap F) (hcomm : w * u = v * w) :
    move F u = move F v := by
  rw [← move_mul_left hw hu h, hcomm, move_mul_right hv hw h]

/-- Intertwining by a costly unit. -/
lemma move_transport_le (hu : IsUnit u) (hv : IsUnit v) (hw : IsUnit w)
    (h : w * u = v * w) (F : X.Flt) :
    move F u ≤ move F v + 2 * move F w := by
  rw [move, ← unit_dist F hw, ← unit_comp F hw hu, h]
  refine (dist_triangle _ F _).trans ?_
  rw [dist_comm _ F]
  exact (add_le_add le_rfl (move_mul_le F hv hw)).trans_eq (by unfold move; ring)

/-! ## Amplification -/

private lemma push_action
    {z : Y.End} (hu : IsUnit u) (hz : IsUnit z)
    {c : ℝ} {φ : X.Cut → Y.Cut} (hφ : Push c φ)
    (h : ∀ t, z.map (φ (cut F t)) = φ (u.map (cut F t))) :
    z.mapF (pushF φ F) = pushF φ (u.mapF F) := by
  have hc (G : X.Flt) (t : ℝ) :
      cut (pushF φ G) t = φ (cut G t) :=
    hφ.cut_push (Y := Y.Flt) _ _
  apply cut_ext
  intro t
  rw [Hom.cut_mapF (bij hz).2, hc, hc, Hom.cut_mapF (bij hu).2, h]

lemma move_embed
    {z : Y.End} (hu : IsUnit u) (hz : IsUnit z)
    {c : ℝ} {φ : X.Cut → Y.Cut} (hφ : Embed c φ)
    (h : ∀ t, z.map (φ (cut F t)) = φ (u.map (cut F t))) :
    move (pushF φ F) z = Real.sqrt c * move F u := by
  rw [move, push_action hu hz hφ.toPush h, move]
  have he := hφ.dist_push_sq (Y := Y.Flt) F (u.mapF F)
  change dist (pushF φ F) (pushF φ (u.mapF F)) ^ 2 = _ at he
  rw [← Real.sqrt_sq dist_nonneg, he, Real.sqrt_mul hφ.nonneg, Real.sqrt_sq dist_nonneg]

lemma move_iso (e : X ≅ₒ Y)
    {z : Y.End} (hu : IsUnit u) (hz : IsUnit z)
    (h : z.comp e.hom = e.hom.comp u) (F : X.Flt) :
    move (e.mapF F) z = move F u := by
  change move (pushF e.hom.map F) z = _
  rw [move_embed hu hz e.embed_map, Real.sqrt_one, one_mul]
  intro t
  rw [← Hom.comp_map, h, Hom.comp_map]

section
variable (ι : Type) [Finite ι]

/-- Diagonal repetition. -/
def rep : X.End →+* (C.copies ι X).End where
  toFun u := Hom.piMap fun _ => u
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl

omit [C.Full] in
lemma rep_apply (u : X.End) (x : C.copies ι X) (i : ι) :
    rep ι u x i = u (x i) := rfl

lemma rep_cheap (h : u ∈ cheap F) :
    rep ι u ∈ cheap (Flt.copies ι F) := by
  rw [mem_cheap]
  intro t
  rw [Flt.cut_copies]
  exact Hom.map_le.mpr fun _ hx i => (mem_cheap.mp h t).mem (hx i)

lemma mapF_rep (hu : IsUnit u) (F : X.Flt) :
    (rep ι u).mapF (Flt.copies ι F) = Flt.copies ι (u.mapF F) := by
  refine cut_ext fun t => ?_
  rw [Hom.cut_mapF (bij (hu.map (rep ι))).2, Flt.cut_copies, Flt.cut_copies,
    Hom.cut_mapF (bij hu).2]
  exact Cut.piMap_map_pi ..

lemma move_rep (hu : IsUnit u) (F : X.Flt) :
    move (Flt.copies ι F) (rep ι u) = Real.sqrt (Nat.card ι) * move F u := by
  let := Fintype.ofFinite ι
  rw [move, mapF_rep ι hu, ← Real.sqrt_sq dist_nonneg, Flt.copies, Flt.copies,
      Flt.dist_sq_pi]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq dist_nonneg,
      Nat.card_eq_fintype_card, move]
end

/-! ## Mirrors -/

/-- A symmetry interchanging the flag with its image. -/
structure Mirror (F : X.Flt) (u w : X.End) : Prop where
  unit : IsUnit w
  fwd : w.mapF F = u.mapF F
  bwd : w.mapF (u.mapF F) = F

/-- If `u` becomes involutive after multiplying on the right by
a flag-preserving unit, we have an explicit mirror. -/
lemma mirror_mul (hu : IsUnit u) (hv : IsUnit v) (hc : v ∈ cheap F)
    (hs : u * v * (u * v) = 1) :
    Mirror F u (u * v) := by
  have hf : (u * v).mapF F = u.mapF F := by rw [unit_comp F hu hv, action_fix hv hc]
  have hw := hu.mul hv
  exact ⟨hw, hf, by rw [← hf, ← unit_comp F hw hw, hs, one_action]⟩

/-- Quadrilateral for products. -/
lemma Mirror.mul_sq (h : Mirror F u w)
    (hu : IsUnit u) (hv : IsUnit v) (hc : Commute w v) :
    move F (v * u) ^ 2 ≤ move F v ^ 2 + move F u ^ 2 := by
  -- w exchanges F/uF and also vF/vuF.
  have hf : w.mapF (v.mapF F) = v.mapF (u.mapF F) := by
    rw [← unit_comp F h.unit hv, hc.eq, unit_comp F hv h.unit, h.fwd]
  have e1 := (unit_dist (u.mapF F) h.unit (v.mapF F)).symm
  rw [h.bwd, hf] at e1
  have e2 := unit_dist F h.unit (v.mapF F)
  rw [h.fwd, hf] at e2
  have q := cross_le F (u.mapF F) (v.mapF F) (v.mapF (u.mapF F))
  rw [cross, e1, e2, unit_dist F hv] at q
  rw [move, move, move, unit_comp F hv hu]
  cash only [q]

/-- If `F` and `uF` admit a common upper bound not far from `F`,
a mirror symmetry forces the two themselves not too far apart. -/
lemma Mirror.move_le (h : Mirror F u w)
    {G : X.Flt} (h₁ : F ≤ G) (h₂ : u.mapF F ≤ G) :
    move F u ≤ 2 * dist F G := by
  let P := u.mapF F
  rw [two_mul]
  refine (dist_triangle F (F ⊔ P) P).trans (add_le_add ?_ ?_)
  · exact dist_mono_left le_sup_left (sup_le h₁ h₂)
  · rw [dist_comm]
    have hmono := Hom.mapF_mono (bij h.unit).2
    rw [← unit_dist F h.unit G, h.fwd]
    apply dist_mono_left le_sup_right
    exact sup_le ((ge_of_eq h.bwd).trans (hmono h₂))
      ((ge_of_eq h.fwd).trans (hmono h₁))

/-! ## Low rank -/

/-- Displacement is small for low-rank perturbations satisfying a lag bound,
given symmetry. No summation over levels (or finite-level assumption) needed:
charge a single indicator. -/
lemma Mirror.move_sq_le (h : Mirror F u w)
    (hu : IsUnit u) {L : ℝ} (hL : 0 ≤ L)
    (hlag : ∀ t, u.map (cut F t) ≤ cut F (t - L)) :
    move F u ^ 2 ≤ 4 * L ^ 2 * len (u - 1).range := by
  let R := (u - 1).range
  let J : X.Flt := ind R
  let D := dil L J
  have h0 : cut D 0 = ⊤ := by dsimp only [D, J]; rw [cut_dil_ind, ite_eq_left le_rfl]
  have hR : R ≤ cut D L := by
    change R ≤ cut (dil L (ind (X := X.Flt) R)) L
    rw [cut_dil_ind]
    split
    · exact le_top
    · rw [ite_eq_left le_rfl]
  -- Charge `D` buys the upper bound.
  have h₁ : F ≤ cadd F D := by
    rw [le_iff_cut]
    intro t
    simpa only [h0, inf_top_eq, add_zero] using inf_le_cut_cadd F D t 0
  have h₂ : u.mapF F ≤ cadd F D := by
    rw [le_iff_cut]
    intro t
    rw [Hom.cut_mapF (bij hu).2]
    let d : X.Cut := cut (cadd F D) t
    have key : cut F (t - L) ⊓ cut D L ≤ d := by
      simpa only [sub_add_cancel] using inf_le_cut_cadd F D (t - L) L
    apply Hom.map_le.mpr
    intro x hx
    have ha : x ∈ d := (le_iff_cut.mp h₁ t) hx
    have hb : u x - x ∈ d :=
      key ⟨Cut.sub_mem _
        (hlag t (u.map_mem hx))
        ((isFil_cut F).anti (sub_le_self _ hL) hx),
        hR ((u - 1).range_mem x)⟩
    change u x ∈ d
    simpa only [sub_add_cancel] using d.add_mem hb ha
  calc
    _ ≤ (2 * dist F (cadd F D)) ^ 2 :=
      pow_le_pow_left₀ (move_nonneg ..) (h.move_le h₁ h₂) _
    _ = 4 * L ^ 2 * len R := by
      rw [dist_comm, dist_cadd_left]
      dsimp only [D, J]
      rw [size_dil hL, mul_pow, mul_pow, size_sq_ind]
      ring

/-! ## Triangular degeneration -/

/-- Grading for an upper-triangular action: project by `q` and
intersect with its kernel. -/
private lemma grade_q {q : X.End} (hq : q * q = q) :
    Grade 1 (fun U => q.map U ⊔ (U ⊓ q.ker)) := by
  have h (U : X.Cut) : len (q.map U ⊔ (U ⊓ q.ker)) = len U := by
    have hbot : q.map U ⊓ (U ⊓ q.ker) = ⊥ := by
      apply eq_bot_iff.mpr
      rintro y ⟨hy, _, hy0⟩
      obtain ⟨x, _, rfl⟩ := Hom.mem_map.mp hy
      rw [Cut.mem_bot]
      exact (DFunLike.congr_fun hq x).symm.trans (Hom.mem_ker.mp hy0)
    simpa only [hbot, Cut.len_bot, zero_add, q.rank U] using len_val (q.map U) (U ⊓ q.ker)
  exact {
    nonneg := zero_le_one
    top := eq_of_len_eq le_top (h ⊤)
    mono := fun _ _ h => sup_le_sup (q.map_mono h) (inf_le_inf_right _ h)
    len_eq := fun U => (h U).trans (one_mul _).symm }

/-- `p` projects on the first (invariant) block,
`v` the graded version of `u`. -/
lemma move_triangular {p : X.End}
    (hu : IsUnit u) (hv : IsUnit v)
    (hp : p * p = p) (hc : p ∈ cheap F)
    (h₁ : u * p = v * p) (h₂ : (1 - p) * u = v * (1 - p)) :
    move F v ≤ move F u := by
  let q := 1 - p
  have hq : q * q = q := by
    simp [q, mul_sub, sub_mul, hp]
  let φ (U : X.Cut) := q.map U ⊔ (U ⊓ q.ker)
  have g : Grade 1 φ := grade_q hq
  have glen (U) : len (φ U) = len U := (g.len_eq U).trans (one_mul _)
  have hqf : q ∈ cheap F := (cheap F).sub_mem (cheap F).one_mem hc
  have hfix : pushF φ F = F := by
    apply cut_ext
    intro t
    refine (g.toPush.cut_push (Y := X.Flt) F t).trans ?_
    apply eq_of_len_eq _ (glen _)
    exact sup_le (mem_cheap.mp hqf t) inf_le_left
  have he (U) : v.map (φ U) = φ (u.map U) := by
    apply eq_of_len_eq
    · dsimp only [φ]
      rw [Hom.map_sup]
      apply sup_le
      · change q * u = v * q at h₂
        rw [← Hom.mul_map, ← h₂, Hom.mul_map]
        exact le_sup_left
      · apply le_sup_of_le_right
        apply Hom.map_le.mpr
        rintro x ⟨hx, hx0⟩
        have hz := Hom.mem_ker.mp hx0
        have heq : v x = u x := by
          rw [show x = p x from sub_eq_zero.mp hz]
          exact DFunLike.congr_fun h₁.symm x
        rw [heq]
        refine ⟨u.map_mem hx, Hom.mem_ker.mpr ?_⟩
        calc
          q (u x) = v (q x) := DFunLike.congr_fun h₂ x
          _ = 0 := by rw [hz, map_zero]
    · rw [Hom.len_map_of_injective (bij hv).1, glen, glen,
        Hom.len_map_of_injective (bij hu).1]
  have act := push_action hu hv g.toPush (F := F) (fun _ => he _)
  have ht := g.toPush.dist_push_sq_le (Y := X.Flt) F (u.mapF F)
  change dist (pushF φ F) (pushF φ (u.mapF F)) ^ 2 ≤ _ at ht
  rw [← act, hfix, one_mul] at ht
  exact le_of_sq_le_sq ht dist_nonneg

end OAI.NumberTheory.BSD.MRP
