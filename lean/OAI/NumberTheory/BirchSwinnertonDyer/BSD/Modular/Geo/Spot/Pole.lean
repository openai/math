module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Regular

/-!
# Isolated pole correction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField Filter

namespace Spot

variable {q : Nat.Primes}

private lemma finite_inv (r : kq q) (a : Cp q) (hne : r ≠ red a) :
    ((edgeBase (some r)) - algebraMap _ _ a)⁻¹ ∈ D q := by
  have : 1 ≤ ‖a - teich r‖ := le_of_not_gt fun h =>
    hne ((teich_red r).congr ((norm_sub_rev _ _).trans_lt h)).eq.symm
  have := D_unit ((Disk.linear_unit _).mpr this)
  rw [Disk.linear,map_sub,board_X,board.commutes,map_sub,sub_sub_eq_add_sub,
    add_comm (z q)] at this
  exact this

lemma eventual_linear (a : Cp q) :
    ∀ᶠ i : Spot q in cofinite, i.shift (z q - algebraMap _ _ a) ∈ D q ∧
      i.shift (z q - algebraMap _ _ a)⁻¹ ∈ D q := by
  filter_upwards [eventually_cofinite_ne none, eventually_cofinite_ne (some (red a))]
    with i h g
  rw [map_inv₀,map_sub,i.shift_z,i.shift_cp]
  cases i with
  | none => contradiction
  | some r =>
    exact ⟨sub_mem (add_mem (cpD _) zD) (cpD _),
      finite_inv r a (fun e => g (congrArg _ e))⟩

lemma eventual_D {x} (hx : x ∈ F q) :
    ∀ᶠ i : Spot q in cofinite, i.shift x ∈ D q := by
  suffices ∀ᶠ i : Spot q in cofinite, i.shift x ∈ D q ∧ i.shift x⁻¹ ∈ D q from
    this.mono fun _ => And.left
  have hx' : x ∈ line (Cp q) (z q) := (line_place q (z q)) ▸ hx
  refine line.induct (fresh_z q).trans hx' ?_ eventual_linear ?_ ?_
  · intro c
    exact Eventually.of_forall fun i => by
      rw [← map_inv₀,i.shift_cp,i.shift_cp]
      exact ⟨cpD _,cpD _⟩
  · intro x y h g
    filter_upwards [h,g] with i hi gi
    rw [mul_inv,map_mul,map_mul]
    exact ⟨mul_mem hi.1 gi.1,mul_mem hi.2 gi.2⟩
  · intro x h
    simpa only [inv_inv] using h.mono (fun _ => And.symm)

private lemma infinity_inv (a : Cp q) (ha : ‖a‖ ≤ 1) :
    ((z q)⁻¹ - algebraMap _ _ a)⁻¹ ∈ D q := by
  by_cases n : a = 0
  · simpa [n] using zD (q := q)
  have : 1 ≤ ‖a⁻¹‖ := by rwa [norm_inv,one_le_inv₀ (norm_pos_iff.mpr n)]
  have := D_unit ((Disk.linear_unit _).mpr this)
  rw [Disk.linear,map_sub,board_X,board.commutes,map_inv₀] at this
  have zn := norm_pos_iff.mp (show 0 < ‖z q‖ by rw [(fresh_z q).norm]; exact one_pos)
  let c := algebraMap _ (ProbeField q) a
  have cn : c ≠ 0 := (map_ne_zero _).mpr n
  have e : (z q)⁻¹ - c = -((z q)⁻¹ * c) * (z q - c⁻¹) := by field_simp; ring
  have hc : c⁻¹ ∈ D q := (map_inv₀ (algebraMap _ (ProbeField q)) a) ▸ cpD _
  rw [e,mul_inv,inv_neg,mul_inv,inv_inv]
  exact mul_mem (neg_mem (mul_mem zD hc)) this

lemma pole (i j : Spot q) (ne : j ≠ i) (a : Cp q) (ha : ‖a‖ < 1) :
    j.shift (i.shift.symm (board (Disk.linear a)))⁻¹ ∈ D q := by
  rw [map_inv₀,Disk.linear,map_sub,board_X,board.commutes]
  cases i with
  | some r =>
    let c := teich r + a
    have hc : Red c r := by simpa [c] using (teich_red r).add (Red.lt_iff.mpr ha)
    have e : (shift (some r)).symm (z q - algebraMap _ _ a) = z q - algebraMap _ _ c := by
      rw [RingEquiv.symm_apply_eq,map_sub,shift_z,shift_cp,edgeBase,global_some]
      rw [show c = _ + _ from rfl,map_add,add_sub_add_left_eq_sub]
    rw [e,map_sub,j.shift_cp,j.shift_z]
    cases j with
    | some s => exact finite_inv s c (fun h => ne (congrArg _ (h.trans hc.eq)))
    | none => exact infinity_inv c hc.le
  | none =>
    have e : (shift none).symm (z q - algebraMap _ _ a) = (z q)⁻¹ - algebraMap _ _ a := by
      rw [RingEquiv.symm_apply_eq,map_sub,shift_cp,map_inv₀,shift_z,edgeBase,global_none,inv_inv]
    rw [e,map_sub,map_inv₀,j.shift_z,j.shift_cp]
    have n : j.edgeBase ≠ 0 := norm_pos_iff.mp (by rw [j.fresh.norm]; exact one_pos)
    have d : j.edgeBase ∈ D q := by
      cases j
      · contradiction
      · exact add_mem (cpD _) zD
    have : j.edgeBase⁻¹ - algebraMap _ _ a =
        j.edgeBase⁻¹ * (1 - j.edgeBase * algebraMap _ _ a) := by
      rw [mul_sub,mul_one,inv_mul_cancel_left₀ n]
    rw [this,mul_inv,inv_inv]
    exact mul_mem d (D_one_sub (mul_mem d (cpD _)) (by
      rwa [norm_mul,norm_algebraMap',j.fresh.norm,one_mul]))

/-- Solution on F with poles isolated at i. -/
structure Solves (i : Spot q) (x p : ProbeField q) : Prop where
  mem : p ∈ F q
  here : x - i.shift p ∈ D q
  away (j : Spot q) : j ≠ i → j.shift p ∈ D q

variable {i : Spot q} {x p : ProbeField q}

lemma solves_zero (i : Spot q) (hx : x ∈ D q) : i.Solves x 0 :=
  ⟨zero_mem _,by simpa,fun _ _ => by rw [map_zero]; exact zero_mem _⟩

private def OK (i : Spot q) (x : ProbeField q) : Prop :=
  ∃ p, i.Solves x p ∧ ‖p‖ ≤ ‖x‖

private lemma OK.step (h : OK i x) (a : Cp q) (ha : ‖a‖ < 1) :
    OK i (x / board (Disk.linear a)) := by
  obtain ⟨p,hp,hb⟩ := h
  obtain ⟨f,ef⟩ := as_board hp.here
  let c := Disk.eval a ha f
  let u := board (Disk.linear a)
  let v := i.shift.symm u
  have fU : u ∈ F q := by
    unfold u; rw [Disk.linear,map_sub,board_X,board.commutes]
    exact sub_mem (zF _) (cpF _)
  have hu : ‖u‖ = 1 := (board_norm _).trans (Disk.linear_norm a ha)
  have hv : ‖v‖ = 1 := (i.shiftF.symm.steady _ fU).trans hu
  refine ⟨(p + algebraMap _ _ c) / v,⟨div_mem (add_mem hp.mem (cpF _)) (i.shiftF.symm.to fU),?_,?_⟩,?_⟩
  · obtain ⟨g,e⟩ := Disk.linear_division a ha f
    have eg := congrArg board e
    rw [map_sub,board.commutes,ef,map_mul] at eg
    rw [map_div₀,map_add,i.shift_cp,show i.shift v = u from i.shift.apply_symm_apply _,
      ← sub_div,← sub_sub,eg,mul_div_cancel_left₀ _ (norm_pos_iff.mp (hu.symm ▸ one_pos))]
    exact board_mem _
  · intro j ne
    rw [div_eq_mul_inv,map_mul,map_add,j.shift_cp]
    exact mul_mem (add_mem (hp.away j ne) (cpD _)) (i.pole j ne a ha)
  · rw [norm_div,norm_div,hv,hu,div_one,div_one]
    refine NA.add hb ?_
    rw [norm_algebraMap']
    apply (Disk.norm_eval_le a ha f).trans
    rw [← board_norm,ef]
    exact NA.sub le_rfl ((i.shiftF.steady _ hp.mem).trans_le hb)

private lemma ok (i : Spot q) (hx : x ∈ E q) : OK i x := by
  obtain ⟨x,rfl⟩ := as_boundary hx
  obtain ⟨f,g,ng,rfl⟩ := IsFractionRing.div_surjective (Disk q) x
  rw [map_div₀]
  refine Disk.induct (P := fun g => OK i (board f / board g)) ?_ ?_ g
    (nonZeroDivisors.ne_zero ng)
  · intro u hu
    rw [div_eq_mul_inv]
    exact ⟨_,solves_zero i (mul_mem (board_mem _) (D_unit hu)),by rw [norm_zero]; exact norm_nonneg _⟩
  · intro a ha u _ ih
    rw [map_mul,mul_comm (board _),← div_div]
    exact ih.step a ha

variable {y r : ProbeField q}

lemma Solves.sub (h : i.Solves x p) (g : i.Solves y r) :
    i.Solves (x-y) (p-r) :=
  ⟨sub_mem h.mem g.mem,by
    rw [map_sub,sub_sub_sub_comm]; exact sub_mem h.here g.here, fun j ne => by
    rw [map_sub]; exact sub_mem (h.away j ne) (g.away j ne)⟩

lemma solves_const (i : Spot q) (c : Cp q) : i.Solves 0 (algebraMap _ _ c) :=
  ⟨cpF _,by rw [i.shift_cp,zero_sub]; exact neg_mem (cpD _),
   fun j _ => by rw [j.shift_cp]; exact cpD _⟩

open scoped Classical in
lemma Solves.const (h : i.Solves 0 p) : p ∈ constants q :=
  regular_F h.mem fun j => if ne : j ≠ i then h.away j ne else by
    simpa [not_ne_iff.mp ne] using neg_mem h.here

private def av (q : Nat.Primes) := Disk.eval (q := q) (0 : Cp q) (by simp)

private def Z (i j : Spot q) (x p : ProbeField q) : Prop :=
  i.Solves x p ∧ ∃ f, board f = j.shift p ∧ av q f = 0

variable {j : Spot q}

private lemma Z.sub (h : Z i j x p) (g : Z i j y r) :
    Z i j (x-y) (p-r) :=
  let ⟨f,ef,zf⟩ := h.2
  let ⟨u,eu,zu⟩ := g.2
  ⟨h.1.sub g.1,f-u,by rw [map_sub,map_sub,ef,eu],by rw [map_sub,zf,zu,sub_self]⟩

private lemma Z.zero (h : Z i j 0 p) : p = 0 := by
  obtain ⟨c,ec⟩ := h.1.const
  change algebraMap _ _ _ = p at ec
  obtain ⟨f,e,z⟩ := h.2
  rw [← ec,j.shift_cp,← board.commutes,board_iso.injective.eq_iff] at e
  rw [e,(av q).commutes,Algebra.algebraMap_self_apply] at z
  rw [← ec,z,map_zero]

private lemma exists_Z (ne : j ≠ i) (hx : x ∈ E q) :
    ∃ p, Z i j x p ∧ ‖p‖ ≤ ‖x‖ := by
  obtain ⟨p,hp,hb⟩ := ok i hx
  obtain ⟨f,e⟩ := as_board (hp.away j ne)
  refine ⟨p - algebraMap _ _ (av q f), ⟨sub_zero x ▸ hp.sub (solves_const i _),
    f - algebraMap _ _ (av q f), ?_,?_⟩, NA.sub hb ?_⟩
  · rw [map_sub,map_sub,board.commutes,j.shift_cp,e]
  · rw [map_sub,(av q).commutes,Algebra.algebraMap_self_apply,sub_self]
  rw [norm_algebraMap']
  apply (Disk.norm_eval_le _ _ _).trans
  rwa [← board_norm,e,j.shiftF.steady _ hp.mem]

private lemma Z.le (h : Z i j x p) (ne : j ≠ i) (hx : x ∈ E q) :
    ‖p‖ ≤ ‖x‖ :=
  let ⟨_,g,hb⟩ := exists_Z ne hx
  sub_eq_zero.mp (Z.zero (sub_self x ▸ g.sub h)) ▸ hb

lemma select (i : Spot q) :
    ∃ f : E q → ProbeField q, (∀ x, i.Solves x.val (f x)) ∧
      LipschitzWith 1 f ∧ f 0 = 0 := by
  obtain ⟨j,ne⟩ := exists_ne i
  choose f h b using fun x : E q => exists_Z ne x.property
  refine ⟨f,fun x => (h x).1, LipschitzWith.of_dist_le_mul ?_, (h 0).zero⟩
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm]
  exact ((h x).sub (h y)).le ne (sub_mem x.property y.property)

end Spot
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
