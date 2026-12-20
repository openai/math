module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Law
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Tasks
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Flat
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EpiKernel

/-!
# Specialized quotient flatness and length of rectangles

Use doubling to prove the cross inequalities are equalities
for tensoring with a quotient by a specialized cut. Use this
to finish the assembly of both evaluation services.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
open Sheet Arr Ob OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} (v : W.Place)

/-- Length aspects of a crossing point. -/
structure Point (ℓ : W.C.LocLen) : Prop where
  loc ⦃X⦄ : v.Local X → ℓ.Local X.full
  cross : v.Crosses ℓ.obj
  bundle ⦃A X⦄ : W.Bundle A → v.Local X → ℓ.obj (A*X) = W.r A * ℓ.obj X
  tape ⦃s⦄ : 0 ≤ s → ℓ.obj (v.tape s) = s

/-- Pointwise flatness. -/
structure FlatAt (ℓ : W.C.LocLen) (s : ℝ) (X : W.C.Ob) : Prop where
  killed : v.Killed s X
  length ⦃Y⦄ : v.Killed s Y → ℓ.obj (X*Y) = ℓ.obj X * ℓ.obj Y / s

/-- Quotient by specialized cut. -/
def Q (s) (A) (R) := (v.red s A).quot (v.spec s A R)

variable {v} [W.Strict] {A B X Y : W.C.Ob} {f : W.C.Arr} {R : W.G.Cut} {s t : ℝ}
  {ℓ : W.C.LocLen}

theorem killed_Q (v : W.Place) (hs : 0 ≤ s) (A R) :
    v.Killed s (Q v s A R) := (v.killed_red hs A).quot _

theorem d_Q (hs : 0 ≤ s) (a : v.Dom A R) :
    W.d (Q v s A R) = v.weight * s * (W.r A - len R) := by
  rw [Q, W.d_quot (a.spec_le hs), v.d_red hs a.bundle, a.charge_spec hs, mul_sub]

theorem red_Q (hs : 0 ≤ s) (st : s ≤ t) (a : v.Dom A R) :
    ∃ f, (f :ₒ v.red s (Q v t A R) ⟶ Q v s A R) ∧ f.Iso := by
  let p := v.redArr s ((v.red t A).proj (v.spec t A R))
  let q := (v.red s A).proj (v.spec s A R)
  have ep : p.Epi := by wt
  have hp : p :ₒ v.red s A ⟶ v.red s (Q v t A R) := by
    have h := v.redArr_on s (Ob.proj_on (v.red t A) (v.spec t A R))
    rwa [v.red_red_of_le hs st] at h
  have hq : q :ₒ v.red s A ⟶ Q v s A R := Ob.proj_on ..
  have ker : q.ker = p.ker := by
    unfold q p redArr
    rw [ker_proj (a.spec_le hs), (Ob.epi_proj ..).ker_id_mul_rect,
      ker_proj (a.spec_le (hs.trans st)), ← v.map_reduce s (a.spec_le (hs.trans st))]
    exact (a.down_spec hs st).symm
  exact ⟨q.outOf p, by wt, iso_outOf (by wt) ep (by wt) ker⟩

/-- For an object linear across two slices, the tail
is isomorphic to the shifted reduction. -/
theorem tail_iso (hs : 0 ≤ s) (hy : v.Killed (s+s) Y)
    (d : W.d Y = W.d (v.red s Y) + W.d (v.red s Y)) :
    ∃ f, (f :ₒ v.shift (-s) (v.red s Y) ⟶ tail v s Y) ∧ f.Iso := by
  have ht := killed_tail hs hs hy
  have tr := (v.killed_red hs Y).tor
  obtain ⟨g,hg,eg,_⟩ := tail_cover v s Y
  have hf := v.redArr_on s hg
  rw [ht.red_eq, v.red_shift] at hf
  have ef := v.epi_redArr s eg
  refine ⟨_,hf, W.iso_of_epi hf ef (W.eta_iso_of_epi hf ef ?_).mono ?_⟩
  · rw [r_shift, tr.r_eq, ht.tor.r_eq]
  · obtain ⟨_,_,hi,hp,he⟩ := SES.reduction v s Y
    have add := W.d_shortExact he
    rw [hi.src, hi.tgt, hp.tgt] at add
    rw [tr.d_shift]
    linarith

namespace Point
variable (h : Point v ℓ)
include h

omit [W.Strict] in
theorem iso (hx : v.Local X) (hf : f :ₒ X ⟶ Y) (i : f.Iso) :
    ℓ.obj X = ℓ.obj Y := by
  obtain ⟨rfl,rfl⟩ := hf
  exact ℓ.obj_of_iso i (h.loc hx)

omit [W.Strict] in
theorem shift (hx : v.Local X) (t) : ℓ.obj (v.shift t X) = ℓ.obj X := by
  rw [Place.shift, h.bundle (v.bundle_line _) hx, v.r_line, one_mul]

theorem flat_iso (hx : FlatAt v ℓ s X) (hf : f :ₒ X ⟶ Y) (i : f.Iso) :
    FlatAt v ℓ s Y where
  killed := hx.killed.of_epi hf i.epi
  length := by
    intro Z kz
    have lx := hx.killed.isLocal
    have e : ℓ.obj (X*Z) = ℓ.obj (Y*Z) :=
      h.iso (lx.mul_right Z) (by wt) (i.mul (iso_id Z))
    rw [← e, hx.length kz, h.iso lx hf i]

omit h in
private theorem flat_any_zero (hx : v.Killed 0 X) : FlatAt v ℓ 0 X where
  killed := hx
  length := by
    intro _
    rw [v.killed_zero_iff.mp hx, zero_mul, ℓ.obj_zero]
    simp

/-- Doubling criterion for pointwise flatness. -/
theorem flat_of_double (hs : 0 ≤ s) (hy : v.Killed (s+s) Y)
    (d : W.d Y = W.d (v.red s Y) + W.d (v.red s Y)) :
    FlatAt v ℓ s (v.red s Y) := by
  have kr := v.killed_red hs Y
  have lr := kr.isLocal
  rcases hs.eq_or_lt with e|pos
  · subst s
    exact flat_any_zero kr
  have kt := killed_tail hs hs hy
  obtain ⟨f,hf,i⟩ := tail_iso hs hy d
  refine ⟨kr, fun X kx => ?_⟩
  have lt : ℓ.obj (v.red s Y) = ℓ.obj (tail v s Y) := by
    rw [← h.iso (lr.shift v _) hf i, h.shift lr]
  have mul : ℓ.obj (X * v.red s Y) = ℓ.obj (X * tail v s Y) := by
    rw [← h.shift (lr.mul_left X) (-s), mul_shift]
    exact h.iso ((lr.shift v _).mul_left X) (by wt) ((iso_id X).mul i)
  rw [h.iso (lr.mul_right X) (swap_on ..) (iso_swap ..),
    mul_comm (ℓ.obj _), eq_div_iff pos.ne', mul_comm _ s]
  have c₁ : s * ℓ.obj (X * tail v s Y) ≤ ℓ.obj X * ℓ.obj (v.red s Y) :=
    (h.cross pos kx hy.isLocal).1
  have c₂ : ℓ.obj X * ℓ.obj (v.red s (tail v s Y)) ≤ s * ℓ.obj (X*Y) :=
    (h.cross pos kx hy.isLocal).2
  rw [← mul] at c₁
  rw [kt.red_eq, ← lt, ← kx.mul_red_eq Y] at c₂
  exact c₁.antisymm c₂

theorem flat_Q (hs : 0 ≤ s) (a : v.Dom A R) : FlatAt v ℓ s (Q v s A R) := by
  have p := add_nonneg hs hs
  obtain ⟨_,hf,i⟩ := red_Q hs (show s ≤ s+s by linarith) a
  refine h.flat_iso (h.flat_of_double hs (killed_Q v p A R) ?_) hf i
  rw [W.d_iso hf i, d_Q p a, d_Q hs a]
  ring

theorem flat_red (hs : 0 ≤ s) (a : W.Bundle A) :
    FlatAt v ℓ s (v.red s A) := by
  have kr := v.killed_red hs A
  rcases hs.eq_or_lt with e | p
  · subst s
    exact flat_any_zero kr
  refine ⟨kr, fun Y ky => ?_⟩
  rw [ky.red_mul_eq A, h.bundle a ky.isLocal, v.red_eq_right,
    h.bundle a (local_tape v hs), h.tape hs, eq_div_iff p.ne']
  ring

/-- Flatness on cuts. -/
theorem full_mul (hx : FlatAt v ℓ s X) (ky : v.Killed s Y)
    {U} (u : U ≤ Y.full) :
    ℓ (X.full * U) = ℓ.obj X * ℓ U / s := by
  have ep := Y.epi_proj U
  have e := ℓ.arr_add_ker (X.id * Y.proj U) (by
    rw [src_mul, src_id, Ob.src_proj]
    exact h.loc (hx.killed.isLocal.mul_right Y))
  rw [ℓ.arr_of_epi ((epi_id X).mul ep), tgt_mul, tgt_id, Ob.tgt_proj,
    ep.ker_id_mul_rect, ker_proj u, src_mul, src_id, Ob.src_proj,
    hx.length (ky.quot U), hx.length ky, ℓ.obj_quot (h.loc ky.isLocal) u,
    mul_sub, sub_div] at e
  linarith


/-- Evaluated length of specialization rectangles before variance
fixes the length of the specialization itself. -/
theorem rectangle (hs : 0 ≤ s) (a : v.Dom A R) (b : W.Bundle B)
    {U} (u : U ≤ (v.red s B).full) :
    ℓ (v.spec s A R * U) = ℓ (v.spec s A R) * ℓ U / s := by
  have ha := v.killed_red hs A
  have hb := v.killed_red hs B
  have l := h.loc ha.isLocal
  let p := (v.red s A).proj (v.spec s A R)
  have ep : p.Epi := by wt
  let V := (v.red s A).full * U
  have v' : V ≤ (v.red s A * v.red s B).full := by wt
  have lv := (h.loc (ha.isLocal.mul_right _)).of_le v'
  have e := ℓ.map (p * (v.red s B).id) lv (by wt)
  dsimp only [V,p] at e ep
  rwₒ [ep.ker_mul_id_rect, ker_proj (a.spec_le hs), inf_comm, a.exchange hs b u,
      map_mul_id, map_full, ep.im, Ob.tgt_proj] at e
  have q := h.flat_Q hs a
  unfold Q at q
  rw [h.full_mul q hb u, h.full_mul (h.flat_red hs a.bundle) hb u,
      ℓ.obj_quot l (a.spec_le hs), sub_mul, sub_div] at e
  linarith

end Point

/-! ## Assembly -/

namespace Space
open MeasureTheory

def length (ω : Ω v) : W.C.LocLen :=
  ω.val.state.loc

theorem length_eval (ω : Ω v) {U} (u : U ≤ X.full) :
    length ω U = ω.val.val (X.sub U) :=
  ω.val.state.additiveOn.eval_single u

theorem length_obj (ω : Ω v) : (length ω).obj = ω.val.val := by
  ext X
  rw [LocLen.obj, length_eval ω (le_refl X.full), sub_full]

theorem point (ω : Ω v) : Point v (length ω) where
  loc := fun _ => ω.val.state.loc_local
  cross := by rw [length_obj]; exact ω.val.cross
  bundle := by
    intro A X ha hx
    rw [length_obj]
    exact ω.val.state.bundle ha hx
  tape := by
    intro s hs
    rw [length_obj]
    exact ω.val.state.tape hs

theorem continuous_length (v : W.Place) (U) :
    Continuous fun ω : Ω v => length ω U := by
  have e : (fun ω : Ω v => length ω U) =
      fun ω => ∑ X ∈ U.support, ω.val.val (X.sub U) := by
    ext ω
    exact ω.val.state.additiveOn.eval_eq_sum (Finset.Subset.refl _)
  rw [e]
  exact continuous_finsetSum _ (fun X _ =>
    (continuous_coord v (X.sub U)).comp continuous_subtype_val)

theorem average_length (hx : v.Local X) {U} (u : U ≤ X.full) :
    (∫ ω, length ω U ∂prob v) = W.charge U / v.weight := by
  simp_rw [fun ω => length_eval ω u]
  rw [avg_prob, ordinary_eq (hx.sub U), W.d_sub u]

private theorem var_zero {g : Ω v → ℝ} (cg : Continuous g) {m : ℝ}
    (avg : (∫ ω, g ω ∂prob v) = m)
    (second : (∫ ω, g ω ^ 2 ∂prob v) = m ^ 2) (ω) : g ω = m := by
  have := compact v
  have c : Continuous fun ω => (g ω - m) ^ 2 :=
    (cg.sub continuous_const).pow 2
  have e : (∫ ω, (g ω - m)^2 ∂prob v) = 0 := by
    simp_rw [show ∀ x : ℝ, (x-m)^2 = x^2 - (2*m)*x + m^2 from fun _ => by ring]
    rw [integral_add, integral_sub, integral_const_mul, integral_const, second, avg,
        probReal_univ, one_smul]
    · ring
    all_goals apply integrable_compact; fun_prop
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (integrable_compact c),
      c.ae_eq_iff_eq (prob v) continuous_zero] at e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun e ω))

private theorem length_zero (ω : Ω v) {U} (u : U ≤ (v.red 0 A).full) :
    length ω U = 0 := by
  have e := v.killed_zero_iff.mp (v.killed_red (le_refl 0) A)
  have : U = ⊥ := bot_unique (by simpa [e] using u)
  rw [this, LocLen.zero]

theorem spec_length (ω : Ω v) (hs : 0 ≤ s) (a : v.Dom A R) :
    length ω (v.spec s A R) = s * len R := by
  have u := a.spec_le hs
  rcases hs.eq_or_lt with e|p
  · subst s
    rw [length_zero ω u, zero_mul]
  have l := (v.killed_red hs A).isLocal
  have w := v.pos.ne'
  refine var_zero (continuous_length v _) ?_ ?_ ω
  · rw [average_length l u, a.charge_spec hs]
    field_simp
  · let S := v.spec s A R
    have k (x : Ω v) : length x S ^ 2 = s * length x (S*S) := by
      unfold S
      rw [(point x).rectangle hs a a.bundle u]
      field_simp
    have le : S*S ≤ (v.red s A * v.red s A).full := by unfold S; wt
    change (∫ x, length x S ^ 2 ∂prob v) = _
    simp_rw [k]
    rw [integral_const_mul, average_length (l.mul_right _) le]
    unfold S
    rw [a.charge_mul hs a.bundle u, a.charge_spec hs]
    field_simp

def pack (v : W.Place) : v.EvalPack where
  Ω := Ω v
  compact := compact v
  law := prob v
  L := length
  local_full ω _ := ω.val.state.loc_local_iff
  cont := continuous_length v
  sep := by
    intro ω₁ ω₂ h
    rw [length_obj, length_obj] at h
    exact Subtype.ext (ext_local h)
  average hx u := average_length hx u
  tape ω := fun hs => (point ω).tape hs
  bundle_mul ω := fun ha hx => (point ω).bundle ha hx
  mul_pos ω := by
    intro X Y hx hy
    rw [length_obj]
    exact ω.val.state.mul_pos ω.val.cross hx hy
  crosses ω := (point ω).cross
  spec ω := fun hs a => spec_length ω hs a
  spec_mul ω := by
    intro s A R B U hs a b u
    rw [(point ω).rectangle hs a b u, spec_length ω hs a]
    rcases hs.eq_or_lt with e|p
    · subst s
      rw [div_zero, length_zero ω u, mul_zero]
    · field_simp

theorem match_pack {V : Coh} [V.Strict] {w : V.Place} {F : W.Map V}
    (p : F.Places v w) : (pack v).Match (pack w) F := by
  refine ⟨restrict p, continuous_restrict p, map_restrict p, surjective_restrict p,
    fun ω X U _ u => ?_⟩
  change length (restrict p ω) U = length ω (F.c.cut U)
  rw [length_eval _ u, length_eval _ (F.c.cut_le_fullT u), ← F.c.ob_subT u]
  rfl

end Space

theorem eval : OAI.NumberTheory.BSD.RADCOM.EvalTheory :=
  ⟨Space.pack, fun _ _ _ => Space.match_pack⟩

/-! ## Flatness service -/

variable [EvalTheory]

theorem ev_point (ω : v.Ev) : Point v ω.len where
  loc := fun _ => ω.local_full
  cross := ω.crosses
  bundle := fun _ _ => ω.len_bundle_mul
  tape := fun _ => ω.len_tape

theorem flat_iff : v.Flat s X ↔ ∀ ω : v.Ev, FlatAt v ω.len s X :=
  ⟨fun h ω => ⟨h.killed, fun _ ky => h.len_mul ky ω⟩,
   fun h => ⟨(h (Classical.ofNonempty)).killed, fun ky ω => (h ω).length ky⟩⟩

theorem detect (hx : v.Local X) {U} (u : U ≤ X.full)
    (z : ∀ ω : v.Ev, ω.len U = 0) : U = ⊥ := by
  have a := v.integral_len hx u
  simp_rw [z] at a
  rw [MeasureTheory.integral_zero, eq_div_iff v.pos.ne', zero_mul] at a
  by_contra ne
  have t := hx.tor.strict (show ⊥ ≤ X.full from bot_le) u (bot_lt_iff_ne_bot.mpr ne)
  rw [W.charge.zero, ← a] at t
  exact lt_irrefl _ t

theorem mono_flat (hx : v.Flat s X) (m : f.Mono) (k : v.Killed s f.tgt) :
    (X.id * f).Mono := by
  have ks := k.of_mono ⟨rfl,rfl⟩ m
  have l : v.Local (X.id * f).src := by
    rw [src_mul, src_id]
    exact ks.isLocal.mul_left _
  refine detect l (by wt) (fun ω => ?_)

  have t := ω.len.arr_add_ker _ (ω.local_full l)
  have val : ω.len f.im = ω.len.obj f.src :=
    ω.len.arr_of_mono m (ω.local_full ks.isLocal)
  rw [LocLen.arr, im_mul, im_id,
    (ev_point ω).full_mul (flat_iff.mp hx ω) k (by wt), val,
    src_mul, src_id, hx.len_mul ks] at t
  linarith

theorem exact_flat (hx : v.Flat s X) {g : W.C.Arr} (e : Exact f g)
    (k : v.Killed s g.tgt) : Exact (X.id * f) (X.id * g) := by
  obtain ⟨u,w,mid,ep,m,rfl⟩ := g.exists_epi_mono_fact
  rw [tgt_comp] at k
  have hu : Exact f u :=
    ⟨e.mid.trans (src_comp ..), e.eq.trans (m.ker_comp mid)⟩
  rw [id_mul_comp _ mid]
  exact (hu.id_mul_of_epi ep X).post (mono_flat hx m k) (by wt)

theorem flat_mul (hx : v.Flat s X) (hy : v.Flat s Y) :
    v.Flat s (X*Y) where
  killed := hx.killed.mul_right _
  len_mul := by
    intro Z kz ω
    rw [mul_assoc, hx.len_mul (kz.mul_left Y), hy.len_mul kz, hx.len_mul hy.killed]
    ring

theorem evalFlat : OAI.NumberTheory.BSD.RADCOM.EvalFlatTheory where
  ops _ := {
    flat_spec_quot := fun hs a =>
      flat_iff.mpr fun ω => (ev_point ω).flat_Q hs a
    flat_red := fun hs a =>
      flat_iff.mpr fun ω => (ev_point ω).flat_red hs a
    iso := fun h hf i =>
      flat_iff.mpr fun ω => (ev_point ω).flat_iso (flat_iff.mp h ω) hf i
    mul := flat_mul
    mono_id_mul := fun h _ => mono_flat h
    exact_id_mul := fun h _ _ he _ => exact_flat h he
    len_full_mul := fun h _ k _ u ω =>
      (ev_point ω).full_mul (flat_iff.mp h ω) k u
  }

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
