module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Mix
import Mathlib.Tactic.Linarith

/-!
# Commutation of repaired blocks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Set

variable {R : Type*} [Ring R] [Lab R] {U V W : Cut R} {f g : R} {s t : Set ℕ}

namespace Cut

@[simp] theorem move_inf (σ : Equiv.Perm ℕ) (U V : Cut R) :
    move σ (U ⊓ V) = move σ U ⊓ move σ V := by
  ext; simp [mem_move]

omit [Lab R] in
theorem map_sub_le (hf : map f U ≤ V) (hg : map g U ≤ V) : map (f-g) U ≤ V := by
  intro x hx
  obtain ⟨_, hy, rfl⟩ := mem_map.mp hx
  rw [sub_mul]
  exact sub_mem (hf (mem_map_of_mem _ hy)) (hg (mem_map_of_mem _ hy))

omit [Lab R] in
theorem map_mul_le (hf : map f V ≤ W) (hg : map g U ≤ V) : map (f*g) U ≤ W := by
  rw [← map_map]
  exact (map_mono f hg).trans hf

theorem map_inf_le (hu : map f U ≤ U) (hv : map f V ≤ V) :
    map f (U ⊓ V) ≤ U ⊓ V :=
  le_inf ((map_mono _ inf_le_left).trans hu) ((map_mono _ inf_le_right).trans hv)

/-- Intersection of disjoint-local cuts. Use idempotent for second cut. -/
theorem Local.mass_inf_idem (hu : U.Local s) (hf : On t f)
    (hd : Disjoint s t) (he : IsIdempotentElem f) :
    mass (U ⊓ im f) = rk f * mass U := by
  rw [hu.inf_idem hf hd.symm he]
  exact hu.rk_map hf hd.symm

theorem Local.out_inf_idem (hu : U.Local s) (hf : On t f)
    (hd : Disjoint s t) (he : IsIdempotentElem f) (hg : On s g) :
    out g (U ⊓ im f) = rk f * out g U := by
  rw [hu.inf_idem hf hd.symm he]
  unfold out
  rw [map_map, (hg.comm hf hd).eq, ← map_map]
  exact (hu.map hg).rk_map hf hd.symm

theorem inf_idem_preserved (hf : map f U ≤ U) (he : IsIdempotentElem f) :
    U ⊓ im f = map f U := by
  refine le_antisymm ?_ (le_inf hf (map_le_im ..))
  intro x hx
  exact mem_map.mpr ⟨_, hx.1, (mem_im_idem he).mp hx.2⟩

theorem im_mul (hf : IsIdempotentElem f) (hc : Commute f g) :
    im (f*g) = im f ⊓ im g := by
  rw [← map_im, inf_comm, inf_idem_preserved _ hf]
  rw [map_im, hc.eq]
  exact im_le.mpr (mul_mem_im ..)

theorem Local.inf_idem_local (hu : U.Local s) (hf : On s f)
    (hp : Cut.map f U ≤ U) (he : IsIdempotentElem f) :
    (U ⊓ im f).Local s := by
  rw [inf_idem_preserved hp he]
  exact hu.map hf

end Cut

theorem out.sub_le (f g : R) (U : Cut R) :
    out (f-g) U ≤ out f U + out g U := by
  obtain ⟨_, rfl⟩ := U.exists_im
  rw [out.im_eq, out.im_eq, out.im_eq, sub_mul]
  exact rk_sub_le ..

/-- A block `u` and its insert `v` before repair. -/
structure Sound (T : Cut R) (s : Set ℕ) (e u v : R) (κ : ℝ) : Prop where
  idem : IsIdempotentElem e
  loc : On s e
  away : T.Local sᶜ
  kernel (W : Cut R) :
    W.Local sᶜ → mass (W ⊓ im e ⊓ ker u) ≤ κ * mass W
  into_v : T.map v ≤ T

/-- After repair. -/
structure Correct (T : Cut R) (s : Set ℕ) (e u v d : R) (κ : ℝ) : Prop
    extends Sound T s e u v κ where
  into_d : T.map d ≤ T ⊓ im e
  error : out (u * (d-v)) T ≤ 2*κ * mass T

-- Note strong error bound even on T (not just coded inputs), since d
-- allowed to act with input uncompressed.

variable {T : Cut R} {e u v d : R} {κ : ℝ}

theorem Sound.correct (h : Sound T s e u v κ)
    (hu : On t u) (hv : On t v) (ht : T.Local t) (hs : s ⊆ t) (ne : t.Nonempty)
    (high : out u T ≤ (rk e + κ)*mass T) :
    ∃ d, On t d ∧ Correct T s e u v d κ := by
  let P := T ⊓ im e
  have ploc : P.Local t := ht.inf (h.loc.mono hs).im ne
  obtain ⟨p, lp, hp⟩ := ploc
  obtain ⟨y, ly, hy⟩ := (hu.mul lp).pinv ne
  let d := p * (y * (u * v))
  refine ⟨d, lp.mul (ly.mul (hu.mul hv)), h, ?_, ?_⟩
  · rw [show T ⊓ im e = im p from hp.symm]
    exact (Cut.map_le_im ..).trans (im_le.mpr (mul_mem_im ..))
  let r := u*p*y - 1
  have rz : r * (u*p) = 0 := by unfold r; rw [sub_mul, hy, one_mul, sub_self]
  have er : u * (d-v) = r * (u*v) := by
    simp only [d, r, mul_sub, sub_mul, one_mul, mul_assoc]
  have pe : mass P = rk e * mass T :=
    h.away.mass_inf_idem h.loc disjoint_compl_left h.idem
  rw [er, out.mul, ← Cut.map_map]
  calc
    _ ≤ out r (T.map u) := out.mono _ (Cut.map_mono u h.into_v)
    _ ≤ mass (T.map u) - mass (P.map u) := by
      apply out.vanishes (Cut.map_mono _ inf_le_left)
      rw [← hp, Cut.map_im]
      exact im_le.mpr (mem_ker.mpr rz)
    _ = out u T - out u P := rfl
    _ ≤ _ := by linarith only [high, out.nullity u P, h.kernel T h.away, pe]

namespace Correct

theorem preserve (h : Correct T s e u v d κ) : T.map d ≤ T :=
  h.into_d.trans inf_le_left

theorem residual (h : Correct T s e u v d κ) : T.map (d-v) ≤ T :=
  Cut.map_sub_le h.preserve h.into_v

/-- Distance to model transfers through approximate intertwining. -/
theorem approx (h : Correct T s e u v d κ) (m : R)
    (hm : On sᶜ m) (hm' : T.map m ≤ T) :
    out (d-m) (T ⊓ im e) ≤ out (u * (v-m)) T + 3*κ*mass T := by
  let P := T ⊓ im e
  have into : P.map (d-m) ≤ P :=
    Cut.map_sub_le ((Cut.map_mono _ inf_le_left).trans h.into_d)
      (Cut.map_inf_le hm' (h.loc.im.preserved hm disjoint_compl_left))
  have e1 := (out.mono (u*(d-m)) (show P ≤ T from inf_le_left))
  rw [mul_sub] at e1
  have e2 := out.cancel u into
  have e3 := h.error
  rw [mul_sub] at e2 e3 ⊢
  linarith only [e1, e2, e3, out.triangle (u*d) (u*v) (u*m) T, h.kernel _ h.away]

theorem extend (h : Correct T s e u v d κ)
    (hu : On t u) (hv : On t v) (hd : On t d) (ht : T.Local t) (hs : s ⊆ t)
    {p : R} (hp : On tᶜ p) (he : IsIdempotentElem p) :
    Correct (T ⊓ im p) s e u v d κ := by
  refine ⟨⟨h.idem, h.loc, ?_, h.kernel, ?_⟩, ?_, ?_⟩
  · exact h.away.inf_idem_local (hp.mono (compl_subset_compl.mpr hs))
      (ht.preserved hp disjoint_compl_left) he
  · exact Cut.map_inf_le h.into_v (hp.im.preserved hv disjoint_compl_right)
  · exact le_inf
      (Cut.map_inf_le h.preserve (hp.im.preserved hd disjoint_compl_right))
      ((Cut.map_mono _ inf_le_left).trans (h.into_d.trans inf_le_right))
  · rw [ht.out_inf_idem hp disjoint_compl_right he (hu.mul (hd.sub hv)),
        ht.mass_inf_idem hp disjoint_compl_right he, mul_left_comm (2 * κ)]
    exact mul_le_mul_of_nonneg_left h.error (Lab.rk_nn _)

theorem move (h : Correct T s e u v d κ) (σ : Equiv.Perm ℕ) :
    Correct (T.move σ) (σ '' s) (ren σ e) (ren σ u) (ren σ v) (ren σ d) κ := by
  have mc : MapsTo σ sᶜ (σ '' s)ᶜ := by
    rintro x hx ⟨y, hy, he⟩
    exact hx (σ.injective he ▸ hy)
  refine ⟨⟨h.idem.map _, h.loc.rename _, h.away.move mc, ?_, ?_⟩, ?_, ?_⟩
  · intro W hw
    have mk : Cut.move σ (ker u) = ker (ren σ u) := by
      ext x
      rw [Cut.mem_move, mem_ker, mem_ker, ← (ren σ).injective.eq_iff,
        map_mul, Lab.ren_symm, map_zero]
    have ms : MapsTo σ.symm (σ '' s)ᶜ sᶜ :=
      fun x hx he => hx ⟨_, he, σ.apply_symm_apply _⟩
    have key := h.kernel _ (hw.move ms)
    rw [Cut.mass_move, ← Cut.mass_move σ, Cut.move_inf, Cut.move_inf,
      Cut.move_symm, Cut.move_im, mk] at key
    exact key
  · rw [← Cut.move_map]; exact Cut.move_mono _ h.into_v
  · rw [← Cut.move_map, ← Cut.move_im, ← Cut.move_inf]; exact Cut.move_mono _ h.into_d
  · rw [← map_sub, ← map_mul, out.move, Cut.mass_move]; exact h.error

variable {e' u' v' d' : R}

theorem cm_into (h : Correct T s e u v d κ) (hp : T.map f ≤ T) (hf : On sᶜ f) :
    T.map (cm d f) ≤ T ⊓ im e :=
  Cut.map_sub_le
    (Cut.map_mul_le h.into_d hp)
    (Cut.map_mul_le
      (Cut.map_inf_le hp (h.loc.im.preserved hf disjoint_compl_left)) h.into_d)

/-- Repair errors decorrelate: translated from probe errors by paying the
coded kernel losses twice, in two different orders of applying blocks. -/
theorem comm (h : Correct T s e u v d κ) (h' : Correct T t e' u' v' d' κ)
    (hd : On tᶜ d) (hd' : On sᶜ d') (hu : On tᶜ u)
    (hc₁ : Commute v d') (hc₂ : Commute d v') (hc₃ : Commute v v')
    (hκ : 0 ≤ κ) :
    out (cm d d') T ≤ out (cm u' u) T + 6*κ*mass T := by
  let D := cm d d'
  -- u first
  have e1 : out D T ≤ κ*mass T + out (u*D) T :=
    (out.cancel u (h.cm_into h'.preserve hd')).trans
      (add_le_add (h.kernel _ h.away) le_rfl)
  have into : T.map D ≤ T ⊓ im e' :=
    Cut.map_sub_le (Cut.map_mul_le (Cut.map_inf_le h.preserve
      (h'.loc.im.preserved hd disjoint_compl_left)) h'.into_d)
      (Cut.map_mul_le h'.into_d h.preserve)
  -- u' second
  have iu : T.map (u*D) ≤ T.map u ⊓ im e' := by
    rw [← Cut.map_map]
    exact le_inf (Cut.map_mono u (into.trans inf_le_left))
      ((Cut.map_mono _ (into.trans inf_le_right)).trans
        (h'.loc.im.preserved hu disjoint_compl_left))
  have e2 : out (u*D) T ≤ κ*mass T + out (u'*(u*D)) T :=
    (out.cancel u' iu).trans (add_le_add
      ((h'.kernel _ (h'.away.map hu)).trans
        (mul_le_mul_of_nonneg_left (out.le _ _) hκ)) le_rfl)
  let r := d-v
  let r' := d'-v'
  have de : D = r*r'-r'*r := by
    unfold D cm r r'
    rw [sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, hc₁.eq, hc₂.eq, hc₃.eq]
    abel
  have expand : u' * (u * D) =
      u' * ((u*r) * r') - u * ((u'*r') * r) - (cm u' u) * (r'*r) := by
    rw [de, mul_sub, mul_sub]
    simp only [cm, sub_mul, mul_assoc]
    abel
  have e3 := calc
    out (u' * (u * D)) T ≤
        (out ((u*r)*r') T + out ((u'*r')*r) T) + out ((cm u' u)*(r'*r)) T := by
          rw [expand]
          exact (out.sub_le ..).trans (add_le_add
            ((out.sub_le ..).trans (add_le_add (out.mul_le ..) (out.mul_le ..))) le_rfl)
    _ ≤ (2*κ*mass T + 2*κ*mass T) + out (cm u' u) T := by
          rw [out.mul (u*r), out.mul (u'*r'), out.mul (cm u' u)]
          exact add_le_add
            (add_le_add
              ((out.mono _ h'.residual).trans h.error)
              ((out.mono _ h.residual).trans h'.error))
            (out.mono _ (Cut.map_mul_le h'.residual h.residual))
  linarith only [e1, e2, e3]

end Correct
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
