module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra

/-!
# Quotient rectangles: crosses

For `U ≤ X.full` and `V ≤ Y.full`, `X.cross Y U V` is the join of
the two cylinders. In the regular right-exact case this operation
tensors quotient cuts (kernel rule for epis); dually to direct
images of ordinary rectangles, we prove preimage rules for crosses
under additional exactness.

We also give finite meet laws in one factor when tensoring by the quotient
in the other is flat.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr Cut

variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {X Y : C.Ob} {U V U' V' : C.Cut} {f g : C.Arr}

namespace Ob

@[wt] theorem cross_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V ≤ (X*Y).full :=
  sup_le (mul_le_full hu le_rfl) (mul_le_full le_rfl hv)

theorem cross_mono (X Y : C.Ob) (hu : U ≤ U') (hv : V ≤ V') :
    X.cross Y U V ≤ X.cross Y U' V' :=
  sup_le_sup (mul_le_mul_left hu _) (mul_le_mul_right hv _)

@[simp] theorem cross_bot_left (X Y : C.Ob) (V : C.Cut) :
    X.cross Y ⊥ V = X.full * V := by simp [cross]

@[simp] theorem cross_bot_right (X Y : C.Ob) (U : C.Cut) :
    X.cross Y U ⊥ = U * Y.full := by simp [cross]

theorem cross_full_left (X : C.Ob) (hv : V ≤ Y.full) :
    X.cross Y X.full V = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_left (mul_le_mul_right hv _)]

theorem cross_full_right (hu : U ≤ X.full) (Y : C.Ob) :
    X.cross Y U Y.full = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_right (mul_le_mul_left hu _)]

theorem cross_unit_left (Y : C.Ob) (V : C.Cut) :
    (1 : C.Ob).cross Y ⊥ V = V := by rw [cross_bot_left, full_one, one_mul]

theorem cross_unit_right (X : C.Ob) (U : C.Cut) :
    X.cross 1 U ⊥ = U := by rw [cross_bot_right, full_one, mul_one]

theorem cross_assoc (X Y Z : C.Ob) (U V W : C.Cut) :
    (X*Y).cross Z (X.cross Y U V) W =
      X.cross (Y*Z) U (Y.cross Z V W) := by
  simp only [cross,full_mul,sup_mul_cut,mul_sup_cut,sup_assoc,mul_assoc]

theorem cross_sup_sup (X Y : C.Ob) (U U' V V' : C.Cut) :
    X.cross Y (U ⊔ U') (V ⊔ V') =
      X.cross Y U V ⊔ X.cross Y U' V' := by
  simp only [cross,sup_mul_cut,mul_sup_cut]
  exact sup_sup_sup_comm ..

theorem cross_sup_left (X Y : C.Ob) (U U' V : C.Cut) :
    X.cross Y (U ⊔ U') V = X.cross Y U V ⊔ X.cross Y U' V := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_sup_right (X Y : C.Ob) (U V V' : C.Cut) :
    X.cross Y U (V ⊔ V') = X.cross Y U V ⊔ X.cross Y U V' := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_finset_sup_sup {ι : Type*}
    (X Y : C.Ob) (s : Finset ι) (U V : ι → C.Cut) :
    X.cross Y (s.sup U) (s.sup V) =
      s.sup (fun i => X.cross Y (U i) (V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, cross_sup_sup, ih]

theorem mul_le_cross (X : C.Ob) (U : C.Cut) (hv : V ≤ Y.full) :
    U*V ≤ X.cross Y U V :=
  (mul_le_mul_right hv _).trans le_sup_left

theorem map_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (X.cross Y U V) = Y.cross X V U := by
  rw [cross, map_sup, map_swap_mul hu le_rfl, map_swap_mul le_rfl hv, sup_comm, cross]

theorem comap_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).comap (Y.cross X V U) = X.cross Y U V := by
  rw [comap_swap, map_swap_cross hv hu]

theorem Apart.cross_comm (p : X.Apart Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V = Y.cross X V U := by
  rw [← map_swap_cross hu hv, p.swap, map_id, inf_of_le_left (cross_le_full hu hv)]

end Ob

namespace Arr

theorem map_mul_cross (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.map U * g.im ⊔ f.im * g.map V := by
  rw [cross, map_sup, map_mul_cut hu le_rfl, map_mul_cut le_rfl hv,
      map_full rfl, map_full rfl]

theorem map_mul_cross_le (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) ≤
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [map_mul_cross hu hv]
  exact sup_le_sup (mul_le_mul_right (by wt) _) (mul_le_mul_left (by wt) _)

theorem Epi.map_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [Arr.map_mul_cross hu hv, ef.im, eg.im]
  rfl

theorem cross_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.src.cross g.src (f.comap U) (g.comap V) ≤
      (f*g).comap (f.tgt.cross g.tgt U V) := by
  rwₒ [← map_le_iff_le_comap]
  refine (map_mul_cross_le (by wt) (by wt)).trans ?_
  rw [map_comap,map_comap]
  exact cross_mono _ _ inf_le_right inf_le_right

theorem cross_le_ker_mul (f g : C.Arr) :
    f.src.cross g.src f.ker g.ker ≤ (f*g).ker :=
  sup_le (ker_mul_le ..) (mul_ker_le ..)

namespace Epi

variable [C.Reg] [C.RightExact]

theorem ker_mul (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  rwₒ [mul_eq_comp', ker_comp, eg.ker_id_mul,
       ef.comap_mul_id_mul, comap_full rfl]
  rfl

theorem comap_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) =
      f.src.cross g.src (f.comap U) (g.comap V) := by
  have h := ef.map_mul_cross eg (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  rw [← h, comap_map_of_le _ (by wt)]
  rw [ef.ker_mul eg]
  exact cross_mono _ _ (ker_le_comap ..) (ker_le_comap ..)

theorem comap_mul_id_cross (ef : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) =
      f.src.cross Y (f.comap U) V := by
  have h := ef.comap_mul_cross Y.epi_id hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hv] at h

theorem comap_id_mul_cross (eg : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) =
      X.cross g.src U (g.comap V) := by
  have h := X.epi_id.comap_mul_cross eg hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hu] at h

end Epi

theorem Epi.comap_mul_mul (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U*V) =
      (f*g).ker ⊔ f.comap U * g.comap V := by
  have h := map_mul_cut (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  rwₒ [← h, comap_map, inf_of_le_left]

theorem ker_mul [C.Reg] [C.Biexact] (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  obtain ⟨p,i,m,e,h,rfl⟩ := f.exists_epi_mono_fact
  obtain ⟨q,j,n,d,k,rfl⟩ := g.exists_epi_mono_fact
  rwₒ [comp_mul_comp, (h.mul k).ker_comp, h.ker_comp, k.ker_comp,
       src_comp, src_comp, e.ker_mul d]

/-! ### Pulling back from a flat quotient -/

section
variable [C.Reg] [C.RightExact]

/-- If `g : Y → Y'` is epi, crossing with its kernel is preimage of
an ordinary cylinder. -/
theorem Epi.comap_id_mul_cyl (e : g.Epi) (hu : U ≤ X.full) :
    (X.id * g).comap (U * g.tgt.full) =
      X.cross g.src U g.ker := by
  rw [← cross_bot_right, e.comap_id_mul_cross hu bot_le, comap_bot]

theorem Epi.comap_mul_id_cyl (e : f.Epi) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.full * V) =
      f.src.cross Y f.ker V := by
  rw [← cross_bot_left, e.comap_mul_id_cross bot_le hv, comap_bot]

theorem comap_mul_id_cross_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ f.tgt.full) :
    (f * g.src.id).comap (f.tgt.cross g.src U g.ker) =
      f.src.cross g.src (f.comap U) g.ker := by
  rwₒ [← eg.comap_id_mul_cyl, ← comap_comp, ← cylinder_comm,
       comap_comp, h.comap_mul_id, eg.comap_id_mul_cyl]

theorem comap_id_mul_cross_ker (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ g.tgt.full) :
    (f.src.id * g).comap (f.src.cross g.tgt f.ker V) =
      f.src.cross g.src f.ker (g.comap V) := by
  rwₒ [← ef.comap_mul_id_cyl, ← comap_comp, cylinder_comm,
       comap_comp, h.comap_id_mul, ef.comap_mul_id_cyl]

theorem cross_inf_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    X.cross g.src (U ⊓ U') g.ker =
      X.cross g.src U g.ker ⊓ X.cross g.src U' g.ker := by
  rwₒ [← eg.comap_id_mul_cyl, h.inf_mul_full hu hu', comap_inf,
       eg.comap_id_mul_cyl, eg.comap_id_mul_cyl]

theorem cross_ker_inf (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    f.src.cross Y f.ker (V ⊓ V') =
      f.src.cross Y f.ker V ⊓ f.src.cross Y f.ker V' := by
  rwₒ [← ef.comap_mul_id_cyl, h.full_mul_inf hv hv', comap_inf,
       ef.comap_mul_id_cyl, ef.comap_mul_id_cyl]

end
end Arr

section
variable [C.Ab] [C.RightExact]

theorem Ob.Flat.cross_inf_left (h : (Y.quot V).Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  simpa only [src_proj, ker_proj hv] using cross_inf_ker (epi_proj Y V) h hu hu'

theorem Ob.Flat.cross_inf_right (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  simpa only [src_proj, ker_proj hu] using cross_ker_inf (epi_proj X U) h hv hv'

theorem Ob.Flat.comap_mul_id_cross (h : (Y.quot V).Flat)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  simpa only [src_proj, ker_proj hv] using comap_mul_id_cross_ker (epi_proj Y V) h hu

theorem Ob.Flat.comap_id_mul_cross (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  simpa only [src_proj, ker_proj hu] using comap_id_mul_cross_ker (epi_proj X U) h hv

theorem Ob.Flat.cross_finset_inf'_left (h : (Y.quot V).Flat)
    {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => h.cross_inf_left a b hv) hs hu

theorem Ob.Flat.cross_finset_inf'_right (h : (X.quot U).Flat)
    {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => h.cross_inf_right hu) hs hv

end

section

private theorem modularRect {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c d e : L} (he : e ≤ a) (hd : d ≤ b)
    (h : (a ⊔ b) ⊓ c = e ⊔ d) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ e := by
  have h' : (b ⊔ c) ⊓ (a ⊔ b) = b ⊔ e := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm, h,
        sup_comm e, ← sup_assoc, sup_of_le_left hd]
  rw [inf_sup_assoc_of_le _ he, ← h', inf_comm _ (a ⊔ b),
      ← inf_assoc, inf_of_le_left (show a ≤ a ⊔ b from le_sup_left)]

variable [C.PureRects]

namespace Cut
variable {P Q : C.Cut}

theorem inf_sup_rect_left
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*Q ⊓ (U'*Q ⊔ P*V) = (U ⊓ U') * Q ⊔ U*V := by
  rw [inf_mul_cut (hu.trans hp) (hu'.trans hp) hq]
  apply modularRect (mul_le_mul_right hv _) (mul_le_mul_right hv _)
  rw [← sup_mul_cut, mul_inf_mul_cut ((sup_le hu hu').trans hp) hp hq (hv.trans hq),
      inf_of_le_left (sup_le hu hu'), inf_of_le_right hv, sup_mul_cut]

theorem inf_sup_rect_right
    (hu : U ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    P*V ⊓ (P*V' ⊔ U*Q) = P * (V ⊓ V') ⊔ U*V := by
  rw [mul_inf_cut hp (hv.trans hq) (hv'.trans hq)]
  apply modularRect (mul_le_mul_left hu _) (mul_le_mul_left hu _)
  rw [← mul_sup_cut, mul_inf_mul_cut hp (hu.trans hp) ((sup_le hv hv').trans hq) hq,
      inf_of_le_right hu, inf_of_le_left (sup_le hv hv'), mul_sup_cut]

theorem inf_sup_rect
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*V ⊓ (U'*Q ⊔ P*V') = (U ⊓ U')*V ⊔ U*(V ⊓ V') := by
  conv => lhs; lhs; rw [← inf_of_le_left (mul_le_mul_right hv U)]
  rw [inf_assoc, inf_sup_rect_left hu hu' hv' hp hq,
      sup_comm _ (U*V'), inf_sup_rect_right inf_le_left hv hv' (hu.trans hp) hq, sup_comm]

theorem mul_inf_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U*V ⊓ X.cross Y U' V' = (U ⊓ U')*V ⊔ U*(V ⊓ V') :=
  inf_sup_rect hu hu' hv hv' le_rfl le_rfl

end Cut

namespace Ob

theorem cross_inf_left (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  symm
  unfold cross
  rw [sup_comm (U * Y.full), sup_inf_assoc_of_le _ le_sup_right,
      inf_sup_rect_left hu hu' hv le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc,
      sup_of_le_left (mul_le_mul_left hu V), sup_comm]

theorem cross_inf_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  symm
  unfold cross
  rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm _ (X.full * V'),
      inf_sup_rect_right hu hv hv' le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc, sup_of_le_left (mul_le_mul_right hv U)]

theorem cross_finset_inf'_left {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => cross_inf_left a b hv) hs hu

theorem cross_finset_inf'_right {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => cross_inf_right hu) hs hv

end Ob

namespace Arr

theorem comap_mul_id_cross (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  have e : (f * Y.id).map ((f * Y.id).comap (f.tgt.cross Y U V)) =
      (f * Y.id).map (f.src.cross Y (f.comap U) V) := by
    rw [map_comap, im_mul, im_id, mul_inf_cross (by wt) hu le_rfl hv]
    have h := map_mul_cross (comap_le_full f U) (g := Y.id) hv
    rw [src_id, map_id, im_id, map_comap, inf_of_le_left hv] at h
    rw [h, inf_of_le_right hv]
  have e := congrArg (f * Y.id).comap e
  rw [comap_map_of_le (ker_le_comap ..) (by wt), comap_map_of_le _ (by wt)] at e
  · exact e
  rw [ker_mul_id]
  exact (mul_le_mul_left (ker_le_comap ..) _).trans le_sup_left

theorem comap_id_mul_cross (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  have h := swap_map_comap_mul g X.id (g.tgt.cross X V U)
  rw [src_id, tgt_id, map_swap_cross hv hu, comap_mul_id_cross hv hu,
      map_swap_cross (by wt) hu] at h
  exact h.symm

theorem comap_mul_cross (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) = f.src.cross g.src (f.comap U) (g.comap V) := by
  rwₒ [mul_eq_comp, comap_comp, comap_mul_id_cross, comap_id_mul_cross]

theorem ker_mul_pure (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  rw [ker, ker, ker, ← comap_mul_cross bot_le bot_le, cross_bot_left, mul_bot_cut]

/-- Relative direct image law for crosses. -/
theorem map_mul_cross_eq (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      (f*g).im ⊓ f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rwₒ [map_mul_cross, im_mul, mul_inf_cross,
       inf_of_le_right (map_le_im ..), inf_of_le_right (map_le_im ..)]

end Arr
end
end OAI.NumberTheory.BSD.RADCOM.Sheet
