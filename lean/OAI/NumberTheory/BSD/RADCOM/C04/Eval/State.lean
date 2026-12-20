module
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Subdivision
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.SES
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
public import OAI.NumberTheory.BSD.RADCOM.Cat.FactorIso
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# The cone of states; short exact sequence calculus
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
open Sheet Arr Ob

section
variable {C : Sheet}

/-- Existence of a short exact sequence. -/
def SES (A X B : C.Ob) : Prop :=
  ∃ i p : C.Arr, (i :ₒ A ⟶ X) ∧ (p :ₒ X ⟶ B) ∧ ShortExact i p

namespace SES

variable {A B X D E : C.Ob} {i p : C.Arr}

theorem mk (hi : i :ₒ A ⟶ X) (hp : p :ₒ X ⟶ B) (mi : i.Mono) (ep : p.Epi)
    (eq : i.im = p.ker) : SES A X B :=
  ⟨i,p,hi,hp,⟨⟨by wt, eq⟩,mi,ep⟩⟩

theorem of_short (h : ShortExact i p) : SES i.src p.src p.tgt :=
  ⟨i,p,⟨rfl, h.mid⟩,⟨rfl, rfl⟩,h⟩

theorem refl (X : C.Ob) : SES X X 0 :=
  mk (i := X.id) (p := X.zero 0) (by wt) (by wt) (by wt)
    (by simp [Arr.Epi]) (by simp)

variable [C.Ab]

theorem sub_quot (X : C.Ob) (U : C.Cut) : SES (X.sub U) X (X.quot U) :=
  ⟨_,_,incl_on ..,proj_on ..,X.shortExact U⟩

private theorem half_diamond (hi : i :ₒ A ⟶ X) (hp : p :ₒ X ⟶ B)
    (mi : i.Mono) (ep : p.Epi) :
    ∃ S, SES (X.sub (i.im ⊓ p.ker)) A S ∧ SES S B (X.quot (i.im ⊔ p.ker)) := by
  let j := X.incl (i.im ⊓ p.ker)
  let q := X.proj (i.im ⊔ p.ker)
  let k := B.incl (p ⊚ i).im
  have ij : j.im = i.im ⊓ p.ker := im_incl (inf_le_left.trans (by wt))
  have kq : q.ker = i.im ⊔ p.ker := ker_proj (sup_le (by wt) (by wt))
  have ik : k.im = (p ⊚ i).im := im_incl (by wt)
  have le1 : j.im ≤ i.im := ij.le.trans inf_le_left
  have le2 : p.ker ≤ q.ker := le_sup_right.trans kq.ge
  refine ⟨B.sub (p ⊚ i).im, mk (i := j.into i) (p := (p ⊚ i).into k)
    (by wt) (by wt) (mono_into (by wt) mi (by wt) le1)
    (epi_into (by wt) (by wt) ik.symm) ?_,
    mk (i := k) (p := q.outOf p) (by wt) (by wt) (by wt)
    (epi_outOf (by wt) ep (by wt) le2) ?_⟩
  · rwₒ [im_into mi _ le1, ker_into _ _ ik.ge, ij, ker_comp, comap_inf, comap_im,
      inf_of_le_right]
  · rwₒ [ker_outOf ep _ le2, kq, map_sup, map_ker, sup_bot_eq, ik, im_comp]

/-- Refinement of two short exact sequences on the same middle term,
by the intersection, both images, and the quotient by the sum. -/
theorem diamond (h : SES A X B) (h' : SES D X E) :
    ∃ R S T U, SES R A S ∧ SES T B U ∧ SES R D T ∧ SES S E U := by
  obtain ⟨i,p,hi,hp,h⟩ := h
  obtain ⟨j,q,hj,hq,h'⟩ := h'
  have s := half_diamond hi hq h.mono h'.epi
  have t := half_diamond hj hp h'.mono h.epi
  rw [inf_comm, sup_comm, ← h.eq, h'.eq] at t
  obtain ⟨S,s₁,s₂⟩ := s
  obtain ⟨T,t₁,t₂⟩ := t
  exact ⟨_,S,T,_,s₁,t₂,t₁,s₂⟩

theorem assoc (h : SES A B D) (h' : SES B X E) :
    ∃ Z, SES A X Z ∧ SES D Z E := by
  obtain ⟨i,p,hi,hp,h⟩ := h
  obtain ⟨j,q,hj,hq,h'⟩ := h'
  let r := X.proj (j ⊚ i).im
  have kr : r.ker = (j ⊚ i).im := ker_proj (by wt)
  have krj : (r ⊚ j).ker = p.ker := by
    rwₒ [ker_comp, kr, im_comp, comap_map_of_le (by rw [h'.mono.ker]; exact bot_le), h.eq]
  have le : r.ker ≤ q.ker := kr.le.trans ((im_comp_le_im ..).trans h'.eq.le)
  refine ⟨X.quot (j ⊚ i).im, mk (p := r) (i := j ⊚ i)
    (by wt) (by wt) (h'.mono.comp h.mono (by wt)) (by wt) kr.symm,
    mk (i := (r ⊚ j).outOf p) (p := q.outOf r) (by wt) (by wt)
      (mono_outOf h.epi (by wt) krj) (epi_outOf h'.epi (by wt) (by wt) le) ?_⟩
  rwₒ [im_outOf h.epi _ krj.ge, ker_outOf _ _ le, im_comp, h'.eq]

end SES
end

variable {W : Coh} (v : W.Place)


/-- Nonnegative additive functional, zero off local objects. -/
structure Semilength (L : W.C.Ob → ℝ) : Prop where
  nonneg (X) : 0 ≤ L X
  off ⦃X⦄ : ¬ v.Local X → L X = 0
  add ⦃A X B⦄ : SES A X B → v.Local X → L A + L B = L X

/-- Respects bundles. -/
structure Ray (L : W.C.Ob → ℝ) : Prop extends Semilength v L where
  bundle ⦃A X⦄ : W.Bundle A → v.Local X → L (A * X) = W.r A * L X

/-- Normalized. -/
structure IsState (L : W.C.Ob → ℝ) : Prop extends Ray v L where
  norm : L (v.tape 1) = 1

def states : Set (W.C.Ob → ℝ) := {L | IsState v L}

/-- Power object. -/
def tail (s : ℝ) (X : W.C.Ob) := X.sub (v.power s X)

variable {v} [W.Strict] {L : W.C.Ob → ℝ}
  {A B X Y Z : W.C.Ob} {f g : W.C.Arr} {s : ℝ}

namespace SES

theorem left (h : SES A X B) (hx : v.Local X) : v.Local A := by
  obtain ⟨_,_,hi,_,hs⟩ := h
  exact hx.of_mono hi hs.mono

theorem right (h : SES A X B) (hx : v.Local X) : v.Local B := by
  obtain ⟨_,_,_,hp,hs⟩ := h
  exact hx.of_epi hp hs.epi

theorem killed_left (h : SES A X B) (hx : v.Killed s X) : v.Killed s A := by
  obtain ⟨_,_,hi,_,hs⟩ := h
  exact hx.of_mono hi hs.mono

theorem killed_right (h : SES A X B) (hx : v.Killed s X) : v.Killed s B := by
  obtain ⟨_,_,_,hp,hs⟩ := h
  exact hx.of_epi hp hs.epi

theorem mul_left (h : SES A X B) (hz : W.Bundle Z) : SES (Z*A) (Z*X) (Z*B) := by
  obtain ⟨i,p,hi,hp,hs⟩ := h
  exact ⟨_,_,by wt,by wt,hz.flat.shortExact_id_mul hs⟩

theorem mul_right (h : SES A X B) (hz : W.Bundle Z) : SES (A*Z) (X*Z) (B*Z) := by
  obtain ⟨i,p,hi,hp,hs⟩ := h
  exact ⟨_,_,by wt,by wt,hz.flat.shortExact_mul_id hs⟩

theorem reduction (v : W.Place) (s : ℝ) (X) :
    SES (tail v s X) X (v.red s X) :=
  mk (incl_on X (v.power s X)) (v.reduce_on s X) (by wt) (by wt)
    ((im_incl (by wt)).trans (v.ker_reduce s X).symm)

end SES

theorem local_tail (hx : v.Local X) (s) : v.Local (tail v s X) := hx.sub _

theorem local_tape (v : W.Place) (hs : 0 ≤ s) : v.Local (v.tape s) :=
  (v.killed_tape hs).isLocal

theorem local_red (v : W.Place) (hs : 0 ≤ s) (X) : v.Local (v.red s X) :=
  (v.killed_red hs X).isLocal

namespace Semilength
variable (h : Semilength v L)
include h

theorem additiveOn : AdditiveOn v.Local L where
  zero := v.local_zero
  plus _ _ := Local.plus
  sub _ m l := l.of_mono ⟨rfl, rfl⟩ m
  quot _ e l := l.of_epi ⟨rfl, rfl⟩ e
  add _ _ he := h.add (SES.of_short he)

theorem zero : L 0 = 0 := h.additiveOn.d_zero

def loc : W.C.LocLen :=
  LocLen.ofSES v.Local L h.additiveOn (fun X _ => h.nonneg X)

theorem loc_local_iff : h.loc.Local X.full ↔ v.Local X :=
  LocLen.ofSES_local_full ..

theorem loc_local (hx : v.Local X) : h.loc.Local X.full :=
  h.loc_local_iff.mpr hx

theorem obj (hx : v.Local X) : h.loc.obj X = L X :=
  LocLen.ofSES_obj _ _ hx

theorem iso (hf : f :ₒ X ⟶ Y) (hi : f.Iso) (hx : v.Local X) : L X = L Y := by
  obtain ⟨rfl,rfl⟩ := hf
  exact h.additiveOn.d_iso f hi (hx.of_epi ⟨rfl, rfl⟩ hi.epi)

theorem comm (hl : v.Local (X * Y)) : L (X * Y) = L (Y * X) :=
  h.iso (swap_on ..) (iso_swap ..) hl

theorem le_of_epi (hf : f :ₒ X ⟶ Y) (he : f.Epi) (hx : v.Local X) :
    L Y ≤ L X := by
  obtain ⟨rfl,rfl⟩ := hf
  rw [← h.obj hx, ← h.obj (hx.of_epi ⟨rfl,rfl⟩ he)]
  exact h.loc.obj_le_of_epi he (h.loc_local hx)

theorem add_exact (hg : g :ₒ X ⟶ Y) (he : Exact f g)
    (ep : g.Epi) (hx : v.Local X) :
    h.loc.arr f + L Y = L X := by
  obtain ⟨rfl,rfl⟩ := hg
  have hy := hx.of_epi ⟨rfl,rfl⟩ ep
  rw [← h.obj hy, ← h.obj hx, ← h.loc.arr_of_epi ep]
  exact h.loc.exact he (h.loc_local hx)

theorem tensor_subadd (ses : SES A X B) (hx : v.Local X) (Y) :
    L (X * Y) ≤ L (A * Y) + L (B * Y) := by
  have ha := (ses.left hx).mul_right Y
  obtain ⟨i,p,hi,hp,hs⟩ := ses
  have hh : h.loc.arr (i*Y.id) + L (B*Y) = L (X*Y) :=
    h.add_exact (by wt) (hs.toExact.mul_id_of_epi hs.epi Y)
      (hs.epi.mul (epi_id Y)) (hx.mul_right Y)
  have eq : (i*Y.id).src = A*Y := by wt
  rw [← hh, ← h.obj ha, ← eq]
  exact add_le_add_left (h.loc.arr_le_src (eq.symm ▸ h.loc_local ha)) _

end Semilength

namespace Ray
variable (h : Ray v L)
include h

theorem right (ha : W.Bundle A) (hx : v.Local X) :
    L (X * A) = W.r A * L X :=
  (h.comm (hx.mul_right A)).trans (h.bundle ha hx)

theorem middle (ha : W.Bundle A) (hx : v.Local X) (Y) :
    L (X * A * Y) = W.r A * L (X * Y) := by
  rw [h.iso ((swap_on X A).mul (show Y.id :ₒ Y ⟶ Y by wt)) ((iso_swap ..).mul (iso_id Y))
    (by wt), mul_assoc, h.bundle ha (hx.mul_right Y)]

omit [W.Strict] in
theorem shift (hx : v.Local X) (t) : L (v.shift t X) = L X := by
  rw [Place.shift, h.bundle (v.bundle_line _) hx, v.r_line, one_mul]

theorem tape_add {t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    L (v.tape (s + t)) = L (v.tape s) + L (v.tape t) := by
  have le : s ≤ s + t := by linarith
  have hsess : SES (v.shift (s-(s+t)) (v.red s 1)) (v.red (s+t) 1)
      (v.red (s+t-s) 1) :=
    ⟨_,_,v.up_on _ _ _, v.down_on (by linarith) (by linarith) _,
      v.shortExact_up_down hs le W.bundle_one⟩
  rw [show s+t-s=t by ring, red_one, red_one, red_one] at hsess
  rw [← h.add hsess (local_tape v (hs.trans le)),
      h.shift (local_tape v hs)]

end Ray

namespace IsState

private theorem standard {F : ℝ → ℝ} (nn : ∀ x, 0 ≤ F x) (one : F 1 = 1)
    (add : ∀ ⦃x y⦄, 0 ≤ x → 0 ≤ y → F (x+y) = F x + F y) (hs : 0 ≤ s) :
    F s = s := by
  have mono {x y} (hx : 0 ≤ x) (le : x ≤ y) : F x ≤ F y := by
    rw [show y = x + (y - x) by ring]
    rw [add hx (sub_nonneg.mpr le)]
    exact le_add_of_nonneg_right (nn _)
  have zero : F 0 = 0 := by
    simpa using add le_rfl le_rfl
  have mul (n : ℕ) {x} (hx : 0 ≤ x) : F (n*x) = n * F x := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add (by positivity) hx, ih, add_mul, one_mul]
  have nat (m : ℕ) : F m = m := by simpa [one] using mul m zero_le_one
  by_contra ne
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / |F s - s|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne)), ← abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity),
      ← abs_mul] at hn
  apply hn.not_ge
  let m := ⌊(n:ℝ)*s⌋₊
  have h1 : (m:ℝ) ≤ n*s := Nat.floor_le (by positivity)
  have h2 : (n:ℝ)*s ≤ (↑(m+1:ℕ):ℝ) := by
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have l1 := mono (by positivity) h1
  have l2 := mono (by positivity) h2
  rw [nat, mul n hs] at l1 l2
  push_cast at h2 l2
  rw [abs_le]
  constructor <;> linarith

variable (h : IsState v L)
include h

theorem tape (hs : 0 ≤ s) : L (v.tape s) = s :=
  standard (F := fun x => L (v.tape x)) (fun _ => h.nonneg _) h.norm
    (fun _ _ => h.tape_add) hs

theorem red (hs : 0 ≤ s) (ha : W.Bundle A) :
    L (v.red s A) = W.r A * s := by
  rw [Place.red, h.right ha (local_tape v hs), h.tape hs]

theorem red_bound (hs : 0 ≤ s) (ha : W.Bundle A)
    (hf : f :ₒ A ⟶ X) (he : f.Epi) :
    L (v.red s X) ≤ W.r A * s := by
  rw [← h.red hs ha]
  exact h.le_of_epi (v.redArr_on s hf) (v.epi_redArr s he) (local_red v hs _)

end IsState

theorem states_bounded (v : W.Place) (X : W.C.Ob) :
    ∃ M, ∀ ⦃L⦄, IsState v L → L X ≤ M := by
  by_cases hx : v.Local X
  · obtain ⟨s,hx⟩ := hx
    obtain ⟨p,t,b,e⟩ := W.exists_cover X
    refine ⟨W.r p.src * s, fun _ h => ?_⟩
    rw [← hx.red_eq]
    exact h.red_bound hx.nonneg b ⟨rfl,t⟩ e
  · exact ⟨0, fun _ h => (h.off hx).le⟩

omit [W.Strict] in
open Classical in
def trim (v : W.Place) (L : W.C.Ob → ℝ) (X : W.C.Ob) : ℝ :=
  if v.Local X then L X else 0

omit [W.Strict] in
theorem trim_eq (hx : v.Local X) : trim v L X = L X := by
  simp [trim, hx]

omit [W.Strict] in
theorem trim_off (hx : ¬ v.Local X) : trim v L X = 0 := by
  simp [trim, hx]

def ordinary (v : W.Place) : W.C.Ob → ℝ :=
  trim v (fun X => W.d X / v.weight)

omit [W.Strict] in
theorem ordinary_eq (hx : v.Local X) : ordinary v X = W.d X / v.weight :=
  trim_eq hx

theorem ordinary_state (v : W.Place) : IsState v (ordinary v) where
  nonneg X := by
    by_cases hx : v.Local X
    · rw [ordinary_eq hx]
      exact div_nonneg hx.tor.d_nonneg v.pos.le
    · exact (trim_off hx).ge
  off := fun _ => trim_off
  add := by
    intro A X B he hx
    rw [ordinary_eq hx, ordinary_eq (he.left hx), ordinary_eq (he.right hx)]
    obtain ⟨i,p,hi,hp,he⟩ := he
    rw [← hi.tgt, W.d_shortExact he, hi.src, hp.tgt, add_div]
  bundle := by
    intro A X ha hx
    rw [ordinary_eq hx, ordinary_eq (hx.mul_left A), W.d_mul ha, hx.tor]
    ring
  norm := by
    rw [ordinary_eq (local_tape v zero_le_one), v.d_tape zero_le_one, mul_one,
      div_self v.pos.ne']

end OAI.NumberTheory.BSD.RADCOM.Coh.Place.Evaluation
