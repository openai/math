module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.RayPencil

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep.OneRay
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom}
  {A G H : HMat ℕ} {p q : Wall J} {ℓ : C.LocLen} {v : QRow ℕ}
  {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} {x y : T.A}
  {a c t : ℝ}

namespace Pencil

variable (K : Pencil W D G G)

/-- Image of the nth power. -/
def flag : ℕ → HMat ℕ → C.Cut
  | 0, A => (W.X A).full
  | n+1, A => (K.x (A-G)).map (flag n (A-G))

theorem flag_step (A : HMat ℕ) (n : ℕ) :
    K.flag (n+1) (A+G) = (K.x A).map (K.flag n A) := by
  rw [flag, add_sub_cancel_right]

/-- A set of widths stable downwards and constant length forward. -/
structure Flat (W : WallRep C J) (D : WallDom) (ℓ : C.LocLen)
    (G : HMat ℕ) (S : HMat ℕ → Prop) : Prop where
  valid {A : HMat ℕ} : S A → D.Valid A
  back {A : HMat ℕ} : S A → S (A-G)
  len {A : HMat ℕ} : S A → ℓ.obj (W.X (A + G)) = ℓ.obj (W.X A)

variable {S : HMat ℕ → Prop} (fl : Flat W D ℓ G S)
include fl

theorem flag_le_step (hA : S A) : ∀ n, K.flag n (A+G) ≤ (W.X (A+G)).full
  | 0 => by rw [flag]
  | n+1 => by
    have := K.xon (fl.valid hA)
    rw [K.flag_step]
    wt

theorem flag_le (hA : S A) (n : ℕ) : K.flag n A ≤ (W.X A).full := by
  simpa using K.flag_le_step fl (fl.back hA) n

theorem flag_y (hA : S A) (n : ℕ) :
    (K.y A).map (K.flag n A) ≤ K.flag n (A+G) := by
  induction n generalizing A with
  | zero =>
    have := K.yon (fl.valid hA)
    rw [flag, flag]
    wt
  | succ n ih =>
    have e := K.comm (fl.valid (fl.back hA))
    have d := ih (fl.back hA)
    rw [sub_add_cancel] at e d
    rw [K.flag_step, flag, ← map_comp, e, map_comp]
    exact map_mono _ d

omit fl in
theorem covers_flat [ℓ.Strict] (K : Pencil W D G H)
    (loc : W.IsLocal D ℓ) (cv : K.Cover) (hA : D.Valid A)
    (e : ℓ.obj (W.X (A+G+H)) = ℓ.obj (W.X A)) :
    K.Covers A := by
  by_cases nz : (W.X A).full ≠ ⊥
  · exact cv hA nz
  · have := K.top hA
    have := K.bot hA
    refine le_antisymm (sup_le (by wt) (by wt)) ?_
    rw [ℓ.eq_bot (loc (K.right (K.left hA))) (by
      change ℓ.obj _ ≤ 0
      rw [e, LocLen.obj, not_ne_iff.mp nz, ℓ.zero])]
    exact bot_le

variable [ℓ.Strict] (loc : W.IsLocal D ℓ) (cv : K.Cover)
include loc cv

theorem join_flat (hA : S A) :
    (K.y A).im ⊔ (K.x A).im = (W.X (A+G)).full := by
  have b := fl.back hA
  simpa [Covers] using K.covers_flat loc cv (fl.valid b)
    (by simpa [fl.len hA] using fl.len b)

theorem flag_join (hA : S A) (n : ℕ) :
    (K.y A).im ⊔ K.flag n (A+G) = (W.X (A+G)).full := by
  induction n generalizing A with
  | zero =>
    have := K.yon (fl.valid hA)
    rw [flag, sup_eq_right.mpr (by wt)]
  | succ n ih =>
    have h := fl.valid hA
    have b := fl.back hA
    have d := ih b
    have e := K.comm (fl.valid b)
    have := K.yon (fl.valid b)
    rw [sub_add_cancel] at d e this
    have := K.xon h
    have := K.flag_le fl hA n
    symm
    rwₒ [← K.join_flat fl loc cv hA, K.flag_step, ← map_full (K.xon h).1,
      ← d, map_sup, ← im_comp, ← e, im_comp, ← sup_assoc,
      sup_eq_left.mpr (map_le_im ..)]

/-- Each successive subquotient of the target flag costs at least
the joint kernel at the source. -/
theorem decrement (hA : S A) (n : ℕ) :
    ℓ (K.col A).ker + ℓ (K.flag (n+1) (A+G)) ≤ ℓ (K.flag n (A+G)) := by
  have h := fl.valid hA
  have := K.xon h
  have := K.yon h
  rwₒ [K.flag_step, col, ker_pair]
  let U := K.flag n A
  let V := K.flag n (A+G)
  let Z := (K.y A).comap V
  have u : U ≤ (W.X A).full := K.flag_le fl hA n
  have v : V ≤ (W.X (A+G)).full := K.flag_le_step fl hA n
  have z : Z ≤ (W.X A).full := by unfold Z; wt
  have l := loc h
  have r := loc (K.left h)
  have eq : ℓ Z = ℓ V := by
    -- Compare codimensions.
    have yi : ℓ.Local (K.y A).im := r.of_le (by wt)
    have e := ℓ.gap_map (K.y A) l (by wt) V
    rwₒ [map_full, ℓ.gap_eq_sup yi (r.of_le v), ℓ.gap_of_ge z,
      K.flag_join fl loc cv hA n] at e
    have len := fl.len hA
    unfold LocLen.obj at len
    rw [len] at e
    linarith only [e]
  let U₀ := (K.x A).ker ⊓ (K.y A).ker
  have i : U₀ ≤ Z := inf_le_right.trans (ker_le_comap ..)
  have j : U ≤ Z := (map_le_iff_le_comap (by wt)).mp (K.flag_y fl hA n)
  rw [ℓ.map_eq_gap (K.x A) (l.of_le u) (by wt)]
  calc
    _ ≤ ℓ U₀ + ℓ.gap U U₀ :=
      add_le_add le_rfl (ℓ.gap_anti_right (l.of_le u) inf_le_left)
    _ = ℓ (U ⊔ U₀) := by rw [ℓ.gap_eq_sup (l.of_le u) (l.of_le (i.trans z))]; ring
    _ ≤ ℓ Z := ℓ.mono (l.of_le z) (sup_le j i)
    _ = ℓ V := eq

theorem col_flat (hA : S A) : (K.col A).Mono := by
  let s := Set.range (fun n => ℓ (K.flag n (A+G)))
  have h := fl.valid hA
  have l : ℓ.Local (K.col A).src.full := by rw [(K.col_on h).1]; exact loc h
  have b : BddBelow s :=
    ⟨0, by rintro _ ⟨n,rfl⟩; exact ℓ.nonneg ((loc (K.left h)).of_le (K.flag_le_step fl hA n))⟩
  have e : ℓ (K.col A).ker + sInf s ≤ sInf s := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact (add_le_add le_rfl (csInf_le b ⟨n+1,rfl⟩)).trans (K.decrement fl loc cv hA n)
  exact ℓ.eq_bot l.ker (by linarith)

end Pencil

namespace Pencil
variable [ℓ.Strict]

/-- Case of zero degree. -/
theorem pb_zero (K : Pencil W D 0 0)
    (loc : W.IsLocal D ℓ) (cv : K.Cover) (hA : D.Valid A) :
    K.PB A := by
  have fl : Flat W D ℓ 0 D.Valid := ⟨id, fun h => by simpa, fun _ => by simp⟩
  exact (K.pb_iff loc hA).mpr ⟨K.col_flat fl loc cv hA,
    (K.sized_iff loc hA (by simp [Euler])).mpr (K.covers_flat loc cv hA (by simp))⟩

theorem sized_constant (K : Pencil W D G H)
    (dc : D.Closed) (loc : W.IsLocal D ℓ)
    (cv : K.Cover) (hA : D.Valid A)
    (hg : Along D v G) (hh : Along D v H)
    (g : W.ConstantAt D ℓ A v) :
    K.Sized ℓ A := by
  rw [K.sized_iff loc hA (constant_euler dc hg hh g)]
  exact K.covers_flat loc cv hA (by rw [add_assoc, (hg.add hh dc).len g])

theorem col_constant (K : Pencil W D G H)
    (dc : D.Closed) (loc : W.IsLocal D ℓ)
    (cv : K.Cover) (hA : D.Valid A)
    (hv : D.Ray v) (hg : Along D v G) (he : G = H)
    (g : W.ConstantAt D ℓ A v) :
    (K.col A).Mono := by
  subst H
  have fl : Flat W D ℓ G (fun B => D.Valid B ∧ W.ConstantAt D ℓ B v) := by
    refine ⟨And.left, ?_, fun h => hg.len h.2⟩
    obtain ⟨t,ht,-,rfl⟩ := hg
    exact fun h => ⟨dc.back' h.1 hv ht, h.2.sub dc ht⟩
  exact K.col_flat fl loc cv ⟨hA,g⟩

theorem pb_constant (K : Pencil W D G G)
    (dc : D.Closed) (loc : W.IsLocal D ℓ)
    (cv : K.Cover) (hA : D.Valid A)
    (hv : D.Ray v) (hg : Along D v G)
    (g : W.ConstantAt D ℓ A v) :
    K.PB A :=
  (K.pb_iff loc hA).mpr ⟨K.col_constant dc loc cv hA hv hg rfl g,
    K.sized_constant dc loc cv hA hg hg g⟩

end Pencil

theorem wall_ker_ext (dc : D.Closed) (l : W.Laws D)
    (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) :
    (W.d p A).ker ≤ (W.d (p+q) A).ker := by
  change _ ≤ (W.d (p + p.setT q.t) A).ker
  have hr := hp.setT hq.scalar hq.nonneg
  have := l.on hA hp
  have := l.on (dc.step hA hp) hr
  rwₒ [l.add hA hp hr ⟨rfl,rfl⟩, ker_comp]
  exact ker_le_comap ..

theorem wall_constant [ℓ.Strict]
    (dc : D.Closed) (loc : W.IsLocal D ℓ) (l : W.Laws D) (cv : W.Cover D)
    (g : W.ConstantAt D ℓ A p.v)
    (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) (ha : p.Alt q) :
    (Pencil.wall dc l hp hq).PB A := by
  let K := Pencil.wall dc l hp hq
  refine (K.pb_iff loc hA).mpr ⟨?_,
    K.sized_constant dc loc (Pencil.wall_cover cv ha) hA (along hp) (along_alt hq ha) g⟩
  have hp' := dc.step_add hp hq
  have hq' := dc.step_add hq hp
  have ha' : (p+q).Alt (q+p) := ha
  let L := Pencil.wall dc l hp' hq'
  have e : (p+q).wt = (q+p).wt := by
    rw [Wall.wt_add ha.1, Wall.wt_add ha.1.symm, add_comm]
  have m := L.col_constant dc loc (Pencil.wall_cover cv ha') hA hp'.ray (along hp') e g
  have := K.xon hA
  have := K.yon hA
  have := L.xon hA
  have := L.yon hA
  change (K.col A).Mono
  rwₒ [Mono, Pencil.col, ker_pair] at m ⊢
  exact le_bot_iff.mp ((inf_le_inf (wall_ker_ext dc l hA hp hq)
    (wall_ker_ext dc l hA hq hp)).trans m.le)

end OAI.NumberTheory.BSD.RADCOM.WallRep.OneRay
