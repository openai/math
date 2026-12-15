module
public import OAI.NumberTheory.Beal.ProbeCalculus.ProbeFocus

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι κ : Type} (u : Ultrafilter ι) {v : Ultrafilter κ}

variable {L : ι → Series v}
variable {X Y : ι → κ → Type} {A : ∀ i j, Env (X i j)} {B : ∀ i j, Env (Y i j)}
variable {I J : Sector}

namespace Probe

variable [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    [∀ i j, Finite (Y i j)] [∀ i j, AddCommGroup (Y i j)]
variable (P Q : ∀ i, Probe (L i) I (X i))

def pack (P : ∀ i, Probe (L i) I (X i)) :
    Probe (Series.pack u L) I (fun z => X z.1 z.2) :=
  mk I (Raw.pack u (fun i => (P i).rep))

variable [Costs]

theorem defect_pack_raw (I : Sector) (P Q : ∀ i, Raw (L i) (X i)) :
    (mk I (Raw.pack u P)).defect (mk I (Raw.pack u Q)) =
      Asymptotic.pack u v (fun i => (mk I (P i)).defect (mk I (Q i))) := by
  simp only [defect_eq_mk, Asymptotic.pack_mk]
  refine congrArg _ (funext fun z => ?_)
  unfold Raw.defectAt
  rfl

theorem mk_pack (I : Sector) (P : ∀ i, Raw (L i) (X i)) :
    mk I (Raw.pack u P) = pack u (fun i => mk I (P i)) := by
  unfold pack
  apply le_antisymm <;> rw [← defect_eq_zero, defect_pack_raw] <;>
    simp only [mk_rep, defect_self] <;> exact map_zero (Asymptotic.pack u v)

theorem defect_pack :
    (pack u P).defect (pack u Q) = Asymptotic.pack u v (fun i => (P i).defect (Q i)) := by
  simp only [pack, defect_pack_raw, mk_rep]

theorem pack_tapSeq (a : ι → κ → Plane) :
    pack u (fun i => (tapSeq (a i) : Probe (L i) I (X i))) =
      tapSeq (fun z => a z.1 z.2) := by
  simp only [tapSeq, ← mk_pack]

theorem pack_tap (a : Plane) :
    pack u (fun i => (tap a : Probe (L i) I (X i))) = tap a :=
  pack_tapSeq _ _

theorem len_pack : (pack u P).len = Asymptotic.pack u v (fun i => (P i).len) := by
  let T (i) : Probe (L i) I (X i) := tap 0
  have ht : pack u T = tap 0 := pack_tap u 0
  calc
    (pack u P).len = (pack u P).defect (pack u T) - (pack u T).defect (pack u P) := by
      rw [defect_sub_defect, ht, len_tap_zero, sub_zero]
    _ = _ := by
      rw [defect_pack, defect_pack, ← Asymptotic.pack_sub]
      simp only [defect_sub_defect, T, len_tap_zero, sub_zero]

theorem pack_shiftSeq (a : ι → κ → Plane) :
    pack u (fun i => (P i).shiftSeq (a i)) = (pack u P).shiftSeq (fun z => a z.1 z.2) := by
  show pack u (fun i => mk I ((P i).rep.shift (a i))) = (mk I _).shiftSeq _
  rw [← mk_pack, ← mk_shift]

theorem pack_shift (a : Plane) :
    pack u (fun i => (P i).shift a) = (pack u P).shift a :=
  pack_shiftSeq _ _ _

theorem pack_ask (R : ∀ i, Probe (L i) I (Y i)) (f : ∀ i j, X i j →+ Y i j) :
    pack u (fun i => (P i).ask (R i) (f i)) =
      (pack u P).ask (pack u R) (fun z => f z.1 z.2) := by
  show pack u (fun i => mk I ((P i).rep.ask (R i).rep (f i))) =
    (mk I _).ask (mk I _) _
  rw [← mk_pack, ← mk_ask _ _ _ le_rfl]

theorem pack_pull (a : Plane) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).pull a (f i)) = (pack u P).pull a (fun z => f z.1 z.2) := by
  simp_rw [pull]
  rw [pack_ask, pack_tap]

theorem pack_transfer (R : ∀ i, Probe (L i) I (Y i)) (f : ∀ i j, Y i j →+ X i j) :
    pack u (fun i => (P i).transfer (f i) (R i)) =
      (pack u P).transfer (fun z => f z.1 z.2) (pack u R) := by
  show pack u (fun i => mk I ((R i).rep.tr I (P i).rep (f i))) =
    (mk I _).tr (mk I _) _
  rw [← mk_pack, ← mk_tr _ _ _ le_rfl]

theorem pack_prod (R : ∀ i, Probe (L i) I (Y i)) :
    pack u (fun i => (P i).prod (R i)) = (pack u P).prod (pack u R) := by
  show pack u (fun i => mk I ((P i).rep.prod (R i).rep)) = (mk I _).prod (mk I _)
  rw [← mk_pack, ← mk_prod]

theorem pack_res (h : J ≤ I) :
    pack u (fun i => (P i).res J) = (pack u P).res J := by
  show pack u (fun i => mk J (P i).rep) = (mk I _).res J
  rw [← mk_pack, ← mk_res _ h]

theorem pack_sup : pack u (fun i => P i ⊔ Q i) = pack u P ⊔ pack u Q :=
  pack_ask u P Q (fun _ _ => .id _)

theorem pack_inf : pack u (fun i => P i ⊓ Q i) = pack u P ⊓ pack u Q :=
  pack_transfer u Q P (fun _ _ => .id _)

theorem pack_pi {μ : Type} [Finite μ] {X : μ → ι → κ → Type}
    [∀ k i j, Finite (X k i j)] [∀ k i j, AddCommGroup (X k i j)]
    (P : ∀ k i, Probe (L i) I (X k i)) :
    pack u (fun i => pi (fun k => P k i)) = pi (fun k => pack u (P k)) := by
  let := Fintype.ofFinite μ
  show pack u (fun i => mk I (Raw.pi fun k => (P k i).rep)) =
    pi (fun k => mk I (Raw.pack u (fun i => (P k i).rep)))
  rw [← mk_pack, ← mk_pi]

theorem pack_focus (a : Plane) (h : I ≤ J) :
    pack u (fun i => (P i).focus J a) = (pack u P).focus J a := by
  apply eq_focus h
  · rw [← pack_res _ _ h]
    simp only [res_focus _ _ h]
  · intro K k ha
    rw [← pack_res _ _ k]
    simp only [res_focus_apart _ _ h k ha, pack_tap]

theorem pack_mask (a b : Plane) (h : J ≤ I) :
    pack u (fun i => (mask J a b : Probe (L i) I (X i))) = mask J a b := by
  simp only [mask, pack_focus _ _ _ h, pack_tap]

variable {u P Q}

theorem pack_mono (h : ∀ᶠ i in u, P i ≤ Q i) : pack u P ≤ pack u Q := by
  rw [← defect_eq_zero, defect_pack, ← map_zero (Asymptotic.pack u v)]
  exact Asymptotic.pack_congr (h.mono fun _ hi => defect_eq_zero.mpr hi)

theorem pack_congr (h : ∀ᶠ i in u, P i = Q i) : pack u P = pack u Q :=
  le_antisymm (pack_mono (h.mono fun _ hi => hi.le)) (pack_mono (h.mono fun _ hi => hi.ge))

theorem pack_ofBody (I : Sector) {b : ∀ i j, Body ((L i).lab j) (X i j)}
    (h : ∀ᶠ i in u, Valid (L i) (b i)) :
    pack u (fun i => ofBody (L i) I (b i)) =
      ofBody (Series.pack u L) I (fun z => b z.1 z.2) := by
  let b' (i) : ∀ j, Body ((L i).lab j) (X i j) :=
    if Valid (L i) (b i) then b i else fun _ => Body.tap _ 0 id
  have hv (i) : Valid (L i) (b' i) := by
    unfold b'
    split
    · assumption
    · exact valid_tap _
  have he : ∀ᶠ i in u, b' i = b i := h.mono fun _ hi => ite_eq_left hi
  refine Eq.trans (pack_congr (Q := fun i => ofBody (L i) I (b' i))
    (he.mono fun _ hi => by rw [hi])) ?_
  have hp := valid_pack (u := u) (.of_forall hv)
  rw [← ofBody_congr I hp ((eventually_tensor ..).mpr
    (he.mono fun i hi => .of_forall fun j => congrFun hi j)), ← mk_ofBody hp]
  simp_rw [← mk_ofBody (hv _)]
  rw [← mk_pack]

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
