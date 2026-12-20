module
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Spec
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.GoodSet
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# CombStage for mixed combinatorics

The same combinatorics plays out generically and locally. Here we
unify both on one stage. We have reduction on objects, arrows, and
specialization on generic cuts. The latter is monotone scaling, but
not necessarily lattice preserving. We also collect some tensor
compatibilities and scaling laws on cylinders.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Sheet OAI.NumberTheory.HeckeWeil.AR

inductive CombStage (W : Coh) (Ps : GoodSet) where
  | gen
  | loc (p : Nat.Primes) (h : ℝ) (good : p ∈ Ps) (nonneg : 0 ≤ h)

namespace CombStage

variable {W : Coh} {Ps : GoodSet}

def d : CombStage W Ps → ℝ
  | gen => 1
  | loc _ h _ _ => h

def S : CombStage W Ps → Sheet
  | gen => W.G
  | loc .. => W.C

def q : (s : CombStage W Ps) → s.S.Charge
  | gen => Length.charge W.G
  | loc .. => W.charge

instance : (s : CombStage W Ps) → s.S.Tensor
  | gen => W.gTensor
  | loc .. => inferInstanceAs W.C.Tensor

instance : (s : CombStage W Ps) → s.S.Ab
  | gen => W.gAb
  | loc .. => inferInstanceAs W.C.Ab

instance : (s : CombStage W Ps) → s.S.Rectangle
  | gen => W.gRectangle
  | loc .. => inferInstanceAs W.C.Rectangle

theorem d_nonneg : (s : CombStage W Ps) → 0 ≤ s.d
  | gen => zero_le_one
  | loc _ _ _ h => h

variable [W.Here]

def F : (s : CombStage W Ps) → W.C.Map s.S
  | gen => W.η
  | loc p h .. => ((W.place p).tape h).tensorLeft

instance : (s : CombStage W Ps) → s.F.Total
  | gen => inferInstanceAs W.η.Total
  | loc p h .. => inferInstanceAs ((W.place p).tape h).tensorLeft.Total

def sp : (s : CombStage W Ps) → W.C.Ob → W.G.Cut → s.S.Cut
  | gen => fun _ => id
  | loc p h .. => (W.place p).spec h

variable (s : CombStage W Ps) {A B : W.C.Ob} {f : W.C.Arr} {X Y : W.G.Cut}

abbrev hi (A : W.C.Ob) : s.S.Cut := (s.F.ob A).full

theorem ob_mul (A B : W.C.Ob) :
    s.F.ob (A*B) = s.F.ob A * s.F.ob B := by
  cases s with
  | gen => exact W.η.ob_mulT A B
  | loc p h _ _ => exact ((W.place p).red_mul_red h A B).symm

theorem hi_mul (A B : W.C.Ob) : s.hi (A * B) = s.hi A * s.hi B := by
  unfold hi; rw [s.ob_mul, Ob.full_mul]

theorem monoScale (a : W.Bundle A) :
    MonoScaleOn ⊥ (W.η.ob A).full len ⊥ (s.hi A) s.q (s.sp A) s.d := by
  cases s with
  | gen => exact (ScaleOn.id ⊥ (W.η.ob A).full len).monoScaleOn
  | loc p h _ hd => exact Coh.monoScaleOn_spec p hd a

theorem q_hi (a : W.Bundle A) :
    s.q (s.hi A) = s.d * W.r A := by
  have e := (s.monoScale a).coscale (x := ⊥) ⟨le_rfl,bot_le⟩
  rwa [(s.monoScale a).lo, s.q.zero, Cut.len_bot, sub_zero, sub_zero] at e

theorem rank [W.TorComplete] (A : W.C.Ob) : IsRankOn ⊥ (s.hi A) s.q := by
  cases s with
  | gen => exact Cut.isRankOn (V := (W.η.ob A).full) bot_le
  | loc p h _ hd => exact ((W.place p).tor_red hd A).isRankOn

theorem scale_right (a : W.Bundle A) (b : W.Bundle B) :
    ScaleOn ⊥ (s.hi A) s.q ⊥ (s.hi (A*B)) s.q (· * s.hi B) (W.r B) := by
  cases s with
  | gen => exact W.scaleOn_right A B
  | loc p h _ hd => exact (W.place p).scaleOn_right hd a b

theorem scale_left (a : W.Bundle A) (b : W.Bundle B) :
    ScaleOn ⊥ (s.hi B) s.q ⊥ (s.hi (A*B)) s.q (s.hi A * ·) (W.r A) := by
  cases s with
  | gen => exact W.scaleOn_left B A
  | loc p h _ hd => exact (W.place p).scaleOn_left hd b a

theorem sp_hi (a : W.Bundle A) : s.sp A (W.η.ob A).full = s.hi A := (s.monoScale a).hi

theorem sp_le (x : W.Host A X) : s.sp A X ≤ s.hi A :=
  ((s.monoScale x.bundle).mem ⟨bot_le,x.le⟩).2

theorem sp_mul (x : W.Host A X) (y : W.Host B Y) :
    s.sp (A * B) (X * Y) = s.sp A X * s.sp B Y := by
  cases s with
  | gen => rfl
  | loc p h _ hd => exact (W.extended p).spec_mul hd x y

theorem sp_right (x : W.Host A X) (b : W.Bundle B) :
    s.sp (A * B) (X * (W.η.ob B).full) = s.sp A X * s.hi B := by
  rw [s.sp_mul x ⟨b,le_rfl⟩, s.sp_hi b]

theorem sp_left (a : W.Bundle A) (y : W.Host B Y) :
    s.sp (A * B) ((W.η.ob A).full * Y) = s.hi A * s.sp B Y := by
  rw [s.sp_mul ⟨a,le_rfl⟩ y, s.sp_hi a]

theorem map_sp (x : W.Host A X) (b : W.Bundle B) (hf : f :ₒ A ⟶ B)
    (m : (s.F.arr f).Mono) :
    (s.F.arr f).map (s.sp A X) = s.sp B ((W.η.arr f).map X) := by
  cases s with
  | gen => rfl
  | loc p h _ hd => exact (((W.extended p).dom x).spec_map_of_mono hd b hf m).symm

theorem sp_comap (a : W.Bundle A) (y : W.Host B Y) (hf : f :ₒ A ⟶ B)
    (e : (s.F.arr f).Epi) :
    s.sp A ((W.η.arr f).comap Y) = (s.F.arr f).comap (s.sp B Y) := by
  cases s with
  | gen => rfl
  | loc p h _ hd => exact ((W.extended p).dom y).spec_comap_of_epi hd a hf e

theorem sp_ker (a : W.Bundle A) (b : W.Bundle B) (hf : f :ₒ A ⟶ B)
    (e : (s.F.arr f).Epi) :
    s.sp A (W.η.arr f).ker = (s.F.arr f).ker := by
  rw [Arr.ker, s.sp_comap a ⟨b,bot_le⟩ hf e, (s.monoScale b).lo]
  rfl

variable {U : s.S.Cut}

theorem exchange (x : W.Host A X) (b : W.Bundle B) (u : U ≤ s.hi B) :
    (s.sp A X * s.hi B) ⊓ (s.hi A * U) = s.sp A X * U := by
  cases s with
  | gen => exact Cut.exchange (C := W.G) x.le u
  | loc p h _ hd => exact (W.extended p).exchange hd x b u

theorem q_mul (x : W.Host A X) (b : W.Bundle B) (u : U ≤ s.hi B) :
    s.q (s.sp A X * U) = len X * s.q U := by
  cases s with
  | gen => exact Cut.len_mul (C := W.G) x.le u
  | loc p h _ hd => exact (W.extended p).charge_mul hd x b u

/-- Horizontal cylinder, projected onto a vertical cell from X to Y. -/
theorem scale_cell [W.TorComplete] (y : W.Host A Y) (xy : X ≤ Y) (b : W.Bundle B) :
    ScaleOn ⊥ (s.hi B) s.q (s.sp A X * s.hi B) (s.sp A Y * s.hi B) s.q
      (fun u => (s.sp A X * s.hi B ⊔ s.hi A * u) ⊓ (s.sp A Y * s.hi B))
      (len Y - len X) := by
  have x : W.Host A X := ⟨y.bundle,xy.trans y.le⟩
  have he := (s.monoScale y.bundle).mono ⟨bot_le,x.le⟩ ⟨bot_le,y.le⟩ xy
  have hef := mul_le_mul' he (le_refl (s.hi B))
  have last : s.sp A Y * s.hi B ≤ s.hi (A * B) := by
    rw [s.hi_mul]
    exact mul_le_mul' (s.sp_le y) le_rfl
  have form {u} (hu : u ≤ s.hi B) :
      (s.sp A X * s.hi B ⊔ s.hi A * u) ⊓ (s.sp A Y * s.hi B) =
        s.sp A X * s.hi B ⊔ s.sp A Y * u := by
    rw [sup_inf_assoc_of_le _ hef, inf_comm, s.exchange y b hu]
  apply ScaleOn.of_sup (s.rank B).toIsValOn
    ((s.rank _).toIsStrictOn.interval bot_le hef last)
  · rw [form bot_le, Cut.mul_bot_cut, sup_bot_eq]
  · rw [form le_rfl, sup_eq_right.mpr hef]
  · intro u v hu hv
    rw [form (sup_le hu.2 hv.2), form hu.2, form hv.2, Cut.mul_sup_cut]
    rw [sup_sup_sup_comm, sup_idem]
  · exact sub_nonneg.mpr (len_mono xy)
  · intro u hu
    have val := s.q.val (s.sp A X * s.hi B) (s.sp A Y * u)
    have meet : (s.sp A X * s.hi B) ⊓ (s.sp A Y * u) = s.sp A X * u := by
      rw [← s.exchange y b hu.2, ← inf_assoc, inf_eq_left.mpr hef, s.exchange x b hu.2]
    rw [meet, s.q_mul x b hu.2, s.q_mul y b hu.2] at val
    rw [form hu.2, s.q.zero, sub_zero]
    linarith only [val]

open Arr Ob Cut

theorem q_comap {C : Sheet} {A : C.Ob} (q : C.Charge) {f : C.Arr} (t : f.src = A) (U : C.Cut) :
    q A.full - q (f.comap U) = q (U ⊔ f.im) - q U := by
  subst A
  have e := (q.gap_map f le_rfl U).symm
  rw [Charge.gap, inf_eq_right.mpr (f.comap_le_full U), map_full rfl, Charge.gap] at e
  rw [e, sup_comm]
  linarith only [q.val f.im U]

theorem co_cross [W.TorComplete] (x : W.Host A X) (b : W.Bundle B) (u : U ≤ s.hi B) :
    s.q (s.hi (A * B)) - s.q (s.sp A X * s.hi B ⊔ s.hi A * U) =
      (W.r A - len X) * (s.q (s.hi B) - s.q U) := by
  have e := (s.scale_cell ⟨x.bundle,le_rfl⟩ x.le b).monoScaleOn.coscale ⟨bot_le,u⟩
  rw [s.sp_hi x.bundle, inf_eq_left.mpr (sup_le
    (mul_le_mul' (s.sp_le x) le_rfl) (mul_le_mul' le_rfl u)), ← s.hi_mul] at e
  exact e

variable {B' : W.C.Ob} {g : s.S.Arr}

theorem on_id_mul (t : g :ₒ s.F.ob B' ⟶ s.F.ob B) (A : W.C.Ob) :
    (s.F.ob A).id * g :ₒ s.F.ob (A * B') ⟶ s.F.ob (A * B) := by
  rw [s.ob_mul, s.ob_mul]
  exact On.mul ⟨rfl,rfl⟩ t

variable [W.TorComplete]

/-- Pullback of cross-shaped cut under horizontal arrow. -/
theorem comap_cross (x : W.Host A X) (b' : W.Bundle B') (b : W.Bundle B)
    (t : g :ₒ s.F.ob B' ⟶ s.F.ob B) (u : U ≤ s.hi B) :
    ((s.F.ob A).id * g).comap (s.sp A X * s.hi B ⊔ s.hi A * U) =
      s.sp A X * s.hi B' ⊔ s.hi A * g.comap U := by
  have tg := s.on_id_mul t A
  have i : g.im ≤ s.hi B := by simpa only [t.tgt] using g.im_le_full
  have u' : g.comap U ≤ s.hi B' := by simpa only [t.src] using g.comap_le_full U
  have le : s.sp A X * s.hi B' ⊔ s.hi A * g.comap U ≤ s.hi (A * B') := by
    rw [s.hi_mul]
    exact sup_le (mul_le_mul' (s.sp_le x) le_rfl) (mul_le_mul' le_rfl u')
  symm
  apply (s.rank _).eq_of_le ⟨bot_le,le⟩ ⟨bot_le,by unfold hi; rw [← tg.src]; exact comap_le_full ..⟩
  · rw [← map_le_iff_le_comap (tg.src.symm ▸ le), Arr.map_sup,
      map_mul_cut (s.sp_le x) (t.src ▸ le_rfl),
      map_mul_cut (U := s.hi A) le_rfl (g.comap_le_full U), map_id, map_full t.src,
      map_id, map_comap]
    exact sup_le_sup (mul_le_mul' inf_le_left i)
      (mul_le_mul' inf_le_left inf_le_right)
  · rw [← sub_le_sub_iff_left (s.q (s.hi (A * B'))), s.co_cross x b' u',
      q_comap _ t.src, q_comap _ tg.src, im_mul, im_id,
      sup_assoc, ← mul_sup_cut]
    linarith only [s.co_cross x b (sup_le u i), s.co_cross x b u]

theorem comap_cylinder (x : W.Host A X) (b' : W.Bundle B') (b : W.Bundle B)
    (t : g :ₒ s.F.ob B' ⟶ s.F.ob B) (m : g.Mono) :
    ((s.F.ob A).id * g).comap (s.sp A X * s.hi B) = s.sp A X * s.hi B' := by
  have h : g.comap ⊥ = ⊥ := m
  simpa only [h, mul_bot_cut, sup_bot_eq] using s.comap_cross x b' b t bot_le

theorem mono_id_mul (a : W.Bundle A) (b' : W.Bundle B') (b : W.Bundle B)
    (t : g :ₒ s.F.ob B' ⟶ s.F.ob B) (m : g.Mono) :
    ((s.F.ob A).id * g).Mono := by
  have e := s.comap_cylinder ⟨a,bot_le⟩ b' b t m
  rwa [(s.monoScale a).lo, bot_mul_cut, bot_mul_cut] at e

end CombStage
end OAI.NumberTheory.BSD.RADCOM.Cones
