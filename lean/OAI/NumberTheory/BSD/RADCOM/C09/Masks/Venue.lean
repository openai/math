module

public import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Estimate
public import OAI.NumberTheory.BSD.RADCOM.C09.Cloth.Clear

/-! # Trials and opposite kernels in meets format

Starting with trial as in the statement, including spectator X, we
re-express it and the related opposite domain as meets with an
entry per leaf.

Also: transporting trials along isomorphisms of center tapes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Masks
open Sheet Ob Arr Cut OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} {G : QGroup} {L : Weaver W G} {I J : Type}

/-- The leaf tapes, edges, spectator. -/
structure Venue (L : Weaver W G) (I : Type) where
  c : L.Cloth I
  p : I → Profile G
  lsc (i) : (p i).Lsc
  X : W.C.Ob

variable [W.Core]

/-- An isomorphism between tapes. -/
structure TapeIso (T S : Kernel W G) where
  f : W.G.Arr
  integral : W.Integral T.obj S.obj f
  iso : f.Iso
  kernel (P) : f.map (T.ker P) = S.ker P

lemma gen_mul (A B : W.C.Ob) : W.η.ob (A * B) = W.η.ob A * W.η.ob B := by
  rwₒ [W.η.ob_mul]

lemma host_mul (A B : W.C.Ob) : host (A * B) = host A * host B := by
  unfold host
  rw [gen_mul, full_mul]

namespace Venue
variable [Finite I] (v : Venue L I)

/-- Opposite tensor product. -/
def obj : W.C.Ob := v.c.obj * v.X

/-- Object complementary to a leaf. -/
def rem (i : I) : W.C.Ob := (v.c.erase i).obj * v.X

/-- Trial cut using mask pieces K on center T. -/
def play (T : Kernel W G) (K : J → W.G.Cut) (M : W.G.Cut) (C : J → W.G.Cut) :
    W.G.Cut :=
  Weaver.trialCut T.obj v.c.obj (v.c.incident T v.p) v.X M K C

/-- Opposite pressure domain. -/
def domain (M : W.G.Cut) (z : Z G) : W.G.Cut :=
  M ⊓ v.c.kernels (fun i => (v.p i).rt z) * host v.X

/-- Diagonal, as cylinder (including spectator). -/
def beam (T : Kernel W G) (i : I) : W.G.Cut :=
  T.diag (v.c.slot i) (v.p i) * host (v.rem i)

/-- Kernel, as cylinder. -/
def ray (z : Z G) (i : I) : W.G.Cut :=
  (v.c.slot i).ker ((v.p i).rt z) * host (v.rem i)

variable {T S : Kernel W G} {M : W.G.Cut}

lemma peel (i) : v.obj = (v.c.slot i).obj * v.rem i := by
  rw [obj, v.c.obj_peel (Weaver.removesSubtype i), mul_assoc]
  rfl

lemma host_obj : host v.obj = v.c.full * host v.X :=
  host_mul _ _

lemma bundle [L.Ready] (hx : W.Bundle v.X) : W.Bundle v.obj :=
  v.c.bundle.mul hx

lemma neutral [L.Ready] (hx : W.Neutral v.X) : W.Neutral v.obj :=
  v.c.neutral.mul hx

lemma bundle_rem [L.Ready] (hx : W.Bundle v.X) (i) : W.Bundle (v.rem i) :=
  (v.c.erase i).bundle.mul hx

lemma neutral_rem [L.Ready] (hx : W.Neutral v.X) (i) : W.Neutral (v.rem i) :=
  (v.c.erase i).neutral.mul hx

lemma domain_le (hM : M ≤ host v.obj) (z) : v.domain M z ≤ host v.obj :=
  inf_le_of_left_le hM

lemma play_le (T) (K : J → W.G.Cut) (hM : M ≤ host v.obj) (C) :
    v.play T K M C ≤ host T.obj * host v.obj :=
  (meets_le_self ..).trans (inf_le_of_right_le (mul_le_mul' le_rfl hM))

variable [L.Ready]

lemma ray_le (z i) : v.ray z i ≤ host v.obj := by
  rw [v.peel i, host_mul]
  exact mul_le_mul' ((v.c.basic i).ker_le _) le_rfl

lemma domain_meets (hM : M ≤ host v.obj) (z) :
    v.domain M z = meets M (v.ray z) := by
  rw [domain, ← v.c.kAll_false, v.c.kAll_meets,
    meets_mul_cut (U := v.c.full) le_rfl _ le_rfl]
  · rw [← v.host_obj, ← meets_inf_left, inf_eq_left.mpr hM]
    congr 1
    funext i
    rw [ray, rem, host_mul, ← mul_assoc]
    rfl
  exact fun _ => v.c.kAt_le ..

variable [C08.AlgebraTheory]

lemma beam_le (hT : T.Basic) (i) : v.beam T i ≤ host T.obj * host v.obj := by
  rw [v.peel i, host_mul, ← mul_assoc, ← host_mul]
  exact mul_le_mul' ((hT.diag (v.c.basic i)).diag_le _) le_rfl

lemma play_meets (hT : T.Basic) (K : J → W.G.Cut) (hM : M ≤ host v.obj) (C) :
    v.play T K M C =
      meets (meets (host T.obj * M) (v.beam T)) (fun j => W.cyl T.obj v.obj (K j) (C j)) := by
  unfold play Weaver.trialCut
  congr 1
  rw [v.c.incident_meets, meets_mul_cut (X := W.η.ob (T.obj * v.c.obj)) _ _ le_rfl]
  · rw [inf_comm, ← meets_inf_left, mul_assoc, ← v.host_obj,
        inf_eq_left.mpr (mul_le_mul' le_rfl hM)]
    congr 1
    funext i
    rw [beam, rem, host_mul, ← mul_assoc]
    rfl
  · exact (host_mul ..).ge
  · intro i
    rw [v.c.obj_peel (Weaver.removesSubtype i), ← mul_assoc, gen_mul, full_mul]
    exact mul_le_mul' ((hT.diag (v.c.basic i)).diag_le _) le_rfl

lemma map_beam (hT : T.Basic) (hS : S.Basic) (e : TapeIso T S) (i) :
    (e.f * (W.η.ob v.obj).id).map (v.beam T i) = v.beam S i := by
  have a := v.c.basic i
  have d := hT.diag a
  rw [v.peel i, gen_mul, id_mul, ← mul_assoc, beam, beam, map_mul_cut]
  · rw [map_id, inf_idem, d.map_iso hS a e.integral.on e.iso e.kernel
      (by wt) (by wt)]
    intro P
    rw [map_id, inf_eq_left.mpr (a.ker_le _)]
  · rw [src_mul, e.integral.on.src, src_id, ← gen_mul]
    exact d.diag_le _
  · rw [src_id]

lemma len_play (hT : T.Basic) (hS : S.Basic) (e : TapeIso T S)
    {K : J → W.G.Cut} (hK : ∀ j, K j ≤ host T.obj) (hM : M ≤ host v.obj)
    {C : J → W.G.Cut} (hC : ∀ j, C j ≤ host v.obj) :
    len (v.play T K M C) =
      len (v.play S (fun j => e.f.map (K j)) M C) := by
  have on := e.integral.on
  have hm := (e.iso.mul (W.η.ob v.obj).iso_id).mono
  rw [← hm.len_map (by rw [src_mul, on.src, src_id, full_mul]; exact v.play_le _ _ hM _)]
  congr 1
  rw [v.play_meets hT _ hM, v.play_meets hS _ hM,
      hm.map_meets, hm.map_meets]
  simp_rw [v.map_beam hT hS e]
  rwₒ [map_mul_cut, map_full on.src, e.iso.epi.im, on.tgt, map_id, inf_eq_left.mpr hM]
  congr 1
  funext j
  have g := e.iso.epi.map_mul_cross (U := K j) (V := C j) (W.η.ob v.obj).epi_id
    (by rw [on.src]; exact hK j) (by rw [src_id]; exact hC j)
  rw [on.src, src_id, on.tgt, tgt_id, map_id, inf_eq_left.mpr (hC j)] at g
  exact g

end Venue
end OAI.NumberTheory.BSD.RADCOM.C09.Masks
