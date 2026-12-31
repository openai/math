module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Extension

/-!
# Lifting integral extensions into any fractional hull
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Hull.BoxLift

variable {D E : DivSys} {A : IntFam D} {B : IntFam E} {F : Fam D} {G : Fam E}
  (I : Hull A F) (J : Hull B G)

def put (p : D.pr) (x : A) := F.cut (-p) (I.inc x)
def read (p : D.pr) (u : F) := I.clip (F.cut p u)

lemma gc (p) : GaloisConnection (put I p) (read I p) := by
  intro x u
  rw [put, F.cut_le_iff, neg_neg,I.gc]
  rfl

lemma put_read (p) (u) : put I p (read I p u) = u ⊓ F.scalar (-p) := by
  rw [put,read,I.inc_clip,map_inf,F.cut_neg_cut,F.cut_scalar]
  simp

lemma read_put (p) (x : A) : read I p (put I p x) = x := by
  rw [read,put,F.cut_cut_neg,I.clip_inc]

lemma put_inj (p) : Function.Injective (put I p) :=
  Function.LeftInverse.injective (read_put I p)

/-- Transport to a larger box. -/
lemma put_cut {p q} (h : p ≤ q) (x) : put I q (A.cut (q-p) x) = put I p x := by
  rw [put,I.cut (sub_nonneg.mpr h), ← F.cut_add,
    show -q + (q-p) = -p by abel]
  rfl

lemma put_inf (p) (x y) : put I p (x ⊓ y) = put I p x ⊓ put I p y := by
  rw [put,I.inc_inf,map_inf]
  rfl

lemma put_top (p) : put I p ⊤ = F.scalar (-p) := by
  rw [put,I.inc_top,F.cut_scalar]
  simp

lemma sign {p q : D.pr} (h : p ≤ q) :
    F.scalar (-p) ≤ F.scalar (-q) :=
  F.scalar_anti (neg_le_neg h)

lemma lock {p q} (h : p ≤ q) (u : F) :
    read I q u ⊓ A.cut (q-p) ⊤ = A.cut (q-p) (read I p u) := by
  apply put_inj I q
  rw [put_inf,put_cut I h,put_cut I h,put_read,put_read,put_top,
    inf_assoc,inf_eq_right.mpr (sign h)]

lemma directed_read {ι : Type} {u : ι → F} (h : Directed (· ≤ ·) u) (p) :
    read I p (⨆ i, u i) = ⨆ i, read I p (u i) := by
  apply put_inj I p
  rw [put_read, iSup_inf_dir h,(gc I p).l_iSup]
  exact iSup_congr fun i => (put_read ..).symm

lemma union {ι : Type} {f : ι → D.pr} (cof : ∀ p, ∃ i, p ≤ f i) (u : F) :
    (⨆ i, put I (f i) (read I (f i) u)) = u := by
  simp_rw [put_read]
  apply le_antisymm (iSup_le fun i => inf_le_left)
  conv_lhs => rw [← F.exhaust_inf u]
  refine iSup_le fun p => ?_
  obtain ⟨i,h⟩ := cof (-p)
  exact le_iSup_of_le i (inf_le_inf le_rfl (F.scalar_anti
    (by change -f i ≤ p; exact neg_le.mp h)))

lemma density (u : F) : (⨆ p, put I p (read I p u)) = u :=
  union I (f := id) (fun p => ⟨p,le_rfl⟩) u

variable {j : D.pr →+ E.pr} (e : IntExtension j A B)

def chunk (u : F) (p : D.pr) : G := put J (j p) (e.hom (read I p u))
def lift (u : F) := ⨆ p, chunk I J e u p

lemma chunk_cap (m : Monotone j) {p q} (h : p ≤ q) (u) :
    chunk I J e u q ⊓ G.scalar (-j p) = chunk I J e u p := by
  have key := congrArg e.hom (lock I h u)
  rw [map_inf,e.cut (sub_nonneg.mpr h),map_top,e.cut (sub_nonneg.mpr h),map_sub] at key
  rw [chunk, ←put_top J (j p), ←put_cut J (m h),←put_inf,
    key, put_cut J (m h)]
  rfl

lemma chunk_mono (m : Monotone j) (u : F) : Monotone (chunk I J e u) :=
  fun _ _ h => (chunk_cap I J e m h u).ge.trans inf_le_left

lemma read_lift (m : Monotone j) (p u) :
    read J (j p) (lift I J e u) = e.hom (read I p u) := by
  apply put_inj J (j p)
  rw [put_read,lift,iSup_inf_dir (chunk_mono I J e m u).directed_le]
  refine le_antisymm (iSup_le fun q => ?_) ?_
  · obtain ⟨r,rp,rq⟩ := exists_ge_ge p q
    have := chunk_cap I J e m rp u
    exact (inf_le_inf (chunk_mono I J e m u rq) le_rfl).trans this.le
  · exact le_iSup_of_le p (chunk_cap I J e m le_rfl u).ge

lemma lift_put (m : Monotone j) (p x) :
    lift I J e (put I p x) = put J (j p) (e.hom x) := by
  have big q (h : p ≤ q) : chunk I J e (put I p x) q = put J (j p) (e.hom x) := by
    rw [chunk, ←put_cut I h, read_put,e.cut (sub_nonneg.mpr h),
      map_sub,put_cut J (m h)]
  refine le_antisymm (iSup_le fun q => ?_) (le_iSup_of_le p (big p le_rfl).ge)
  obtain ⟨r,rp,rq⟩ := exists_ge_ge p q
  exact (chunk_mono I J e m _ rq).trans (big r rp).le

variable (m : Monotone j) (cof : ∀ q, ∃ p, q ≤ j p)

include cof in
lemma separate (x y : G) (h : ∀ p, read J (j p) x = read J (j p) y) : x = y := by
  rw [←union J cof x, ←union J cof y]
  simp_rw [h]

include m cof

lemma lift_iInf {ι : Type} (u : ι → F) :
    lift I J e (⨅ i, u i) = ⨅ i, lift I J e (u i) := by
  refine separate J cof _ _ fun p => ?_
  rw [read_lift I J e m,(gc I p).u_iInf,map_iInf,(gc J (j p)).u_iInf]
  exact iInf_congr fun i => (read_lift I J e m p (u i)).symm

omit cof m in
lemma lift_dir {ι : Type} {u : ι → F} (h : Directed (· ≤ ·) u) :
    lift I J e (⨆ i, u i) = ⨆ i, lift I J e (u i) := by
  unfold lift chunk
  conv_rhs => rw [iSup_comm]
  refine iSup_congr fun p => ?_
  rw [directed_read I h,map_iSup,(gc J _).l_iSup]

omit cof in
lemma lift_iSup {ι : Type} (u : ι → F) :
    lift I J e (⨆ i, u i) = ⨆ i, lift I J e (u i) := by
  have reform : (⨆ i, u i) = ⨆ p, ⨆ i, put I p (read I p (u i)) := by
    conv_rhs => rw [iSup_comm]
    exact iSup_congr fun _ => (density I _).symm
  have mon : Monotone (fun p => ⨆ i, put I p (read I p (u i))) := by
    intro p q h
    refine iSup_mono fun i => ?_
    rw [put_read,put_read]
    exact inf_le_inf le_rfl (sign h)
  rw [reform,lift_dir I J e mon.directed_le]
  conv_rhs => unfold lift; rw [iSup_comm]
  refine iSup_congr fun p => ?_
  rw [← (gc I p).l_iSup,lift_put I J e m,map_iSup,(gc J _).l_iSup]
  rfl

omit m cof in
lemma read_cut (p t) (u : F) :
    read I p (F.cut t u) = read I (p+t) u := by
  rw [read,read,F.cut_add]

lemma lift_cut (t) (u : F) :
    lift I J e (F.cut t u) = G.cut (j t) (lift I J e u) := by
  refine separate J cof _ _ fun p => ?_
  rw [read_lift I J e m, read_cut, read_cut, ←map_add,read_lift I J e m]

omit m cof in
lemma put_zero (x) : put I 0 x = I.inc x := by rw [put,neg_zero,F.cut_zero]

omit cof in
lemma lift_inc (x) : lift I J e (I.inc x) = J.inc (e.hom x) := by
  rw [←put_zero,lift_put I J e m,map_zero,put_zero]

omit m cof in
lemma put_ell (w p x) (v : F) :
    F.ell w (put I p x) v = A.ell (w + D.deg p) x (read I p v) := by
  have h : put I p x ≤ F.scalar (-p) := by
    rw [←put_top I p]
    exact (gc I p).monotone_l le_top
  rw [←(F.ell w).trim_inf h,←put_read I p,put,put,F.ell_cut,I.ell]
  simp

omit cof in
lemma lift_ell (deg : ∀ p, E.deg (j p) = D.deg p) (w) (u v : F) :
    G.ell w (lift I J e u) (lift I J e v) = F.ell w u v := by
  have mon : Monotone (fun p => put I p (read I p u)) := by
    simp_rw [put_read]
    exact fun _ _ h => inf_le_inf le_rfl (sign h)
  conv_rhs => rw [←density I u,F.lower _ mon.directed_le]
  rw [lift,G.lower _ (chunk_mono I J e m u).directed_le]
  refine iSup_congr fun p => ?_
  rw [chunk,put_ell,deg,read_lift I J e m,e.ell,put_ell]

lemma solution (deg : ∀ p, E.deg (j p) = D.deg p) :
    ∃ f : Extension j F G, ∀ x, f.hom (I.inc x) = J.inc (e.hom x) := by
  have h : lift I J e (F.scalar 0) = G.scalar 0 := by
    rw [←I.inc_top,lift_inc I J e m,map_top,J.inc_top]
  let hom : CompleteLatticeHom F G := {
    toFun := lift I J e
    map_sInf' := fun s => by
      rw [sInf_image,sInf_eq_iInf]
      simpa [iInf_subtype] using lift_iInf I J e m cof (fun x : s => x.val)
    map_sSup' := fun s => by
      rw [sSup_image,sSup_eq_iSup]
      simpa [iSup_subtype] using lift_iSup I J e m (fun x : s => x.val)}
  exact ⟨⟨hom,h,lift_cut I J e m cof,lift_ell I J e m deg⟩,lift_inc I J e m⟩

end Hull.BoxLift

lemma ext_full : HasExtLifts := by
  intro D E A B F G j I J m coinit deg e
  refine Hull.BoxLift.solution I J e m ?_ deg
  intro q
  obtain ⟨p,h⟩ := coinit (-q)
  exact ⟨-p,by rw [map_neg]; exact le_neg.mpr h⟩


end OAI.NumberTheory.Langlands.BlochKato.Section
