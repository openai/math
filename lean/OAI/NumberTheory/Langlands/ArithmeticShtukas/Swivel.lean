module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rotates
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Double
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Bellows

/-! Alias twin relation at a Galois lock. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open EN ArithmeticIntersections Arith FundamentalCurve WireSys

variable {K : LabelKit} {B : Base} {N : Sky K B.R} {E : GField}

private lemma forall_stable {ι : Type*} {r : ι → Duple N.gen}
    (h : ∀ i, (r i).Stable N.height) :
    Duple.Stable (fun A x y => ∀ i, r i A x y) N.height where
  closed A := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => (h i).closed A)
  clear hx i := (h i).clear hx
  dilate hx u hu i := (h i).dilate (hx i) u hu
  tens hx hy i := (h i).tens (hx i) (hy i)
  push g hx i := (h i).push g (hx i)
  interp hx hy u hu i := (h i).interp (hx i) (hy i) u hu
  erase hx i := (h i).erase (fun ε hε => by
    obtain ⟨c,y,y',hy,d⟩ := hx ε hε
    exact ⟨c,y,y',hy i,d⟩)

-- See also LockProof.
private lemma flat_wave {A} {x : State N.gen A} (hx : N.height x = 0) :
    Horizontal.Wave B N E (fun _ => x) := by
  refine ⟨continuous_const, ?_, ?_, 1, one_pos, ?_⟩
  · exact fun _ he => ⟨1, one_pos, fun _ _ _ => by simpa using he.le⟩
  · intro _ ε he
    exact .of_forall (fun _ => ⟨x, by simpa using he.le, hx.trans_le (EReal.coe_nonneg.mpr he.le)⟩)
  · intro _ η hη
    refine ⟨1, one_pos, fun ε he => .of_forall (fun _ W hw => ?_)⟩
    have : W = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨_,h⟩ := (hw p hp).2
      rw [Horizontal.lagGap, dist_self, zero_div] at h
      exact hη.not_gt h)
    rw [this, Finset.sum_empty]
    exact he.le

variable [HaveSun] [B.R.Full]
variable {T : Tower B} [T.ProductLaws]
variable {L : T.Lock} {G : GLift N}

@[expose]
def swivel (G : GLift N) (L : T.Lock) (σ : Gal(E/ℚ)) : Duple N.gen :=
  fun A x y =>
    ∀ k : {k | GalCompact.artin T.K E k = σ},
      G.Double L.ambient (L.ambient.comp (L.shift (1,k))) A x y

lemma swivel.archive {A x y} {k : T.K}
    (h : swivel G L (GalCompact.artin T.K E k) A x y)
    {t a} (hx : G.Archive L x t a) : G.Archive L y t ((L.shift (1,k)).flag a) := by
  obtain ⟨b,hb,hb'⟩ := h ⟨k,rfl⟩ t
  have := L.ambient.isometry_flag.injective (hx.trans hb.symm)
  subst b
  rw [Emb.comp_flag] at hb'
  exact hb'

variable [T.D.sub.sys.Complete]

omit [HaveSun] in
lemma incl_shift_flag {X} (z : T.Z) (a : L.unary.Flag X) :
    L.unarySub.incl.flag ((L.shift z).flag a) =
      (T.D.action.act z).flag (L.unarySub.incl.flag a) := by
  ext r
  simp only [Emb.ge_flag]
  exact L.incl_shift ..

lemma swivel.wave (rh : Rotates T G) (hh : Horizontal B N E (G.InSub L.ambient.range))
    {A} {x : TimeGroup Gal(E/ℚ) → State N.gen A}
    (w : Horizontal.Wave B N E x) (σ) :
    swivel G L σ A (x 1) (x (1, σ)) := by
  rintro ⟨k,rfl⟩ t
  obtain ⟨a,ha⟩ := GLift.has_archive (hh.wave w 1) t
  refine ⟨a,ha,?_⟩
  obtain ⟨b,hb⟩ := rh t E x w
  have h1 := hb 1
  have one : (T.D.action.act 1).flag b = b := by
    ext r
    simp
  rw [one, map_one] at h1
  unfold GLift.Archive Tower.Lock.ambient at ha
  rw [Emb.comp_flag] at ha
  have e := T.D.sub.incl.isometry_flag.injective (ha.trans h1.symm)
  rw [Emb.comp_flag, Tower.Lock.ambient, Emb.comp_flag, incl_shift_flag, e]
  exact hb (1,k)

lemma swivel.twins [IsCone N.gen] (rh : Rotates T G)
    (hh : Horizontal B N E (G.InSub L.ambient.range)) :
    Twins B N E (swivel G L) where
  wave := swivel.wave rh hh
  stable σ := forall_stable fun k =>
    GLift.stable_double hh fun hx => swivel.wave rh hh (flat_wave hx) σ k

end OAI.NumberTheory.Langlands.ArithmeticShtukas
