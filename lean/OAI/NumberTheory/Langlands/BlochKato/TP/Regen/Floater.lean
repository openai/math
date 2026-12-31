module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.ReadOp
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-!
# Floating the critical reading test

Abstract part of feedback epicity. The contraction estimate lives on a positive
rectangle, after identifying back to the critical width by `fetch`. Float its
epicity to the requested negative rectangle, via the PP residue for a spare pin.
Only need to hit a given summand (batch singleton).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Studio Fabric DC Function

variable {R : Type} [Ring R]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D}

def Hits {r : D} (m : Op F F ∅ r) (e : Op F F ∅ 0)
    (K : Set D) {s t : D} (h : s+r ≤ t) (i : ℤ) : Prop :=
  ∀ y, ∃ x, ((m.cut (Set.empty_subset K)).map h).H i x =
    ((e.cut (Set.empty_subset K)).diag t).H i y

variable {r : D} {m : Op F F ∅ r} {e : Op F F ∅ 0}

private lemma hits_of_fetch {s t a : D}
    (rw : F.Readway s t a) (h : s+r ≤ t)
    (epic : ∀ y, ∃ x, F.fetch s t a (m.Wmap h x) = Op.Wdiag s e y) :
    Hits m e {a} h 0 := by
  intro z
  obtain ⟨y,rfl⟩ := rw.bij.2 z
  obtain ⟨x,hx⟩ := epic y
  refine ⟨F.castH {a} s x, ?_⟩
  rw [Op.cut_castH, LinearMap.comp_apply, Op.diag, Op.cut_castH,
    ← rw.castH_fetch (m.Wmap h x), hx]
  change F.castH {a} t (F.Wup rw.le (e.Wmap (add_zero _).le y)) = _
  rw [Op.Wmap_post, Op.Wmap_pre]

private lemma raise_square {c : D} {K : Set D} (f : Op F F K c)
    {s t s' t' : D} (h : s+c ≤ t) (h' : s'+c ≤ t')
    (l : s ≤ s') (u : t ≤ t') (j : ℤ) (x) :
    (F.up K u).H j ((f.map h).H j x) =
      (f.map h').H j ((F.up K l).H j x) := by
  have E : (F.up K u).comp (f.map h) = (f.map h').comp (F.up K l) := by
    rw [f.post,f.pre]
  simpa using congrArg (fun g => g.H j x) E

private lemma hit_below {s t a b : D} (crt : F.CRT b a) (h : s+r ≤ t)
    (h' : s+b+r ≤ t+b) {j} (epi : Hits m e {a} h' j) :
    Hits m e {a} h j := by
  have l (u) : u ≤ u+b := le_add_of_nonneg_right crt.left
  have bij (u) := (F.up {a} (l u)).quasi_of_bijective (crt.waive.bij_of _ le_rfl) j
  intro y
  obtain ⟨z,hz⟩ := epi ((F.up {a} (l t)).H j y)
  obtain ⟨x,rfl⟩ := (bij s).2 z
  refine ⟨x,(bij t).1 ?_⟩
  rw [raise_square _ h h' (l s),hz]
  symm
  exact raise_square _ _ _ _ _ _ _

private lemma δcut {a c : D} (ha : 0 ≤ a) (f : Op F F ∅ c)
    {s t : D} (h : s+c ≤ t) (h' : s-a+c ≤ t-a) x :
    (f.map h').H 1 (((F.monic_empty ha).short s).δ 0 1 rfl x) =
      ((F.monic_empty ha).short t).δ 0 1 rfl
        (((f.cut (Set.empty_subset _)).map h).H 0 x) := by
  symm
  refine Short.δ_naturality _ _ _ (f.map h) _ ?_ ?_ ..
  · intro y; rw [f.post_apply, f.pre_apply]
  · intro y; exact (f.cut_res_apply ..).symm


def Hit {r : D} (m : Op F F ∅ r) (e : Op F F ∅ 0)
    {s t} (h : s+r ≤ t) : Prop :=
  ∀ y, ∃ x, (m.map h).H 1 x = (e.diag t).H 1 y

private lemma hit_delta {s t u v a : D} (ha : 0 ≤ a) (hs : u = s-a) (ht : v = t-a)
    (van : (F.slot ∅ t).Van 1) (h : s+r ≤ t) (h' : u+r ≤ v)
    (epi : Hits m e {a} h 0) :
    Hit m e h' := by
  subst u v
  intro y
  obtain ⟨z,rfl⟩ := (((F.monic_empty ha).short t).exact_δ_H 0 1 rfl y).mp (van.elim ..)
  rw [show ({a} : Set D) = insert a ∅ by simp] at epi
  obtain ⟨w,hw⟩ := epi z
  refine ⟨((F.monic_empty ha).short s).δ 0 1 rfl w,?_⟩
  rw [δcut ha m h, hw]
  symm
  exact δcut ha e _ _ _

end


variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {F : Fabric R (Twist P S)} {b : Bed P S B}

theorem hit_float (L : F.Aligned b) (rug : b.rug = 0)
    {r : Twist P S} (m : Op F F ∅ r) (e : Op F F ∅ 0)
    (x : ℕ) {f : P} (nn : 0 ≤ f)
    {s t : Twist P S} (rect : s.2 = 0) (he : t = s + mark x f)
    (neg : b.w s x ≤ 0) (high : ∀ i, i ≠ x → 0 ≤ b.w s i)
    (w : B) (hw : -b.w s x ≤ w)
    (page : ∀ u v p (h : u+r ≤ v), b.Drape x p u v →
      v = u + mark x f → b.w u x = w → (∀ i, i ≠ x → b.w u i = b.w s i) →
      ∀ y, ∃ z, F.fetch u v (mark x p) (m.Wmap h z) = Op.Wdiag u e y)
    (h : s+r ≤ t) :
    Hit m e h := by
  have w0 := (neg_nonneg.mpr neg).trans hw
  obtain ⟨p,hp,hpf,hwp⟩ := L.ok.fresh f w nn w0
  obtain ⟨q,hq,hqp,hwq⟩ := L.ok.fresh p _ hp (neg_nonneg.mpr neg)
  let a : Twist P S := mark x p
  let j : Twist P S := mark x q

  have hs (i) : 0 ≤ b.w (s+a) i := by
    by_cases hix : i = x
    · simpa [hix,a,Bed.w_add,hwp] using neg_le_iff_add_nonneg'.mp hw
    simpa [a,Bed.w_add,hix] using high i hix
  have st : s ≤ t := he ▸ le_add_of_nonneg_right (mark_nonneg.mpr nn)
  have van : (F.slot ∅ (t+a)).Van 1 :=
    L.rect_upper rug (by simp [a,he,rect]) (fun i =>
      (hs i).trans (L.ok.w_mono (add_le_add_left st a) i)) _ (by decide)
  have h0 : s+a+r ≤ t+a := by simpa only [add_right_comm s r] using add_le_add_left h a
  refine hit_delta (a:=a) (mark_nonneg.mpr hp)
    (add_sub_cancel_right s a).symm (add_sub_cancel_right t a).symm van h0 h ?_
  have h1 : s+a+j+r ≤ t+a+j := by
    simpa only [add_right_comm (s+a) r] using add_le_add_left h0 j
  refine hit_below (L.covered x hqp) h0 h1 ?_
  have crit : b.w (s+a+j) x = b.pole p := by
    simp [a,j,Bed.w_add,hwq]
  have shift : t+a+j = s+a+j+mark x f := by rw [he]; ac_rfl
  have drape : b.Drape x p (s+a+j) (t+a+j) :=
    ⟨by simp [a,j,rect], fun i => (hs i).trans (L.ok.w_mono
      (le_add_of_nonneg_right (mark_nonneg.mpr hq)) i), crit, f, shift, hpf⟩
  exact hits_of_fetch (L.readway rug drape) h1 (page _ _ _ _ drape shift
    (crit.trans hwp) (fun i ne => by simp [a,j,Bed.w_add,ne]))

theorem hit_inc (L : F.Aligned b) (rug : b.rug = 0) (e : Op F F ∅ 0)
    (x : ℕ) {f : P} (nn : 0 ≤ f)
    {s t : Twist P S} (rect : s.2 = 0) (he : t = s + mark x f)
    (neg : b.w s x ≤ 0) (high : ∀ i, i ≠ x → 0 ≤ b.w s i)
    (h : s+0 ≤ t) :
    Hit (Op.id F ∅) e h := by
  refine hit_float L rug _ _ x nn rect he neg high _ le_rfl ?_ _
  intro u v p _ hdr _ _ _ y
  refine ⟨Op.Wdiag u e y, ?_⟩
  rw [Op.id_Wmap, (L.readway rug hdr).fetch_Wup]

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
