module

public import OAI.NumberTheory.Langlands.DG.SeqRealize
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Stalling double sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {R D : DGCat.{0}} {k : ℕ → ℕ}

section

variable {X Y Z : Diag seq (seq ⤇ R)}

/-- The columns of Y are compared with X isomorphically on longer and
longer prefixes, and on corresponding tails with the columns of Z
which are constant. -/
structure Stall (k : ℕ → ℕ) (p : Y ⟶ X) (q : Y ⟶ Z) : Prop where
  stop : IsConst Z
  head : ∀ i j : ℕ, i ≤ k j → IsIso (atV (atV p i) j)
  tail : ∀ i j : ℕ, k j ≤ i → IsIso (atV (atV q i) j)

lemma vert_col (f : X ⟶ Y) (i j : ℕ) :
    IsIso (atV (atV f i) j) ↔ IsIso (atV (((vert R j).post seq).h.map f) i) := by
  rw [atV_post]
  rfl

lemma stall_swap (f : X ⟶ Y) (i j : ℕ) :
    IsIso (atV (atV ((swapDiag seq seq R).h.map f) i) j) ↔ IsIso (atV (atV f j) i) := by
  rw [vert_col]
  have tst := post_vert_swap_prop (fun v => IsIso (atV v i)) f j
  exact tst

lemma exists_stall [Stable R] (X : Diag seq (seq ⤇ R)) (m : Monotone k) :
    ∃ Y Z, ∃ p : Y ⟶ X, ∃ q : Y ⟶ Z, Stall k p q := by
  have s : Function.Surjective (swapDiag seq seq R).h.obj := obj_swap_surjective
  obtain ⟨X,rfl⟩ := s X
  obtain ⟨_,_,p,q,z,h,t⟩ := stall X m
  exact ⟨_,_,(swapDiag seq seq R).h.map p,(swapDiag seq seq R).h.map q,Flat.swap z,
    fun i j e => (stall_swap p i j).mpr (h j i e),
    fun i j e => (stall_swap q i j).mpr (t j i e)⟩

lemma stall_post (J : Enh R D) (f : X ⟶ Y) (i j : ℕ)
    (h : IsIso (atV (atV f i) j)) :
    IsIso (atV (atV (((J.post seq).post seq).h.map f) i) j) := by
  rw [atV_post_enh]
  change IsIso (atV ((J.post seq).h.map (atV f i)) j)
  rw [atV_post_enh]
  exact J.h.map_isIso _

variable {p : Y ⟶ X} {q : Y ⟶ Z}

lemma Stall.comp (s : Stall k p q) (J : Enh R D) :
    Stall k (((J.post seq).post seq).h.map p) (((J.post seq).post seq).h.map q) where
  stop := s.stop.comp _
  head i j e := stall_post _ _ _ _ (s.head i j e)
  tail i j e := stall_post _ _ _ _ (s.tail i j e)

lemma Stall.colim [Stable R] (s : Stall k p q) : IsColim q := by
  apply isColim_pointwise
  intro j
  exact isColim_of_tail (s.stop.post _)
    ⟨k j,fun i h => (vert_col q i j).mp (s.tail i j h)⟩

end

open Filter

variable [Stable D]

/-- Eventually an isomorphism on vertices. -/
def Tail {C : DGCat} {X Y : Diag seq C} (f : X ⟶ Y) : Prop :=
  ∀ᶠ i : ℕ in atTop, IsIso (atV f i)

lemma Stall.eventually {X Y Z : Diag seq (seq ⤇ R)} {p : Y ⟶ X} {q : Y ⟶ Z}
    (s : Stall k p q) (t : Tendsto k atTop atTop) (i) : Tail (atV p i) :=
  (t.eventually (eventually_ge_atTop i)).mono (fun _ h => s.head i _ h)

lemma Tail.colim {A B A' B' : Diag seq D} {p : A ⟶ B} {q : A' ⟶ B'}
    {u : A ⟶ A'} {v : B ⟶ B'} (t : Tail p)
    (a : IsColim u) (b : IsColim v) (e : p ≫ v = u ≫ q) : IsIso q := by
  obtain ⟨_,_,r⟩ := (seq ⤇ D).triCat.cone p
  have c : IsColim (u ≫ q) := by
    rw [← e]
    refine ⟨b.isConst,fun Z z => ?_⟩
    have h : Test p Z := (r.lorth_cone stable_isConst).mp (null_cone r (eventually_atTop.1 t)) Z z
    exact (h.comp_iff _).mpr (b.universal _ z)
  obtain ⟨g,h⟩ := a.uniq c
  have : g.hom = q := (a.universal _ b.isConst).1 h
  rw [← this]
  infer_instance

variable {S : Diag seq R → Prop} {j : Enh R D}

lemma ScriptCone.tail (c : ScriptCone S j) {x y : (Scripts S).Obj} {v : x ⟶ y}
    (t : Tail ((perform S j).h.map v)) : IsIso (c.apex.h.map v) := by
  have : IsIso (c.Y.h.map v) := t.colim (c.colim x) (c.colim y) (atV_nat c.u v)
  unfold apex
  rw [DGCat.Obj.comp_h, Strict.enh_h]
  exact (vertZero D).h.map_isIso _

variable {X Y Z : Diag seq (Scripts S)} {p : Y ⟶ X} {q : Y ⟶ Z}

lemma send_pointwise {U V : Enh R (seq ⤇ D)} (u : U ⟶ V) (col : ∀ i, IsColim (atV u i))
    {Y Z : Diag seq R} {q : Y ⟶ Z} (z : IsConst Z) (h : Send U q) :
    Send ((vertZero D).enh.comp V) q := by
  rw [send_comp]
  unfold Send
  rw [Strict.enh_post, Strict.enh_h]
  have f := fubini (PreOn_sq u q)
    (fun i => (PreOn_atV IsColim Y u i).mpr (col _))
    h (z.comp V) (fun i => (col (Z.ob i)).isConst)
  have g := f.trans (PreOn_atV IsColim Z u (0:ℕ))
  exact g.mpr (col _)

lemma ScriptCone.send (c : ScriptCone S j) (z : IsConst Z) (h : Send (perform S j) q) :
    Send c.apex q :=
  send_pointwise c.u c.colim z h

lemma ScriptCone.send_stall (c : ScriptCone S j) (t : Tendsto k atTop atTop)
    (s : Stall k (((inputs S).post seq).h.map p) (((inputs S).post seq).h.map q)) :
    IsIso ((c.apex.post seq).h.map p) ∧ IsConst Z ∧ Send c.apex q := by
  have z : IsConst Z := by
    have := ((seq ⤇ R).ι_qff S).full
    have := ((seq ⤇ R).ι_qff S).faithful
    intro i
    have h : IsIso ((((inputs S).post seq).obj Z).step i) := s.stop i
    rw [Strict.post_step] at h
    exact isIso_of_reflects_iso _ (inputs S).h
  have r : Stall k (((perform S j).post seq).h.map p) (((perform S j).post seq).h.map q) := by
    unfold perform
    rw [DGCat.Obj.comp_post, DGCat.Obj.comp_h, Strict.enh_post, Strict.enh_h]
    exact s.comp j
  refine ⟨isIso_of_atV _ (fun i => ?_), z, c.send z r.colim⟩
  have h := r.eventually t i
  rw [atV_post_enh] at h ⊢
  exact c.tail h

end OAI.NumberTheory.Langlands.DG.seq
