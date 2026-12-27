module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Local

@[expose] public section
noncomputable section

/-!
# Cubic power: voting

At selector threshold 1/3 the trilinear residual excludes triples
with two very low slots. Each deposit votes for a slot with smallest
fraction. On unbalanced deposits this is exactly matched by a low
cutoff (at least on contributions from outside a balanced input band).
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Cubic

def vote (f : Frac) : Slot := (Finset.univ.exists_min_image f.val Finset.univ_nonempty).choose

lemma vote_le (f : Frac) (i : Slot) : f (vote f) ≤ f i :=
  (Finset.univ.exists_min_image f.val Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ _)

def line (h : ℝ) (I : Band) := (1/3 - 100*h)*I.a

def Balanced (h : ℝ) (f : Frac) := 1/3 - 200*h ≤ f (vote f)

variable {k : Knob} {f : Frac} {I : Band} {i : Slot}

private lemma two_low {j} (ht : k.t = 1/3)
    (ok : k.Allowed f)
    (a : f i < k.t - 20*k.h) (b : f j < k.t - 20*k.h) :
    i = j := by
  have no (c) (h : f (c+1) < k.t - 20*k.h) (g : f (c+2) < k.t - 20*k.h) : False := by
    rcases ok c with r|⟨e,ne,r⟩
    · have s := f.sum
      rw [sum_slot c] at s
      linarith [k.pos]
    rcases slot_cases c e with e'|rfl|rfl
    · exact ne e'
    · exact h.not_ge r
    · exact g.not_ge r
  rcases slot_cases i j with rfl|rfl|rfl
  · rfl
  · specialize no (i+2)
    rw [show i+2+1=i by fin_cases i <;> decide, show i+2+2=i+1 by fin_cases i <;> decide] at no
    exact (no a b).elim
  · specialize no (i+1)
    rw [show i+1+1=i+2 by fin_cases i <;> decide, show i+1+2=i by fin_cases i <;> decide] at no
    exact (no b a).elim

lemma low_votes (ht : k.t = 1/3) (ok : k.Allowed f)
    {r} (n : NearFrac k.h I (f i) r) (h : r ≤ line k.h I) :
    vote f = i := by
  have e : f i - 2*k.h ≤ 1/3 - 100*k.h :=
    le_of_mul_le_mul_right (n.1.trans h) I.pos
  have a : f i < k.t - 20*k.h := by linarith [k.pos]
  exact two_low ht ok ((vote_le f i).trans_lt a) a

variable {h : ℝ} {J : Band} {r : ℝ}

lemma high_balanced (p : 0 < h) (n : NearFrac h I (f (vote f)) r)
    (a : line h I ≤ r) : Balanced h f := by
  have e : 1/3 - 100*h ≤ f (vote f) + 2*h :=
    le_of_mul_le_mul_right (a.trans n.2) I.pos
  unfold Balanced; linarith

lemma Balanced.inside (t : Balanced h f) (p : 0 < h) (w : Spans 3 h I J)
    (n : NearFrac h I (f i) r) : J.a < r ∧ r < J.b := by
  have b (j) : 1/3 - 200*h ≤ f j := le_trans t (vote_le f j)
  have s := f.sum
  rw [sum_slot i] at s
  obtain ⟨a,c⟩ := w
  norm_num at a c
  exact ⟨(a.trans_lt (mul_lt_mul_of_pos_right (by linarith [b i]) I.pos)).trans_le n.1,
    n.2.trans_lt ((mul_lt_mul_of_pos_right (by linarith [b (i+1),b (i+2)]) I.pos).trans_le c)⟩

variable {R : Type} [CommRing R] [Spectra R]

def low (h : ℝ) (I : Band) (i j : Slot) : R →+ R :=
  if j = i then lo (line h I) else .id R

open Spectral
variable [Spectral R]

lemma trim_low (h I i j) (x : R) : Trim (low h I i j x) x := by
  unfold low; split
  · exact .lo _ _
  · exact .refl _

variable {α ι : Type} [Fintype ι] {x : α → R} {frac : ι → Frac} {out}
variable (L : Law k I x frac out) (d : ι) (q : Triple α)

lemma nonwinner_low (ht : k.t = 1/3)
    (ne : vote (frac d) ≠ i)
    (v : Triple R) (hv : ∀ j, Trim (v j) (L.part d j (q j))) :
    L.form d (fun j => low k.h I i j (v j)) = 0 := by
  by_contra nz
  obtain ⟨ok,all⟩ := L.fires _ _ _
    (fun j => (trim_low _ _ _ _ _).trans (hv j)) nz
  obtain ⟨z,hz,n⟩ := all i
  rw [low,_root_.ite_eq_left rfl] at hz
  exact ne (low_votes ht ok n (live_lo hz).2)

lemma winner_low (unbal : ¬ Balanced k.h (frac d))
    (v : Triple R) (hv : ∀ j, Trim (v j) (L.part d j (q j))) :
    L.form d v = L.form d (fun j => low k.h I (vote (frac d)) j (v j)) := by
  refine L.form_eq d q _ _ hv
    (fun j => (trim_low _ _ _ _ _).trans (hv j)) ?_
  intro j z hz n
  rw [low] at hz
  split at hz
  · subst j
    rw [← upper_apply] at hz
    exact unbal (high_balanced k.pos n (live_upper hz).2)
  · simp [live_zero] at hz

lemma balanced_no_gap (bal : Balanced k.h (frac d))
    (w : Spans 3 k.h I J) (ops : Triple (R →+ R))
    (tr : ∀ i v, Trim (ops i v) v) :
    L.form d (fun j => ops j (L.part d j (q j))) =
    L.form d (fun j => ops j (listen J (L.part d j (q j)))) := by
  refine L.form_eq d q _ _ (fun j => tr j _)
    (fun j => (tr j _).trans (.listen _ _)) ?_
  intro j z hz n
  rw [← map_sub] at hz
  obtain ⟨a,b⟩ := bal.inside k.pos w n
  exact (live_rest (tr j _ _ _ hz)).2.elim a.not_ge b.not_ge

omit [Spectral R] in
def delta (J : Band) (ops : Triple (R →+ R)) :=
  L.form d (fun j => ops j (L.part d j (q j))) -
    L.form d (fun j => ops j (listen J (L.part d j (q j))))

lemma vote_rule (ht : k.t = 1/3) (w : Spans 3 k.h I J) (i : Slot) :
    (if vote (frac d) = i then delta L d q J (fun _ => .id R) else 0) =
      delta L d q J (low k.h I i) := by
  unfold delta
  split
  · subst i
    by_cases b : Balanced k.h (frac d)
    · rw [balanced_no_gap L d q b w (fun _ => .id R) (fun _ _ => .refl _),
        balanced_no_gap L d q b w (low k.h I (vote (frac d))) (trim_low _ _ _),sub_self,sub_self]
    · simp only [AddMonoidHom.id_apply]
      exact congrArg₂ (· - ·)
        (winner_low L d q b _ (fun _ => .refl _))
        (winner_low L d q b _ (fun _ => .listen _ _))
  · rename_i ne
    rw [nonwinner_low L d q ht ne (fun j => L.part d j (q j)) (fun _ => .refl _),
      nonwinner_low L d q ht ne (fun j => listen J (L.part d j (q j)))
        (fun _ => .listen _ _), sub_self]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Cubic
