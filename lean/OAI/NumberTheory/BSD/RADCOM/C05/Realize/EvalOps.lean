module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Eval
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.PP
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Operations on term intervals

This includes a transfer lemma used for sharpness. Given a matrix
comparison X→D←Y of patches with right leg epic, a competitor for Y
can be turned into one for X (simultaneously with respect to all
vertical arrows). Costs: kernel and cokernel on left leg; vertical
cokernel on the right kernel.

Two uses here, for a map P→Q:

* set X=P, D=image, Y=numerator;
* for X=f⁻¹(P.lo), set D=f⁻¹(pullback of Q.lo),
  Y=matrix kernel presenting D.

Thus to reduce intervals to terms to kernels, the costs come from:

* Error=kernel of P→Q (both uses),
* Tail=denominator of Q, resp. kernel of a presentation g of Q.lo
  as image.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Post Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {s t : Finset ℕ} {A : HMat ℕ}
  {P Q : Patch W} {c d : Carrier C} {f g : Ev C.Arr} {u v : Ev C.Cut}

omit [C.Tensor] in
lemma Shot.Valid.weaken {e : Shot} (h : e.Valid W t) (hst : s ⊆ t) : e.Valid W s := by
  cases e with
  | single _ => exact World.On.weaken h hst
  | pair _ _ => exact ⟨World.On.weaken h.1 hst, World.On.weaken h.2 hst⟩

namespace Patch

lemma Valid.mono (h : P.Valid s) (hst : W.Above s t) : P.Valid t :=
  ⟨h.lower.mono hst, h.upper.mono hst, fun k => h.le (k.weaken hst.sub)⟩

lemma Sub.mono (h : P.Sub s u) (hst : W.Above s t) : P.Sub t u :=
  ⟨h.term.mono hst, fun k => h.low (k.weaken hst.sub), fun k => h.high (k.weaken hst.sub)⟩

lemma Map.mono (h : P.Map s f Q) (hst : W.Above s t) : P.Map t f Q :=
  ⟨h.src.mono hst, h.tgt.mono hst, h.mat.mono hst,
    fun k => h.low (k.weaken hst.sub), fun k => h.high (k.weaken hst.sub)⟩

omit [C.Tensor] in
lemma Onto.mono (h : P.Onto s f Q) (hst : W.Above s t) : P.Onto t f Q :=
  fun _ _ _ k => h (k.weaken hst.sub)

def shift (P : Patch W) (A : HMat ℕ) : Patch W :=
  ⟨P.c.shift A, P.lo.shift A, P.hi.shift A⟩

omit [C.Tensor] in
lemma shift_term :
    (term W c u).shift A = term W (c.shift A) (u.shift A) := rfl

omit [C.Tensor] in
lemma shift_valid {r F B} (h : W.Valid s A) (k : W.Test s r F B) :
    W.Test s r F (A+B) :=
  k.withWidth ((h.mono k.axes.sub).add k.valid)

lemma Valid.shift (h : P.Valid s) (ha : W.Valid s A) :
    (P.shift A).Valid s :=
  ⟨h.lower.shift ha, h.upper.shift ha, fun k => h.le (shift_valid ha k)⟩

lemma Map.shift (h : P.Map s f Q) (ha : W.Valid s A) :
    (P.shift A).Map s (f.shift A) (Q.shift A) :=
  ⟨h.src.shift ha, h.tgt.shift ha, h.mat.shift ha,
    fun k => h.low (shift_valid ha k), fun k => h.high (shift_valid ha k)⟩

omit [C.Tensor] in
lemma Onto.shift (h : P.Onto s f Q) (ha : W.Valid s A) :
    (P.shift A).Onto s (f.shift A) (Q.shift A) :=
  fun _ _ _ k => h (shift_valid ha k)

variable [C.Linear KB] [C.Length] [hW : W.Good]
include hW

lemma term_valid (h : Term W s c u) : (term W c u).Valid s :=
  ⟨.bot h.valid, h, fun _ => bot_le⟩

lemma Map.pre_sub (m : P.Map s f Q) (hu : Q.Sub s u) :
    P.Sub s (P.pre f u) :=
  ⟨m.src.upper.inf (hu.term.comap m.mat),
    fun k => le_inf (m.src.le k)
      ((Arr.map_le_iff_le_comap (by rw [(m.mat.on k).src]; exact m.src.lower.le k)).mp
        ((m.low k).trans (hu.low k))),
    fun _ => inf_le_left⟩

lemma Map.post_sub (m : P.Map s f Q) (hu : P.Sub s u) :
    Q.Sub s (Q.post f u) :=
  ⟨(hu.term.map m.mat).sup m.tgt.lower, fun _ => le_sup_right,
    fun k => sup_le (((f _ _ _).map_mono (hu.high k)).trans (m.high k)) (m.tgt.le k)⟩

lemma Map.ker_valid (m : P.Map s f Q) : (P.ker f Q).Valid s :=
  m.src.upto (m.pre_sub m.tgt.bottom)

lemma Map.coker_valid (m : P.Map s f Q) : (P.coker f Q).Valid s :=
  let h := m.post_sub m.src.top
  ⟨h.term, m.tgt.upper, h.high⟩

lemma Valid.cover (h : P.Valid s) :
    ∃ c u f, Kernel W s c u ∧ (term W c u).Map s f P ∧ (term W c u).Onto s f P := by
  obtain ⟨d,v,hd,hv,e⟩ := h.upper.presentation
  exact ⟨_, _, _, hv,
    ⟨term_valid hv.term, h, .fst h.car hd, by simp [term], fun k => (e k).ge⟩,
    fun _ _ _ k => (e k).le.trans le_sup_left⟩

def Covers (s : Finset ℕ) (P Q : Patch W) : Prop :=
  ∃ f, P.Map s f Q ∧ P.Onto s f Q

/-- Specific covering, with tail controlled by a prescribed term. -/
lemma cover_kernel {b : Carrier C}
    (hf : Mat W s c b f) (hg : Mat W s d b g)
    (hu : ∀ ⦃t F A⦄, W.Test s t F A → u t F A = (f t F A).comap (g t F A).im)
    (hv : ∀ ⦃t F A⦄, W.Test s t F A → v t F A = (g t F A).ker) :
    ∃ a z p, Kernel W s a z ∧
      (term W a z).Map s p (term W c u) ∧
      (term W a z).Onto s p (term W c u) ∧
      (term W d v).Covers s ((term W a z).ker p (term W c u)) := by
  let a := c ⊞ d
  let z : Ev C.Cut := fun t F A => ((f t F A).copair (g t F A)).ker
  have hz : Kernel W s a z := (hf.copair hg).kernel
  let p : Ev C.Arr := fun t F A => (c.X W t F A).fst (d.X W t F A)
  have hm {t F A} (k : W.Test s t F A) : u t F A = (p t F A).map (z t F A) := by
    rw [hu k, Arr.comap_im_via_ker ((hf.on k).tgt.trans (hg.on k).tgt.symm),
      (hf.on k).src, (hg.on k).src]
  have m : (term W a z).Map s p (term W c u) :=
    ⟨term_valid hz.term, term_valid ⟨_, _, _, _, hf, hg, hu⟩,
      .fst hf.src hg.src, by simp [term], fun k => (hm k).ge⟩
  let K := (term W a z).ker p (term W c u)
  have hn {t F A} (k : W.Test s t F A) :
      ((c.X W t F A).inr (d.X W t F A)).map (v t F A) = K.hi t F A := by
    let i := (c.X W t F A).inr (d.X W t F A)
    change i.map _ = z t F A ⊓ (p t F A).ker
    rw [show (p t F A).ker = i.im by simp only [p, i, Ob.ker_fst, Ob.im_inr],
      inf_comm, ← Arr.map_comap, hv k]
    dsimp [z, i]
    have h := hf.on k
    have h' := hg.on k
    rwₒ [← Arr.ker_comp, Arr.copair_inr]
  have tv : Kernel W s d v := ⟨_, _, hg, hv⟩
  exact ⟨_, _, _, hz, m, fun _ _ _ k => (hm k).le.trans le_sup_left,
    _, ⟨term_valid tv.term, m.ker_valid, .inr hf.src hg.src,
        by simp [term], fun k => (hn k).le⟩,
    fun _ _ _ k => (hn k).ge.trans le_sup_left⟩

lemma Valid.quotient (h : P.Valid s) :
    ∃ p, (term W P.c P.hi).Map s p P ∧ (term W P.c P.hi).Onto s p P ∧
      (term W P.c P.lo).Covers s ((term W P.c P.hi).ker p P) := by
  let p : Ev C.Arr := fun t F A => (P.c.X W t F A).id
  have m : (term W P.c P.hi).Map s p P :=
    ⟨term_valid h.upper, h, .id h.car, by simp [term],
      fun _ => by rw [Ob.map_id]; exact inf_le_left⟩
  let K := (term W P.c P.hi).ker p P
  have e {t F A} (k : W.Test s t F A) :
      K.hi t F A = (p t F A).map (P.lo t F A) := by
    change P.hi t F A ⊓ ((P.c.X W t F A).id.comap _) = _
    rw [Ob.comap_id, Ob.map_id,
      inf_of_le_left (h.lower.le k), inf_of_le_right (h.le k)]
  refine ⟨p, m, ?_, p,
    ⟨term_valid h.lower, m.ker_valid, .id h.car, by simp [term], fun k => (e k).ge⟩,
    fun _ _ _ k => (e k).le.trans le_sup_left⟩
  intro t F A k
  rw [Ob.map_id]
  exact (le_inf le_rfl (h.upper.le k)).trans le_sup_left

def image (P : Patch W) (f : Ev C.Arr) (Q : Patch W) : Patch W :=
  Q.upto (Q.post f P.hi)

lemma Map.image (m : P.Map s f Q) :
    P.Map s f (P.image f Q) :=
  ⟨m.src, m.tgt.upto (m.post_sub m.src.top), m.mat, m.low, fun _ => le_sup_left⟩

omit hW [C.Tensor] [C.Linear KB] [C.Length] in
lemma onto_image : P.Onto s f (P.image f Q) :=
  fun _ _ _ _ => le_rfl

/-- Transport interval inclusions by preimage. -/
lemma lift_interval (h : P.Valid s) (hf : Mat W s c P.c f)
    (hu : ∀ ⦃t F A⦄, W.Test s t F A → u t F A = (f t F A).comap (P.lo t F A))
    (hv : ∀ ⦃t F A⦄, W.Test s t F A → v t F A = (f t F A).comap (P.hi t F A)) :
    let X := term W c u
    let Y := term W c v
    ∃ i, X.Map s i Y ∧ ∀ ⦃e : Shot⦄, e.Valid W s →
      (X.ker i Y).wt e = 0 ∧ (X.coker i Y).wt e ≤ P.wt e := by
  intro X Y
  have tx := (h.lower.comap hf).congr (fun _ _ _ k => (hu k).symm)
  have ty := (h.upper.comap hf).congr (fun _ _ _ k => (hv k).symm)
  let i : Ev C.Arr := fun t F A => (c.X W t F A).id
  refine ⟨i, ⟨term_valid tx, term_valid ty, .id hf.src, by simp [X,Y,term], ?_⟩, ?_⟩
  · intro t F A k
    change (i t F A).map (u t F A) ≤ v t F A
    rw [Ob.map_id, hu k, hv k]
    exact inf_le_left.trans ((f t F A).comap_mono (h.le k))
  intro e he
  constructor
  · have eq := he.eq (X := c.X W) (u := (X.ker i Y).hi) (v := ⊥)
      (fun t F A _ => by simp [ker, upto, X, Y, term, pre, i])
    rw [wt]
    change len (e.cut (c.X W) _) - len (e.cut (c.X W) ⊥) = _
    rw [eq, sub_self]
  · have hlow : e.cut (c.X W) (X.coker i Y).lo =
        (e.arr f).comap (e.cut (P.c.X W) P.lo) := by
      rw [he.comap hf]
      refine he.eq ?_
      intro t F A k
      change (i t F A).map (u t F A) ⊔ ⊥ = _
      rw [sup_bot_eq, Ob.map_id, inf_of_le_left (tx.le k), hu k]
    have hhi : e.cut (c.X W) v =
        (e.arr f).comap (e.cut (P.c.X W) P.hi) := by
      rw [he.comap hf]
      exact he.eq hv
    have incl := he.le (X := P.c.X W) (fun _ _ _ k => h.le k)
    have j := (e.arr f).gap_comap_le (e.cut (P.c.X W) P.hi) (e.cut (P.c.X W) P.lo)
    rw [gap_eq, gap_eq, inf_of_le_right incl, inf_of_le_right ((e.arr f).comap_mono incl)] at j
    change len (e.cut (c.X W) v) - len (e.cut (c.X W) (X.coker i Y).lo) ≤ _
    rw [hhi, hlow]
    exact j

/-- Pass a competitor through a comparison diagram, with two error terms. -/
def Transfer (s : Finset ℕ) (X Y Error Tail : Patch W) : Prop :=
  ∀ ⦃t v⦄, W.Above s t → Y.Sub t v → ∃ u, X.Sub t u ∧
    ∀ ⦃a : Vertical W⦄, a.Valid t →
      X.miss a u ≤ Y.miss a v + Tail.co a + Error.wt a.src + Error.wt a.tgt

lemma transfer {X Y D Error Tail : Patch W}
    (l : X.Map s f D) (r : Y.Map s g D) (epi : Y.Onto s g D)
    (tail : Tail.Covers s (Y.ker g D))
    (err : ∀ ⦃e : Shot⦄, e.Valid W s →
      (X.coker f D).wt e ≤ Error.wt e ∧ (X.ker f D).wt e ≤ Error.wt e) :
    X.Transfer s Y Error Tail := by
  obtain ⟨i, mi, ei⟩ := tail
  intro t v st hv
  have sub := (r.mono st).post_sub hv
  refine ⟨_, (l.mono st).pre_sub sub, ?_⟩
  intro a ha
  exact ((l.mono st).pull ha sub).trans (add_le_add
    (add_le_add (((r.mono st).push (epi.mono st) ha hv).trans
      (add_le_add le_rfl ((mi.mono st).onto_co (ei.mono st) ha)))
      (err (ha.source.weaken st.sub)).1) (err (ha.target.weaken st.sub)).2)

/-- Pass from a term to a general patch. -/
lemma Map.transfer_interval (m : P.Map s f Q) :
    ∃ z, Term W s Q.c z ∧
      P.Transfer s (term W Q.c z) (P.ker f Q) (term W Q.c Q.lo) := by
  obtain ⟨p, r, epi, tail⟩ := m.image.tgt.quotient
  refine ⟨_, m.image.tgt.upper, transfer m.image r epi tail ?_⟩
  intro e he
  refine ⟨?_, le_rfl⟩
  rw [m.image.wt_coker he, (m.image.seg he).c_zero (m.image.onto onto_image he)]
  exact m.ker_valid.wt_nonneg he

/-- Pass from a matrix kernel to a term. -/
lemma Map.transfer_term {i} (m : P.Map s i Q) (hP : P.hi = P.c.full W)
    (hf : Mat W s c P.c f) (hg : Mat W s d Q.c g)
    (hQ : ∀ ⦃t F A⦄, W.Test s t F A → Q.lo t F A = (g t F A).im)
    (hu : ∀ ⦃t F A⦄, W.Test s t F A → u t F A = (f t F A).comap (P.lo t F A))
    (hv : ∀ ⦃t F A⦄, W.Test s t F A → v t F A = (g t F A).ker) :
    ∃ a z, Kernel W s a z ∧
      (term W c u).Transfer s (term W a z) (P.ker i Q) (term W d v) := by
  obtain ⟨a,z,p,hz,r,epi,tail⟩ := cover_kernel (m.mat.comp hf) hg (fun _ _ _ _ => rfl) hv
  obtain ⟨j,l,err⟩ := lift_interval m.ker_valid hf hu
    (v := fun t F A => (i t F A ⊚ f t F A).comap (g t F A).im) (by
      intro t F A k
      change _ = (f t F A).comap (P.hi t F A ⊓ (i t F A).comap (Q.lo t F A))
      rw [hP, Carrier.full_apply, ← (m.mat.on k).src,
        inf_of_le_right ((i t F A).comap_le_full _), hQ k,
        Arr.comap_comp ((hf.on k).tgt.trans (m.mat.on k).src.symm)])
  exact ⟨_, _, hz, transfer l r epi tail fun _ e =>
    ⟨(err e).2, (err e).1.trans_le (m.ker_valid.wt_nonneg e)⟩⟩

end Patch
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
