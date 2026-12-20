module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.EvalOps

/-!
# Triple principle

A left exact triple of shots. On matrix kernels it remains left exact.
To get exactness on all intervals it suffices to check the Euler
characteristic vanishes on all terms. And asymptotically.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Post Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} {W : World T C} {s : Finset ℕ}
  {P : Patch W} {c : Carrier C} {u : Ev C.Cut}

/-- Consecutive verticals. -/
structure Triple (_W : World T C) where
  src : Shot
  mid : Shot
  tgt : Shot
  f : Carrier C → C.Arr
  g : Carrier C → C.Arr

section
variable [C.Tensor]

lemma Vertical.Valid.kernel_comap {a : Vertical W} (h : a.Valid s)
    (m : ∀ ⦃c : Carrier C⦄, c.Valid W s → (a.a c).Mono) (k : Kernel W s c u) :
    (a.a c).comap (a.tgt.cut (c.X W) u) = a.src.cut (c.X W) u := by
  obtain ⟨d,f,hf,e⟩ := k
  have E {x : Shot} (v : x.Valid W s) : x.cut (c.X W) u = (x.arr f).ker :=
    (v.eq e).trans (v.ker hf).symm
  rw [E h.source, E h.target,
      ← Arr.ker_comp ((h.on hf.src).tgt.trans (h.target.mat_on hf).src.symm),
      h.comm hf,
      (m hf.tgt).ker_comp ((h.source.mat_on hf).tgt.trans (h.on hf.tgt).src.symm)]

lemma Patch.h_term [C.Length] (a : Vertical W) :
    (term W c u).h a = len (a.src.cut (c.X W) u ⊓ (a.a c).ker) := by
  simp [h, Seg.h, seg, term, Seg.ker, Shot.cut_bot]

end

namespace Triple

def fst (r : Triple W) : Vertical W := ⟨r.src,r.mid,r.f⟩
def snd (r : Triple W) : Vertical W := ⟨r.mid,r.tgt,r.g⟩

variable [C.Tensor]

structure Valid (s : Finset ℕ) (r : Triple W) : Prop where
  fst : r.fst.Valid s
  snd : r.snd.Valid s
  mono {c : Carrier C} : c.Valid W s → (r.f c).Mono
  exact {c : Carrier C} : c.Valid W s → Exact (r.f c) (r.g c)

variable {r : Triple W}

lemma Valid.kernel_exact (h : r.Valid s) (k : Kernel W s c u) :
    (r.f c).map (r.src.cut (c.X W) u) = r.mid.cut (c.X W) u ⊓ (r.g c).ker := by
  have e := h.fst.kernel_comap (fun _ => h.mono) k
  dsimp [Triple.fst] at e
  rw [← e, Arr.map_comap, (h.exact k.valid).eq, inf_comm]

variable [C.Length]

/-- Euler characteristic of a triple. -/
def chi (r : Triple W) (P : Patch W) : ℝ :=
  P.wt r.src - P.wt r.mid + P.wt r.tgt

/-- Numerical lex defect (left + middle). -/
def defect (r : Triple W) (P : Patch W) : ℝ :=
  P.h r.fst + (P.h r.snd - (P.wt r.src - P.h r.fst))

namespace Valid

lemma kernel (h : r.Valid s) (k : Kernel W s c u) :
    (Patch.term W c u).h r.snd = (Patch.term W c u).wt r.src := by
  rw [Patch.wt_term, Patch.h_term]
  dsimp [Triple.snd]
  rw [← h.kernel_exact k, (h.mono k.valid).len_map]
  have on := h.fst.on k.valid
  dsimp [Triple.fst] at on
  rw [on.src, ← Shot.cut_full]
  exact h.fst.source.le (fun _ _ _ x => k.le x)

lemma snd_sub (h : r.Valid s) (p : P.Valid s) :
    P.h r.snd - P.wt r.src = P.co r.snd - r.chi P := by
  rw [p.euler h.snd]
  dsimp [Patch.euler, chi, Triple.snd]
  ring

lemma defect (h : r.Valid s) (p : P.Valid s) :
    r.defect P = 2 * P.h r.fst + P.co r.snd - r.chi P := by
  rw [Triple.defect, sub_sub_eq_add_sub, add_sub_right_comm, h.snd_sub p]
  ring

/-- Left defect bounded by middle defect of denominator. -/
lemma fst_le (h : r.Valid s) (p : P.Valid s) :
    P.h r.fst ≤ (Patch.term W P.c P.lo).h r.snd - (Patch.term W P.c P.lo).wt r.src := by
  rw [Patch.h_term, Patch.wt_term]
  let x := (P.seg r.src).ker (r.f P.c) (P.seg r.mid)
  have le : x ≤ (r.f P.c).src.full := inf_le_right.trans (Arr.comap_le_full ..)
  change len x - _ ≤ _
  rw [← (h.mono p.car).len_map le]
  exact sub_le_sub (len_mono (le_inf Seg.map_ker
    ((Arr.map_le_im _ _).trans (h.exact p.car).eq.le))) le_rfl

end Valid

variable [C.Linear KB] [hW : W.Good]
include hW

lemma snd_bound (p : P.Valid s) :
    ∃ Q : Patch W, Q.Valid s ∧
      ∀ ⦃r : Triple W⦄, r.Valid s → P.co r.snd ≤ r.chi Q := by
  obtain ⟨_, _, _, k, m, epi⟩ := p.cover
  refine ⟨_, m.src, ?_⟩
  intro r h
  refine (m.onto_co epi h.snd).trans (sub_nonpos.mp ?_)
  rw [← h.snd_sub m.src, h.kernel k, sub_self]

namespace Valid

lemma zero_co (h : r.Valid s) (p : P.Valid s)
    (z : ∀ ⦃Q : Patch W⦄, Q.Valid s → r.chi Q = 0) : P.co r.snd = 0 := by
  obtain ⟨_,q,w⟩ := snd_bound p
  exact le_antisymm ((w h).trans_eq (z q)) (p.co_nonneg h.snd)

lemma zero_h (h : r.Valid s) (p : P.Valid s)
    (z : ∀ ⦃Q : Patch W⦄, Q.Valid s → r.chi Q = 0) : P.h r.fst = 0 := by
  have q := Patch.term_valid p.lower
  apply le_antisymm ((h.fst_le p).trans ?_) (p.h_nonneg h.fst)
  rw [h.snd_sub q, h.zero_co q z, z q, sub_self]

lemma zero_defect (h : r.Valid s) (p : P.Valid s)
    (z : ∀ ⦃Q : Patch W⦄, Q.Valid s → r.chi Q = 0) : r.defect P = 0 := by
  rw [h.defect p, h.zero_h p z, h.zero_co p z, z p]; ring

end Valid

open Filter Topology

structure Vanish (s : Finset ℕ) (t : ℕ → Triple W) : Prop where
  valid (n) : (t n).Valid s
  chi {Q : Patch W} : Q.Valid s → Tendsto (fun n => (t n).chi Q) atTop (𝓝 0)

namespace Vanish
variable {t : ℕ → Triple W}

lemma co (v : Vanish s t) (p : P.Valid s) :
    Tendsto (fun n => P.co (t n).snd) atTop (𝓝 0) := by
  obtain ⟨_,q,w⟩ := snd_bound p
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (v.chi q)
    (fun n => p.co_nonneg (v.valid n).snd) (fun n => w (v.valid n))

lemma h (v : Vanish s t) (p : P.Valid s) :
    Tendsto (fun n => P.h (t n).fst) atTop (𝓝 0) := by
  have q := Patch.term_valid p.lower
  have w := (v.co q).sub (v.chi q)
  rw [sub_self] at w
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w
    (fun n => p.h_nonneg (v.valid n).fst)
    (fun n => ((v.valid n).fst_le p).trans_eq ((v.valid n).snd_sub q))

lemma defect (v : Vanish s t) (p : P.Valid s) :
    Tendsto (fun n => (t n).defect P) atTop (𝓝 0) := by
  simpa only [(v.valid _).defect p, mul_zero, add_zero, sub_zero]
    using (((v.h p).const_mul 2).add (v.co p)).sub (v.chi p)

end Vanish
end Triple

/-- Single-shot naturality. -/
abbrev Loc.Flow [C.Tensor] (W : World T C) (s : Finset ℕ)
    (p : Loc) (a : Carrier C → C.Arr) (q : Loc) : Prop :=
  Vertical.Valid (W := W) s ⟨.single p, .single q, a⟩

namespace Loc.Flow

variable [C.Tensor] {p q r : Loc} {a b : Carrier C → C.Arr}

lemma pair (h : p.Flow W s a q) (k : p.Flow W s b r) :
    Vertical.Valid (W := W) s ⟨.single p, .pair q r, fun c => (a c).pair (b c)⟩ := by
  refine ⟨h.source, ⟨h.target,k.target⟩, fun hc => (h.on hc).pair (k.on hc), ?_⟩
  intro c d f hf
  have u := h.on hf.src
  have v := k.on hf.src
  have w := h.on hf.tgt
  have x := k.on hf.tgt
  have y := h.target.mat_on hf
  have z := k.target.mat_on hf
  have e := h.comm hf
  have g := k.comm hf
  dsimp [Shot.obj, Shot.arr] at u v w x y z e g ⊢
  rwₒ [Arr.plus_pair, Arr.pair_comp, e, g]

lemma spin (h : p.Flow W s a r) (k : q.Flow W s b r) :
    Vertical.Valid (W := W) s ⟨.pair p q, .single r, fun c => (-a c).copair (b c)⟩ := by
  refine ⟨⟨h.source,k.source⟩, h.target, fun hc => (h.on hc).neg.copair (k.on hc), ?_⟩
  intro c d f hf
  have u := h.on hf.src
  have v := k.on hf.src
  have w := h.on hf.tgt
  have x := k.on hf.tgt
  have y := h.source.mat_on hf
  have z := k.source.mat_on hf
  have e := h.comm hf
  have g := k.comm hf
  dsimp [Shot.obj, Shot.arr] at u v w x y z e g ⊢
  rwₒ [Arr.comp_copair, Arr.copair_plus, Arr.comp_neg, Arr.neg_comp, e, g]

end Loc.Flow

namespace Triple

/-- Pencil-like triple. -/
def fork (W : World T C) (p q r t : Loc) (i j k l : Carrier C → C.Arr) : Triple W :=
  ⟨.single p, .pair q r, .single t, fun c => (i c).pair (j c), fun c => (-k c).copair (l c)⟩

lemma valid_fork [C.Tensor] {p q r t : Loc} {i j k l : Carrier C → C.Arr}
    (hi : p.Flow W s i q) (hj : p.Flow W s j r) (hk : q.Flow W s k t) (hl : r.Flow W s l t)
    (m : ∀ ⦃c : Carrier C⦄, c.Valid W s → IsPullback (i c) (j c) (k c) (l c)) :
    (fork W p q r t i j k l).Valid s :=
  ⟨hi.pair hj, hk.spin hl, fun hc => (m hc).mono, fun hc => (m hc).exact⟩

end Triple
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
