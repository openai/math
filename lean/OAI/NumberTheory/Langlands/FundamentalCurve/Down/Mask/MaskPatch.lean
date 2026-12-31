module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Mask.MaskDecompose

/-!
# Patches as fractions with denominators from basis masks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED ED.Torsion ED.Code
open scoped Ac

variable [Division] [TorsionData] [Phases]
  {d : Type} [Fintype d] {G : Ac.{0}} {T : Target G} {A : Diagram d G}

namespace Mask

variable {I : Type} [Fintype I]
  {p : Module.Basis I P (d → P)}
  {W V U : Width d} {k l : I → ℕ}
  {f : Mor (A W) (A V)}

structure Rep (p : Module.Basis I P (d → P)) (k : I → ℕ)
    (f : Mor (A W) (A V)) (a : (d → P) → K0) : Prop where
  mem : a ∈ gamma (V + boxWidth p k - W)
  eq : f ≫ₐ A.act V (V + boxWidth p k) (mask p k) = A.act W _ a

def Has (p : Module.Basis I P (d → P)) (f : Mor (A W) (A V)) :=
  ∃ k a, Rep p k f a

lemma Rep.has {a} (r : Rep p k f a) : Has p f := ⟨_,_,r⟩

variable (h : IsPencil T Set.univ A)
  (hd : ∀ i, Denominators A (p i))

include h

lemma Has.neg : Has p f → Has p (-f) := by
  rintro ⟨k,a,r⟩
  exact ⟨k,-a,(gamma _).neg_mem r.mem,by rw [Mor.neg_seq,r.eq,h.act_neg]⟩

lemma Rep.add {g a b} (r : Rep p k f a) (s : Rep p k g b) : Rep p k (f+g) (a+b) :=
  ⟨(gamma _).add_mem r.mem s.mem,by rw [Mor.add_seq,r.eq,s.eq,h.act_add]⟩

variable [TorsionLaws]

lemma read (p : Module.Basis I P (d → P)) {a} (ma : a ∈ gamma (V-W)) :
    Rep p 0 (A.act W V a) a := by
  constructor
  · simpa
  · rw [boxWidth_zero,add_zero,mask_zero,h.act_one,Mor.seq_aid]

variable [InfiniteLaws]

lemma Rep.seq {g : Mor (A V) (A U)} {a b} (r : Rep p k f a) (s : Rep p l g b) :
    Rep p (k+l) (f ≫ₐ g) (a*b) := by
  let x := boxWidth p k
  let y := boxWidth p l
  let Z := U + boxWidth p (k+l)
  have eq : Z = U + (x+y) := by rw [← boxWidth_add]
  have mb : b ∈ gamma (Z - (V+x)) := by
    rw [eq,show U+(x+y)-(V+x) = U+y-V by abel]
    exact s.mem
  have mk {U V} (e : U - V = x) : mask p k ∈ gamma (U - V) := by
    rw [e]; exact mask_mem ..
  have ml : mask p l ∈ gamma (U + y - U) := by
    rw [add_sub_cancel_left]; exact mask_mem ..
  constructor
  · change _ ∈ gamma (Z-W)
    rw [show Z-W = (V+x-W)+(Z-(V+x)) by abel]
    exact gamma_mul r.mem mb
  · have e : Z - (U+y) = x := by rw [eq]; abel
    rw [Mor.seq_assoc,mask_add,mul_comm,h.act_mul ml (mk e),
      ← Mor.seq_assoc g, s.eq, ← h.act_mul s.mem (mk e),
      mul_comm b, h.act_mul (mk (add_sub_cancel_left V x)) mb,
      ← Mor.seq_assoc, r.eq, ← h.act_mul r.mem mb]

lemma Rep.pre {a b} (r : Rep p k f a) (mb : b ∈ gamma (W-U)) :
    Rep p k (A.act U W b ≫ₐ f) (b*a) := by
  simpa using (read h p mb).seq h r

lemma Rep.post {a b} (r : Rep p k f a) (mb : b ∈ gamma (U-V)) :
    Rep p k (f ≫ₐ A.act V U b) (b*a) := by
  rw [mul_comm]
  simpa using r.seq h (read h p mb)

include hd

lemma Rep.eq_of {a} (r : Rep p k f a) {g} (s : Rep p k g a) :
    f = g := by
  apply (mask_iso h hd (d := k) (add_sub_cancel_left ..)).cancel_right.mp
  rw [r.eq,s.eq]

lemma Rep.eq_aid {f : Mor (A W) (A W)} {a} (r : Rep p k f a) (e : mask p k = a) :
    f = aid _ := by
  apply (mask_iso h hd (d := k) (add_sub_cancel_left ..)).cancel_right.mp
  rw [r.eq,Mor.aid_seq,e]

lemma rep_some {a} (ma : a ∈ gamma (V + boxWidth p k - W)) :
    ∃ f : Mor (A W) (A V), Rep p k f a := by
  let e := (mask_iso h hd (d := k) (add_sub_cancel_left V _)).iso
  exact ⟨A.act W _ a ≫ₐ e.inv,ma, show _ ≫ₐ e.hom = _ by simp [Mor.seq_assoc]⟩

lemma Has.ring_mem [Division.Laws] {f : Mor (A W) (A W)} (r : Has p f)
    (R : Subring (Mor (A W) (A W))) (hs : ∀ c, T.scalar c (A W) ∈ R)
    (hr : ∀ i t, ratio A (p i) t W ∈ R) : f ∈ R := by
  obtain ⟨k,a,s⟩ := r
  have he := add_sub_cancel_left W (boxWidth p k)
  obtain ⟨g,hg,e⟩ := polynomial h p.linearIndependent hd R hs hr he
    (f := a) (by simpa using s.mem)
  rwa [s.eq_of h hd (g := g) ⟨s.mem,e.symm⟩]

omit h hd [Division] [TorsionData] [Phases] [TorsionLaws] [InfiniteLaws] in
private lemma short_of [Abel G] {X Y Z : G}
    {f : Mor X Y} {g : Mor Y Z} {r : Mor Y X} {s : Mor Z Y}
    (h : f ≫ₐ g = 0) (hr : f ≫ₐ r = aid _) (hs : s ≫ₐ g = aid _)
    (e : r ≫ₐ f + g ≫ₐ s = aid _) :
    ShortExactA f g := by
  constructor
  · intro a b hab
    rw [← Mor.aid_apply a, ← Mor.aid_apply b, ← hr, Mor.seq_apply, Mor.seq_apply,hab]
  · intro y
    constructor
    · intro hy
      exact ⟨r y,by simpa [hy] using congrArg (fun v : Mor Y Y => v y) e⟩
    · rintro ⟨x,rfl⟩
      rw [← Mor.seq_apply,h,Mor.zero_apply]
  · exact fun z => ⟨s z,by rw [← Mor.seq_apply,hs,Mor.aid_apply]⟩

variable [Division.Laws] [UnaryLaws] [PhaseLaws] [Abel G]

lemma both (W : Width d) (u : d → P) :
    ShortExactA (pinc A W u) (pquo A (W + twice u) u) ∧
    (∃ f g, Has p f ∧ Has p g ∧ pinc A W u ≫ₐ bip.desc f g = aid _) ∧
    (∃ f g, Has p f ∧ Has p g ∧ bip.lift f g ≫ₐ pquo A (W + twice u) u = aid _) := by
  obtain ⟨k,a,ma,b,mb,e⟩ := split_mask p u
  let V := W + twice u
  have r (W) {c} (mc : c ∈ gamma (boxWidth p k - twice u)) :
      ∃ f : Mor (A (W + twice u)) (A W), Rep p k f c :=
    rep_some h hd (by simpa)
  obtain ⟨f,hf⟩ := r W ma
  obtain ⟨g,hg⟩ := r W mb
  obtain ⟨f',hf'⟩ := r V ma
  obtain ⟨g',hg'⟩ := r V mb
  have m0 W : charS u ∈ gamma (W + twice u - W) := by simpa using memS u
  have m1 W : charT u ∈ gamma (W + twice u - W) := by simpa using memT u
  have er : pinc A W u ≫ₐ bip.desc f g = aid _ := by
    rw [pinc,actS,actT,bip.lift_desc]
    exact ((hf.pre h (m0 W)).add h (hg.pre h (m1 W))).eq_aid h hd e
  have es : bip.lift (-g') f' ≫ₐ pquo A V u = aid _ := by
    rw [pquo,actS,actT,bip.lift_desc,Mor.neg_seq,Mor.seq_neg,neg_neg,add_comm (_ ≫ₐ _)]
    exact ((hf'.post h (m0 V)).add h (hg'.post h (m1 V))).eq_aid h hd e
  refine ⟨short_of ?_ er es ?_, ⟨_,_,hf.has,hg.has,er⟩, ⟨_,_,hg'.has.neg h,hf'.has,es⟩⟩
  · rw [pinc,pquo,bip.lift_desc,Mor.seq_neg]
    simp only [actS,actT]
    rw [← h.act_mul (m0 W) (m1 V), ← h.act_mul (m1 W) (m0 V),mul_comm,neg_add_cancel]
  · rw [pinc,pquo]
    simp only [actS,actT]
    apply bip.ext_out
    all_goals
      rw [Mor.seq_add,← Mor.seq_assoc,← Mor.seq_assoc _ (bip.desc (-_) _)]
      apply bip.ext_in <;> simp [Mor.add_seq,Mor.seq_assoc]
    · exact ((hf.post h (m0 W)).add h (hg'.pre h (m1 V))).eq_aid h hd e
    · rw [(hf.post h (m1 W)).eq_of h hd (hf'.pre h (m1 V)),add_neg_cancel]
    · rw [(hg.post h (m0 W)).eq_of h hd (hg'.pre h (m0 V)),add_neg_cancel]
    · rw [add_comm (_ ≫ₐ _)]
      exact ((hf'.pre h (m0 V)).add h (hg.post h (m1 W))).eq_aid h hd e

def patch : Patch A where
  short W u := (both h hd W u).1
  has := Has p
  sec a := by
    rw [← A.act_arEval]
    exact (read h p (arEval_mem a)).has
  id W := by
    rw [← h.act_one]
    exact (read h p (by rw [sub_self]; exact gamma_one)).has
  neg := Has.neg h
  seq := by
    rintro _ _ _ _ _ ⟨_,_,r⟩ ⟨_,_,s⟩
    exact (r.seq h s).has
  frac := by
    rintro W V f ⟨k,a,r⟩
    exact ⟨_,_,_,mask_iso h hd (d := k) (add_sub_cancel_left ..),r.eq⟩
  retract W u := (both h hd W u).2.1
  split W u := by
    rw [← sub_add_cancel W (twice u)]
    exact (both h hd _ u).2.2

end Mask
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
