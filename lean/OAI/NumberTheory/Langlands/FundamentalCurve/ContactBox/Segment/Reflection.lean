module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Segment.Meeting

/-!
# Gluing two leaves hosted in the total segment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


namespace Segment

open Set

variable {H c d : ℝ} {F : Type} {S L R : Segment H}

namespace Leaf

/-- Joint level set. -/
def level [Fintype F] (A : Leaf F S c) (B : Leaf F S d) (t) :=
  Finset.univ.sup fun i =>
    A.flag i ⊓ B.flag i ⊓ S.bar (t - (A.price i + B.price i))

end Leaf

namespace Sewn

variable (T : Sewn L R S)

lemma left_le {x y} : T.left x ≤ T.left y ↔ x ≤ y := by
  rw [← gap_eq_zero, T.left_gap, gap_eq_zero]

lemma left_injective : Function.Injective T.left :=
  fun _ _ e => le_antisymm (T.left_le.mp e.le) (T.left_le.mp e.ge)

lemma left_crop {a} (ha : 0 ≤ a) (x) :
    T.left (L.crop a x) = S.crop a (T.left x) := by
  rw [← T.zip_left,T.crop_left ha,T.zip_left]

lemma left_density (x) : S.density (T.left x) = L.density x := by
  rw [Segment.density,T.left_rank]; rfl

lemma pure_left {x} (h : S.Pure (T.left x)) : L.Pure x := by
  intro a ha
  rw [← T.left_gap,T.left_bar,h a ha,T.left_density]

lemma left_compl {x y} (h : IsCompl (T.left x) (T.left y)) : IsCompl x y := by
  constructor
  · rw [disjoint_iff]
    apply T.left_injective
    rw [map_inf,h.inf_eq_bot,map_bot]
  · rw [codisjoint_iff]
    apply T.left_injective
    rw [map_sup,h.sup_eq_top,map_top]

/-- Action left-resident. -/
def Lives (f : End S.W) :=
  ∃ g : End L.W, ∀ x y, f.img (T.zip x y) = T.zip (g.img x) y

lemma lives_one : T.Lives 1 := ⟨1,fun _ _ => rfl⟩

lemma lives_proj (P : Proj S.W) (ha : P.A ∈ range T.left) (hk : P.K ∈ range T.left) :
    T.Lives P.op := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨k,hk⟩ := hk
  let Q : Proj L.W := ⟨a,k,T.left_compl (by rw [ha,hk]; exact P.compl)⟩
  exact ⟨Q.op,T.zip_proj Q P ha hk⟩

lemma Lives.mul {T : Sewn L R S} {f g} (h : T.Lives f) (k : T.Lives g) :
    T.Lives (f*g) := by
  obtain ⟨f',hf⟩ := h
  obtain ⟨g',hg⟩ := k
  exact ⟨f'*g',fun x y => by rw [End.mul_img,hg,hf]; rfl⟩

structure Hosts (A : Leaf F S c) (q : A.Overlay) : Prop where
  d : A.mask.d ∈ range T.left
  j : A.mask.j ∈ range T.left
  flag i : A.flag i ∈ range T.left
  lives : T.Lives q.e

lemma reflect {A : Leaf F S c} {q : A.Overlay} (h : T.Hosts A q) :
    ∃ (C : Leaf F L c) (p : C.Overlay),
      T.left C.mask.d = A.mask.d ∧
      (∀ i, T.left (C.flag i) = A.flag i) ∧
      C.price = A.price ∧
      ∀ x y, q.e.img (T.zip x y) = T.zip (p.e.img x) y := by
  obtain ⟨d,ed⟩ := h.d
  obtain ⟨j,ej⟩ := h.j
  choose f ef using h.flag
  let m : L.Mask :=
    { d := d
      j := j
      split := T.left_compl (by rw [ed,ej]; exact A.mask.split)
      pure := T.pure_left (by rw [ed]; exact A.mask.pure)
      junk := T.pure_left (by rw [ej]; exact A.mask.junk)
      pos := by rw [← T.left_density,ed]; exact A.mask.pos }
  let C : Leaf F L c :=
    { nonneg := A.nonneg
      mask := m
      flag := f
      pure i := T.pure_left (by rw [ef]; exact A.pure i)
      le i := T.left_le.mp (by change _ ≤ T.left d; rw [ef,ed]; exact A.le i)
      price := A.price
      good := A.good
      win := by
        obtain ⟨i,hi,e⟩ := A.win
        exact ⟨i,hi,T.left_injective ((ef i).trans (e.trans ed.symm))⟩ }
  have part (t i) : T.left (C.part t i) = A.part t i := by
    rw [Leaf.part,map_inf,T.left_bar, show T.left (C.flag i) = _ from ef i]
    rfl
  obtain ⟨g,hg⟩ := h.lives
  have via (x) : T.left (g.img x) = q.e.img (T.left x) := by
    simpa using (hg x ⊤).symm
  let p : C.Overlay :=
    { e := g
      holds t i := T.left_le.mp (by rw [via,part]; exact q.holds t i)
      crop ha x := T.left_injective (by rw [T.left_crop ha,via,via,T.left_crop ha,q.crop ha]) }
  exact ⟨C,p,ed,ef,rfl,hg⟩

variable [Fintype F]

lemma hosts_glued (st : T.Stitch) {A : Leaf F S c} {B : Leaf F S d}
    (h : A.Interlaces B) {p : A.Overlay} {q : B.Overlay}
    (hp : T.Hosts A p) (hq : T.swap.Hosts B q) {M} (hM : 0 ≤ M) :
    let z := A.level B
    let l t := p.e.img (z t) ⊔ z (t-M)
    let r t := q.e.img (z t) ⊔ z (t-M)
    Glued (Ioo (c+d+M) H) M (S.density (A.mask.d ⊓ B.mask.d))
      (fun t s => gap (l t) (z s)) (fun t s => gap (r t) (z s)) (fun t s => gap (l t) (r s)) := by
  obtain ⟨C,a,dC,fC,pC,gC⟩ := T.reflect hp
  obtain ⟨D,b,dD,fD,pD,gD⟩ := T.swap.reflect hq
  have inter : C.Interlaces D := by
    intro i j
    rw [pC,pD]
    obtain ⟨k,h1,h2,h3,h4⟩ := h i j
    exact ⟨k,h1,T.left_injective (by rw [fC,fC,h2]),
      h3,T.swap.left_injective (by rw [fD,fD,h4])⟩
  have lvl : T.joint C D = A.level B := by
    change ∀ i, T.right (D.flag i) = _ at fD
    ext1 t
    rw [joint,Leaf.level]
    refine Finset.sup_congr rfl fun i _ => ?_
    rw [pair,pC,pD,st.sharp.1.rect _ _ (D.pure i),fC,fD]
  change T.right D.mask.d = _ at dD
  rw [← lvl, ← dC, ← dD, ← st.sharp.1.rect _ _ D.mask.pure,st.sharp.1.density _ _ D.mask.pure]
  exact T.glued C D inter st a b _ _ gC (fun x y => gD y x) hM

end Sewn
end Segment

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
