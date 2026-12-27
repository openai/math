module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court.Rally

/-!
# Crossing from the pair estimate to arbitrary switches

Instead of boosting widths we scan the receiving star first. Then as far as
this receiver is concerned, every source window can be cut down enough to
make the first star subcritical.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court

open Stars Window SharedCat CategoryTheory

variable {ι : Type} {K : Court ι}

/-- A switch with some leaves of the receiver already scanned.
`s` contains all the pending ones. -/
structure Crossing (p : K.Plan) (L : Leg K) (s : Finset ι) (c d : ℝ) where
  A : K.Star
  B : K.Star
  f : A ⟶ B
  src : A.val.root = L.i
  tgt : B.val.root = L.j
  hd : 0 ≤ d
  source : Aster.Ctrl p.H d A.val
  target : Aster.Ctrl c d B.val
  zone : ∀ i, B.val.Leaf i → ∀ t, 0 < B.val.wind i () t → t ∈ p.ball d
  cap : ∀ i, B.val.Leaf i → ∀ t, B.val.wind i () t ≤ p.H
  done : ∀ i, B.val.Leaf i → i ∉ s → ShortWind (5*p.u) (B.val.wind i)

variable {p : K.Plan} {L : Leg K} {c : ℝ}

namespace Crossing
variable {s : Finset ι} {d : ℝ}

section scan

variable [LinearOrder ι] {v : ι} (z : Crossing p L (insert v s) c d)

def skip (nv : ¬z.B.val.Leaf v) : Crossing p L s c d :=
  {z with done := fun i hi ns => z.done i hi (by
    simpa using And.intro (show i ≠ v from fun e => nv (e ▸ hi)) ns)}

variable (hc : p.c ≤ c) (hv : z.B.val.Leaf v)

def scan : Scan K.base K.short c d :=
  ⟨K.habitat,z.B,v,hv,z.target,p.u,p.cut z.hd hc⟩

def step (n : ℕ) : Crossing p L s (c+1) d := by
  let S := z.scan hc hv
  have sub : Trim z.B.val (S.step n).val := S.trim _ _
  exact {
    A := z.A
    B := S.step n
    f := z.f ≫ S.M n
    src := z.src
    tgt := z.tgt
    hd := z.hd
    source := z.source
    target := S.ctrl z.hd _ _
    zone := fun i hi t ht => z.zone i hi t (ht.trans_le (sub.wind i hi _ _))
    cap := fun i hi t => (sub.wind i hi _ _).trans (z.cap i hi t)
    done := fun i hi ns => by
      rcases eq_or_ne i v with rfl|ne
      · exact S.short_of (by change 4*p.u < 5*p.u; linarith [p.pos]) n
      exact (z.done i hi (by simpa using And.intro ne ns)).of_le (sub.wind i hi)
  }

end scan

/-! ### Narrow receiver -/

variable (z : Crossing p L ∅ c d)

lemma in_src : L.i.val ∈ z.A.val.face := z.src ▸ z.A.val.root_mem
lemma leaf : z.B.val.Leaf L.i :=
  ⟨(leOfHom z.f).1 z.in_src, z.tgt.symm ▸ L.ne⟩

lemma src_ctrl : Aster.Ctrl p.c d z.A.val :=
  z.source.mono (by linarith [p.buffered]) (by linarith [p.buffered])

variable (x : Box ι Unit) (hx : x ∈ z.B.val.mask)
include hx

lemma close {i} (hi : z.B.val.Leaf i) {t} (ht : 0 < z.B.val.wind i () t) :
    |t - (x.t i - x.t z.B.val.root)| ≤ 5*p.u := by
  obtain ⟨a,b,e,h⟩ := z.done i hi (Finset.notMem_empty _)
  obtain ⟨l,r⟩ := h _ _ ht
  obtain ⟨l,r⟩ := h _ _ (aboard hx hi).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma small {i} (hi : i ∈ z.A.val.face) {y} (hy : y ∈ z.B.val.mask) :
    |(y.t i - y.t z.A.val.root) - (x.t i - x.t z.A.val.root)| ≤ 10*p.u := by
  have one j (hj : j ∈ z.A.val.face) :
      |(y.t j - y.t z.B.val.root) - (x.t j - x.t z.B.val.root)| ≤ 5*p.u := by
    rcases eq_or_ne j z.B.val.root with rfl|ne
    · rw [sub_self,sub_self,sub_self,abs_zero]
      linarith [p.pos]
    have l : z.B.val.Leaf j := ⟨(leOfHom z.f).1 hj,ne⟩
    exact z.close x hx l (aboard hy l).1
  have := abs_le.mp (one i hi)
  have := abs_le.mp (one _ z.A.val.root_mem)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def atTime := x.t L.i - x.t z.B.val.root

lemma time : z.atTime x ∈ p.ball d :=
  z.zone _ z.leaf _ (aboard hx z.leaf).1

lemma stage [LinearOrder ι] : L.node (p.pair (z.atTime x)) ≤ z.B := by
  refine L.le z.leaf.1 z.tgt (fun t => ?_)
  rcases le_or_gt (z.B.val.wind L.i () t) 0 with n|pos
  · exact n.trans (nonneg ..)
  rw [(p.pair (z.atTime x)).full ((z.close x hx z.leaf pos).trans (by
    change _ ≤ 20*p.u; linarith [p.pos]))]
  exact (z.cap _ z.leaf _).trans (p.height _).1

omit hx

def focus (i : ι) := x.t i - x.t z.A.val.root

def narrow i g :=
  z.A.val.wind i g * plateau (z.focus x i - 10*p.u) (z.focus x i + 10*p.u) p.u

lemma smaller i : z.narrow x i ≤ z.A.val.wind i :=
  fun _ _ => mul_le_of_le_one_right (nonneg ..) (plateau_le_one ..)

/-- Narrow the source until light. -/
def lens : K.Star :=
  ⟨{z.A.val with wind := z.narrow x},
   ⟨z.A.property.1.1, fun _ => mono _⟩,
   fun i hi => (z.A.property.2 i hi).of_le (z.smaller x i)⟩

def toLens : z.A ⟶ z.lens x :=
  homOfLE (Aster.le_root le_rfl rfl (fun i _ => z.smaller x i))

def send : single L.i ⟶ z.lens x := homOfLE (single_le z.in_src)

lemma lens_ctrl : Aster.Ctrl (p.c+1) d (z.lens x).val :=
  fun i hi g => (z.src_ctrl i hi g).cutoff z.hd _ _ (p.cut z.hd le_rfl)

lemma light : Light (z.lens x) := by
  intro i hi
  apply p.light_win (t := z.focus x i) _ _ (z.A.property.1.1 hi.1)
  · intro t ht
    change 0 < z.narrow x i () t at ht
    rw [narrow,mul_apply] at ht
    obtain ⟨l,r⟩ := (plateau_pos p.pos).mp (pos_of_mul_pos_right ht (nonneg ..))
    exact abs_le.mpr ⟨by linarith [p.pos], by linarith [p.pos]⟩
  · exact fun t => ((z.smaller x i () t).trans ((z.source i hi ()).bound _)).trans (by linarith)

include hx

lemma lens_le : z.lens x ≤ z.B := by
  refine ⟨(leOfHom z.f).1, fun y hy => ?_⟩
  obtain ⟨pos,a⟩ := (leOfHom z.f).2 hy
  refine ⟨pos,fun i hi => ?_⟩
  change _ < z.narrow x i () (y.t i - y.t z.A.val.root)
  have h := z.small x hx hi.1 hy
  change |_ - z.focus x i| ≤ _ at h
  rw [abs_le] at h
  rw [narrow,mul_apply,plateau_one p.pos ⟨by linarith, by linarith⟩,mul_one]
  exact a i hi

end Crossing

namespace Ready

variable {C : Type*} [Category* C] [Preadditive C] [FDel C] [LinearOrder ι]
variable {m : Meter C} [m.Lawful] {D : m.Drive} {X : K.Star ⥤ C} {n : ℕ}
variable {I : Type} {d : I → ℝ}
variable (h : K.Ready D X n)
include h

lemma live (hc : p.c ≤ c) (z : ∀ i, Crossing p L ∅ c (d i))
    (ne : ∀ i, (z i).B.val.mask.Nonempty) :
    m.Good d (fun i => X.map (z i).f) := by
  choose x hx using ne
  have hd i := (z i).hd
  have lc i := (z i).lens_ctrl (x i)
  obtain ⟨g,qg,eg⟩ := h.fat p hd (by linarith) lc (fun i => (z i).light _) (fun i => (z i).src)
    (fun i => (z i).send (x i))
  have first := h.slow.stay hd (fun i => (z i).src_ctrl.mono (by linarith) (by linarith)) lc
    (fun _ => rfl) (fun i => (z i).toLens (x i))
  have time i := (z i).time _ (hx i)
  have last := h.slow.stay hd
    (fun i => L.ctrl ((p.pair_ctrl (hd i) (time i)).mono hc (by linarith)))
    (fun i => (z i).target) (fun i => (z i).tgt.symm)
    (fun i => homOfLE ((z i).stage _ (hx i)))
  refine (first.comp ((D.good qg).comp ((h.pair p L hd _ time).comp last))).congr (fun i => ?_)
  rw [factor _ _ (eg i) _ _ (homOfLE ((z i).lens_le _ (hx i))), ← X.map_comp]
  rfl

lemma crossing (s : Finset ι) (hc : p.c ≤ c) (z : ∀ i, Crossing p L s c (d i)) :
    m.Good d (fun i => X.map (z i).f) := by
  induction s using Finset.induction_on generalizing c I with
  | empty =>
    apply Meter.Good.supports (fun i => (z i).B.val.mask.Nonempty)
      (h.live hc (fun _ => z _) Subtype.property)
    exact fun i e => (h.subdivision.empty _ (Set.not_nonempty_iff_eq_empty.mp e)).eq_of_tgt _ _
  | insert v s _ ih =>
    apply Meter.Good.cases (fun i => (z i).B.val.Leaf v) _
      (ih hc (fun i : {i // ¬(z i).B.val.Leaf v} => (z i).skip i.2))
    let J := {i // (z i).B.val.Leaf v}
    let S (i : J) := (z i).scan hc i.2
    have hd (i : J) := (z i).hd
    obtain ⟨u,gu,e⟩ := reconstruct h.slow h.subdivision hd S
    let a (i : J) (j : Fin (S i).length) := (z i).step hc i.2 j
    have g := ih (by linarith) (fun ij : Σ i : J, Fin (S i).length => a ij.1 ij.2)
    refine (Meter.Good.sum (X := fun i : J => X.obj (z i).A) (Y := fun i => X.obj (z i).B)
      (fun i j => X.map (a i j).f ≫ u (i,j))
      (g.comp (gu.pull (fun ij : Σ i : J, Fin (S i).length => (ij.1,ij.2))))
      (Scan.moderate (by linarith [p.large,p.buffered]) hd S)).congr ?_
    intro i
    let w : (z i).A ⟶ (S i).A := (z i).f
    change ∑ j : Fin (S i).length, (X.map (w ≫ (S i).M j) ≫ u (i,j)
      : _ ⟶ X.obj (S i).A) = X.map w
    simp_rw [X.map_comp,Category.assoc]
    rw [← Preadditive.comp_sum, e i, Category.comp_id]

/-- Large-separated-time estimates from still estimates. -/
theorem estimates : Estimates m X K.b n where
  toStill := h.slow
  restrict {I d} hd c A B hA hB f := by
    obtain ⟨p,e⟩ := K.plan (le_max_left 1 c)
    have cH : c ≤ p.H := e.symm ▸ le_max_right 1 c
    have Hc : p.H ≤ p.c := by linarith [p.buffered]
    have mem (z : K.Star) : z.val.root ∈ K.V := z.property.1.1 z.val.root_mem
    apply Meter.Good.finite (K.V ×ˢ K.V) (fun i => ((A i).val.root,(B i).val.root))
      (fun i => Finset.mem_product.mpr ⟨mem _,mem _⟩)
    rintro ⟨a,b⟩ hab J g w
    simp only [Prod.mk.injEq] at w
    rcases eq_or_ne a b with rfl|ne
    · exact h.slow.stay (fun _ => hd _) (fun _ => hA _) (fun _ => hB _)
        (fun i => (w i).1.trans (w i).2.symm) _
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    let L : Leg K := ⟨⟨a,ha⟩,⟨b,hb⟩,ne⟩
    have up j := (hB (g j)).mono cH (add_le_add_right cH _)
    exact h.crossing (p := p) (L := L) K.V le_rfl (fun j =>
      ⟨_,_,f (g j),(w j).1,(w j).2,hd _,
        (hA _).mono cH (add_le_add_right cH _), (up j).mono Hc (add_le_add_right Hc _),
        fun i hi => (up j i hi ()).supp, fun i hi => (up j i hi ()).bound,
        fun _ hi no => (no ((B _).property.1.1 hi.1)).elim⟩)

end Ready
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Telescope.Court
