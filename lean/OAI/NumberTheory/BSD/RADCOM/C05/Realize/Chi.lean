module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Stamp
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Profile
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Dial

/-!
# Vanishing Euler characteristics

Samples on curve over positive integer raises have differences
converging to the expected linear slope. Thus curve trial Euler
characteristics tend to zero. On points they vanish outright.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {T : Tower} {C : Sheet} [C.Tensor] [C.Length] {W : World T C}
  {v : Dims kindBlocks} {G : Grove C v}
  {P : Patch W} {A B : HMat ℕ} {i j : G.Tree W}

open scoped Classical

variable {F H : Face} {s : Stamp} {z : Sat.Trial T}

namespace Lab
variable (L : Lab W G)

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending]
include hW

lemma sample_point (f : L.shape.Point F) (p : P.Valid i.axes)
    (a : L.D.Valid A) (b : L.D.Valid B) :
    L.sample i P A F B = L.factor F * mass i P / i.border.μ :=
  (eq_div_iff (L.positive i).ne').mpr
    ((mul_comm ..).trans (L.point f (Shape.Valid.add a b |>.coord) p))

lemma chi_zero (f : L.shape.Point F) (p : P.Valid i.axes) (hs : s.Balanced L.D F) :
    s.chi (L.sample i P 0) F = 0 := by
  cases s with
  | cut A a =>
    obtain ⟨_,_,n,g⟩ := hs
    have c := (Shape.Node.face g).card_le
    rw [Finset.card_insert_of_notMem n, f.card] at c
    exact False.elim (Nat.not_succ_le_self _ c)
  | fork A B X Y =>
    obtain ⟨a,b,x,y,_⟩ := hs
    have u : L.D.Valid 0 := Shape.Valid.zero
    rw [Stamp.chi,L.sample_point f p u a,L.sample_point f p u b,
      L.sample_point f p u x,L.sample_point f p u y]
    ring

lemma lex_point (f : L.shape.Point F) (p : P.Valid i.axes) (h : z.Valid L.D F) :
    (z.line (L.canvas i P) F).Lex := by
  apply (h.complex L.closed (L.smooth p)).lex
  obtain ⟨s,b,m⟩ := L.stamped p h
  obtain ⟨r,val,d,c⟩ := m (S := 0) Shape.Valid.zero
  rw [Grid.shift_zero] at d
  rw [d]
  exact val.zero_defect p (fun _ q => (c q).trans (L.chi_zero f q b))

end Lab

namespace Experiment

variable (E : Experiment W G)

lemma tangent : Tangent W.k E.r E.F E.color E.x :=
  ⟨E.curve,E.pin,E.ker,E.unit⟩

def shift (n : ℕ) : HMat ℕ := (E.drum n).w

lemma valid_shift (n) : E.D.Valid (E.shift n) := (E.valid_drum n).w.coord

lemma factor_insert [HMat.RegionTheory] {p : Wall ℤ} (n : p ∉ E.F)
    (g : E.shape.Point (insert p E.F)) :
    E.factor (insert p E.F) = E.factor E.F * p.wt.quad E.x := by
  have w : E.F.cost.quad E.x = 0 := by
    rw [HMat.quad,QMat.mul_assoc,E.ker,QMat.mul_zero]
    simp
  unfold Lab.factor
  rw [← g.cap_cost (Finset.subset_insert p E.F), E.tangent.cap,
    max_eq_left (HMat.nonneg_iff.mp g.face.cost_nonneg _),
    Face.cost_insert n, HMat.add_quad,w,add_zero]

variable [T.Laws] [C.Ranked] [C.Ab] [C.Rectangle] [C.ProductLength] [C.Biexact]
  [C.Linear KB] [C.Compatible KB] [hW : W.Good] [Appending] [HMat.RegionTheory]
include hW

lemma sample_diff (p : P.Valid i.axes) (a : E.D.Valid A) (b : E.D.Valid B) :
    Tendsto (fun n =>
      E.sample i P (E.shift n) E.F A - E.sample i P (E.shift n) E.F B)
      atTop (𝓝 (E.factor E.F * (A-B).quad E.x * mass i P / i.border.μ)) := by
  have h := ((E.raw_inf p (Shape.Valid.coord a)).sub (E.raw_inf p (Shape.Valid.coord b))).div_const
    (E.norm i)
  have pr : E.price i P A - E.price i P B = (A-B).quad E.x * mass i P := by
    rw [sub_eq_iff_eq_add, ← price_add, sub_add_cancel]
  have val (x y) : x * y / E.norm i = E.factor E.F * x * y / i.border.μ := by
    rw [norm, Lab.scale, div_div_eq_mul_div]; ring
  rw [pr, val] at h
  refine h.congr ?_
  intro n
  rw [sub_sub_sub_cancel_right, raw, raw, ← mul_sub, mul_div_cancel_left₀ _ (E.pos_norm i).ne']
  rfl

lemma stamp_inf (p : P.Valid i.axes) (hs : s.Balanced E.D E.F) :
    Tendsto (fun n => s.chi (E.sample i P (E.shift n)) E.F) atTop (𝓝 0) := by
  cases s with
  | fork A B X Y =>
    obtain ⟨a,b,x,y,e⟩ := hs
    have w := (E.sample_diff p a b).sub (E.sample_diff p x y)
    rw [show A-B = X-Y by rw [sub_eq_sub_iff_add_eq_add]; exact e.trans (add_comm ..),
      sub_self] at w
    refine w.congr ?_
    intro n
    rw [Stamp.chi]
    ring
  | cut A b =>
    obtain ⟨a,k,m,g⟩ := hs
    have pt := E.curve.node.point_insert (Shape.Node.face g) m
    have w := E.sample_diff p a (E.closed.wall.back a k)
    rw [sub_sub_cancel, ← E.factor_insert m pt] at w
    have z := (tendsto_sub_nhds_zero_iff.mpr w).neg
    rw [neg_zero] at z
    refine z.congr ?_
    intro n
    rw [Stamp.chi,E.sample_point pt p (E.valid_shift n) a]
    ring

lemma trial (p : P.Valid i.axes) (h : z.Valid E.D E.F) :
    Tendsto (fun n => (z.line ((E.canvas i P).shift (E.shift n)) E.F).defect)
      atTop (𝓝 0) := by
  obtain ⟨s,b,m⟩ := E.stamped p h
  choose r val d c using (fun n => m (E.valid_shift n))
  have v : Triple.Vanish i.axes r :=
    ⟨val, fun q => (E.stamp_inf q b).congr (fun n => (c n q).symm)⟩
  exact (v.defect p).congr (fun n => (d n).symm)

end Experiment
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
