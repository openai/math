module

public import OAI.NumberTheory.BSD.C06.Diagonal.Face
public import OAI.NumberTheory.BSD.C06.Diagonal.Test
public import OAI.NumberTheory.BSD.C05.Action.Spec
public import OAI.NumberTheory.BSD.C04.Wall.Slice
public import OAI.NumberTheory.BSD.C04.Stab.FaceCutGap
public import OAI.NumberTheory.BSD.C06.Diagonal.Estimate
import OAI.NumberTheory.BSD.C05.Mark.Basic
import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Candidates for the marker action in diagonal transfer

Here we give the relation formula directly (without stabilized action).
Additivity, multiplicativity on the positive cone, wall commutation,
and scalar compatibility then hold exactly as inclusions of relations.
The tests only ask for these inclusions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Diagonal

open ShaFiniteness Stage Obj HeckeWeil.AR Pulse

variable {C : Stage}

def weft {X Y Z : C.Obj} (u : X ⟶ₒ Z) (v : Y ⟶ₒ Z) (q : Z.Cut) :
    (X ×ₒ Y).Cut :=
  (u.comp (X.fst Y) - v.comp (X.snd Y)).comap q

lemma mem_weft {X Y Z : C.Obj} (u : X ⟶ₒ Z) (v : Y ⟶ₒ Z) (q : Z.Cut)
    (x y) : (x,y) ∈ weft u v q ↔ u x - v y ∈ q :=
  Iff.rfl

variable {M : MarkAlg} {k : C.Scalars Kalg}

abbrev Input (M : MarkAlg) (k : C.Scalars Kalg) (α β : Type) [Finite α] [Finite β] :=
  C05.Action.Level M k (.inl : α ↪ α ⊕ β)

namespace Scale

variable {α β : Type} [Finite α] [Finite β]
  (d : Scale) (e : α ↪ β) (X : Input M k α β)

def slice (d : Scale) (α β : Type) : Herm.Slice β (α ⊕ β) ℚ :=
  .blockInr (d.narrow α)

abbrev base (d : Scale) (α : Type) (A : Herm β ℚ) := (d.slice α β).w A

abbrev family (A) := X.obj (d.base α A)

abbrev ops : WallAct WallPos.weight (d.family X) := X.D.slice (d.slice α β)

open Classical in
def posPart (H : Herm α ℚ) : Cone α := if h : 0 ≤ H then ⟨H,h⟩ else 0

def num (a : M.Lbl α) : GOp X.obj X.obj :=
  X.D (d.advance e true (posPart a.wt)) * X.act a

def den (H : Herm α ℚ) : GOp X.obj X.obj :=
  X.D (d.advance e false (posPart H))

def loft (B : Herm β ℚ) (H : Herm α ℚ) (u : Bool) :=
  d.base α B + WallPos.weight (d.advance e u (posPart H))

abbrev trash := X.D.faceCut (d.face e)

/-- Diagonal marker candidates: equality of two images modulo the diagonal face. -/
def candidates : RawActs M e (d.family X) :=
  fun a {_ B} _ =>
    let T := d.loft e B a.wt false
    weft ((d.num e X a).run _ T) ((d.den e X a.wt).run _ T) (d.trash e X T)

lemma den_deg (B H) : d.base α B + (d.den e X H).deg = d.loft e B H false := by
  rw [den, X.D.deg]
  rfl

variable {A B : Herm β ℚ}

omit [Finite β] in
lemma top_eq {H : Herm α ℚ} (hp : 0 ≤ H) (h : A + H.pad e = B) :
    d.base α A + H.pad .inl + WallPos.weight (d.advance e true (posPart H)) =
      d.loft e B H false := by
  rw [add_assoc, loft, posPart, dite_eq_left hp]
  have hs : d.base α B = d.base α A + (H.pad e).pad .inr :=
    h ▸ (d.slice α β).add A _
  rw [hs, add_assoc, ← d.balance e ⟨H,hp⟩]

lemma num_deg {a : M.Lbl α} (hp : 0 ≤ a.wt) (h : A + a.wt.pad e = B) :
    d.base α A + (d.num e X a).deg = d.loft e B a.wt false := by
  rw [num, GOp.deg_mul, X.act.deg, X.D.deg, ← add_assoc, ← d.top_eq e hp h]
  rfl

lemma num_zero {a : M.Lbl α} (hn : ¬0 ≤ a.wt) (I J) :
    (d.num e X a).run I J = 0 := by
  have hz : a.val = 0 := not_not.mp fun ne => hn (M.wt_nonneg a.mem ne)
  rw [num, GOp.run_mul_right _ _ rfl, X.act.zero_val hz, Hom.comp_zero]

lemma mem {a : M.Lbl α} (h : A + a.wt.pad e = B)
    (x : d.family X A) (y : d.family X B) :
    (x,y) ∈ d.candidates e X a h ↔
    ∀ J, (d.num e X a).run _ J x - (d.den e X a.wt).run _ J y ∈ d.trash e X J := by
  refine ⟨fun hxy J => ?_, fun hall => hall (d.loft e B a.wt false)⟩
  by_cases hj : d.loft e B a.wt false = J
  · subst J
    exact hxy
  have zero : (d.num e X a).run (d.base α A) J = 0 := by
    by_cases hp : 0 ≤ a.wt
    · exact GOp.off _ (by rwa [d.num_deg e X hp h])
    · exact d.num_zero e X hp ..
  rw [zero, GOp.off _ (by rwa [d.den_deg]), Hom.zero_apply, Hom.zero_apply, sub_self]
  exact Cut.zero_mem _

lemma sweep {z : GOp X.obj X.obj} (hz : X.D.Intertwine X.D z) (I J) :
    (z.run I J).map (d.trash e X I) ≤ d.trash e X J := by
  rw [Hom.gc]
  apply Finset.sup_le
  intro w hw
  rw [← Hom.gc]
  exact le_trans (GOp.range_sq (hz.single _ _) I J)
    (Finset.le_sup (f := fun w => (X.D.single w ((d.face e).thickness w)).range J) hw)

lemma post {a : M.Lbl α} {h : A + a.wt.pad e = B}
    {x : d.family X A} {y : d.family X B}
    (hxy : (x,y) ∈ d.candidates e X a h)
    {z : GOp X.obj X.obj} (hz : X.D.Intertwine X.D z) (J) :
    (z * d.num e X a).run _ J x - (z * d.den e X a.wt).run _ J y ∈ d.trash e X J := by
  rw [GOp.run_mul_left _ _ _ (sub_add_cancel J _), GOp.run_mul_left _ _ _ (sub_add_cancel J _),
    Hom.comp_apply, Hom.comp_apply, ← map_sub]
  exact Hom.map_le.mp (d.sweep e X hz _ _) ((d.mem e X h _ _).mp hxy _)

lemma num_comm (a) : X.D.Intertwine X.D (d.num e X a) :=
  fun p => (X.D.commute _ p).mul_left (X.commutes a p)

omit [Finite α] in
lemma posPart_add {H K : Herm α ℚ} (hp : 0 ≤ H) (hq : 0 ≤ K) :
    posPart (H + K) = posPart H + posPart K := by
  simp only [posPart, dite_eq_left hp, dite_eq_left hq, dite_eq_left (add_nonneg hp hq)]
  rfl

lemma num_mul {a b : M.Lbl α} (pa : 0 ≤ a.wt) (pb : 0 ≤ b.wt) :
    d.num e X (a * b) = d.num e X a * d.num e X b := by
  unfold num
  rw [MarkAlg.Lbl.wt_mul, posPart_add pa pb, map_add, X.D.add, X.act.mul]
  rw [mul_assoc, ← (X.commutes a _).left_comm, ← mul_assoc]

lemma den_comm H : X.D.Intertwine X.D (d.den e X H) :=
  X.D.intertwine _

open scoped Corr

lemma mul_le {a b : M.Lbl α} (pa : 0 ≤ a.wt) (pb : 0 ≤ b.wt) {F}
    (hb : A + b.wt.pad e = B)
    (ha : B + a.wt.pad e = F)
    (hm : A + (a * b).wt.pad e = F) :
    (Corr.ofCut (d.candidates e X b hb) ;;ₒ Corr.ofCut (d.candidates e X a ha)).cut ≤
      d.candidates e X (a * b) hm := by
  rintro ⟨x,z⟩ ⟨y,h₁,h₂⟩
  refine (d.mem e X hm x z).mpr fun J => ?_
  rw [num_mul d e X pa pb, MarkAlg.Lbl.wt_mul]
  have den_eq : d.den e X (a.wt + b.wt) = d.den e X b.wt * d.den e X a.wt := by
    unfold den
    rw [posPart_add pa pb, map_add, X.D.add']
  rw [den_eq]
  have comm : Commute (d.num e X a) (d.den e X b.wt) := d.num_comm e X a _
  have t := d.post e X (x := x) (y := y) (h := hb) h₁ (d.num_comm e X a) J
  rw [comm.eq] at t
  simpa using (d.trash e X J).add_mem t (d.post e X (h := ha) h₂ (d.den_comm e X b.wt) J)

lemma wall_le (a : M.Lbl α) (p : WallPos β ℚ) {A' B' : Herm β ℚ}
    (h : A + a.wt.pad e = B)
    (h' : A' + a.wt.pad e = B')
    (hA : A + WallPos.weight p = A')
    (hB : B + WallPos.weight p = B') :
    (Corr.ofCut (d.candidates e X a h) ;;ₒ ((d.ops X p).run B B').corr).cut ≤
      (((d.ops X p).run A A').corr ;;ₒ Corr.ofCut (d.candidates e X a h')).cut := by
  rw [ops, X.D.slice_run, X.D.slice_run]
  let z := X.D (WallPos.pad (d.slice α β).e p)
  have hs {U V} (hu : U + WallPos.weight p = V) :
      d.base α U + z.deg = d.base α V := by
    rw [← hu]
    unfold z
    rw [X.D.deg]
    exact ((d.slice α β).add_weight p U).symm
  rintro ⟨x,w⟩ ⟨y,hxy,hw⟩
  change z.run _ _ y = w at hw
  subst w
  refine ⟨z.run _ _ x,rfl,(d.mem e X h' _ _).mpr fun J => ?_⟩
  have hn : Commute (d.num e X a) z := d.num_comm e X a _
  have hd : Commute (d.den e X a.wt) z := d.den_comm e X _ _
  have t := d.post e X (h := h) (x := x) (y := y) hxy (z := z) (X.D.intertwine _) J
  rw [← hn.eq, ← hd.eq, GOp.run_mul_right _ _ (hs hA), GOp.run_mul_right _ _ (hs hB)] at t
  exact t

lemma num_add {a b c : M.Lbl α} (hr : a.AddRel b c) (I J) :
    (d.num e X c).run I J = (d.num e X a).run I J + (d.num e X b).run I J := by
  unfold num
  rw [← hr.2.1, ← hr.1]
  let z := X.D (d.advance e true (posPart a.wt))
  rw [GOp.run_mul_left _ _ _ (sub_add_cancel J z.deg),
    GOp.run_mul_left _ _ _ (sub_add_cancel J z.deg),
    GOp.run_mul_left _ _ _ (sub_add_cancel J z.deg), X.act.add hr, Hom.comp_add]

lemma add_le {a b c : M.Lbl α} (hr : a.AddRel b c)
    (ha : A + a.wt.pad e = B)
    (hb : A + b.wt.pad e = B)
    (hc : A + c.wt.pad e = B) :
    (Corr.ofCut (d.candidates e X a ha) + Corr.ofCut (d.candidates e X b hb)).cut ≤
      d.candidates e X c hc := by
  rintro ⟨x,y⟩ hy
  obtain ⟨u, hu, v, hv, rfl⟩ := Corr.add_apply.mp hy
  refine (d.mem e X hc _ _).mpr fun J => ?_
  rw [num_add d e X hr, Hom.add_apply, map_add, add_sub_add_comm]
  apply Cut.add_mem
  · rw [← hr.2.1]
    exact (d.mem e X ha _ _).mp hu J
  · rw [← hr.2.1, hr.1]
    exact (d.mem e X hb _ _).mp hv J

omit [Finite α] in
lemma posPart_zero : posPart (0 : Herm α ℚ) = 0 := by rw [posPart, dite_eq_left le_rfl]; rfl

lemma scalar_le (r : Kalg) (A) (h : A + (M.scalar α r).wt.pad e = A) :
    (k.map (d.family X A) r).graph ≤ d.candidates e X (M.scalar α r) h := by
  have hz : (M.scalar α r).wt = 0 := rfl
  have hj : d.loft e A (M.scalar α r).wt false = d.base α A := by
    rw [loft, hz, posPart_zero, map_zero, map_zero, add_zero]
  rintro ⟨x,y⟩ hy
  change k.map (X.obj (d.base α A)) r x = y at hy
  rw [candidates, hj, mem_weft]
  rw [num, den, hz, posPart_zero, map_zero, map_zero, X.D.zero, one_mul, GOp.run_one,
    Obj.id_apply, X.linear, hy, sub_self]
  exact Cut.zero_mem _


def gate {c : ℝ} (W : WallSys (α ⊕ β) ℚ C c)
    (B : Herm β ℚ) (H : Herm α ℚ) (u : Bool) :
    W.obj (d.base α B) ⟶ₒ (W.faceCut (d.face e) (d.loft e B H u)).quot :=
  Cut.proj _ ∘ₒ (W.D (d.advance e u (posPart H))).run _ _

lemma presents {H : Herm α ℚ} {a : M.Lbl α} (h : A + a.wt.pad e = B) (hw : a.wt = H) :
    Presents (d.candidates e X a h)
      ((d.trash e X (d.loft e B H false)).proj ∘ₒ (d.num e X a).run _ _)
      (d.gate e X.toWallSys B H false) := by
  subst H
  intro x y
  exact (Cut.proj_eq_proj ..).symm

def along (a : M.Lbl α) (I J) :
    (d.trash e X I).quot ⟶ₒ (d.trash e X J).quot :=
  ((X.act a).run I J).quotMap _ _ (d.sweep e X (fun p => X.commutes a p) I J)

lemma presents_gate {H : Herm α ℚ} {a : M.Lbl α} (h : A + a.wt.pad e = B) (hw : a.wt = H) :
    Presents (d.candidates e X a h)
      (d.along e X a (d.loft e A H true) (d.loft e B H false) ∘ₒ d.gate e X.toWallSys A H true)
      (d.gate e X.toWallSys B H false) := by
  subst H
  intro x y
  have he :
      d.base α A + (X.D (d.advance e true (posPart a.wt))).deg = d.loft e A a.wt true := by
    rw [X.D.deg]; rfl
  rw [d.presents e X h rfl x y]
  rw [num, ← (X.commutes a _).eq, GOp.run_mul_right _ _ he]
  rfl

lemma along_range (a : M.Lbl α) {I J} (h : I + a.wt.pad .inl = J) :
    (d.trash e X J).proj.map ((X.act a).range J) ≤ (d.along e X a I J).range := by
  have hs : I + (X.act a).deg = J := by rw [X.act.deg]; exact h
  rw [GOp.range_eq _ hs, Hom.map_le]
  intro x hx
  obtain ⟨v,rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_range.mpr ⟨(d.trash e X I).proj v,rfl⟩

omit [Finite β] in
lemma loft_balance {H : Herm α ℚ} (hp : 0 ≤ H) (h : A + H.pad e = B) :
    d.loft e A H true + H.pad .inl = d.loft e B H false := by
  rw [loft, add_right_comm]
  exact d.top_eq e hp h

lemma minus_loft_pd {H : Herm α ℚ} (hp : 0 ≤ H)
    (h : (B - H.pad e - H.pad e).PD) :
    (d.loft e B H false - H.pad .inl - H.pad .inl).PD := by
  let l := WallPos.weight (d.advance e true (posPart H))
  let r := WallPos.weight (d.advance e false (posPart H))
  have hpd : (d.base α (B - H.pad e - H.pad e) + (l+l-r)).PD :=
    ((narrow_pd d).block h).add_nonneg (d.advance_bound e _)
  have hs : d.base α (B - H.pad e - H.pad e) =
      d.base α B - (H.pad e).pad .inr - (H.pad e).pad .inr := by
    rw [base, (d.slice α β).sub, (d.slice α β).sub]
    rfl
  have hw : H.pad .inl + l = (H.pad e).pad .inr + r := by
    unfold l r posPart
    rw [dite_eq_left hp]
    exact d.balance e ⟨H,hp⟩
  suffices d.base α B + r - H.pad .inl - H.pad .inl =
      d.base α (B - H.pad e - H.pad e) + (l+l-r) from this.symm ▸ hpd
  rw [hs, eq_sub_of_add_eq hw]
  abel

lemma cover_err {a b : M.Lbl α} (hp : a.Pencil b)
    (ha : A + a.wt.pad e = B) (hb : A + b.wt.pad e = B)
    (h : (B - a.wt.pad e - b.wt.pad e).PD) :
    gap ⊤ (d.candidates e X a ha ⊔ d.candidates e X b hb ⊔ (Obj.snd _ _).ker) ≤
      2 * (gap ⊤ (d.gate e X.toWallSys A a.wt true).range +
           gap ⊤ (d.gate e X.toWallSys B a.wt false).range) := by
  have hw := hp.wt_eq.symm
  rw [hw] at h
  let I := d.loft e A a.wt true
  let J := d.loft e B a.wt false
  have nn := hp.2.nonneg
  have hs : I + a.wt.pad .inl = J := d.loft_balance e nn ha
  have hc : (X.act a).range J ⊔ (X.act b).range J = ⊤ := by
    apply X.marker_cover hp J
    rw [hw]
    exact d.minus_loft_pd e nn h
  apply Presents.gap_cover (d.presents_gate e X ha rfl) (d.presents_gate e X hb hw)
  apply top_unique
  rw [← (d.trash e X J).range_proj, ← Hom.map_top, ← hc, Hom.map_sup]
  exact sup_le_sup (d.along_range e X a hs) (d.along_range e X b (by rwa [hw]))

end Scale
end OAI.NumberTheory.BSD.C06.Diagonal
