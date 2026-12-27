module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Rank

/-! Further flag rules, in particular residues (subquotients). -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}
variable {X Y Z V : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
  [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (V i)]

/-- An exact square embeds X in Y and Z in V, with vertical quotient maps,
such that X contains the kernel of Y → V. -/
structure Pull (e : Macro I) (j : Wire X Y) (k : Wire Z V) (p : Wire X Z) (q : Wire Y V) :
    Prop where
  top : e.Inj j
  bot : e.Inj k
  left : e.Surj p
  right : e.Surj q
  comm : e.Same (q.comp j) (k.comp p)
  kernel : ∀ᶠ i in e.filter, ∀ y, q i y = 0 → ∃ x, j i x = y

variable {j : Wire X Y} {k : Wire Z V} {p : Wire X Z} {q : Wire Y V}
variable {R : I → Type} [∀ i, AddCommGroup (R i)]

lemma Pull.ses_vert (h : e.Pull j k p q) {f : Wire R X} (hf : e.SES f p) :
    e.SES (j.comp f) q where
  inj := h.top.comp hf.inj
  surj := h.right
  exact := by
    filter_upwards [h.kernel,h.comm,h.bot,hf.exact] with i hk hc hi he
    have m (x : X i) : q i (j i x) = k i (p i x) :=
      congrArg (fun g : X i →+ V i => g x) hc
    intro y
    constructor
    · intro hy
      obtain ⟨x,rfl⟩ := hk y hy
      have hx : p i x = 0 := hi (by rw [← m,hy,map_zero])
      obtain ⟨r,rfl⟩ := (he x).mp hx
      exact ⟨r,rfl⟩
    · rintro ⟨r,rfl⟩
      rw [Wire.comp_apply,m,(he _).mpr ⟨r,rfl⟩,map_zero]

lemma Pull.ses_horiz (h : e.Pull j k p q) {g : Wire V R} (hg : e.SES k g) :
    e.SES j (g.comp q) where
  inj := h.top
  surj := hg.surj.comp h.right
  exact := by
    filter_upwards [h.kernel,h.comm,h.left,hg.exact] with i hk hc hs he
    have m (x : X i) : q i (j i x) = k i (p i x) :=
      congrArg (fun g : X i →+ V i => g x) hc
    intro y
    rw [Wire.comp_apply,he]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨x,rfl⟩ := hs z
      obtain ⟨x',hx⟩ := hk (y-j i x) (by rw [map_sub,m,hz,sub_self])
      exact ⟨x' + x, by rw [map_add,hx,sub_add_cancel]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,(m x).symm⟩

lemma Surj.prod (hj : e.Surj j) (hk : e.Surj k) : e.Surj (j.prod k) := by
  filter_upwards [hj,hk] with i h g
  rintro ⟨y,v⟩
  obtain ⟨x,rfl⟩ := h y
  obtain ⟨z,rfl⟩ := g v
  exact ⟨(x,z),rfl⟩

namespace Obj

variable [∀ i, Finite (X i)] [∀ i, Finite (Y i)] [∀ i, Finite (Z i)] [∀ i, Finite (V i)]

/-- Residue is independent of the order of subgroup and quotient. -/
lemma residue (y : e.Obj Y) (h : e.Pull j k p q) :
    (y.ins j).out p = (y.out q).ins k := by
  have a := ((y.arrow_out h.right).comp (y.arrow_ins h.top)).congr h.comm
  have le := (ins_le h.bot).mpr ((from_out h.left).mpr a)
  apply Eq.symm
  apply eq_of_len le
  have l := len_ses y (h.ses_vert h.left.ses)
  rw [ins_comp y h.left.ses.inj h.top] at l
  have r := len_ses y (h.ses_horiz h.bot.ses)
  rw [out_comp y h.right h.bot.ses.surj] at r
  dlinarith [l,r,len_ses (y.ins j) h.left.ses,len_ses (y.out q) h.bot.ses]

lemma out_tensor (x : e.Obj X) (z : e.Obj Z) (hj : e.Surj j) (hk : e.Surj k) :
    (x.tensor z).out (j.prod k) = (x.out j).tensor (z.out k) := by
  apply eq_of_forall_le_iff
  intro u
  have a : (j.prod k).comp Wire.inl = Wire.inl.comp j := Wire.ext (by simp)
  have b : (j.prod k).comp Wire.inr = Wire.inr.comp k := Wire.ext (by simp)
  rw [le_out (hj.prod hk), from_tensor, a, b, ← from_out hj, ← from_out hk]
  exact (from_tensor (g := Wire.id _)).symm

lemma Arrow.out {x : e.Obj X} {y : e.Obj Y}
    (a : x.Arrow j y) (hp : e.Surj p) (hq : e.Surj q)
    (c : e.Same (q.comp j) (k.comp p)) :
    (x.out p).Arrow k (y.out q) :=
  (from_out hp).mpr (((y.arrow_out hq).comp a).congr c)

lemma Arrow.ins {y : e.Obj Y} {v : e.Obj V}
    (a : y.Arrow q v) (hj : e.Inj j) (hk : e.Inj k)
    (c : e.Same (q.comp j) (k.comp p)) :
    (y.ins j).Arrow p (v.ins k) :=
  (to_ins hk).mpr ((a.comp (y.arrow_ins hj)).congr c)

/-- Relabeling relation. -/
structure Iso (x : e.Obj X) (j : Wire X Y) (y : e.Obj Y) : Prop where
  bij : e.Bij j
  eqn : x.out j = y

namespace Iso

variable {x x' : e.Obj X} {y y' : e.Obj Y} {z : e.Obj Z} {v : e.Obj V}

lemma mk_out (x : e.Obj X) (b : e.Bij j) : x.Iso j (x.out j) := ⟨b,rfl⟩

lemma arrow (h : x.Iso j y) : x.Arrow j y := by
  rw [← h.eqn]; exact x.arrow_out h.bij.surj

lemma len (h : x.Iso j y) : x.len = y.len :=
  (len_out_bij x h.bij).symm.trans (congrArg Obj.len h.eqn)

lemma of_arrow (b : e.Bij j) (a : x.Arrow j y) (l : x.len ≤ y.len) : x.Iso j y :=
  ⟨b,(a.iso b l).symm⟩

lemma refl (x : e.Obj X) : x.Iso (Wire.id X) x := ⟨e.bij_id,x.out_id⟩

lemma of_id (h : x.Iso (Wire.id X) x') : x = x' := x.out_id.symm.trans h.eqn

lemma inv (h : x.Iso j y) : y.Iso j.inv x :=
  ⟨h.bij.inv, by rw [← h.eqn, out_inv x h.bij]⟩

lemma comp (g : y.Iso q v) (h : x.Iso j y) : x.Iso (q.comp j) v :=
  .of_arrow (g.bij.comp h.bij) (g.arrow.comp h.arrow) (h.len.trans g.len).le

lemma congr {f : Wire X Y} (h : x.Iso j y) (c : e.Same j f) : x.Iso f y := by
  refine .of_arrow ?_ (h.arrow.congr c) h.len.le
  filter_upwards [h.bij,c] with i hi ci
  rwa [← ci]

lemma tensor (h : x.Iso j y) (g : z.Iso k v) :
    (x.tensor z).Iso (j.prod k) (y.tensor v) :=
  ⟨(inj_prod h.bij.inj g.bij.inj).and (h.bij.surj.prod g.bij.surj),
    by rw [out_tensor x z h.bij.surj g.bij.surj,h.eqn,g.eqn]⟩

lemma shift (h : x.Iso j y) (t : ℝ) : (x.shift t).Iso j (y.shift t) :=
  ⟨h.bij, by rw [out_shift _ h.bij.surj,h.eqn]⟩

lemma anchor (b : e.Bij j) (t : ℝ) : (e.anchor X t).Iso j (e.anchor Y t) :=
  ⟨b,anchor_out b.surj t⟩

lemma d2 (h : x.Iso j y) (g : x'.Iso j y') : x.d2 x' = y.d2 y' := by
  rw [← h.eqn,← g.eqn,d2_out_bij x x' h.bij]

lemma inf (h : x.Iso j y) (g : x'.Iso j y') :
    (x ⊓ x').Iso j (y ⊓ y') :=
  ⟨h.bij, by rw [out_inf _ _ h.bij.surj,h.eqn,g.eqn]⟩

lemma D (h : x.Iso j y) (g : x'.Iso j y') : x.D x' = y.D y' := by
  rw [D_len_inf,D_len_inf,h.len,(h.inf g).len]

lemma le_iff (h : x.Iso j y) (g : x'.Iso j y') : x ≤ x' ↔ y ≤ y' := by
  rw [← D_eq_zero,h.D g,D_eq_zero]

lemma eq_iff (h : x.Iso j y) (g : x'.Iso j y') : x = x' ↔ y = y' := by
  rw [le_antisymm_iff,h.le_iff g,g.le_iff h, ← le_antisymm_iff]

lemma sup (h : x.Iso j y) (g : x'.Iso j y') :
    (x ⊔ x').Iso j (y ⊔ y') :=
  .of_arrow h.bij (h.arrow.sup g.arrow)
    (by dlinarith [valuation x x', valuation y y', h.len,g.len,(h.inf g).len])

lemma clip (h : x.Iso j y) (a b : ℝ) : (x.clip a b).Iso j (y.clip a b) :=
  (h.sup (anchor h.bij a)).inf (anchor h.bij b)

lemma size (h : x.Iso j y) (a b : ℝ) : x.size a b = y.size a b := by
  rw [Obj.size,Obj.size,h.len,h.bij.span_eq]

lemma rank (h : x.Iso j y) (a b : ℝ) (H : Subwire X) :
    x.rank a b H = y.rank a b (H.map j) := by
  rw [← h.eqn,rank_bij x h.bij]

lemma ins_eqn (h : x.Iso j y) : y.ins j = x := by
  rw [ins_eq_out y h.bij,h.inv.eqn]

lemma mk_ins (y : e.Obj Y) (b : e.Bij j) : (y.ins j).Iso j y :=
  ⟨b, by rw [ins_eq_out y b,out_inv' y b]⟩

lemma out (h : x.Iso j y) (hp : e.Surj p) (hq : e.Surj q) (b : e.Bij k)
    (c : e.Same (q.comp j) (k.comp p)) :
    (x.out p).Iso k (y.out q) :=
  ⟨b, by rw [← out_comp x hp b.surj, ← out_congr x (hq.comp h.bij.surj) c,
    out_comp x h.bij.surj hq, h.eqn]⟩

lemma ins (h : y.Iso q v) (hj : e.Inj j) (hk : e.Inj k) (b : e.Bij p)
    (c : e.Same (q.comp j) (k.comp p)) :
    (y.ins j).Iso p (v.ins k) := by
  rw [← h.ins_eqn, ← ins_comp v hj h.bij.inj, ins_congr v (h.bij.inj.comp hj) c,
    ins_comp v b.inj hk]
  exact mk_ins _ b

end Iso
end Obj
end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
