module
public import OAI.NumberTheory.BSD.RADCOM.C02.PP.Obj

/-! # Gates and splitting on literal predicates -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PP

open Mat Layout Filter

variable {ι : Type 1} {τ : Type} {X : Tile ι τ}
variable {A B C D S T Z Z' : Rows ι} {L M N : Layout τ}

/-! ## Gates -/

namespace Mat

lemma gate_sum (g : A.Gate C) (h : B.Gate D) :
    gate (g.sum h) = (gate g).diag (gate h) := by
  apply ext_out
  · rw [diag_inl]
    ext i c a
    rw [comp_inl_apply, comp_gate_apply]
    rfl
  · rw [diag_inr]
    ext i c a
    rw [comp_inr_apply, comp_gate_apply]
    rfl

end Mat

namespace Iso

lemma gate_trans (g : A.Gate B) (h : B.Gate C) :
    gate (g.trans h) = (gate g).trans (gate h) := ext (Mat.gate_trans ..)

lemma gate_prod (g : A.Gate C) (h : B.Gate D) :
    gate (g.prod h) = (gate g).prod (gate h) := ext (Mat.gate_prod ..)

lemma gate_sum (g : A.Gate C) (h : B.Gate D) :
    gate (g.sum h) = (gate g).diag (gate h) := ext (Mat.gate_sum ..)

end Iso

variable {E : Env X}

namespace Obj
variable [Nonempty ι] [E.Laws]

lemma gate_trans (g : A.Gate B) (h : B.Gate C) (r : L.Hom M) (s : M.Hom N) (P : Obj E A L) :
    gate (g.trans h) (r.trans s) P = gate h s (gate g r P) := by
  simp only [gate, Iso.gate_trans, move_trans]

lemma gate_id (P : Obj E A L) : gate (.refl _) (.refl _) P = P := move_id P

lemma gate_prod (g : A.Gate C) (h : B.Gate D)
    {L' M' : Layout τ} (r : L.Hom L') (s : M.Hom M') (P : Obj E A L) (Q : Obj E B M) :
    gate (g.prod h) (r.append s) (ten P Q) = ten (gate g r P) (gate h s Q) := by
  simp only [gate, Iso.gate_prod, ten_move]

lemma left_unit (P : Obj E A L) :
    gate (fun _ => Equiv.punitProd _) (.left L) (ten (0 : Obj E (Rows.unit ι) .empty) P) = P := by
  rw [← origin, ← swap_atom, ← gate_trans]
  have e : (Hom.swap L empty).trans (.left L) = .right L := by
    ext i
    rcases i with i|i
    · rfl
    · cases i
  rw [e]
  exact ten_unit P

omit [E.Laws] in
lemma iso_proj (e : Iso A C) (f : Iso B D) (b : Bal A B) (c : Bal C D)
    (P : Obj E (A.sum B) L) :
    iso e (proj (.std b) P) = proj (.std c) (iso (e.diag f) P) :=
  ext (by simp [← Form.im_comp, Iso.diag_hom])

omit [E.Laws] in
lemma iso_ker (e : Iso A C) (f : Iso B D) (b : Bal A B) (c : Bal C D)
    (P : Obj E (A.sum B) L) :
    iso f (ker (.std b) P) = ker (.std c) (iso (e.diag f) P) :=
  ext (by simp [Form.im_iso_eq_pre, ← Form.pre_comp, Iso.diag_inv])

lemma germ (u : Filter ι)
    (hu : ∀ {A B : Rows ι} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
      ∀ x : X A L, X.push (.gate g) x = X.push (.gate h) x)
    (P : Obj E A L) :
    ∀ {B} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
      iso (.gate g) P = iso (.gate h) P := by
  refine generate (fun A P => ∀ {B} (g h : A.Gate B), (∀ᶠ i in u, g i = h i) →
    iso (.gate g) P = iso (.gate h) P) ?_ ?_ P
  · intro _ x hx B g h k
    rw [iso_atom, iso_atom]
    exact ext (congrArg Form.atom (hu g h k x))
  · intro A B b P ih
    constructor
    · intro C g h k
      let c := (Iso.gate g).bal.symm.trans b
      let f := Iso.gate (Rows.Gate.refl B)
      rw [iso_proj _ f b c, iso_proj _ f b c]
      unfold f
      rw [← Iso.gate_sum, ← Iso.gate_sum, ih _ (h.sum _)]
      filter_upwards [k] with i hi
      simp [Rows.Gate.sum, hi]
    · intro D g h k
      let c := b.trans (Iso.gate g).bal
      let e := Iso.gate (Rows.Gate.refl A)
      rw [iso_ker e _ b c, iso_ker e _ b c]
      unfold e
      rw [← Iso.gate_sum, ← Iso.gate_sum, ih _ (Rows.Gate.sum _ h)]
      filter_upwards [k] with i hi
      simp [Rows.Gate.sum, hi]

lemma sum_mono (b : Bal A B) {P P' : Obj E A L} {Q Q' : Obj E B L}
    (hp : P ≤ P') (hq : Q ≤ Q') :
    sum b P Q ≤ sum b P' Q' := by
  rw [← sup_eq_right, ← sum_sup, sup_eq_right.mpr hp, sup_eq_right.mpr hq]

lemma ten_sum (b : Bal A B) (P : Obj E A L) (Q : Obj E B L) (T : Obj E C M) :
    iso (.prodAdd C A B) (ten T (sum b P Q)) =
      sum (Bal.rfl.prod b) (ten T P) (ten T Q) := by
  refine ext ?_
  rw [iso_val, ten_val, sum_val, sum_val, ten_val, ten_val, Form.sum,
    Form.ten_inf, Form.ten_pre, Form.ten_pre, Form.sum, Form.im_iso_eq_pre]
  refine Form.ext_mem fun m a => ?_
  rw [Form.mem_pre, Form.inf_eval, Form.inf_eval]
  rw [Submodule.mem_inf, Submodule.mem_inf]
  rw [Form.mem_pre, Form.mem_pre, Form.mem_pre, Form.mem_pre]
  simp [Iso.prodAdd]

end Obj

/-! ## Interval splitting -/

namespace Form

variable {P P' : Form X A L} {Q Q' : Form X B L} {R : Form X (A.sum B) L}

lemma split_join (lo : sum P Q ≤ R) (hi : R ≤ sum P' Q') :
    R ⊔ sum P Q' = sum (im fst R) Q' := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · exact fun _ m _ h => ⟨im_mem _ h, (hi m h).2⟩
    · have h := im_mono fst lo
      rw [im_fst_sum] at h
      exact fun _ m _ ha => ⟨h m ha.1, ha.2⟩
  · intro _ m a ha
    obtain ⟨b, hb, e⟩ := mem_im.mp ha.1
    rw [sup_eval, Submodule.mem_sup]
    refine ⟨b, hb, a-b, ?_, add_sub_cancel ..⟩
    rw [mem_sum, comp_sub, comp_sub, e, post_apply, sub_self]
    exact ⟨Submodule.zero_mem _, Submodule.sub_mem _ ha.2 (hi m hb).2⟩

lemma split_meet (lo : sum P Q ≤ R) (hi : R ≤ sum P' Q') :
    R ⊓ sum P Q' = sum P (pre inr R) := by
  have h := pre_mono inr hi
  rw [pre_inr_sum] at h
  refine ext_mem fun m a => ?_
  rw [inf_eval, Submodule.mem_inf, mem_sum, mem_sum, mem_pre]
  have e : inl ⋄ fst ⋄ a + inr ⋄ snd ⋄ a = a := pair_proj ..
  constructor
  · rintro ⟨ha,hp,-⟩
    have sub := (R m).sub_mem ha (lo m (inl_mem_sum.mpr hp))
    rw [sub_eq_iff_eq_add'.mpr e.symm] at sub
    exact ⟨hp, sub⟩
  · rintro ⟨hp,hq⟩
    refine ⟨?_, hp, h m hq⟩
    rw [← e]
    exact (R m).add_mem (lo m (inl_mem_sum.mpr hp)) hq

end Form

namespace Obj
variable [Nonempty ι] [E.Laws]

lemma splitting {b : Bal A B} {P P' : Obj E A L} {Q Q' : Obj E B L} {R : Obj E (A.sum B) L}
    (lo : sum b P Q ≤ R) (hi : R ≤ sum b P' Q') :
    R ⊔ sum b P Q' = sum b (proj (.std b) R) Q' ∧
    R ⊓ sum b P Q' = sum b P (ker (.std b) R) := by
  rw [le_val, sum_val] at lo hi
  exact ⟨ext (Form.split_join lo hi), ext (Form.split_meet lo hi)⟩

end Obj
end OAI.NumberTheory.BSD.RADCOM.PP
