module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Enc
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Wire
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Wt

/-!
# Arrow coherence on binary encodings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Book.Enc

open BookData Sheet OAI.NumberTheory.HeckeWeil Information

variable {W : Coh} [W.Metric] (B : W.Book)

section

variable {n m k : ℕ}

lemma perm_on (g : Wire n ≃ Wire m) :
    perm B g :ₒ B.bit ^ n ⟶ B.bit ^ m := by
  cases Wire.eq g
  exact B.perm_on _

lemma perm_iso (g : Wire n ≃ Wire m) : (perm B g).Iso := B.perm_iso _

lemma perm_eq (g : Equiv.Perm (Wire n)) : perm B g = B.perm g := by
  rfl

lemma perm_id (g : Wire n ≃ Wire m) (h : n = m)
    (t : ∀ x, g x = cast (congrArg Wire h) x) :
    perm B g = (B.bit ^ n).id := by
  subst m
  have : g = Equiv.refl _ := Equiv.ext t
  rw [this, perm_eq, B.perm_refl]

lemma perm_trans (g : Wire n ≃ Wire m) (f : Wire m ≃ Wire k) :
    perm B (g.trans f) = perm B f ⊚ perm B g := by
  cases Wire.eq g
  cases Wire.eq f
  rw [perm_eq, perm_eq, perm_eq, B.perm_trans]

lemma perm_par {n' m' : ℕ} (a : Wire (n+m) ≃ Wire (n'+m'))
    (g : Wire n ≃ Wire n') (f : Wire m ≃ Wire m')
    (h : ∀ x y, a (Wire.zip rfl (x,y)) = Wire.zip rfl (g x, f y)) :
    perm B a = perm B g * perm B f := by
  cases Wire.eq g
  cases Wire.eq f
  rw [perm_eq, perm_eq, perm_eq, ← B.perm_par rfl]
  congr 1
  ext z : 1
  obtain ⟨⟨x,y⟩, rfl⟩ := (Wire.zip rfl).surjective z
  rw [h, Wire.par_zip]

lemma perm_swap (g : Wire (n+m) ≃ Wire (m+n))
    (h : ∀ x y, g (Wire.zip rfl (x,y)) = Wire.zip rfl (y,x)) :
    perm B g = (B.bit ^ n).swap (B.bit ^ m) := by
  rw [perm, ← B.perm_swap rfl (Nat.add_comm ..)]
  congr 1
  ext z : 1
  obtain ⟨⟨x,y⟩, rfl⟩ := (Wire.zip rfl).surjective z
  rw [Equiv.trans_apply, h, Wire.swap_zip]
  exact Wire.cast_zip ..

lemma perm_read (g : Wire n ≃ Wire m) {α : Type} {r : Wire m → α} (hr : Uniform r) (t : ℝ) :
    (W.η.arr (perm B g)).map (((B.page n).read (r ∘ g)).atCut t) = ((B.page m).read r).atCut t := by
  cases Wire.eq g
  rw [perm_eq]; exact B.perm_read g hr t

end

variable {B} {α β γ α' β' : Type} (e : B.Enc α) (f : B.Enc β)

def code (g : α ≃ β) : Wire e.n ≃ Wire f.n :=
  e.label.symm.trans (g.trans f.label)

lemma code_label (g : α ≃ β) (x : α) : e.code f g (e.label x) = f.label (g x) := by
  simp [code]

lemma arrow_eq (g : α ≃ β) :
    e.arrow f g = (f.link.inv ⊚ perm B (e.code f g) ⊚ e.link).back := (e.arrowAux f g).prop

lemma src_link : e.link.src = e.box := e.on.src
lemma tgt_link : e.link.tgt = B.bit ^ e.n := e.on.tgt

lemma src_perm {n m} (g : Wire n ≃ Wire m) : (perm B g).src = B.bit ^ n :=
  (perm_on B g).src
lemma tgt_perm {n m} (g : Wire n ≃ Wire m) : (perm B g).tgt = B.bit ^ m :=
  (perm_on B g).tgt

attribute [local wt] src_link tgt_link iso src_perm tgt_perm perm_iso

variable [BackAPI]

lemma arrow_on' (g : α ≃ β) : e.arrow f g :ₒ f.box.back ⟶ e.box.back := by
  rw [arrow_eq]; wt

lemma arrow_iso' (g : α ≃ β) : (e.arrow f g).Iso := by
  rw [arrow_eq]; wt

omit [BackAPI] in
lemma arrow_eq_of (g : α ≃ β) (a : W.C.Arr) (ha : a.tgt = f.box)
    (h : perm B (e.code f g) ⊚ e.link = f.link ⊚ a) :
    e.arrow f g = a.back := by
  rwₒ [arrow_eq, h, ← Arr.comp_assoc, f.iso.inv_comp, Arr.id_comp]

omit [BackAPI] in
lemma perm_code_id (g : α ≃ β) (h : e.n = f.n)
    (label : ∀ x, f.label (g x) = cast (congrArg Wire h) (e.label x)) :
    perm B (e.code f g) = (B.bit ^ e.n).id :=
  perm_id B _ h (fun y => by
    obtain ⟨x,rfl⟩ := e.label.surjective y
    rw [code_label, label])

lemma arrow_id (g : α ≃ β) (h : e.n = f.n)
    (label : ∀ x, f.label (g x) = cast (congrArg Wire h) (e.label x))
    (link : e.link = f.link) :
    e.arrow f g = e.box.back.id := by
  rw [arrow_eq, perm_code_id _ _ _ h label, Arr.id_comp e.on.tgt,
    ← link, e.iso.inv_comp, src_link, Ob.back_id]

lemma arrow_refl' : e.arrow e (Equiv.refl _) = e.box.back.id :=
  arrow_id _ _ _ rfl (fun _ => rfl) rfl

lemma arrow_relabel' (g : α ≃ β) : e.arrow (e.relabel g) g = e.box.back.id :=
  arrow_id _ _ _ rfl (fun x => congrArg e.label (g.symm_apply_apply x)) rfl

omit [BackAPI] in
lemma arrow_move' {A : W.C.Ob} (j : W.C.Arr) (hj : j :ₒ A ⟶ e.box) (i : j.Iso) :
    (e.move j hj i).arrow e (Equiv.refl _) = j.back := by
  refine arrow_eq_of _ _ _ _ hj.tgt ?_
  rwₒ [perm_code_id (e.move j hj i) e (Equiv.refl _) rfl (fun _ => rfl), Arr.id_comp]
  rfl

lemma arrow_trans' (h : B.Enc γ) (g : α ≃ β) (k : β ≃ γ) :
    e.arrow h (g.trans k) = e.arrow f g ⊚ f.arrow h k := by
  have codeTrans : e.code h (g.trans k) = (e.code f g).trans (f.code h k) := by
    refine Equiv.ext fun x => ?_
    obtain ⟨y,rfl⟩ := e.label.surjective x
    rw [code_label, Equiv.trans_apply (code ..), code_label, code_label]
    rfl
  rw [arrow_eq, arrow_eq, arrow_eq, ← Arr.back_comp, codeTrans, perm_trans]
  simp only [Arr.comp_assoc]
  rwₒ [← Arr.comp_assoc f.link, f.iso.comp_inv, Arr.id_comp]

lemma arrow_symm' (g : α ≃ β) : f.arrow e g.symm = (e.arrow f g).inv := by
  have a := e.arrow_on' f g
  have b := f.arrow_on' e g.symm
  rwₒ [← Arr.id_comp (show _ = (e.arrow f g).src from b.tgt.trans a.src.symm),
    ← (e.arrow_iso' f g).inv_comp, Arr.comp_assoc, ← arrow_trans',
    Equiv.self_trans_symm, arrow_refl', Arr.comp_id]

omit [BackAPI] in
lemma label_prod (x : α) (y : β) :
    (e.prod f).label (x,y) = Wire.zip rfl (e.label x, f.label y) := rfl

omit [BackAPI] in
lemma link_prod : (e.prod f).link = e.link * f.link := rfl

lemma arrow_prodAssoc' (h : B.Enc γ) :
    ((e.prod f).prod h).arrow (e.prod (f.prod h)) (Equiv.prodAssoc _ _ _) =
      ((e.box * f.box) * h.box).back.id := by
  refine arrow_id _ _ _ (Nat.add_assoc e.n f.n h.n) ?_ (mul_assoc e.link f.link h.link)
  rintro ⟨⟨x,y⟩,z⟩
  symm
  exact (Wire.cast_zip (Wire.zip rfl (e.label x,f.label y)) (h.label z)
    (Nat.add_assoc ..)).trans (Wire.zip_assoc rfl rfl _ rfl ..)

omit [BackAPI] in
lemma link_unit : B.unit.link = 1 := Ob.id_one

lemma arrow_prodPUnit' :
    (e.prod B.unit).arrow e (Equiv.prodPUnit _) = e.box.back.id := by
  rw [arrow_id (e.prod B.unit) e _ (Nat.add_zero e.n), box_prod, box_unit, mul_one]
  · rintro ⟨x,y⟩
    exact (Wire.zip_right (e.label x) (B.unit.label y)).symm
  · rw [link_prod, link_unit, mul_one]

lemma arrow_punitProd' :
    (B.unit.prod e).arrow e (Equiv.punitProd _) = e.box.back.id := by
  rw [arrow_id (B.unit.prod e) e _ (Nat.zero_add e.n), box_prod, box_unit, one_mul]
  · rintro ⟨x,y⟩
    symm
    exact (Wire.cast_zip (B.unit.label x) (e.label y) (Nat.zero_add _)).trans (Wire.zip_left ..)
  · rw [link_prod, link_unit, one_mul]

lemma arrow_prod' (e' : B.Enc α') (f' : B.Enc β') (g : α ≃ α') (k : β ≃ β') :
    (e.prod f).arrow (e'.prod f') (g.prodCongr k) = e.arrow e' g * f.arrow f' k := by
  have p : perm B ((e.prod f).code (e'.prod f') (g.prodCongr k)) =
      perm B (e.code e' g) * perm B (f.code f' k) := by
    refine perm_par B _ _ _ (fun x y => ?_)
    obtain ⟨x,rfl⟩ := e.label.surjective x
    obtain ⟨y,rfl⟩ := f.label.surjective y
    rw [code_label, code_label]
    exact code_label _ _ _ (x,y)
  rwₒ [arrow_eq, arrow_eq, arrow_eq, link_prod, link_prod, Arr.Iso.inv_mul, p,
    ← Arr.back_mul, Arr.comp_mul_comp, Arr.comp_mul_comp]

lemma arrow_prodComm' :
    (e.prod f).arrow (f.prod e) (Equiv.prodComm _ _) = f.box.back.swap e.box.back := by
  have p : perm B ((e.prod f).code (f.prod e) (Equiv.prodComm _ _)) =
      (B.bit ^ e.n).swap (B.bit ^ f.n) := by
    refine perm_swap B _ (fun x y => ?_)
    obtain ⟨x,rfl⟩ := e.label.surjective x
    obtain ⟨y,rfl⟩ := f.label.surjective y
    exact code_label _ _ _ (x,y)
  rw [← Ob.back_swap]
  refine arrow_eq_of _ _ _ _ (by rw [box_prod]; wt) ?_
  rw [p, link_prod, link_prod, Ob.swap_nat_on e.on f.on]

end OAI.NumberTheory.BSD.RADCOM.Coh.Book.Enc
