module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtSlot

/-!
# Composing wire comparisons

`Through.trans` composes with a `Txn`, and compares `flash` with its
slot descent. Also vector versions `pt`, `fp`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Preadditive C] [Abelian D] [Abelian E]

variable {W : Pole ⥤ C} {X : Sh I T D} {Y : Sh J U E}
variable {F : C ⥤ D} {G : D ⥤ E} {τ : TMap Pole T} {σ : TMap T U}
variable (H : Through F τ W X) (R : Txn G σ X Y)

variable (desc : ∀ c : Cut Pole, R.Descends [τ.cut c] [σ.cut (τ.cut c)])

set_option backward.isDefEq.respectTransparency false in
/-- Compose a wire comparison with a transaction. -/
def trans : Through (F ⋙ G) (τ.trans σ) W Y where
  app p := G.mapIso (H.app p) ≪≫ R.app (τ p)
  naturality h := by
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc,
      TMap.trans_apply, Functor.go]
    rw [← G.map_comp_assoc]
    change G.map (F.map (W.go h) ≫ _) ≫ _ = _
    rw [H.naturality, G.map_comp_assoc, Functor.go, R.naturality]
  binary := H.binary
  critical p c h := by
    have := H.critical p c h
    exact IsIso.of_isIso_fac_left (R.qslot_π (desc c) (τ p)).symm
  inert {p q c} h a := by
    have : IsIso ((Γ (QSlot X [τ.cut c])).map (homOfLE (τ.monotone h))) :=
      H.inert h a
    exact IsIso.of_isIso_fac_left ((R.qslot (desc c)).naturality (τ.monotone h)).symm

@[simp] lemma trans_app (p) :
    (H.trans R desc).app p = G.mapIso (H.app p) ≪≫ R.app (τ p) := rfl

variable {H R}

set_option backward.isDefEq.respectTransparency false in
lemma Rel.trans {d : Pole} {e : T} {u : U}
    {f : Sat W W d} {g : Sat X X e} {k : Sat Y Y u}
    (h : H.Rel f g) (j : R.Rel R g k) :
    (H.trans R desc).Rel f k := by
  refine ⟨h.fee.trans j.fee, fun p q a => ?_⟩
  simp only [trans_app, Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map,
    Category.assoc, TMap.trans_apply]
  rw [← G.map_comp_assoc, h.comm, G.map_comp_assoc, j.comm]

variable {v : Place ℚ} {S : Pane v} {p : Pole} {z : Cut T} {w : Cut U}

variable (H R)
set_option backward.isDefEq.respectTransparency false in
lemma trans_flash (h : S.Filed τ p z) (k : S.Filed (τ.trans σ) p w)
    (d : R.Descends [z] [w]) :
    (H.trans R desc).flash S p w =
      G.map (H.flash S p z) ≫ ((R.qslot d).app (τ p)).hom := by
  have le : p ≤ p ⊔ S.τ := le_sup_left
  have := (H.trans R desc).iso_go k (k.sup k.top) le
  rw [← cancel_mono ((Γ _).go ((τ.trans σ).monotone le)),
    flash_spec _ k le le_sup_right, Category.assoc]
  simp only [trans_app, Iso.trans_hom, Functor.mapIso_hom, TMap.trans_apply]
  have hh := H.flash_spec h le le_sup_right
  simp only [Functor.go] at hh ⊢
  rw [← (R.qslot d).naturality (τ.monotone le), ← G.map_comp_assoc (H.flash ..), hh,
    G.map_comp_assoc, G.map_comp_assoc, (R.qslot d).naturality,
    R.qslot_π_assoc, Category.assoc]


variable [HasVectors C] [HasVectors D] [HasVectors E]
variable [Vec.Push F] [Vec.Push G]

section
omit [LinearOrder I]

/-- Wire vector as a point of the matrix system. -/
def pt (p : Pole) (x : Vec (W.obj p)) : Pt X :=
  ⟨τ p, (Vec.push F x).ap (H.app p).hom⟩

@[simp] lemma deg_pt (p x) : (H.pt p x).deg = τ p := rfl

lemma pt_mono {q : Pole} (h : p ≤ q) (x) :
    H.pt p x ≤ H.pt q (x.ap (W.go h)) := by
  refine ⟨τ.monotone h, ?_⟩
  change ((Vec.push F x).ap (H.app p).hom).ap ((Γ X).go (τ.monotone h)) =
    (Vec.push F (x.ap (W.go h))).ap (H.app q).hom
  rw [← Vec.ap_comp, ← H.naturality, Vec.ap_comp, Vec.push_ap]

end

set_option backward.isDefEq.respectTransparency false in
lemma trans_pt (p x) :
    letI := Vec.pushComp F G
    (H.trans R desc).pt p x = R.pt (H.pt p x) := by
  let := Vec.pushComp F G
  simp [Txn.pt,Txn.vec,pt,Vec.push_comp]

section
omit [LinearOrder I]

/-- Pane vector as a point of a quotient slot of the matrix system.
Specified when filed. -/
def fp (S : Pane v) (p : Pole) (z : Cut T) (x : Vec (S.obj W)) : Pt (QSlot X [z]) :=
  ⟨τ p, (Vec.push F x).ap (H.flash S p z)⟩

@[simp] lemma deg_fp (S : Pane v) (p z x) : (H.fp S p z x).deg = τ p := rfl

lemma fp_mono {q : Pole} (h : S.Filed τ p z) (g : S.Filed τ q z) (le : p ≤ q) (x) :
    H.fp S p z x ≤ H.fp S q z x := by
  refine ⟨τ.monotone le, ?_⟩
  change ((Vec.push F x).ap (H.flash S p z)).ap ((Γ _).go (τ.monotone le)) =
    (Vec.push F x).ap (H.flash S q z)
  rw [← Vec.ap_comp, H.flash_go h g le]

lemma fp_top (h : S.Filed τ S.τ z) (x) :
    H.fp S S.τ z x = (H.pt S.τ x).ap (QSlot.π X [z]) := by
  simp [fp,pt,Pt.ap,H.flash_eq h le_rfl]

lemma fp_read [F.Additive] (h : S.Filed τ p z) (x) :
    H.fp S p z (x.ap (S.read W p)) = (H.pt p x).ap (QSlot.π X [z]) := by
  unfold fp pt Pt.ap
  rw [← Vec.push_ap, ← Vec.ap_comp, H.read_flash h, Vec.ap_comp]

end

set_option backward.isDefEq.respectTransparency false in
lemma trans_fp (h : S.Filed τ p z) (k : S.Filed (τ.trans σ) p w)
    (d : R.Descends [z] [w]) (x) :
    letI := Vec.pushComp F G
    (H.trans R desc).fp S p w x = (R.qslot d).pt (H.fp S p z x) := by
  let := Vec.pushComp F G
  simp [Txn.pt,Txn.vec,fp,H.trans_flash R desc h k d,Vec.push_comp]

variable {d : Pole} {e : T} {f : Sat W W d} {g : Sat X X e}

variable {H}

section
omit [LinearOrder I]

lemma Rel.pt (rel : H.Rel f g) {q : Pole} (h : p + d ≤ q) (x) :
    g.pt (H.pt p x) ≤ H.pt q (x.ap (f.app p q h)) := by
  rw [g.pt_le_iff]
  refine ⟨rel.fee h, ?_⟩
  change ((Vec.push F x).ap (H.app p).hom).ap (g.Γ.app _ _ (rel.fee h)) =
    (Vec.push F _).ap (H.app q).hom
  rw [← Vec.ap_comp, ← rel.comm, Vec.ap_comp, Vec.push_ap]

section

variable [VectorSpan C] [VectorSpan D] [Vec.SpanPush F] (H)

lemma span_pt (hw : Vec.Spanned (W.obj p)) :
    Vec.Span (X := (Γ X).obj (τ p)) (Set.range fun x => (H.pt p x).val) :=
  ((hw.push F).iso (H.app p)).mono (by rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩; exact ⟨x,rfl⟩)

lemma span_fp (hw : Vec.Spanned (S.obj W)) (h : S.Filed τ p z) :
    Vec.Span (X := (Γ (QSlot X [z])).obj (τ p)) (Set.range fun x => (H.fp S p z x).val) :=
  ((hw.push F).iso (H.flashIso h)).mono (by rintro _ ⟨_,⟨x,_,rfl⟩,rfl⟩; exact ⟨x,rfl⟩)

lemma comm_of_pt {q} (h : p + d ≤ q) (k : τ p + e ≤ τ q)
    (hp : Vec.Spanned (W.obj p)) (hq : Vec.Spanned (W.obj q))
    (rel : ∀ x, g.pt (H.pt p x) ≤ H.pt q (x.ap (f.app p q h))) :
    F.map (f.app p q h) ≫ (H.app q).hom =
      (H.app p).hom ≫ g.Γ.app _ _ k := by
  apply (hp.push F).ext (H.span_pt hq).spanned
  rintro _ ⟨x,-,rfl⟩
  obtain ⟨_,eq⟩ := g.pt_le_iff.mp (rel x)
  rw [Vec.ap_comp, Vec.ap_comp, Vec.push_ap]
  exact eq.symm

lemma rel_of_pt (hw : ∀ p, Vec.Spanned (W.obj p))
    (rel : ∀ p x, g.pt (H.pt p x) ≤ H.pt (p+d) (x.ap (f.app p (p+d) le_rfl))) :
    H.Rel f g := by
  have rel' (p q : Pole) (h : p + d ≤ q) (x) :
      g.pt (H.pt p x) ≤ H.pt q (x.ap (f.app p q h)) := by
    apply (rel p x).trans
    simpa only [← Vec.ap_comp, Functor.go, f.post] using
      H.pt_mono h (x.ap (f.app p (p+d) le_rfl))
  refine ⟨fun {p q} h => Pt.deg_mono (rel' p q h 0),
    fun p q h => H.comm_of_pt h _ (hw p) (hw q) (rel' p q h)⟩

end

end

section Coherence

variable (H) {F' : C ⥤ E} [Vec.Push F'] {ρ : TMap Pole U}
  (K : Through F' ρ W Y)

omit [LinearOrder J] [Vec.Push F] [Vec.Push G] in
private lemma eq_of_top (h : S.Filed ρ p w) {y : Pt (QSlot Y [w])}
    (deg : y.deg = ρ p)
    (x : Vec (S.obj W)) (le : y ≤ K.fp S (p ⊔ S.τ) w x) :
    y = K.fp S p w x := by
  rcases y with ⟨d,v⟩
  change d = _ at deg
  subst d
  have := K.iso_go h (h.sup h.top) le_sup_left
  apply Pt.mk_eq_mk.mpr
  exact Vec.ap_injective ((Γ _).go (ρ.monotone le_sup_left))
    ((Pt.val_ap_of_le le).trans (Pt.val_ap_of_le (K.fp_mono h (h.sup h.top) le_sup_left x)).symm)

/-- Coherence with a transaction on the wire implies coherence on slots. -/
lemma txn_fp (eq : ∀ p x, R.pt (H.pt p x) = K.pt p x)
    (h : S.Filed τ p z) (k : S.Filed ρ p w)
    (d : R.Descends [z] [w]) (x) :
    (R.qslot d).pt (H.fp S p z x) = K.fp S p w x := by
  have e (r) : σ (τ r) = ρ r := congrArg Pt.deg (eq r 0)
  apply K.eq_of_top k (e p)
  have top : (R.qslot d).pt (H.fp S S.τ z x) = K.fp S S.τ w x := by
    rw [H.fp_top h.top, K.fp_top k.top, Txn.qslot_pt, eq]
  have a := h.sup h.top
  have b := k.sup k.top
  apply ((R.qslot d).pt_mono (H.fp_mono h a le_sup_left x)).trans
  exact Pt.le_of_common
    ((R.qslot d).pt_mono (H.fp_mono h.top a le_sup_right x))
    (top.le.trans (K.fp_mono k.top b le_sup_right x)) (e _).le

end Coherence

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Through
