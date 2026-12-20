module

public import OAI.NumberTheory.BSD.C09.Chart.WarpDefs
public import OAI.NumberTheory.BSD.C09.Chart.WindowOps
public import OAI.NumberTheory.BSD.C09.Chart.SubquotTensor
public import OAI.NumberTheory.BSD.C10.Seat.Slice
public import OAI.NumberTheory.BSD.Prob.Crop.Subquot

/-!
# Tensor on windows

Let `W` be an external tensor on palettes, and suppose given regularity
domains `A B C` such that tensor boxes and corners are regular. We obtain
a tensor on the window palettes by tensoring presentations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Palette
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {G : Stage}

/-! ### An alternative criterion for warp validity -/

private lemma pair_tot [G.Full] (P : Palette G) (x y : P.Expr) :
    total (P.obj (P.pair x y)).Cut = total (P.obj x).Cut + total (P.obj y).Cut := by
  simpa only [pairCut_top] using! P.len_pairCut x y ⊤ ⊤

variable [G.Tensor] [G.TensorFlat] [G.TensorVol]
variable {P Q R : Palette G}

namespace Warp
variable (W : P.Warp Q R)

section
variable [G.Full] {D : Chart P} {E : Chart Q} {F : Chart R}

/-- The grid rule plus integrality of tensors of projections and identities
suffice for warp validity. -/
lemma valid_of_proj
    (hg : ∀ x y, (W.rect x y).Grid (D.d x) (E.d y) (F.d (W.obj x y)))
    (hl : ∀ x x' y,
      F.Integral (W.obj (P.pair x x') y) (W.obj x y) (W.map _ y x y (P.fst x x') (Q.obj y).id) ∧
      F.Integral (W.obj (P.pair x x') y) (W.obj x' y) (W.map _ y x' y (P.snd x x') (Q.obj y).id))
    (hr : ∀ x y y',
      F.Integral (W.obj x (Q.pair y y')) (W.obj x y) (W.map x _ x y (P.obj x).id (Q.fst y y')) ∧
      F.Integral (W.obj x (Q.pair y y')) (W.obj x y') (W.map x _ x y' (P.obj x).id (Q.snd y y'))) :
    W.Valid D E F where
  grid := hg
  distL x x' y U := by
    apply Chart.Isom.extd_cut
    apply Chart.Integral.isom_of_le
    · obtain ⟨h₁,h₂⟩ := hl x x' y
      exact (h₁.lift h₂).congr (Hom.ext fun a => (W.distL_apply ..).symm)
    · rw [F.d_pair_top, (hg _ _).d_top, (hg _ _).d_top, (hg _ _).d_top, D.d_pair_top, pair_tot]
      exact le_of_eq (by ring)
  distR x y y' U := by
    apply Chart.Isom.extd_cut
    apply Chart.Integral.isom_of_le
    · obtain ⟨h₁,h₂⟩ := hr x y y'
      exact (h₁.lift h₂).congr (Hom.ext fun a => (W.distR_apply ..).symm)
    · rw [F.d_pair_top, (hg _ _).d_top, (hg _ _).d_top, (hg _ _).d_top, E.d_pair_top, pair_tot]
      exact le_of_eq (by ring)
end

structure Open (A : P.Domain) (B : Q.Domain) (C : R.Domain) : Prop where
  box {x y U V} : A.reg x U → B.reg y V → C.reg (W.obj x y) ((W.rect x y).box U V)
  corner {x y U U' V V'} : A.reg x U → A.reg x U' → B.reg y V → B.reg y V' →
    C.reg (W.obj x y) ((W.rect x y).corner U U' V V')

variable {W}

lemma Valid.open_domain [G.Full] {D : Chart P} {E : Chart Q} {F : Chart R}
    (h : W.Valid D E F) : W.Open D.domain E.domain F.domain where
  box := (h.grid ..).reg_box
  corner := (h.grid ..).reg_corner

variable {A : P.Domain} {B : Q.Domain} {C : R.Domain}

lemma Open.swap (h : W.Open A B C) : W.swap.Open B A C where
  box hy hx := by rw [swap_rect]; exact h.box hx hy
  corner hy hy' hx hx' := by rw [swap_rect, Rect.swap_corner]; exact h.corner hx hx' hy hy'

end Warp
end OAI.NumberTheory.BSD.Palette

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot
open BSD

variable {G : Stage} [G.Full] [G.Tensor] [G.TensorFlat] [G.TensorVol]
  {X Y A B P : G.Obj} (q : A.Subquot X) (p : B.Subquot Y)

/-- Binary subquotient tensor is represented on cuts by the corresponding cell. -/
lemma pairFolio_along (e : P ≅ₒ A ⊗ₒ B) :
    (rectOfIso e).PairFolio (X.rect Y) q.pull p.pull ((q.tens p).along e (.refl _)).pull where
  lhs := q.pull_folio
  rhs := p.pull_folio
  joint := pull_folio _
  bot := by
    rw [pull_along_bot, tens_pull_bot, Iso.comap_eq_cut, map_sup]
    rfl
  box U V := by
    rw [pull_along_bot, pull_along]
    change e.hom.comap ((q.tens p).pull ((_ : G.Obj).id.map (U ⊗ₛ V))) = _
    rw [Hom.id_map, pull_tens, Iso.comap_eq_cut, Iso.comap_eq_cut, map_sup]
    rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Subquot

namespace OAI.NumberTheory.BSD.Palette.Warp
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
variable {G : Stage} [G.Full] [G.Tensor] [G.TensorFlat] [G.TensorVol]
  {P Q R : Palette G} {A : P.Domain} {B : Q.Domain} {C : R.Domain}
  {X X' Y Y' : G.Obj}
  {W : P.Warp Q R} (o : W.Open A B C)
  {D : Chart P} {E : Chart Q} {F : Chart R}
  (w : A.Win X) (v : B.Win Y) (w' : A.Win X') (v' : B.Win Y')

namespace Open

@[implicit_reducible] def tens (o : W.Open A B C) (w : A.Win X) (v : B.Win Y) :
    C.Win (X ⊗ₒ Y) where
  x := W.obj w.x v.x
  q := (w.q.tens v.q).along (W.iso _ _) (.refl _)
  bot := by
    rw [(w.q.pairFolio_along v.q _).bot]
    exact o.corner w.bot w.top v.bot v.top
  top := by
    rw [(w.q.pairFolio_along v.q _).top]
    exact o.box w.top v.top

lemma tens_r (a b) :
    (o.tens w v).q.r a b ↔ (w.q.tens v.q).r (W.iso _ _ a) b :=
  Subquot.r_along ..

lemma pairFolio :
    (W.rect w.x v.x).PairFolio (X.rect Y) w.q.pull v.q.pull (o.tens w v).q.pull :=
  w.q.pairFolio_along v.q _

lemma sq_tens {f g} (hf : w.q.Sq w'.q f g) {a b} (ha : v.q.Sq v'.q a b) :
    (o.tens w v).q.Sq (o.tens w' v').q (W.map w.x v.x w'.x v'.x f a) (g ⊗ₕ b) := by
  intro x y hxy
  apply (o.tens_r w' v' _ _).mpr
  rw [iso_map_apply]
  exact hf.tens ha ((o.tens_r w v _ _).mp hxy)

@[implicit_reducible] def warp (o : W.Open A B C) : A.palette.Warp B.palette C.palette where
  obj x y := (o.tens x.2 y.2).expr
  iso _ _ := .refl _

@[simp] lemma warp_rect :
    o.warp.rect w.expr v.expr = X.rect Y :=
  Warp.strict_rect_aux ..

@[simp] lemma warp_map (f g) :
    o.warp.map w.expr v.expr w'.expr v'.expr f g = f ⊗ₕ g :=
  Hom.ext fun a => o.warp.iso_map_apply w.expr w'.expr v.expr v'.expr f g a

@[simp] lemma warp_mapIso (f g) :
    o.warp.mapIso w.expr v.expr w'.expr v'.expr f g = f.tens g :=
  Iso.ext fun a => DFunLike.congr_fun (o.warp_map w v w' v' f.hom g.hom) a

end Open

omit [G.Tensor] [G.TensorFlat] [G.TensorVol] in
lemma _root_.OAI.NumberTheory.BSD.Chart.crops_window (D : Chart P) (ha : A ≤ D.domain) (w : A.Win X) :
    (D.d w.x).Crops w.q.pull (D.window ha w) 0 :=
  .restrict w.q.pull_folio (ha _ _ w.bot) (ha _ _ w.top)

namespace Valid

variable (h : W.Valid D E F) (ha : A ≤ D.domain) (hb : B ≤ E.domain) (hc : C ≤ F.domain)
include h

lemma grid_window :
    (X.rect Y).Grid (D.window ha w) (E.window hb v) (F.window hc (o.tens w v)) := by
  apply (h.grid ..).crops (o.pairFolio w v) (D.crops_window ha w) (E.crops_window hb v)
  rw [add_zero]
  exact F.crops_window hc (o.tens w v)

private lemma proj {f g a b} (sf : w.q.Sq w'.q f g) (sa : v.q.Sq v'.q a b)
    (hf : D.Integral w.x w'.x f) (h₁ : E.Integral v.x v'.x a) :
    (F.windows hc).Integral (o.tens w v).expr (o.tens w' v').expr
      (o.warp.map w.expr v.expr w'.expr v'.expr g b) := by
  rw [o.warp_map]
  exact (h.integral hf h₁).window hc _ _ (o.sq_tens w v w' v' sf sa)

lemma windows : o.warp.Valid (D.windows ha) (E.windows hb) (F.windows hc) := by
  apply o.warp.valid_of_proj
  · rintro ⟨X,w⟩ ⟨Y,v⟩
    rw [o.warp_rect w v]
    exact h.grid_window o w v ha hb hc
  · rintro ⟨X,w⟩ ⟨X',w'⟩ ⟨Y,v⟩
    exact ⟨h.proj o (w.pair w') v w v hc
      (fun _ _ hx => ((w.pair_r w').mp hx).1) (fun _ _ => id) (D.integral_fst ..) (E.integral_id _),
      h.proj o (w.pair w') v w' v hc
      (fun _ _ hx => ((w.pair_r w').mp hx).2) (fun _ _ => id) (D.integral_snd ..) (E.integral_id _)⟩
  · rintro ⟨X,w⟩ ⟨Y,v⟩ ⟨Y',v'⟩
    exact ⟨h.proj o w (v.pair v') w v hc
      (fun _ _ => id) (fun _ _ hx => ((v.pair_r v').mp hx).1) (D.integral_id _) (E.integral_fst ..),
      h.proj o w (v.pair v') w v' hc
      (fun _ _ => id) (fun _ _ hx => ((v.pair_r v').mp hx).2) (D.integral_id _) (E.integral_snd ..)⟩

lemma win : h.open_domain.warp.Valid D.win E.win F.win :=
  h.windows _ le_rfl le_rfl le_rfl

omit h in
lemma _root_.OAI.NumberTheory.BSD.Palette.Warp.Open.isom_full (x : P.Expr) (y : Q.Expr) :
    (F.windows hc).Isom
      (o.tens (.full A x) (.full B y)).expr
      (Window.full C (W.obj x y)).expr
      (W.iso x y).symm := by
  refine (F.isom_refl (W.obj x y)).window hc (o.tens (.full A x) (.full B y)) (.full C _) ?_
  intro a b
  refine (o.tens_r _ _ a b).trans ?_
  change R.obj (W.obj x y) at a
  change ((Subquot.refl (P.obj x)).tens (.refl (Q.obj y))).r (W.iso x y a) b ↔ a = (W.iso x y).symm b
  rw [Subquot.refl_tens]
  change W.iso x y a = b ↔ _
  conv => rhs; rw [← (W.iso x y).injective.eq_iff, Iso.apply_symm_apply]

lemma exists_win :
    ∃ V : D.domain.palette.Warp E.domain.palette F.domain.palette,
      V.Valid D.win E.win F.win ∧ ∀ x y,
        F.win.Isom
          (V.obj (Window.full D.domain x).expr (Window.full E.domain y).expr)
          (Window.full F.domain (W.obj x y)).expr
          ((V.iso ..).trans (W.iso x y).symm) :=
  ⟨_, h.win, fun x y => (h.open_domain.isom_full le_rfl x y).congr (Iso.ext fun _ => rfl)⟩

end Valid
end OAI.NumberTheory.BSD.Palette.Warp
