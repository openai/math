module

public import OAI.NumberTheory.BSD.C02.Assign.Blocks
public import OAI.NumberTheory.BSD.C02.Assign.Result

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Assign.Profile
open HeckeWeil G AR Stamp

variable {Site : Type} {C : Catalog Site} {L : C.kind → Slot}
  {I : Type} [Nonempty I] {ρ : Roster I}
  {A B : palette C ρ}

local notation "F" => palette C ρ

variable {W : RowWeb I C} [W.TrayData] [W.Trays] {P : Profile L W} {s t : Stamp L A}

variable (P)

/-- If the stamp has no internal symmetry (here deduced from the rack
having at most one position), all raw points are realized. -/
def equivalence (h : s.Full) (uniq : ∀ j j' : s.n.rack.Pos, j = j') :
    P.Point A ≃ᵢ s.Raw W where
  toFun := read h
  invFun x := P.give s x (fun p => by
    have : p = .refl s := Link.ext (Names.Iso.ext (Rack.Iso.ext fun _ => uniq _ _))
    rw [this]
    exact W.move_refl _)
  left_inv X := (give_rep ..).uniq (read_rep h _)
  right_inv _ := (give_rep ..).read_eq _
  isometry_toFun := read_isometry _ h

/-! ## Plain -/

abbrev bare (L : C.kind → Slot) (h : Plain A) :=
  plain L A (Classical.choice h)

def plainIso (h : Plain A) : P.Point A ≃ᵢ W 1 A.row :=
  P.equivalence (full_plain L A (Classical.choice h)) (fun j => Empty.elim j)

theorem plain_rep (h : Plain A) (X : P.Point A) :
    Rep (bare L h) (P.plainIso h X) X :=
  read_rep (full_plain L A (Classical.choice h)) _

private def plainGate (L : C.kind → Slot) (h : Plain A) (j : Plain B) (g : A ⟶ᵍ B) :
    ((bare L h).gate g).Link (bare L j) where
  e := .refl _
  out := g.perm
  iso := g.perm
  tag _ _ := Tag.ext rfl (Rack.Iso.ext fun k => Empty.elim ((Classical.choice j).pos k))
  pack _ _ _ := rfl

private def plainProd (L : C.kind → Slot) (h : Plain A) (j : Plain B) :
    ((bare L h).prod (bare L j)).Link (bare L (h.box j)) where
  e := .leftUnit 1
  out := .refl _
  iso := .refl _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext fun k => Empty.elim ((Classical.choice (h.box j)).pos k))
  pack _ _ _ := rfl

private def plainArray (L : C.kind → Slot) (h : Plain A) (K : Slots) :
    (bare L ((Plain.copy K).box h)).Link ((bare L h).array (.ofSlots K)) where
  e := .refl _
  out := .refl _
  iso := .refl _
  tag _ _ := Tag.ext rfl (Rack.Iso.ext fun k =>
    Empty.elim ((Classical.choice ((Plain.copy K).box h)).pos k))
  pack _ _ _ := rfl

private theorem array_plain (h : Plain A) (K : Slots) (X : P.Point ((F).copy K ▣ A)) :
    Rep ((bare L h).array (.ofSlots K)) (P.plainIso ((Plain.copy K).box h) X) X := by
  rw [← W.move_refl (P.plainIso _ X)]
  exact (P.plain_rep _ X).link (plainArray L h K)

/-! ## Spectators -/

private theorem full_prod_bare (hs : s.Full) (h : Plain B) :
    (s.prod (bare L h)).Full := by
  intro i x
  let b := Classical.choice h
  let r := Rack.Iso.rightUnit s.n.rack
  let e : A.rack.Iso s.n.rack :=
    (Rack.Iso.rightUnit A.rack).symm.trans
      ((Rack.Iso.prod (.refl _) b.symm).trans (x.send.trans r))
  obtain ⟨d,hd⟩ := hs i ⟨x.base.1, e⟩
  refine ⟨(d,x.base.2), ?_⟩
  change Tag.prod (s.tag i d) _ = x
  rw [hd]
  refine Tag.ext rfl (Rack.Iso.ext ?_)
  rintro (j|j)
  · exact r.pos.symm_apply_apply (x.send.pos (Sum.inl j))
  · exact Empty.elim (b.pos j)

omit [Nonempty I] in
private def lastTwo (U V Z : Row I) (a : Row.Iso (V*Z) (V*Z)) :
    Row.Iso ((U*V)*Z) ((U*V)*Z) :=
  (Row.prodAssoc _ _ _).trans ((Row.Iso.prod (.refl _) a).trans (Row.prodAssoc _ _ _).symm)

variable {D : palette C ρ}

private def watchLink (s : Stamp L A) (h : Plain B) (j : Plain D) (g : B ▣ D ⟶ᵍ B ▣ D) :
    let t := ((s.prod (bare L h)).prod (bare L j)).gate ((F).assoc A B D)
    (t.gate ((F).id A ⊠ᵍ g)).Link t where
  e := .refl _
  out := lastTwo s.bill _ _ g.perm
  iso := lastTwo s.row _ _ g.perm
  tag _ _ := Tag.ext rfl (Rack.Iso.ext (by
    rintro (k|k)
    · rfl
    · exact Empty.elim ((Classical.choice (h.box j)).pos k)))
  pack _ _ _ := rfl

omit [Nonempty I] [W.TrayData] [W.Trays] in
private theorem lastTwo_dist (U V Z : Row I) (p : Row.Iso (V*Z) (V*Z))
    {R : Rack C} (v : W R ((U*V)*Z)) :
    dist v (W.reindex (lastTwo U V Z p) v) =
      dist (W.reindex (Row.prodAssoc U V Z) v)
        (W.reindex (.prod (.refl _) p) (W.reindex (Row.prodAssoc U V Z) v)) := by
  unfold RowWeb.reindex
  rw [← W.dist_move (.refl _) (Row.prodAssoc U V Z) v, W.move_move, W.move_move]
  rfl

private theorem spectator (h : Plain B) (X : P.web ρ (A ▣ B)) :
    ∃ (R : Rack C) (E : Row I) (x : W R (E * B.row)),
      ∀ {D : F} (j : Plain D) (g : B ▣ D ⟶ᵍ B ▣ D) (Y : P.web ρ D),
        watch X Y g = watchRow W E B.row D.row x (P.plainIso j Y) g.perm := by
  let s := front L A
  obtain ⟨x,hx⟩ := exists_read (full_prod_bare (full_front L A) h) X
  refine ⟨_, s.row, x, ?_⟩
  intro D j g Y
  have z := (hx.ten (P.plain_rep j Y)).act ((F).assoc A B D)
  refine (z.dist_eq ((z.act _).link (watchLink s h j g))).trans ?_
  exact lastTwo_dist s.row B.row D.row g.perm (W.ten x (P.plainIso j Y))

/-! ## Single leg -/

@[implicit_reducible] def leaf (ρ : Roster I) (L : C.kind → Slot) (k : C.kind) :
    Stamp L (twig ρ k) :=
  complete _ (.single L k) (.refl _) 1 (ρ.slot 1) (L k).row (Row.unitProd _)
    (fun _ =>
      { toFun := fun d => ⟨d, .refl _⟩
        invFun := Tag.base
        left_inv := fun _ => rfl
        right_inv := fun _ => Tag.ext rfl (Rack.Iso.ext fun _ => rfl) })

theorem full_leaf (ρ : Roster I) (L : C.kind → Slot) (k : C.kind) :
    (leaf ρ L k).Full :=
  full_complete _ _ _ _ _ _ _ _

def soloIso (ρ : Roster I) (k : C.kind) (K : Slot) :
    P.Point (arrayReg K (twig ρ k)) ≃ᵢ W (.single k) (K.row * (L k).row) :=
  P.equivalence ((full_leaf ρ L k).array K) (fun _ _ => rfl)

theorem solo_rep (k : C.kind) (K : Slot) (X : P.Point (arrayReg K (twig ρ k))) :
    Rep ((leaf ρ L k).array K) (P.soloIso ρ k K X) X :=
  read_rep ((full_leaf ρ L k).array K) _

private theorem solo_zero (ρ : Roster I) (k : C.kind) (K : Slot) :
    P.soloIso ρ k K 0 = W.diag K (P.y (.single L k)) := by
  refine ((P.solo_rep (ρ := ρ) k K 0).same (Rep.origin ..)).trans ?_
  have e := form_stack (s := leaf ρ L k) P K (fun _ => 0)
  have z : (leaf ρ L k).form P 0 = P.y (.single L k) := W.unit_ltensor _
  rw [W.stack_zero] at e
  exact e.trans (congrArg (W.stack K) (funext fun _ => z))

/-! ## Readout -/

set_option backward.isDefEq.respectTransparency false in
def reads (ρ : Roster I) (Y : ∀ k, W (.single k) (L k).row)
    (hy : ∀ k, P.y (.single L k) = Y k) :
    Reads W (P.web ρ) L Y where
  plain := P.plainIso
  plain_zero {A} h := (P.plain_rep h 0).same (P.rep_plain_zero A _)
  plain_shift h x t := (P.plain_rep h _).same ((P.plain_rep h x).shift t)
  plain_inf h x y := (P.plain_rep h _).same ((P.plain_rep h x).inf (P.plain_rep h y))
  plain_sup h x y := (P.plain_rep h _).same ((P.plain_rep h x).sup (P.plain_rep h y))
  plain_len {A} h x := by
    have e := (P.plain_rep h x).len_eq
    unfold bare at e
    rw [form_plain] at e
    change len x = len (P.plainIso h x) - len (0 : W 1 A.row) at e
    rw [len_zero, sub_zero] at e
    exact e.symm
  plain_act h j g x := by
    exact (P.plain_rep j _).same (((P.plain_rep h x).act g).link (plainGate L h j g))
  plain_tensor h j x y := by
    exact (P.plain_rep (h.box j) _).same
      (((P.plain_rep h x).ten (P.plain_rep j y)).link (plainProd L h j))
  plain_stack K {_} h x := by
    exact (P.array_plain h K _).same (Rep.stack (.ofSlots K) (fun k => P.plain_rep h (x k)))
  plain_mix K {_} h g x := by
    exact (P.array_plain h K _).same ((P.array_plain h K x).mix (.ofSlots K) g)
  spectator := by exact P.spectator
  solo := P.soloIso ρ
  solo_zero k K := by
    exact (P.solo_zero ρ k K).trans (congrArg (W.diag K) (hy k))
  solo_shift k K x t := (P.solo_rep k K _).same ((P.solo_rep k K x).shift t)
  solo_sup k K x y := (P.solo_rep k K _).same ((P.solo_rep k K x).sup (P.solo_rep k K y))
  solo_mix k K g x := (P.solo_rep k K _).same ((P.solo_rep k K x).mix K g)
  solo_block k K J x :=
    (P.solo_rep k (K*J) _).same ((Rep.stack K fun i => P.solo_rep k J (x i)).fuse K J)

end OAI.NumberTheory.BSD.C02.Assign.Profile
